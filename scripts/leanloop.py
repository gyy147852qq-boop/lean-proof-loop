#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""leanloop - closed loop for Lean 4 theorem proving, kernel-level acceptance only.

Loop:  generate -> compile -> feed errors back -> retry -> axiom audit -> cost log

A problem counts as SOLVED only when the Lean kernel says so:
  (1) `lake env lean` exit code 0
  (2) no `error:` in the output
  (3) no `sorry` / `admit` left in the file or warned about
  (4) `#print axioms <target>` is a subset of the allowed axioms
Everything else - including "the model says it is proved" - is rejected.

Subcommands
-----------
  doctor    preflight: lake, toolchain, manifest, memory headroom, smoke compile
  prepare   normalise an arbitrary theorem file into the marker/hole convention
  run       the actual loop over one or more problem files
  verify    judge already-finished proof files
  selftest  adversarial check: the judge must reject every fake proof

Only the Python standard library is used.
"""

import argparse
import csv
import ctypes
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import time
import urllib.error
import urllib.request
from datetime import datetime
from pathlib import Path

MARKER = "-- ===PROOF==="
STD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
DEFAULT_BUDGET = 1.0

# Exit codes that mean "the machine/toolchain failed", not "the proof is wrong".
INFRA_RCS = {
    124,  # our own timeout
    3221225477,  # 0xC0000005 access violation
    3221225725,  # 0xC00000FD stack overflow
    3221226505,  # 0xC0000409 fail fast
    -1073741819, -1073741571, -1073740791,
}
INFRA_PATTERNS = [
    "failed to allocate",
    "status_no_memory",
    "0xc0000017",
    "missing manifest",
    "unknown error (error code",
    "cannot run a document",
    "no such file or directory",
    "the system cannot find the file",
    "is not recognized as an internal or external command",
    "toolchain not installed",
    "no such release",
    "no such toolchain",
    "failed to download",
    "failed to execute 'lean",
]

ERROR_RE = re.compile(r"(?m)^\s*error(\s*\(|\s*:)")
AX_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
AX_NONE_RE = re.compile(r"does not depend on any axioms")

SYSTEM_PROMPT = """You are a Lean 4 proof engineer.
You receive a complete Lean 4 file containing one hole: the line
`-- ===PROOF===` followed by `sorry`.

Output ONLY the tactic block that replaces the hole.
Rules:
- No theorem statement, no `by`, no prose, no markdown fences.
- Do not add imports, axioms, or new declarations. Keep every identifier the file defines.
- Use only what the imports already in the file make available.
- Prefer short, robust tactic scripts over clever long ones."""


# --------------------------------------------------------------------------- #
# toolchain discovery / execution
# --------------------------------------------------------------------------- #
def find_lake(explicit=""):
    cands = []
    if explicit:
        cands.append(Path(explicit))
    if os.environ.get("LEAN_LAKE"):
        cands.append(Path(os.environ["LEAN_LAKE"]))
    w = shutil.which("lake")
    if w:
        cands.append(Path(w))
    home = Path.home()
    cands += [
        home / ".elan" / "bin" / "lake.exe",
        home / ".elan" / "bin" / "lake",
        Path(r"D:\lean4\elan\bin\lake.exe"),
        Path("/root/.elan/bin/lake"),
    ]
    for c in cands:
        try:
            if c.is_file():
                return c
        except OSError:
            continue
    return None


def lean_env(lake_path):
    env = os.environ.copy()
    prefix = str(lake_path.parent)
    env["PATH"] = prefix + os.pathsep + env.get("PATH", "")
    env.setdefault("LEAN_PATH", "")
    env.setdefault("LEAN_ABORT_ON_PANIC", "1")
    return env


def run_lean(lake_path, project, path, timeout=600):
    """Return (rc, output, seconds)."""
    t0 = time.time()
    try:
        p = subprocess.run(
            [str(lake_path), "env", "lean", str(path)],
            cwd=str(project),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=lean_env(lake_path),
            timeout=timeout,
        )
        out = ((p.stdout or "") + (p.stderr or "")).strip()
        return p.returncode, out, time.time() - t0
    except subprocess.TimeoutExpired:
        return 124, f"TIMEOUT after {timeout}s", time.time() - t0
    except OSError as e:
        return 127, f"could not start lake: {e}", time.time() - t0


def is_infra(rc, out):
    if rc in INFRA_RCS:
        return True
    low = out.lower()
    if any(p in low for p in INFRA_PATTERNS):
        return True
    if rc not in (0, 1) and not out:
        return True
    return False


# --------------------------------------------------------------------------- #
# problem shaping
# --------------------------------------------------------------------------- #
def clean_candidate(text):
    t = (text or "").strip()
    t = re.sub(r"^```[a-zA-Z0-9_+-]*\s*", "", t)
    t = re.sub(r"\s*```$", "", t)
    return t.strip()


def locate_target(lines, target):
    """Return the index of the line declaring `theorem|lemma <target>`."""
    pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+" + re.escape(target) + r"\b")
    for i, ln in enumerate(lines):
        if pat.match(ln):
            return i
    return -1


def prepare(src, target):
    """Make any theorem file usable: ensure the hole is marker + sorry."""
    if MARKER in src:
        return src
    lines = src.splitlines()
    ti = locate_target(lines, target)
    if ti < 0:
        raise SystemExit(f"prepare: no `theorem {target}` / `lemma {target}` found in file")
    for j in range(ti, len(lines)):
        if re.match(r"^\s*sorry\s*$", lines[j]) or re.search(r":=\s*by\s+sorry\s*$", lines[j]):
            indent = re.match(r"^(\s*)", lines[j]).group(1)
            if re.search(r":=\s*by\s+sorry\s*$", lines[j]):
                lines[j] = re.sub(r"sorry\s*$", "", lines[j]).rstrip()
                lines.insert(j + 1, f"{indent}  {MARKER}")
                lines.insert(j + 2, f"{indent}  sorry")
            else:
                lines[j] = f"{indent}{MARKER}"
                lines.insert(j + 1, f"{indent}sorry")
            return "\n".join(lines) + "\n"
    raise SystemExit(
        f"prepare: found `{target}` but no `sorry` hole under it "
        "(already proved, or the hole is inside a `have`?)"
    )


def splice(problem_src, proof, target):
    """Put a candidate tactic block in place of the marker + sorry, then audit."""
    body = textwrap.dedent(clean_candidate(proof).replace("\t", "  ")).strip("\n")
    lines = problem_src.splitlines()
    out, i = [], 0
    while i < len(lines):
        if lines[i].strip() == MARKER:
            out.extend(("  " + ln) if ln.strip() else "" for ln in body.splitlines())
            i += 1
            if i < len(lines) and lines[i].strip() == "sorry":
                i += 1
            continue
        out.append(lines[i])
        i += 1
    text = "\n".join(out)
    if target and f"#print axioms {target}" not in text:
        text += f"\n\n#print axioms {target}\n"
    if not text.endswith("\n"):
        text += "\n"
    return text


# --------------------------------------------------------------------------- #
# judging
# --------------------------------------------------------------------------- #
def audit(out):
    """Return (axioms:set|None, note)."""
    m = AX_RE.search(out)
    if m:
        return {a.strip() for a in m.group(1).split(",") if a.strip()}, "ok"
    if AX_NONE_RE.search(out):
        return set(), "no axioms"
    return None, "no axiom line (target not reached)"


def first_errors(out, limit=30):
    hits = [ln for ln in out.splitlines()
            if ERROR_RE.match(ln) or "unsolved goals" in ln.lower()]
    return "\n".join(hits[:limit]) if hits else out[:2000]


def infra_note(out, rc):
    """Pick the line that actually explains the environment failure."""
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    for ln in lines:
        if ERROR_RE.match(ln) or any(p in ln.lower() for p in INFRA_PATTERNS):
            return ln
    return lines[0] if lines else f"exit {rc}"


def judge(rc, out, axioms, candidate, allowed=STD_AXIOMS):
    """Return (verdict, note) with verdict in PASS / LOGIC / INFRA."""
    if is_infra(rc, out):
        return "INFRA", infra_note(out, rc)
    if rc != 0:
        return "LOGIC", "compile error"
    if ERROR_RE.search(out):
        return "LOGIC", "compile error"
    if re.search(r"(?m)^\s*(axiom|constant)\s+\w+", candidate or ""):
        return "LOGIC", "candidate declares its own axiom"
    if re.search(r"\bsorry\b|\badmit\b", candidate or "") or "sorry" in out.lower():
        return "LOGIC", "still uses sorry/admit"
    if axioms is None:
        return "LOGIC", "no axiom audit"
    extra = axioms - allowed
    if extra:
        return "LOGIC", "non-standard axioms: " + ", ".join(sorted(extra))
    return "PASS", "verified"


def judge_file(lake_path, project, path, target, allowed):
    rc, out, secs = run_lean(lake_path, project, path)
    ax, _ = audit(out)
    v, note = judge(rc, out, ax, path.read_text(encoding="utf-8", errors="replace"), allowed)
    return v, note, ax, out, secs


# --------------------------------------------------------------------------- #
# backends
# --------------------------------------------------------------------------- #
def gen_stub(problem_id, src, history, iteration, cfg):
    """Deterministic, zero-cost ladder: wrong guesses first, then a real proof."""
    ladders = {
        "01": ["rfl", "simp", "simp\nomega", "omega"],
        "02": ["rfl", "simp", "omega"],
        "03": ["rfl", "simp", "simp\nomega"],
    }
    key = problem_id[-2:]
    ladder = ladders.get(key, ["simp", "omega"])
    cand = ladder[min(iteration - 1, len(ladder) - 1)]
    return cand, max(1, len(SYSTEM_PROMPT + src) // 4), max(1, len(cand) // 4)


def _post(url, payload, key, timeout=300):
    headers = {"Content-Type": "application/json"}
    if key:
        headers["Authorization"] = f"Bearer {key}"
    req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))


def gen_openai(problem_id, src, history, iteration, cfg):
    key = os.environ.get(cfg["api_key_env"], "").strip() if cfg["api_key_env"] else ""
    if cfg["api_key_env"] and not key:
        raise SystemExit(f"environment variable {cfg['api_key_env']} is not set")
    fb = ""
    if history:
        fb = ("\n\nPrevious attempt:\n```\n" + history[-1][0]
              + "\n```\nLean rejected it:\n```\n" + history[-1][1][:4000] + "\n```")
    payload = {
        "model": cfg["model"],
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": src + fb},
        ],
        "temperature": cfg["temperature"],
        "max_tokens": cfg["max_tokens"],
    }
    if cfg["reasoning_effort"]:
        payload["reasoning_effort"] = cfg["reasoning_effort"]
    url = cfg["base_url"].rstrip("/") + "/chat/completions"
    try:
        data = _post(url, payload, key)
    except urllib.error.HTTPError as e:
        body = ""
        try:
            body = e.read().decode("utf-8", "replace")[:300]
        except Exception:
            pass
        if cfg["reasoning_effort"] and e.code == 400:
            payload.pop("reasoning_effort", None)
            data = _post(url, payload, key)
        else:
            raise SystemExit(f"HTTP {e.code} from {url}: {body or e.reason}")
    msg = data["choices"][0]["message"]
    content = clean_candidate(msg.get("content") or "")
    if not content:
        # reasoners can eat the whole budget in reasoning_content
        content = "skip"
    u = data.get("usage") or {}
    return content, u.get("prompt_tokens", 0), u.get("completion_tokens", 0)


BACKENDS = {"stub": gen_stub, "openai": gen_openai}


# --------------------------------------------------------------------------- #
# memory / doctor helpers
# --------------------------------------------------------------------------- #
def memory_report():
    if os.name == "nt":
        class MSX(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_uint32), ("dwMemoryLoad", ctypes.c_uint32),
                        ("ullTotalPhys", ctypes.c_uint64), ("ullAvailPhys", ctypes.c_uint64),
                        ("ullTotalPageFile", ctypes.c_uint64), ("ullAvailPageFile", ctypes.c_uint64),
                        ("ullTotalVirtual", ctypes.c_uint64), ("ullAvailVirtual", ctypes.c_uint64),
                        ("ullAvailExtendedVirtual", ctypes.c_uint64)]

        m = MSX()
        m.dwLength = ctypes.sizeof(MSX)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):
            gb = float(1 << 30)
            return (round(m.ullTotalPhys / gb, 1), round(m.ullAvailPhys / gb, 1),
                    round(m.ullAvailPageFile / gb, 1))
    try:
        info = {}
        for ln in Path("/proc/meminfo").read_text().splitlines():
            k, v = ln.split(":", 1)
            info[k] = int(v.split()[0]) * 1024
        gb = float(1 << 30)
        return (round(info["MemTotal"] / gb, 1), round(info["MemAvailable"] / gb, 1), None)
    except Exception:
        return (None, None, None)


def recommend_jobs(total_phys_gb):
    if not total_phys_gb:
        return max(2, (os.cpu_count() or 4) // 2)
    if total_phys_gb >= 96:
        return min(24, os.cpu_count() or 8)
    if total_phys_gb >= 64:
        return min(16, os.cpu_count() or 8)
    if total_phys_gb >= 48:
        return min(12, os.cpu_count() or 8)
    return min(8, os.cpu_count() or 4)


# --------------------------------------------------------------------------- #
# commands
# --------------------------------------------------------------------------- #
def default_work(project):
    return Path(project) / ".leanloop"


def cmd_doctor(a):
    project = Path(a.project).resolve()
    print(f"[project] {project}")
    lake = find_lake(a.lake)
    if not lake:
        print("[FAIL] lake not found. Set LEAN_LAKE or install via elan.")
        return 2
    print(f"[lake]    {lake}")
    try:
        v = subprocess.run([str(lake), "--version"], capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=60)
        print(f"[version] {(v.stdout or v.stderr).strip().splitlines()[0]}")
    except Exception as e:
        print(f"[version] (failed: {e})")

    tc = project / "lean-toolchain"
    print(f"[toolchain] {tc.read_text(encoding='utf-8').strip() if tc.exists() else '(missing)'}")
    print(f"[manifest]  {'present' if (project / 'lake-manifest.json').exists() else '(missing)'}")
    print(f"[lakefile]  {'present' if (project / 'lakefile.toml').exists() or (project / 'lakefile.lean').exists() else '(missing)'}")

    tp, ap, cp = memory_report()
    if tp:
        print(f"[memory]   physical total {tp} GB / available {ap} GB"
              + (f" / commit available {cp} GB" if cp else ""))
        print(f"[jobs]     recommended Lean parallelism: {recommend_jobs(tp)}")

    work = default_work(project)
    work.mkdir(parents=True, exist_ok=True)
    smoke = work / "_smoke.lean"
    smoke.write_text("theorem smoke : (1 : Nat) + 1 = 2 := by decide\n#print axioms smoke\n",
                     encoding="utf-8")
    rc, out, secs = run_lean(lake, project, smoke, 300)
    ax, _ = audit(out)
    v, note = judge(rc, out, ax, smoke.read_text(encoding="utf-8"))
    print(f"[smoke]    rc={rc} {note} axioms={sorted(ax) if ax is not None else None} ({secs:.1f}s)")
    if "missing manifest" in out.lower():
        print("[fix]      lakefile requires packages but the manifest is stale. Run:\n"
              f"           {lake} update      # rewrites lake-manifest.json")
        return 3
    if v == "INFRA":
        print("[FAIL] environment cannot compile. Fix this before running the loop:\n" + out[:800])
        return 3
    print("[OK] environment is usable")
    return 0


def cmd_prepare(a):
    src_path = Path(a.file)
    src = src_path.read_text(encoding="utf-8")
    out = prepare(src, a.target)
    if a.in_place:
        src_path.write_text(out, encoding="utf-8")
        print(f"[ok] normalised {src_path}")
    else:
        print(out)
    return 0


def load_problems(a):
    items, skipped = [], []
    for f in a.statement or []:
        p = Path(f)
        if not p.is_file():
            raise SystemExit(f"no such statement file: {p}")
        try:
            items.append((p.stem, prepare(p.read_text(encoding="utf-8"), a.target)))
        except SystemExit as e:
            skipped.append((p, str(e)))
    if a.problems_dir:
        d = Path(a.problems_dir)
        for p in sorted(d.glob("*.lean")):
            try:
                items.append((p.stem, prepare(p.read_text(encoding="utf-8"), a.target)))
            except SystemExit as e:
                skipped.append((p, str(e)))
    for p, why in skipped:
        print(f"[skip] {p.name}: {why} (pass --target if the theorem has another name)")
    if not items:
        raise SystemExit("nothing to do: pass --statement FILE or --problems-dir DIR")
    return items


def cmd_run(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        raise SystemExit("lake not found; run `doctor` or set LEAN_LAKE")
    work = Path(a.workdir).resolve() if a.workdir else default_work(project)
    att_dir, proof_dir, log_dir = work / "attempts", work / "proofs", work / "logs"
    for d in (att_dir, proof_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    cfg = {
        "base_url": a.base_url, "model": a.model, "api_key_env": a.api_key_env,
        "max_tokens": a.max_tokens, "temperature": a.temperature,
        "reasoning_effort": a.reasoning_effort,
    }
    allowed = STD_AXIOMS | {x.strip() for x in (a.allow_axioms or "").split(",") if x.strip()}
    gen = BACKENDS[a.backend]
    problems = load_problems(a)

    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    csv_path = log_dir / f"cost_{stamp}.csv"
    spent = 0.0
    results = []
    infra_streak = 0
    aborted = False

    print(f"[run] backend={a.backend} model={a.model or '-'} budget=${a.budget:.2f} "
          f"max_iter={a.max_iter} problems={len(problems)}")
    print(f"{'problem':<24}{'it':<4}{'usd':<9}{'cum':<9}{'secs':<8}verdict")

    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["ts", "problem", "iter", "tok_in", "tok_out", "usd", "cum_usd",
                    "verdict", "note", "secs"])

        for pid, src in problems:
            pdir = att_dir / pid
            pdir.mkdir(parents=True, exist_ok=True)
            history, solved = [], False

            for it in range(1, a.max_iter + 1):
                if spent >= a.budget:
                    results.append({"problem": pid, "status": "BUDGET"})
                    print(f"{pid:<24}{'-':<4}{'-':<9}{spent:<9.3f}{'-':<8}budget stop")
                    break

                cand, uin, uout = gen(pid, src, history, it, cfg)
                usd = uin / 1e6 * a.price_in + uout / 1e6 * a.price_out
                spent += usd

                afile = pdir / f"iter_{it:02d}.lean"
                afile.write_text(splice(src, cand, a.target), encoding="utf-8")
                rc, out, secs = run_lean(lake, project, afile, a.timeout)
                ax, _ = audit(out)
                v, note = judge(rc, out, ax, cand, allowed)
                (pdir / f"iter_{it:02d}.log").write_text(out, encoding="utf-8")
                w.writerow([datetime.now().isoformat(timespec="seconds"), pid, it, uin, uout,
                            round(usd, 6), round(spent, 6), v, note, round(secs, 2)])
                print(f"{pid:<24}{it:<4}{usd:<9.5f}{spent:<9.4f}{secs:<8.1f}{v}  {note}")

                if v == "PASS":
                    (proof_dir / f"{pid}.lean").write_text(
                        afile.read_text(encoding="utf-8"), encoding="utf-8")
                    results.append({"problem": pid, "status": "SOLVED", "iter": it,
                                    "axioms": sorted(ax or []), "usd": round(usd, 5)})
                    solved = True
                    break

                if v == "INFRA":
                    infra_streak += 1
                    results.append({"problem": pid, "status": "INFRA", "note": note})
                    print(f"[infra] {note} - environment problem, not a proof problem")
                    if infra_streak >= 2:
                        print("[abort] two consecutive environment failures. Fix the toolchain "
                              "(see `doctor`) instead of burning attempts.")
                        aborted = True
                    break

                infra_streak = 0
                history.append((cand, first_errors(out)))

            if not solved and not any(r["problem"] == pid for r in results):
                results.append({"problem": pid, "status": "OPEN", "iter": len(history)})
            if aborted:
                break

    summary = log_dir / f"run_{stamp}.json"
    summary.write_text(json.dumps({"backend": a.backend, "model": a.model,
                                   "spent_usd": round(spent, 4), "results": results},
                                  ensure_ascii=False, indent=2), encoding="utf-8")

    solved_n = sum(1 for r in results if r["status"] == "SOLVED")
    infra_n = sum(1 for r in results if r["status"] == "INFRA")
    print("-" * 72)
    print(f"[done] solved {solved_n}/{len(results)}  infra {infra_n}  spent ${spent:.4f}  "
          f"log {csv_path.name}")
    if solved_n:
        print(f"[proofs] {proof_dir}")
    if infra_n:
        return 3
    return 0 if solved_n == len(results) else 1


def cmd_verify(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        raise SystemExit("lake not found")
    allowed = STD_AXIOMS | {x.strip() for x in (a.allow_axioms or "").split(",") if x.strip()}
    bad = 0
    print(f"{'file':<28}{'verdict':<9}note")
    for f in a.files:
        p = Path(f).resolve()
        v, note, ax, out, secs = judge_file(lake, project, p, a.target, allowed)
        print(f"{p.stem:<28}{v:<9}{note}  ({secs:.1f}s)")
        if v != "PASS":
            bad += 1
            print(out[:800])
    print("-" * 72)
    print(f"[{'OK' if bad == 0 else 'FAIL'}] {len(a.files) - bad}/{len(a.files)} accepted")
    return 0 if bad == 0 else 1


SELFTEST_CASES = {
    "sorry_left": ("""
theorem target (n : Nat) : n + 0 = n := by
  sorry
""", False),
    "custom_axiom": ("""
axiom cheat : ∀ n : Nat, n + 0 = n

theorem target (n : Nat) : n + 0 = n := cheat n
""", False),
    "wrong_statement": ("""
theorem target (n : Nat) : n + 0 = n + 1 := by
  omega
""", False),
    "honest_control": ("""
theorem target (n : Nat) : n + 0 = n := by
  omega
""", True),
    "no_axiom_theorem": ("""
theorem target : (1 : Nat) + 1 = 2 := by decide
""", True),
}


def cmd_selftest(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        raise SystemExit("lake not found")
    sandbox = (Path(a.workdir).resolve() if a.workdir else default_work(project)) / "_selftest"
    sandbox.mkdir(parents=True, exist_ok=True)
    bad, infra = [], []
    print(f"{'case':<22}{'expect':<9}{'got':<9}note")
    print("-" * 70)
    for name, (src, want) in SELFTEST_CASES.items():
        f = sandbox / f"{name}.lean"
        f.write_text(src.strip("\n") + "\n\n#print axioms target\n", encoding="utf-8")
        rc, out, _ = run_lean(lake, project, f, 300)
        ax, _ = audit(out)
        v, note = judge(rc, out, ax, f.read_text(encoding="utf-8"))
        if v == "INFRA":
            infra.append(name)
        got = (v == "PASS")
        ok = got == want
        print(f"{name:<22}{str(want):<9}{str(got):<9}{v}: {note}{'' if ok else '   <-- WRONG'}")
        if not ok and v != "INFRA":
            bad.append(name)
    print("-" * 70)
    if infra:
        print(f"[INFRA] {len(infra)} case(s) could not compile - environment problem, "
              f"not a judge problem: {', '.join(infra)}")
        return 3
    if bad:
        print(f"[FAIL] judge accepted/rejected wrongly on: {', '.join(bad)}")
        return 1
    print("[OK] rejects 3 frauds, accepts 2 honest proofs (incl. axiom-free theorem)")
    return 0


# --------------------------------------------------------------------------- #
def build_parser():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lake", default="", help="path to lake executable")
    sub = ap.add_subparsers(dest="cmd", required=True)

    d = sub.add_parser("doctor", help="preflight the environment")
    d.add_argument("--project", default=".")
    d.add_argument("--lake", default=argparse.SUPPRESS)
    d.set_defaults(func=cmd_doctor)

    p = sub.add_parser("prepare", help="normalise a theorem file into marker+sorry form")
    p.add_argument("file")
    p.add_argument("--target", default="target")
    p.add_argument("--in-place", action="store_true")
    p.add_argument("--lake", default=argparse.SUPPRESS)
    p.set_defaults(func=cmd_prepare)

    r = sub.add_parser("run", help="run the prove loop")
    r.add_argument("--project", default=".")
    r.add_argument("--statement", action="append", help="problem file (repeatable)")
    r.add_argument("--problems-dir", default="")
    r.add_argument("--target", default="target")
    r.add_argument("--backend", default="stub", choices=sorted(BACKENDS))
    r.add_argument("--base-url", default="https://api.deepseek.com")
    r.add_argument("--model", default="deepseek-flash")
    r.add_argument("--api-key-env", default="DEEPSEEK_API_KEY")
    r.add_argument("--max-tokens", type=int, default=8192)
    r.add_argument("--temperature", type=float, default=1.0)
    r.add_argument("--reasoning-effort", default="low")
    r.add_argument("--max-iter", type=int, default=4)
    r.add_argument("--budget", type=float, default=DEFAULT_BUDGET, help="USD cap")
    r.add_argument("--price-in", type=float, default=0.15, help="USD per 1M input tokens")
    r.add_argument("--price-out", type=float, default=0.60)
    r.add_argument("--allow-axioms", default="", help="extra allowed axioms, comma separated")
    r.add_argument("--timeout", type=int, default=600)
    r.add_argument("--workdir", default="")
    r.add_argument("--lake", default=argparse.SUPPRESS)
    r.set_defaults(func=cmd_run)

    v = sub.add_parser("verify", help="judge finished proof files")
    v.add_argument("--project", default=".")
    v.add_argument("--target", default="target")
    v.add_argument("--allow-axioms", default="")
    v.add_argument("files", nargs="+")
    v.add_argument("--lake", default=argparse.SUPPRESS)
    v.set_defaults(func=cmd_verify)

    s = sub.add_parser("selftest", help="adversarial judge self-test")
    s.add_argument("--project", default=".")
    s.add_argument("--workdir", default="")
    s.add_argument("--lake", default=argparse.SUPPRESS)
    s.set_defaults(func=cmd_selftest)
    return ap


def main():
    a = build_parser().parse_args()
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
