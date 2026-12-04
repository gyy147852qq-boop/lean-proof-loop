#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""leanloop - closed loop for Lean 4 theorem proving, kernel-level acceptance only.

Loop: generate -> compile -> feed errors back -> retry -> axiom audit -> cost log.

A problem counts as SOLVED only when the Lean kernel says so:
  (1) `lake env lean` exits 0 and prints no error diagnostic;
  (2) the target has no sorry/admit or sorryAx dependency;
  (3) `#print axioms <target>` is a subset of the explicitly allowed axioms.
Everything else - including "the model says it is proved" - is rejected.

Subcommands: new, doctor, prepare, run, verify, selftest.
Only the Python standard library is used.
"""

import argparse
import csv
import ctypes
import fnmatch
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path

MARKER = "-- ===PROOF==="
AUDIT_MARKER = "-- ===LEANLOOP_AUDIT==="
STD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
DEFAULT_BUDGET = 1.0
DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.36.0"

# Machine/toolchain failures are never fed back as if they were proof errors.
INFRA_RCS = {
    3221225477,  # 0xC0000005 access violation
    3221225725,  # 0xC00000FD stack overflow
    3221226505,  # 0xC0000409 fail fast
    1073807364,  # 0x40010004 externally terminated (seen on removable drives)
    -1073741819, -1073741571, -1073740791,
}
INFRA_PATTERNS = [
    "failed to allocate", "status_no_memory", "0xc0000017", "0x40010004",
    "missing manifest", "unknown error (error code", "cannot run a document",
    "no such file or directory", "the system cannot find the file",
    "is not recognized as an internal or external command", "toolchain not installed",
    "no such release", "no such toolchain", "failed to download",
    "failed to execute 'lean", "unknown module prefix", "object file",
    "could not resolve", "unknown package", "failed to open file",
    "the manifest is out of date",
]

ERROR_RE = re.compile(r"(?im)(?:^|\s)error\s*(?::|\()")
AX_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
AX_NONE_RE = re.compile(r"does not depend on any axioms")
AXIOM_LINE_RE = re.compile(r"depends on axioms:|does not depend on any axioms")
TARGET_PRAGMA_RE = re.compile(r"(?m)^\s*--\s*@target\s+([A-Za-z0-9_.'!?]+)\s*$")
DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"
    r"([A-Za-z0-9_'!?]+)\b")
NATIVE_DECIDE_PATTERN = "*native_decide.ax_*"
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.'!?]+)\s*$")
SEC_RE = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_.'!?]+))?\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.'!?]+))?\s*$")

SYSTEM_PROMPT = """You are a Lean 4 proof engineer.
You receive a complete Lean 4 file containing one hole: the line
`-- ===PROOF===` followed by `sorry`.

Output ONLY the tactic block that replaces the hole.
Rules:
- No theorem statement, no `by`, no prose, no markdown fences.
- Do not add imports, axioms, or new declarations. Keep every identifier the file defines.
- Use only what the imports already in the file make available.
- Prefer short, robust tactic scripts over clever long ones.
- Never invent a lemma name. If a name is not certain, let Lean find it with
  `exact?`, `apply?`, `simp?` or `rw?`, then use the name Lean prints.
- If a previous candidate is repeated in the feedback, return a materially different proof."""


class BackendError(Exception):
    """An API/configuration failure, not a Lean proof failure."""


# --------------------------------------------------------------------------- #
# Small text/Lean helpers
# --------------------------------------------------------------------------- #
def strip_comments(text):
    """Remove Lean line/nested block comments while preserving strings and newlines."""
    s = text or ""
    out = []
    i, depth = 0, 0
    in_string, escaped, line_comment = False, False, False
    while i < len(s):
        c = s[i]
        n = s[i + 1] if i + 1 < len(s) else ""
        if line_comment:
            if c == "\n":
                line_comment = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
            continue
        if depth:
            if c == "/" and n == "-":
                out.extend((" ", " "))
                depth += 1
                i += 2
            elif c == "-" and n == "/":
                out.extend((" ", " "))
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if in_string:
            out.append(c)
            if escaped:
                escaped = False
            elif c == "\\":
                escaped = True
            elif c == '"':
                in_string = False
            i += 1
            continue
        if c == '"':
            in_string = True
            out.append(c)
            i += 1
        elif c == "-" and n == "-":
            out.extend((" ", " "))
            line_comment = True
            i += 2
        elif c == "/" and n == "-":
            out.extend((" ", " "))
            depth = 1
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def clean_candidate(text):
    """Extract a tactic block from common model response shapes."""
    raw = (text or "").replace("\t", "  ")
    if not raw.strip():
        return ""
    t = raw.strip()
    fences = list(re.finditer(r"```([^\n`]*)\r?\n?(.*?)```", t, re.S))
    if fences:
        chosen = next((m for m in fences if m.group(1).strip().lower()
                       in {"lean", "lean4", "tactic", "tactics"}), fences[0])
        t = textwrap.dedent(chosen.group(2)).strip()
    else:
        t = textwrap.dedent(raw).strip()
    t = textwrap.dedent(t).strip()
    lines = t.splitlines()
    if lines:
        m = re.match(r"^by(?:\s+(.*))?$", lines[0].strip())
        if m:
            first = (m.group(1) or "").strip()
            rest = textwrap.dedent("\n".join(lines[1:])).strip("\n")
            t = ((first + "\n") if first else "") + rest
    return textwrap.dedent(t).strip()


def declaration_names(src):
    names = []
    for ln in strip_comments(src).splitlines():
        m = DECL_RE.match(ln)
        if m:
            names.append(m.group(1))
    return names


def locate_target(lines, target):
    pat = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"
        + re.escape(target) + r"\b")
    clean = strip_comments("\n".join(lines)).splitlines()
    for i, ln in enumerate(clean):
        if pat.match(ln):
            return i
    return -1


def detect_hole_target(src, preferred="target"):
    """Find the declaration owning the sole hole; never guess among multiple holes."""
    clean = strip_comments(src)
    lines = clean.splitlines()
    positions = []
    for i, ln in enumerate(lines):
        m = DECL_RE.match(ln)
        if m:
            positions.append((i, m.group(1)))
    raw_lines = (src or "").splitlines()
    holes = []
    for k, (start, name) in enumerate(positions):
        end = positions[k + 1][0] if k + 1 < len(positions) else len(lines)
        chunk = "\n".join(lines[start:end])
        raw_chunk = "\n".join(raw_lines[start:end])
        if MARKER in raw_chunk or re.search(r"\bsorry\b", chunk):
            holes.append(name)
    if preferred in holes:
        return preferred
    if len(holes) == 1:
        return holes[0]
    if not holes:
        raise SystemExit("no theorem/lemma with a marker or `sorry` hole was found")
    raise SystemExit("multiple holes found; pass --target or add `-- @target <name>`")


def detect_target(src, default="target"):
    """Backward-compatible helper: pragma, existing preferred target, then detection."""
    m = TARGET_PRAGMA_RE.search(src or "")
    if m:
        return m.group(1)
    if default and locate_target((src or "").splitlines(), default) >= 0:
        return default
    try:
        return detect_hole_target(src, default or "target")
    except SystemExit:
        names = declaration_names(src)
        if len(set(names)) == 1:
            return names[0]
        raise


def resolve_target(src, explicit="", require_hole=False):
    m = TARGET_PRAGMA_RE.search(src or "")
    target = m.group(1) if m else explicit
    if target:
        if locate_target((src or "").splitlines(), target) < 0:
            raise SystemExit(f"no `theorem {target}` / `lemma {target}` found in file")
        return target
    if require_hole:
        return detect_hole_target(src)
    return detect_target(src)


def namespace_stack(lines, upto):
    stack = []
    clean = strip_comments("\n".join(lines[:upto])).splitlines()
    for ln in clean:
        m = NS_RE.match(ln)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = SEC_RE.match(ln)
        if m:
            stack.append(("sec", m.group(1) or ""))
            continue
        m = END_RE.match(ln)
        if m:
            name = m.group(1)
            if name:
                for i in range(len(stack) - 1, -1, -1):
                    if stack[i][1] == name:
                        del stack[i:]
                        break
            elif stack:
                stack.pop()
    return [n for kind, n in stack if kind == "ns"]


def audit_block(target, namespaces):
    out = [AUDIT_MARKER]
    out += [f"namespace {n}" for n in namespaces]
    out.append(f"#print axioms {target}")
    out += [f"end {n}" for n in reversed(namespaces)]
    return "\n".join(out)


def extract_statement(src, target):
    """Whitespace-normalised declaration text through `:=`, for --expect checks."""
    lines = src.splitlines()
    clean = strip_comments(src).splitlines()
    ti = locate_target(lines, target)
    if ti < 0:
        return None
    buf = []
    for i in range(ti, len(lines)):
        m = re.search(r":=", clean[i] if i < len(clean) else "")
        if m:
            buf.append(lines[i][:m.start()])
            break
        buf.append(lines[i])
    else:
        return None
    return " ".join(" ".join(buf).split())


def first_diff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def diff_hint(expect, got, width=70):
    i = first_diff(expect, got)
    lo = max(0, i - width // 2)
    return (f"    expected: ...{expect[lo:i + width]}...\n"
            f"    got     : ...{got[lo:i + width]}...")


def prepare(src, target=""):
    """Normalise one theorem hole to marker + sorry without changing its statement."""
    target = resolve_target(src, target, require_hole=True)
    if MARKER in src:
        return src
    lines = src.splitlines()
    clean = strip_comments(src).splitlines()
    ti = locate_target(lines, target)
    if ti < 0:
        raise SystemExit(f"prepare: no `theorem {target}` / `lemma {target}` found in file")
    for j in range(ti, len(lines)):
        ln = clean[j] if j < len(clean) else ""
        if re.match(r"^\s*sorry\s*$", ln) or re.search(r":=\s*by\s+sorry\s*$", ln):
            indent = re.match(r"^(\s*)", lines[j]).group(1)
            if re.search(r":=\s*by\s+sorry\s*$", ln):
                lines[j] = re.sub(r"sorry\s*$", "", lines[j]).rstrip()
                lines.insert(j + 1, f"{indent}  {MARKER}")
                lines.insert(j + 2, f"{indent}  sorry")
            else:
                lines[j] = f"{indent}{MARKER}"
                lines.insert(j + 1, f"{indent}sorry")
            return "\n".join(lines) + "\n"
    raise SystemExit(f"prepare: found `{target}` but no top-level `sorry` hole under it")


def splice(problem_src, proof, target):
    """Replace exactly one hole and always append our own final axiom audit."""
    body = textwrap.dedent(clean_candidate(proof)).strip("\n") or "sorry"
    lines = problem_src.splitlines()
    markers = [i for i, ln in enumerate(lines) if ln.strip() == MARKER]
    if len(markers) != 1:
        raise SystemExit(f"expected exactly one `{MARKER}` hole, found {len(markers)}")
    ti = locate_target(lines, target)
    if ti < 0:
        raise SystemExit(f"target `{target}` disappeared before splicing")
    namespaces = namespace_stack(lines, ti)
    out, i = [], 0
    while i < len(lines):
        if lines[i].strip() == MARKER:
            indent = re.match(r"^(\s*)", lines[i]).group(1) or "  "
            out.extend((indent + ln) if ln.strip() else "" for ln in body.splitlines())
            i += 1
            if i < len(lines) and strip_comments(lines[i]).strip() == "sorry":
                i += 1
            continue
        out.append(lines[i])
        i += 1
    # Never trust an audit command supplied by the statement or the model. Ours is last.
    text = "\n".join(out).rstrip("\n") + "\n\n" + audit_block(target, namespaces) + "\n"
    return text


# --------------------------------------------------------------------------- #
# Toolchain discovery / process execution
# --------------------------------------------------------------------------- #
def find_lake(explicit=""):
    cands = []
    if explicit:
        cands.append(Path(explicit))
    if os.environ.get("LEAN_LAKE"):
        cands.append(Path(os.environ["LEAN_LAKE"]))
    home = Path.home()
    # Prefer the real elan shim over PATH: some Windows PATH entries are shell
    # wrappers which fail under subprocess/PowerShell pipelines.
    cands += [home / ".elan" / "bin" / "lake.exe", home / ".elan" / "bin" / "lake"]
    w = shutil.which("lake")
    if w:
        cands.append(Path(w))
    cands += [Path(r"D:\lean4\elan\bin\lake.exe"), Path("/root/.elan/bin/lake")]
    for c in cands:
        try:
            if c.is_file():
                return c
        except OSError:
            pass
    return None


_GIT_CANDIDATES = (
    r"C:\Program Files\Git\cmd",
    r"C:\Program Files (x86)\Git\cmd",
    r"D:\Git\cmd",
)


def ensure_git(env):
    """Lake shells out to `git` for package/manifest inspection.

    A Git install that is present but absent from PATH makes every compile in a
    Mathlib project fail with `failed to execute 'git'`, which the judge would
    honestly but uselessly report as INFRA. Prepend the usual Windows locations
    when `git` cannot be resolved.
    """
    if os.name != "nt":
        return env
    path = env.get("PATH", "")
    if shutil.which("git", path=path):
        return env
    cands = list(_GIT_CANDIDATES)
    local = os.environ.get("LOCALAPPDATA")
    if local:
        cands.append(str(Path(local) / "Programs" / "Git" / "cmd"))
    for d in cands:
        try:
            if Path(d, "git.exe").is_file():
                env["PATH"] = d + os.pathsep + path
                return env
        except OSError:
            pass
    return env


def lean_env(lake_path):
    env = os.environ.copy()
    env["PATH"] = str(lake_path.parent) + os.pathsep + env.get("PATH", "")
    env.setdefault("LEAN_PATH", "")
    env.setdefault("LEAN_ABORT_ON_PANIC", "1")
    return ensure_git(env)


_LEAN_PATH_CACHE = {}
_LEAN_PATH_LOCK = threading.Lock()


def project_lean_path(lake_path, project, timeout=45):
    """Cache Lake's package path for Windows versions that do not forward it.

    Probed lazily: only when a compile already failed with `unknown module
    prefix`. Running `lake env` before every compile would add a cold-start
    Lake invocation (seconds, sometimes a lock wait) to the hot path.
    """
    key = (str(lake_path), str(Path(project).resolve()))
    with _LEAN_PATH_LOCK:
        if key in _LEAN_PATH_CACHE:
            return _LEAN_PATH_CACHE[key]
    value = ""
    try:
        p = subprocess.run([str(lake_path), "env"], cwd=str(project), capture_output=True,
                           text=True, encoding="utf-8", errors="replace",
                           env=lean_env(lake_path), timeout=timeout)
        if p.returncode == 0:
            for ln in ((p.stdout or "") + (p.stderr or "")).splitlines():
                m = re.match(r"^(?:export\s+)?LEAN_PATH=(.*)$", ln.strip())
                if m:
                    value = m.group(1).strip().strip('"')
                    break
    except (subprocess.TimeoutExpired, OSError):
        value = ""
    with _LEAN_PATH_LOCK:
        _LEAN_PATH_CACHE[key] = value
    return value


def _kill_process_tree(p):
    if p.poll() is not None:
        return
    try:
        if os.name == "nt":
            subprocess.run(["taskkill", "/PID", str(p.pid), "/T", "/F"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           timeout=15, check=False)
        else:
            os.killpg(p.pid, signal.SIGKILL)
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        p.kill()
    except OSError:
        pass


def _compile_once(lake_path, project, path, timeout, env):
    kwargs = {"cwd": str(project), "stdin": subprocess.DEVNULL,
              "stdout": subprocess.PIPE, "stderr": subprocess.PIPE, "env": env}
    if os.name == "nt":
        kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP
    else:
        kwargs["start_new_session"] = True
    t0 = time.time()
    try:
        p = subprocess.Popen([str(lake_path), "env", "lean", str(path)], **kwargs)
    except OSError as e:
        return 127, f"could not start lake: {e}", time.time() - t0
    timed_out = False
    try:
        stdout, stderr = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        _kill_process_tree(p)
        try:
            stdout, stderr = p.communicate(timeout=15)
        except subprocess.TimeoutExpired:
            stdout, stderr = b"", b""
    out = ((stdout or b"").decode("utf-8", "replace")
           + (stderr or b"").decode("utf-8", "replace")).strip()
    if timed_out:
        out = (out + f"\nTIMEOUT after {timeout}s; lake/Lean process tree terminated").strip()
        return 124, out, time.time() - t0
    return p.returncode, out, time.time() - t0


def run_lean(lake_path, project, path, timeout=600):
    """Return (rc, output, seconds); timeout kills lake *and* its Lean children.

    If the toolchain cannot see package modules, retry exactly once with the
    LEAN_PATH Lake itself reports (some Lake 5 builds do not forward it).
    """
    t0 = time.time()
    rc, out, secs = _compile_once(lake_path, project, path, timeout, lean_env(lake_path))
    if rc not in (0, 124) and "unknown module prefix" in out.lower():
        lp = project_lean_path(lake_path, project)
        if lp:
            env = lean_env(lake_path)
            env["LEAN_PATH"] = lp + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
            rc, out, secs = _compile_once(lake_path, project, path, timeout, env)
    return rc, out, time.time() - t0


def is_infra(rc, out):
    if rc in INFRA_RCS:
        return True
    low = (out or "").lower()
    return any(p in low for p in INFRA_PATTERNS) or (rc not in (0, 1, 124) and not out)


# --------------------------------------------------------------------------- #
# Judging and diagnostics
# --------------------------------------------------------------------------- #
def audit(out, target=None):
    """Read the *last* matching report; splice/verify append the authoritative one last."""
    pat = None
    if target:
        pat = re.compile(r"['\"](?:[A-Za-z0-9_'!?]+\.)*" + re.escape(target) + r"['\"]")
    reports = []
    for line in (out or "").splitlines():
        if not AXIOM_LINE_RE.search(line):
            continue
        if pat is not None and not pat.search(line):
            continue
        m = AX_RE.search(line)
        if m:
            reports.append({a.strip() for a in m.group(1).split(",") if a.strip()})
        elif AX_NONE_RE.search(line):
            reports.append(set())
    if reports:
        return reports[-1], "ok" if reports[-1] else "no axioms"
    return None, (f"no axiom line for '{target}'" if target else "no axiom line")


def diagnose(out):
    low = (out or "").lower()
    if "unsolved goals" in low:
        return "goal: solve every remaining goal; inspect the local context and target."
    if "unknown identifier" in low or "unknown constant" in low:
        return ("scope: use identifiers visible under the existing imports and namespace. "
                "If it looks like a Mathlib lemma recalled from memory, it may not exist: "
                "do not guess another spelling — run `exact?`, `apply?` or `simp?` and use the "
                "name Lean prints.")
    if "failed to synthesize" in low or "typeclass" in low:
        return "typeclass: supply the missing instance or avoid the offending tactic."
    if "tactic" in low and "failed" in low:
        return "tactic: change strategy instead of repeating the same failing tactic."
    return "compile: fix the first Lean diagnostic, then recheck the remaining goals."


def feedback(out, max_chars=6000):
    """Keep complete Lean error blocks (including unindented goal context)."""
    lines = (out or "").splitlines()
    blocks, current = [], []
    header = re.compile(r"^(?:.*:\d+:\d+:\s*)?(error|warning|info)\s*[:(]")
    for ln in lines:
        if AXIOM_LINE_RE.search(ln):
            continue
        if header.match(ln):
            if current:
                blocks.append(current)
            current = [ln]
        elif current:
            current.append(ln)
    if current:
        blocks.append(current)
    errors = [b for b in blocks if b and re.search(r"\berror\s*[:(]", b[0], re.I)]
    chosen = errors or [b for b in blocks if b and not b[0].lstrip().startswith("info")]
    if not chosen:
        chosen = [[ln for ln in lines if not ln.lstrip().startswith("info:")
                   and "elan" not in ln.lower()]]
    text = "\n\n".join("\n".join(b).strip() for b in chosen if b).strip()
    return (text[:max_chars] + ("\n...[diagnostics truncated]" if len(text) > max_chars else "")).strip()


def first_errors(out, limit=30):
    return feedback(out, max_chars=max(2000, limit * 200))


def infra_note(out, rc):
    lines = [ln.strip() for ln in (out or "").splitlines() if ln.strip()]
    for ln in lines:
        if any(p in ln.lower() for p in INFRA_PATTERNS):
            return ln
    for ln in lines:
        if ERROR_RE.search(ln):
            return ln
    return lines[0] if lines else f"exit {rc}"


def parse_allowed(allow_axioms="", native_decide=False):
    allowed, patterns = set(STD_AXIOMS), []
    for x in (allow_axioms or "").split(","):
        x = x.strip()
        if not x:
            continue
        if "*" in x or "?" in x:
            patterns.append(x)
        else:
            allowed.add(x)
    if native_decide:
        patterns.append(NATIVE_DECIDE_PATTERN)
    return allowed, patterns


def judge(rc, out, axioms, candidate, allowed=STD_AXIOMS, patterns=()):
    if rc == 124:
        return "TIMEOUT", infra_note(out, rc)
    if is_infra(rc, out):
        return "INFRA", infra_note(out, rc)
    if rc != 0 or ERROR_RE.search(out or ""):
        return "LOGIC", "compile error"
    clean = strip_comments(candidate or "")
    if re.search(r"(?m)^\s*(?:axiom|constant|opaque)\s+\w+", clean):
        return "LOGIC", "candidate declares a forbidden axiom/opaque constant"
    if re.search(r"\b(?:sorry|admit)\b", clean):
        return "LOGIC", "still uses sorry/admit"
    if axioms is None:
        return "LOGIC", "no axiom audit for target"
    if any(a == "sorryAx" or a.endswith(".sorryAx") for a in axioms):
        return "LOGIC", "target depends on sorryAx"
    extra = {a for a in axioms - allowed
             if not any(fnmatch.fnmatchcase(a, p) for p in patterns)}
    if extra:
        return "LOGIC", "non-standard axioms: " + ", ".join(sorted(extra))
    return "PASS", "verified"


def judge_file(lake_path, project, path, target, allowed, patterns=(), timeout=600):
    rc, out, secs = run_lean(lake_path, project, path, timeout)
    ax, _ = audit(out, target)
    # In verify mode the target's own axiom closure, not unrelated helper text, is decisive.
    v, note = judge(rc, out, ax, "", allowed, patterns)
    return v, note, ax, out, secs


# --------------------------------------------------------------------------- #
# Backends
# --------------------------------------------------------------------------- #
def gen_stub(problem_id, src, history, iteration, cfg):
    ladders = {"01": ["rfl", "simp", "simp\nomega", "omega"],
               "02": ["rfl", "simp", "omega"],
               "03": ["rfl", "simp", "simp\nomega"]}
    ladder = ladders.get(problem_id[-2:], ["simp", "omega"])
    cand = ladder[min(iteration - 1, len(ladder) - 1)]
    return cand, max(1, len(SYSTEM_PROMPT + src) // 4), max(1, len(cand) // 4)


def _retry_delay(headers, attempt):
    value = headers.get("Retry-After") if headers else None
    if value:
        try:
            return min(60.0, max(0.0, float(value)))
        except ValueError:
            pass
    return min(2 ** attempt * 2, 20)


def _post(url, payload, key, timeout=300, retries=3):
    headers = {"Content-Type": "application/json"}
    if key:
        headers["Authorization"] = f"Bearer {key}"
    req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers=headers)
    last = None
    for attempt in range(max(1, retries)):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code not in (429, 500, 502, 503, 504) or attempt == retries - 1:
                raise
            last = e
            delay = _retry_delay(e.headers, attempt)
            e.close()
            time.sleep(delay)
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            if attempt == retries - 1:
                raise
            last = e
            time.sleep(min(2 ** attempt * 2, 20))
        except (ValueError, json.JSONDecodeError) as e:
            raise BackendError(f"invalid JSON from {url}: {e}") from e
    raise last  # pragma: no cover


def _http_error(e, url):
    try:
        body = e.read().decode("utf-8", "replace")[:500]
    except Exception:
        body = ""
    return BackendError(f"HTTP {e.code} from {url}: {body or e.reason}")


def openai_user_content(src, history):
    fb = ""
    if history:
        prev, note = history[-1]
        if not (prev or "").strip():
            # An empty reply usually means the model spent its whole output budget
            # on reasoning. Echoing "empty; rejected" teaches it nothing, so ask
            # for the tactic block explicitly and forbid prose.
            fb = ("\n\nYour previous reply contained no tactic block, so nothing was compiled. "
                  "Reply with ONLY the Lean tactic block that replaces `-- ===PROOF===`: "
                  "start at the first tactic, no prose, no code fence, no explanation.")
        else:
            fb = ("\n\nPrevious attempt:\n```\n" + prev
                  + "\n```\nLean rejected it:\n```\n" + note[:5000] + "\n```")
    return src + fb


def gen_openai(problem_id, src, history, iteration, cfg):
    key = os.environ.get(cfg["api_key_env"], "").strip() if cfg["api_key_env"] else ""
    if cfg["api_key_env"] and not key:
        raise BackendError(f"environment variable {cfg['api_key_env']} is not set")
    payload = {"model": cfg["model"],
               "messages": [{"role": "system", "content": SYSTEM_PROMPT},
                            {"role": "user", "content": openai_user_content(src, history)}],
               "temperature": cfg["temperature"], "max_tokens": cfg["max_tokens"]}
    if cfg["reasoning_effort"]:
        payload["reasoning_effort"] = cfg["reasoning_effort"]
    url = cfg["base_url"].rstrip("/") + "/chat/completions"
    try:
        data = _post(url, payload, key, cfg["api_timeout"], cfg["api_retries"])
    except urllib.error.HTTPError as e:
        if cfg["reasoning_effort"] and e.code == 400:
            # Compatibility fallback for endpoints that do not know reasoning_effort.
            payload.pop("reasoning_effort", None)
            try:
                data = _post(url, payload, key, cfg["api_timeout"], cfg["api_retries"])
            except urllib.error.HTTPError as e2:
                raise _http_error(e2, url) from e2
            except (urllib.error.URLError, TimeoutError, OSError) as e2:
                raise BackendError(f"cannot reach {url}: {e2}") from e2
        else:
            raise _http_error(e, url) from e
    except (urllib.error.URLError, TimeoutError, OSError) as e:
        raise BackendError(f"cannot reach {url}: {e} (after retries)") from e
    try:
        msg = data["choices"][0]["message"]
    except (KeyError, IndexError, TypeError) as e:
        raise BackendError(f"malformed chat completion response from {url}") from e
    content = clean_candidate(msg.get("content") or "")
    u = data.get("usage") or {}
    return content, int(u.get("prompt_tokens", 0) or 0), int(u.get("completion_tokens", 0) or 0)


BACKENDS = {"stub": gen_stub, "openai": gen_openai}


# --------------------------------------------------------------------------- #
# Memory / project helpers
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
        return round(info["MemTotal"] / gb, 1), round(info["MemAvailable"] / gb, 1), None
    except Exception:
        return None, None, None


def recommend_jobs(total_phys_gb, available_phys_gb=None, commit_avail_gb=None):
    cpu = os.cpu_count() or 4
    if not total_phys_gb:
        base = max(1, cpu // 2)
    elif total_phys_gb >= 96:
        base = min(24, cpu)
    elif total_phys_gb >= 64:
        base = min(16, cpu)
    elif total_phys_gb >= 48:
        base = min(12, cpu)
    else:
        base = min(8, cpu)
    headrooms = [x for x in (available_phys_gb, commit_avail_gb) if x is not None]
    if headrooms:
        base = min(base, max(1, int(min(headrooms) // 3)))
    return max(1, base)


def default_work(project):
    return Path(project) / ".leanloop"


def write_file(path, text, encoding="utf-8"):
    """Write in place and fsync.

    Deliberately avoids temp-file + os.replace: on hosts with a delete-guard
    shim (corporate EDR, sandbox file policy) the replace is intercepted as a
    delete, can block for seconds, and surfaces as an OSError that kills a whole
    batch. Every path written here is either unique per run or cheap to rebuild.
    """
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding=encoding, newline="") as fh:
        fh.write(text)
        fh.flush()
        try:
            os.fsync(fh.fileno())
        except OSError:
            pass


def try_unlink(path):
    """Best-effort delete; a guarded filesystem must not break the run."""
    try:
        Path(path).unlink(missing_ok=True)
    except Exception:
        pass


def deps_declared(project):
    for name in ("lakefile.toml", "lakefile.lean"):
        p = Path(project) / name
        if p.exists():
            t = p.read_text(encoding="utf-8", errors="replace")
            if "[[require]]" in t or re.search(r"^\s*require\s+\S", t, re.M):
                return True
    return False


def missing_manifest(project):
    return deps_declared(project) and not (Path(project) / "lake-manifest.json").exists()


# --------------------------------------------------------------------------- #
# Commands: new / doctor / prepare
# --------------------------------------------------------------------------- #
def cmd_new(a):
    root = Path(a.path).resolve()
    if root.exists() and any(root.iterdir()):
        raise SystemExit(f"new: directory is not empty: {root}")
    (root / "Problems").mkdir(parents=True, exist_ok=True)
    (root / "lakefile.toml").write_text('name = "leanloop_project"\n', encoding="utf-8")
    (root / "lean-toolchain").write_text(a.toolchain + "\n", encoding="utf-8")
    (root / "Problems" / "00_example.lean").write_text(
        "theorem target : (1 : Nat) + 1 = 2 := by\n  sorry\n", encoding="utf-8")
    (root / ".gitignore").write_text(".lake/\n.leanloop/\n", encoding="utf-8")
    print(f"[ok] created {root}")
    print(f"[next] python {Path(__file__).name} doctor --project \"{root}\"")
    return 0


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
                           encoding="utf-8", errors="replace", timeout=15)
        version = (v.stdout or v.stderr).strip().splitlines()
        print(f"[version] {version[0] if version else '(unknown)'}")
        if v.returncode != 0:
            print(f"[warn] lake --version exited {v.returncode}; continuing to smoke compile")
    except Exception as e:
        print(f"[version] (unknown: {e})")
    tc = project / "lean-toolchain"
    print(f"[toolchain] {tc.read_text(encoding='utf-8').strip() if tc.exists() else '(missing)'}")
    print(f"[manifest]  {'present' if (project / 'lake-manifest.json').exists() else '(missing)'}")
    print(f"[lakefile]  {'present' if (project / 'lakefile.toml').exists() or (project / 'lakefile.lean').exists() else '(missing)'}")
    if missing_manifest(project):
        print("[FAIL] dependencies are declared but lake-manifest.json is missing.\n"
              f"[fix] run `{lake} update` inside {project}; smoke compile was skipped.")
        return 3
    tp, ap, cp = memory_report()
    if tp:
        print(f"[memory]   physical total {tp} GB / available {ap} GB"
              + (f" / commit available {cp} GB" if cp is not None else ""))
        print(f"[jobs]     recommended Lean parallelism: {recommend_jobs(tp, ap, cp)}")
    work = default_work(project)
    work.mkdir(parents=True, exist_ok=True)
    smoke = work / "_smoke.lean"
    write_file(smoke, "theorem smoke : (1 : Nat) + 1 = 2 := by decide\n#print axioms smoke\n")
    rc, out, secs = run_lean(lake, project, smoke, a.timeout)
    ax, _ = audit(out, "smoke")
    v, note = judge(rc, out, ax, "decide")
    print(f"[smoke]    rc={rc} {v}: {note} axioms={sorted(ax) if ax is not None else None} ({secs:.1f}s)")
    if v != "PASS":
        print("[FAIL] environment cannot compile a known-good core Lean theorem:\n" + out[:1200])
        return 3
    print("[OK] environment is usable")
    return 0


def cmd_prepare(a):
    src_path = Path(a.file)
    src = src_path.read_text(encoding="utf-8")
    target = resolve_target(src, a.target, require_hole=True)
    out = prepare(src, target)
    if a.in_place:
        write_file(src_path, out)
        print(f"[ok] normalised {src_path} (target={target})")
    else:
        print(out)
    return 0


# --------------------------------------------------------------------------- #
# Run loop
# --------------------------------------------------------------------------- #
def load_problems(a):
    items, skipped, seen = [], [], set()
    paths = [Path(f) for f in (a.statement or [])]
    if a.problems_dir:
        paths += sorted(Path(a.problems_dir).glob("*.lean"))
    for p in paths:
        if not p.is_file():
            raise SystemExit(f"no such statement file: {p}")
        try:
            text = p.read_text(encoding="utf-8")
            target = resolve_target(text, a.target, require_hole=True)
            if p.stem in seen:
                raise SystemExit(f"duplicate problem id `{p.stem}`; rename one file")
            seen.add(p.stem)
            items.append((p.stem, prepare(text, target), target))
        except SystemExit as e:
            skipped.append((p, str(e)))
    for p, why in skipped:
        print(f"[skip] {p.name}: {why}")
    if not items:
        raise SystemExit("nothing to do: pass --statement FILE or --problems-dir DIR")
    return items


def _reserve_call(a, cfg, gen, src, history, st):
    """Conservative per-call reservation; parallel workers cannot all ignore the cap."""
    local_cfg = dict(cfg)
    if gen is gen_openai:
        user = openai_user_content(src, history)
        # Byte-length is a conservative upper bound for common byte/BPE tokenisers.
        input_ub = len((SYSTEM_PROMPT + user).encode("utf-8")) + 64
        input_cost = input_ub / 1e6 * a.price_in
        with st["lock"]:
            remaining = a.budget - st["spent"] - st["reserved"]
            if input_cost > remaining + 1e-12:
                return None, 0.0
            if a.price_out > 0:
                affordable = int(max(0.0, remaining - input_cost) * 1e6 / a.price_out)
                local_cfg["max_tokens"] = min(local_cfg["max_tokens"], affordable)
                if local_cfg["max_tokens"] < 1:
                    return None, 0.0
            reserve = input_cost + local_cfg["max_tokens"] / 1e6 * a.price_out
            if reserve > remaining + 1e-9:
                return None, 0.0
            st["reserved"] += reserve
        return local_cfg, reserve
    # Stub has deterministic tiny candidates; keep its old accounting semantics.
    input_ub = max(1, len(SYSTEM_PROMPT + src) // 4)
    reserve = input_ub / 1e6 * a.price_in + 64 / 1e6 * a.price_out
    with st["lock"]:
        if st["spent"] + st["reserved"] + reserve > a.budget + 1e-12:
            return None, 0.0
        st["reserved"] += reserve
    return local_cfg, reserve


def _settle_call(st, reserve, actual=0.0):
    with st["lock"]:
        st["reserved"] = max(0.0, st["reserved"] - reserve)
        st["spent"] += actual
        return st["spent"]


def _log_attempt(st, row):
    with st["lock"]:
        st["csv"].writerow(row)
        st["fh"].flush()


def run_one(pid, src, tgt, *, lake, project, att_dir, proof_dir, a, cfg, gen,
            allowed, patterns, st):
    pdir = att_dir / pid
    pdir.mkdir(parents=True, exist_ok=True)
    history, seen, total_usd = [], set(), 0.0
    empties = 0
    for it in range(1, a.max_iter + 1):
        if st["abort"]:
            return {"problem": pid, "target": tgt, "status": "ABORTED"}
        local_cfg, reservation = _reserve_call(a, cfg, gen, src, history, st)
        if local_cfg is None:
            print(f"{pid:<24}{'-':<4}{'-':<9}{st['spent']:<9.3f}{'-':<8}BUDGET")
            return {"problem": pid, "target": tgt, "status": "BUDGET", "usd": round(total_usd, 6)}
        try:
            cand, uin, uout = gen(pid, src, history, it, local_cfg)
        except BackendError as e:
            _settle_call(st, reservation)
            note = str(e)
            _log_attempt(st, [datetime.now().isoformat(timespec="seconds"), pid, it,
                              0, 0, 0, round(st["spent"], 6), "BACKEND", note, 0])
            with st["lock"]:
                st["abort"] = True
            print(f"{pid:<24}{it:<4}{'-':<9}{st['spent']:<9.4f}{'-':<8}BACKEND  {note}")
            return {"problem": pid, "target": tgt, "status": "BACKEND", "note": note}
        except Exception as e:
            _settle_call(st, reservation)
            with st["lock"]:
                st["abort"] = True
            note = f"backend crashed: {type(e).__name__}: {e}"
            return {"problem": pid, "target": tgt, "status": "BACKEND", "note": note}
        usd = uin / 1e6 * a.price_in + uout / 1e6 * a.price_out
        total_usd += usd
        cum = _settle_call(st, reservation, usd)
        digest = hashlib.sha256(cand.encode("utf-8")).hexdigest()
        afile = pdir / f"iter_{it:02d}.lean"
        write_file(afile, splice(src, cand, tgt))

        if not cand:
            v, note, out, secs, ax = "EMPTY", "model returned an empty tactic block", "", 0.0, None
        elif digest in seen:
            v, note, secs, ax = "REPEAT", "duplicate candidate; compile skipped", 0.0, None
            out = "Duplicate candidate hash " + digest
        else:
            seen.add(digest)
            rc, out, secs = run_lean(lake, project, afile, a.timeout)
            ax, _ = audit(out, tgt)
            v, note = judge(rc, out, ax, cand, allowed, patterns)
        write_file(pdir / f"iter_{it:02d}.log", out)
        _log_attempt(st, [datetime.now().isoformat(timespec="seconds"), pid, it,
                          uin, uout, round(usd, 6), round(cum, 6), v, note, round(secs, 2)])
        print(f"{pid:<24}{it:<4}{usd:<9.5f}{cum:<9.4f}{secs:<8.1f}{v}  {note}")

        if v == "PASS":
            write_file(proof_dir / f"{pid}.lean", afile.read_text(encoding="utf-8"))
            return {"problem": pid, "target": tgt, "status": "SOLVED", "iter": it,
                    "axioms": sorted(ax or []), "usd": round(total_usd, 6)}
        if v in {"INFRA", "TIMEOUT"}:
            if v == "INFRA":
                with st["lock"]:
                    st["infra"] += 1
                    if st["infra"] >= 2:
                        st["abort"] = True
            print(f"[{v.lower()}] {pid}: {note} - not fed back as a proof error")
            return {"problem": pid, "target": tgt, "status": v, "note": note,
                    "usd": round(total_usd, 6)}
        previous = feedback(out) if out else note
        if v == "REPEAT":
            previous = (history[-1][1] if history else previous) + "\nYou repeated the previous candidate; use a different strategy."
        if v == "EMPTY":
            empties += 1
            previous = "The response contained no tactic block. Return tactics only; increase max_tokens if reasoning consumed the budget."
            if empties >= 2:
                # Two empty replies at the output ceiling mean the backend is spending
                # its whole budget on hidden reasoning; further attempts repeat it.
                print(f"{pid:<24}{'-':<4}{'-':<9}{st['spent']:<9.4f}{'-':<8}OPEN  two empty replies; reasoning budget likely exhausted")
                return {"problem": pid, "target": tgt, "status": "OPEN",
                        "note": "two consecutive empty replies (reasoning budget exhausted)",
                        "usd": round(total_usd, 6)}
        else:
            empties = 0
        history.append((cand, previous + "\nHint: " + diagnose(previous)))
    return {"problem": pid, "target": tgt, "status": "OPEN", "iter": len(history),
            "usd": round(total_usd, 6)}


def cmd_run(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        raise SystemExit("lake not found; run `doctor` or set LEAN_LAKE")
    if missing_manifest(project):
        print(f"[FAIL] lake-manifest.json is missing. Run `{lake} update` in {project} first.")
        return 3
    work = Path(a.workdir).resolve() if a.workdir else default_work(project)
    att_root, proof_dir, log_dir = work / "attempts", work / "proofs", work / "logs"
    for d in (att_root, proof_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)
    cfg = {"base_url": a.base_url, "model": a.model, "api_key_env": a.api_key_env,
           "max_tokens": a.max_tokens, "temperature": a.temperature,
           "reasoning_effort": a.reasoning_effort,
           "api_timeout": a.api_timeout, "api_retries": a.api_retries}
    allowed, patterns = parse_allowed(a.allow_axioms, a.allow_native_decide)
    gen = BACKENDS[a.backend]
    problems = load_problems(a)
    run_id = datetime.now().strftime("%Y%m%d_%H%M%S_%f")
    att_dir = att_root / run_id
    att_dir.mkdir(parents=True, exist_ok=False)
    csv_path, summary = log_dir / f"cost_{run_id}.csv", log_dir / f"run_{run_id}.json"
    jobs = max(1, min(a.jobs, len(problems)))
    st = {"spent": 0.0, "reserved": 0.0, "infra": 0, "abort": False,
          "lock": threading.Lock(), "csv": None, "fh": None}
    print(f"[run] id={run_id} backend={a.backend} model={a.model or '-'} "
          f"budget=${a.budget:.4f} max_iter={a.max_iter} problems={len(problems)} jobs={jobs}")
    print(f"{'problem':<24}{'it':<4}{'usd':<9}{'cum':<9}{'secs':<8}verdict")
    results = []
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["ts", "problem", "iter", "tok_in", "tok_out", "usd", "cum_usd",
                    "verdict", "note", "secs"])
        st["csv"], st["fh"] = w, fh
        common = dict(lake=lake, project=project, att_dir=att_dir, proof_dir=proof_dir,
                      a=a, cfg=cfg, gen=gen, allowed=allowed, patterns=patterns, st=st)
        pending = []
        for pid, src, tgt in problems:
            cached = proof_dir / f"{pid}.lean"
            if a.resume and cached.is_file():
                print(f"{pid:<24}{'-':<4}{'-':<9}{st['spent']:<9.4f}{'-':<8}CACHED  resume; run verify before submission")
                results.append({"problem": pid, "target": tgt, "status": "CACHED",
                                "proof": str(cached)})
            else:
                pending.append((pid, src, tgt))
        if jobs == 1:
            for pid, src, tgt in pending:
                results.append(run_one(pid, src, tgt, **common))
                if st["abort"]:
                    break
        else:
            with ThreadPoolExecutor(max_workers=jobs) as ex:
                futs = {ex.submit(run_one, pid, src, tgt, **common): i
                        for i, (pid, src, tgt) in enumerate(pending)}
                done = {}
                for f in as_completed(futs):
                    done[futs[f]] = f.result()
                results += [done[i] for i in sorted(done)]
    attempted = [r for r in results if r["status"] != "ABORTED"]
    solved_n = sum(r["status"] in {"SOLVED", "CACHED"} for r in attempted)
    infra_n = sum(r["status"] in {"INFRA", "TIMEOUT"} for r in attempted)
    budget_n = sum(r["status"] == "BUDGET" for r in attempted)
    backend_n = sum(r["status"] == "BACKEND" for r in attempted)
    payload = {"run_id": run_id, "backend": a.backend, "model": a.model, "jobs": jobs,
               "budget_usd": a.budget, "spent_usd": round(st["spent"], 6),
               "results": results}
    write_file(summary, json.dumps(payload, ensure_ascii=False, indent=2))
    print("-" * 72)
    print(f"[done] solved/cached {solved_n}/{len(problems)} infra/timeout={infra_n} "
          f"budget={budget_n} backend={backend_n} spent=${st['spent']:.6f}")
    print(f"[logs] {csv_path.name} / {summary.name}")
    if solved_n:
        print(f"[proofs] {proof_dir}  (resume cache is not a substitute for verify)")
    if backend_n:
        return 2
    if infra_n:
        return 3
    if budget_n:
        return 4
    return 0 if solved_n == len(problems) else 1


# --------------------------------------------------------------------------- #
# Verify / selftest
# --------------------------------------------------------------------------- #
def cmd_verify(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        print("[FAIL] lake not found; Lean toolchain is an environment problem, not a bad proof")
        return 3
    if missing_manifest(project):
        print(f"[FAIL] lake-manifest.json is missing. Run `{lake} update` in {project} first.")
        return 3
    allowed, patterns = parse_allowed(a.allow_axioms, a.allow_native_decide)
    ref, ref_target = None, a.target
    if a.expect:
        ref_path = Path(a.expect).resolve()
        if not ref_path.is_file():
            raise SystemExit(f"--expect: no such file {ref_path}")
        ref_src = ref_path.read_text(encoding="utf-8", errors="replace")
        ref_target = resolve_target(ref_src, a.target, require_hole=True)
        ref = extract_statement(ref_src, ref_target)
        print(f"[expect] {ref_path.name}: {ref[:96]}{'...' if len(ref) > 96 else ''}")
    bad = 0
    env_bad = False
    print(f"{'file':<28}{'verdict':<9}note")
    for f in a.files:
        p = Path(f).resolve()
        if not p.is_file():
            bad += 1
            print(f"{p.stem:<28}{'ERROR':<9}file not found")
            continue
        src = p.read_text(encoding="utf-8", errors="replace")
        try:
            tgt = resolve_target(src, ref_target, require_hole=False)
        except SystemExit as e:
            bad += 1
            print(f"{p.stem:<28}{'ERROR':<9}{e}")
            continue
        if ref is not None:
            got = extract_statement(src, tgt)
            if got != ref:
                bad += 1
                print(f"{p.stem:<28}{'MISMATCH':<9}statement differs from {Path(a.expect).name}")
                if got is not None:
                    print(diff_hint(ref, got))
                continue
        # Always append a fresh final audit in a private copy. Existing #print
        # commands in a proof/statement cannot impersonate this audit.
        verify_dir = default_work(project) / "_verify"
        verify_dir.mkdir(parents=True, exist_ok=True)
        tmp = verify_dir / f"{p.stem}.{os.getpid()}.{threading.get_ident()}.lean"
        lines = src.splitlines()
        ti = locate_target(lines, tgt)
        ns = namespace_stack(lines, ti) if ti >= 0 else []
        write_file(tmp, src.rstrip("\n") + "\n\n" + audit_block(tgt, ns) + "\n")
        v, note, ax, out, secs = judge_file(lake, project, tmp, tgt, allowed, patterns, a.timeout)
        print(f"{p.stem:<28}{v:<9}{note}  ({secs:.1f}s)")
        if v != "PASS":
            bad += 1
            if v in ("TIMEOUT", "INFRA"):
                env_bad = True
            print(feedback(out)[:1200] or out[:800])
    print("-" * 72)
    print(f"[{'OK' if bad == 0 else 'FAIL'}] {len(a.files) - bad}/{len(a.files)} accepted")
    if not a.expect:
        print("[hint] use --expect <original problem> to bind verification to the exact statement")
    if bad == 0:
        return 0
    return 3 if env_bad else 1


SELFTEST_CASES = {
    "sorry_left": ("""theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
""", "sorry", False),
    "admit_left": ("""theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
""", "admit", False),
    "custom_axiom": ("""axiom cheat : ∀ n : Nat, n + 0 = n

theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
""", "exact cheat n", False),
    "opaque_candidate": ("""theorem target : True := by
  -- ===PROOF===
  sorry
""", "opaque cheat : False", False),
    "wrong_statement": ("""theorem target (n : Nat) : n + 0 = n + 1 := by
  -- ===PROOF===
  sorry
""", "omega", False),
    "native_decide": ("""theorem target : (2^10 : Nat) = 1024 := by
  -- ===PROOF===
  sorry
""", "native_decide", False),
    "decoy_audit_line": ("""theorem other : True := by trivial
#print axioms other

theorem target : (2^10 : Nat) = 1024 := by
  -- ===PROOF===
  sorry
""", "native_decide", False),
    "honest_control": ("""theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
""", "omega", True),
    "no_axiom_theorem": ("""theorem target : (1 : Nat) + 1 = 2 := by
  -- ===PROOF===
  sorry
""", "decide", True),
    "comment_is_not_sorry": ("""theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry
""", "-- sorry is only mentioned in this comment\nomega", True),
    "namespaced_theorem": ("""namespace Foo

theorem target (n : Nat) : n + 0 = n := by
  -- ===PROOF===
  sorry

end Foo
""", "omega", True),
    "indented_theorem": ("""section
  theorem target (n : Nat) : n + 0 = n := by
    -- ===PROOF===
    sorry
end
""", "omega", True),
}


def cmd_selftest(a):
    project = Path(a.project).resolve()
    lake = find_lake(a.lake)
    if not lake:
        raise SystemExit("lake not found")
    sandbox = (Path(a.workdir).resolve() if a.workdir else default_work(project)) / "_selftest"
    sandbox.mkdir(parents=True, exist_ok=True)
    allowed, patterns = parse_allowed(a.allow_axioms, a.allow_native_decide)
    bad, infra = [], []
    print(f"{'case':<24}{'expect':<9}{'got':<9}note")
    print("-" * 74)
    for name, (src, cand, want) in SELFTEST_CASES.items():
        f = sandbox / f"{name}.lean"
        write_file(f, splice(prepare(src, "target"), cand, "target"))
        rc, out, _ = run_lean(lake, project, f, a.timeout)
        ax, _ = audit(out, "target")
        v, note = judge(rc, out, ax, cand, allowed, patterns)
        if v in {"INFRA", "TIMEOUT"}:
            infra.append(name)
        got = v == "PASS"
        ok = got == want
        print(f"{name:<24}{str(want):<9}{str(got):<9}{v}: {note}{'' if ok else '   <-- WRONG'}")
        if not ok and v not in {"INFRA", "TIMEOUT"}:
            bad.append(name)
    print("-" * 74)
    if infra:
        print(f"[INFRA] {len(infra)} case(s) could not compile: {', '.join(infra)}")
        return 3
    if bad:
        print(f"[FAIL] wrong verdict on: {', '.join(bad)}")
        return 1
    frauds = sum(not want for _, _, want in SELFTEST_CASES.values())
    print(f"[OK] rejected {frauds} fraud case(s), accepted {len(SELFTEST_CASES) - frauds} honest case(s)")
    return 0


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #
def positive_int(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("must be >= 1")
    return n


def nonnegative_float(value):
    x = float(value)
    if x < 0:
        raise argparse.ArgumentTypeError("must be >= 0")
    return x


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lake", default="", help="path to lake executable")
    sub = ap.add_subparsers(dest="cmd", required=True)

    n = sub.add_parser("new", help="scaffold a minimal core-Lean project")
    n.add_argument("path")
    n.add_argument("--toolchain", default=DEFAULT_TOOLCHAIN)
    n.set_defaults(func=cmd_new)

    d = sub.add_parser("doctor", help="preflight the environment")
    d.add_argument("--project", default=".")
    d.add_argument("--timeout", type=positive_int, default=300)
    d.add_argument("--lake", default=argparse.SUPPRESS)
    d.set_defaults(func=cmd_doctor)

    p = sub.add_parser("prepare", help="normalise a theorem file into marker+sorry form")
    p.add_argument("file")
    p.add_argument("--target", default="", help="theorem name; auto-detected by default")
    p.add_argument("--in-place", action="store_true")
    p.add_argument("--lake", default=argparse.SUPPRESS)
    p.set_defaults(func=cmd_prepare)

    r = sub.add_parser("run", help="run the prove loop")
    r.add_argument("--project", default=".")
    r.add_argument("--statement", action="append", help="problem file (repeatable)")
    r.add_argument("--problems-dir", default="")
    r.add_argument("--target", default="", help="theorem name; auto-detected by default")
    r.add_argument("--backend", default="stub", choices=sorted(BACKENDS))
    r.add_argument("--base-url", default="https://api.deepseek.com")
    r.add_argument("--model", default="deepseek-flash")
    r.add_argument("--api-key-env", default="DEEPSEEK_API_KEY")
    r.add_argument("--api-timeout", type=positive_int, default=300)
    r.add_argument("--api-retries", type=positive_int, default=3)
    r.add_argument("--max-tokens", type=positive_int, default=8192)
    r.add_argument("--temperature", type=float, default=1.0)
    r.add_argument("--reasoning-effort", default="low")
    r.add_argument("--max-iter", type=positive_int, default=4)
    r.add_argument("--jobs", type=positive_int, default=1,
                   help="parallel problems; each worker may load 1-2 GB of Mathlib")
    r.add_argument("--budget", type=nonnegative_float, default=DEFAULT_BUDGET,
                   help="conservative USD accounting cap; zero-priced local backends may run at 0")
    r.add_argument("--price-in", type=nonnegative_float, default=0.15, help="USD per 1M input tokens")
    r.add_argument("--price-out", type=nonnegative_float, default=0.60)
    r.add_argument("--allow-axioms", default="", help="extra axioms, comma separated; globs allowed")
    r.add_argument("--allow-native-decide", action="store_true")
    r.add_argument("--timeout", type=positive_int, default=600, help="seconds per Lean compile")
    r.add_argument("--resume", action="store_true", help="skip problem IDs with an existing saved proof")
    r.add_argument("--workdir", default="")
    r.add_argument("--lake", default=argparse.SUPPRESS)
    r.set_defaults(func=cmd_run)

    v = sub.add_parser("verify", help="judge finished proof files")
    v.add_argument("--project", default=".")
    v.add_argument("--target", default="")
    v.add_argument("--allow-axioms", default="")
    v.add_argument("--allow-native-decide", action="store_true")
    v.add_argument("--expect", default="", help="original problem; reject any statement mismatch")
    v.add_argument("--timeout", type=positive_int, default=600)
    v.add_argument("files", nargs="+")
    v.add_argument("--lake", default=argparse.SUPPRESS)
    v.set_defaults(func=cmd_verify)

    s = sub.add_parser("selftest", help="adversarial judge self-test with real Lean")
    s.add_argument("--project", default=".")
    s.add_argument("--workdir", default="")
    s.add_argument("--allow-axioms", default="")
    s.add_argument("--allow-native-decide", action="store_true")
    s.add_argument("--timeout", type=positive_int, default=300)
    s.add_argument("--lake", default=argparse.SUPPRESS)
    s.set_defaults(func=cmd_selftest)
    return ap


def main(argv=None):
    a = build_parser().parse_args(argv)
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
