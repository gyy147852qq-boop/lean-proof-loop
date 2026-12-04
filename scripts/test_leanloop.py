#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Regression tests for leanloop.py - no Lean toolchain required.

    python3 scripts/test_leanloop.py          # or: python -m pytest -q

What is covered here is the part that silently rots: hole detection, splicing
(indentation / fences / `by`), the two `#print axioms` shapes, verdict
classification, and the run loop end to end against a mock `lake`.
The kernel-facing part lives in `leanloop.py selftest`, which needs a real Lean.
"""

import os
import shutil
import stat
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import leanloop as L  # noqa: E402


class TestPrepare(unittest.TestCase):
    def test_existing_marker_is_kept(self):
        src = "theorem target : True := by\n  -- ===PROOF===\n  sorry\n"
        self.assertEqual(L.prepare(src, "target"), src)

    def test_sorry_line_becomes_marker(self):
        src = "theorem target (n : Nat) : n + 0 = n := by\n  sorry\n"
        out = L.prepare(src, "target")
        self.assertIn("  -- ===PROOF===\n  sorry", out)

    def test_inline_by_sorry_is_expanded(self):
        out = L.prepare("theorem foo : True := by sorry\n", "foo")
        self.assertIn("-- ===PROOF===", out)
        self.assertIn("  sorry", out)

    def test_indented_declaration_keeps_its_indent(self):
        src = "section\n  theorem target : True := by\n    sorry\nend\n"
        out = L.prepare(src, "target")
        self.assertIn("    -- ===PROOF===", out)

    def test_no_hole_raises(self):
        with self.assertRaises(SystemExit):
            L.prepare("theorem target : True := by trivial\n", "target")


class TestTargetDetection(unittest.TestCase):
    def test_named_target_wins(self):
        src = "theorem aux : True := by sorry\ntheorem target : True := by sorry\n"
        self.assertEqual(L.detect_hole_target(src), "target")

    def test_single_hole_is_detected(self):
        src = "theorem lemma_17 (n : Nat) : n = n := by\n  sorry\n"
        self.assertEqual(L.detect_hole_target(src), "lemma_17")

    def test_ambiguous_file_asks_for_target(self):
        src = "theorem a : True := by sorry\ntheorem b : True := by sorry\n"
        with self.assertRaises(SystemExit):
            L.detect_hole_target(src)

    def test_finished_file_raises(self):
        with self.assertRaises(SystemExit):
            L.detect_hole_target("theorem target : True := by trivial\n")


class TestCandidateCleaning(unittest.TestCase):
    def test_strips_leading_by(self):
        self.assertEqual(L.clean_candidate("by\n  omega"), "omega")
        self.assertEqual(L.clean_candidate("by simp"), "simp")

    def test_extracts_fenced_block_with_prose(self):
        self.assertEqual(
            L.clean_candidate("Here you go:\n```lean\n  simp\n  omega\n```\nDone."),
            "simp\nomega")

    def test_dedents_tabs(self):
        self.assertEqual(L.clean_candidate("\tomega"), "omega")


class TestSplice(unittest.TestCase):
    def test_no_double_by(self):
        src = L.prepare("theorem target (n : Nat) : n + 0 = n := by\n  sorry\n", "target")
        out = L.splice(src, "by\n  omega", "target")
        self.assertNotIn("by\n  by", out)
        self.assertIn("  omega", out)

    def test_hole_without_sorry_line_is_replaced(self):
        src = "theorem target : True := by\n  -- ===PROOF===\n"
        out = L.splice(src, "trivial", "target")
        self.assertNotIn("===PROOF===", out)
        self.assertIn("  trivial", out)

    def test_audit_block_reopens_namespace(self):
        src = "namespace Foo\n\ntheorem target : True := by\n  -- ===PROOF===\n  sorry\n\nend Foo\n"
        out = L.splice(L.prepare(src, "target"), "trivial", "target")
        self.assertIn("namespace Foo\n#print axioms target\nend Foo", out)

    def test_indented_theorem_keeps_indent(self):
        src = "section\n  theorem target : True := by\n    -- ===PROOF===\n    sorry\nend\n"
        out = L.splice(src, "trivial", "target")
        self.assertIn("    trivial", out)

    def test_empty_candidate_keeps_a_sorry_so_it_fails_cleanly(self):
        src = "theorem target : True := by\n  -- ===PROOF===\n  sorry\n"
        out = L.splice(src, "", "target")
        self.assertIn("sorry", out)


class TestAuditAndJudge(unittest.TestCase):
    def test_both_axiom_shapes(self):
        self.assertEqual(L.audit("'t' does not depend on any axioms", "t")[0], set())
        self.assertEqual(
            L.audit("'t' depends on axioms: [propext, Quot.sound]", "t")[0],
            {"propext", "Quot.sound"})

    def test_other_declaration_is_ignored(self):
        out = "'helper' depends on axioms: [sorryAx]\n'Foo.target' does not depend on any axioms\n"
        self.assertEqual(L.audit(out, "target")[0], set())

    def test_missing_audit_line(self):
        self.assertIsNone(L.audit("error: boom", "target")[0])

    def test_pass(self):
        v, _ = L.judge(0, "'t' depends on axioms: [propext]", {"propext"}, "omega")
        self.assertEqual(v, "PASS")

    def test_lean_error_prefix_is_seen(self):
        out = "f.lean:12:3: error: unknown identifier 'x'"
        self.assertEqual(L.judge(1, out, None, "exact x")[0], "LOGIC")
        # even with a (bogus) exit code 0, an `error:` line must reject
        self.assertEqual(L.judge(0, out, {"propext"}, "exact x")[0], "LOGIC")

    def test_infra_beats_logic(self):
        out = "error: failed to allocate 1554072 bytes for 'Parser.olean.private'"
        self.assertEqual(L.judge(1, out, None, "simp")[0], "INFRA")

    def test_timeout_is_its_own_verdict(self):
        self.assertEqual(L.judge(124, "TIMEOUT after 600s", None, "simp")[0], "TIMEOUT")

    def test_sorryax_is_named(self):
        v, note = L.judge(0, "'t' depends on axioms: [sorryAx]", {"sorryAx"}, "omega")
        self.assertEqual(v, "LOGIC")
        self.assertIn("sorryAx", note)

    def test_candidate_declaring_axiom_is_rejected(self):
        for cand in ("axiom cheat : False", "constant cheat : False", "opaque cheat : False"):
            self.assertEqual(L.judge(0, "'t' does not depend on any axioms", set(), cand)[0],
                             "LOGIC")

    def test_sorry_in_a_comment_is_not_cheating(self):
        cand = "-- sorry, this is the short way\nomega"
        self.assertEqual(L.judge(0, "'t' does not depend on any axioms", set(), cand)[0],
                         "PASS")

    def test_native_decide_rejected_then_allowed(self):
        ax = {"propext", "target._native.native_decide.ax_1_1"}
        self.assertEqual(L.judge(0, "'t' depends on axioms: [x]", ax, "native_decide")[0],
                         "LOGIC")
        allowed, patterns = L.parse_allowed("", native_decide=True)
        self.assertEqual(L.judge(0, "'t' depends on axioms: [x]", ax, "native_decide",
                                 allowed, patterns)[0], "PASS")

    def test_allow_axioms_glob(self):
        allowed, patterns = L.parse_allowed("MyLemma.ax_*, Foo.bar")
        self.assertIn("Foo.bar", allowed)
        self.assertEqual(L.judge(0, "x", {"MyLemma.ax_9"}, "omega", allowed, patterns)[0],
                         "PASS")


class TestFeedback(unittest.TestCase):
    def test_goal_context_survives(self):
        out = textwrap.dedent("""\
            info: Version 4.5.0 of elan is available!
            f.lean:12:3: error: unsolved goals
            case h
            n : Nat
            ⊢ n + 0 = n
            f.lean:13:3: warning: declaration uses 'sorry'
            'target' depends on axioms: [sorryAx]
            """)
        fb = L.feedback(out)
        self.assertIn("⊢ n + 0 = n", fb)
        self.assertNotIn("elan", fb)
        self.assertNotIn("sorryAx", fb)

    def test_second_error_is_kept(self):
        out = ("f.lean:1:1: error: unknown identifier 'a'\n"
               "f.lean:2:1: error: unknown identifier 'b'\n")
        fb = L.feedback(out)
        self.assertIn("'a'", fb)
        self.assertIn("'b'", fb)

    def test_diagnose(self):
        self.assertIn("goal", L.diagnose("error: unsolved goals"))
        self.assertIn("scope", L.diagnose("unknown identifier 'x'"))
        self.assertIn("exact?", L.diagnose("unknown identifier 'harmonic_le_one_add_logb'"))


class TestStripComments(unittest.TestCase):
    def test_line_and_block_comments(self):
        self.assertEqual(L.strip_comments("a -- sorry\nb").split(), ["a", "b"])
        self.assertEqual(L.strip_comments("a /- sorry -/ b").split(), ["a", "b"])

    def test_nested_block(self):
        self.assertEqual(L.strip_comments("x /- a /- b -/ c -/ y").split(), ["x", "y"])


MOCK_LAKE = '''#!/usr/bin/env python3
"""Stand-in for lake, so the run loop can be tested without Lean."""
import sys, pathlib

args = sys.argv[1:]
if "--version" in args:
    print("Lake version 5.0.0 (Lean version 4.36.0)")
    raise SystemExit(0)
if len(args) < 3 or args[0] != "env" or args[1] != "lean":
    print("mock lake: unsupported invocation %r" % (args,))
    raise SystemExit(2)
p = pathlib.Path(args[2])
src = p.read_text(encoding="utf-8")
body = [ln.strip() for ln in src.splitlines()
        if ln.strip() and not ln.strip().startswith("--")
        and not ln.strip().startswith("#print")]
ok = "omega" in body or "trivial" in body or "decide" in body
if ok:
    name = "target"
    for ln in src.splitlines():
        if ln.strip().startswith("#print axioms"):
            name = ln.split()[-1]
    print("'%s' depends on axioms: [propext]" % name)
    raise SystemExit(0)
print("%s:2:3: error: unsolved goals" % p.name)
print("n : Nat")
print("\u22a2 n + 0 = n")
raise SystemExit(1)
'''


def write_project(root: Path, problem: str = "theorem target (n : Nat) : n + 0 = n := by\n  sorry\n"):
    (root / "lakefile.toml").write_text('name = "solver"\n', encoding="utf-8")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (root / "Problems").mkdir(exist_ok=True)
    (root / "Problems" / "01.lean").write_text(problem, encoding="utf-8")
    (root / "mock_lake.py").write_text(MOCK_LAKE, encoding="utf-8")
    if os.name == "nt":
        # CreateProcess runs .cmd shims happily, plain shebang scripts it does not
        lake = root / "lake.cmd"
        lake.write_text('@echo off\r\npython "%~dp0mock_lake.py" %*\r\n', encoding="ascii")
    else:
        lake = root / "lake"
        lake.write_text(MOCK_LAKE, encoding="utf-8")
        lake.chmod(lake.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return lake


class TestRunLoop(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="leanloop_test_"))
        self.lake = write_project(self.tmp)

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def run_cli(self, *extra):
        argv = ["run", "--project", str(self.tmp), "--problems-dir",
                str(self.tmp / "Problems"), "--lake", str(self.lake)] + list(extra)
        return L.main(argv)

    def test_stub_solves_and_writes_artifacts(self):
        rc = self.run_cli("--backend", "stub", "--max-iter", "4")
        self.assertEqual(rc, 0)
        self.assertTrue((self.tmp / ".leanloop" / "proofs" / "01.lean").exists())
        logs = list((self.tmp / ".leanloop" / "logs").glob("cost_*.csv"))
        self.assertEqual(len(logs), 1)
        rows = logs[0].read_text(encoding="utf-8").strip().splitlines()
        self.assertGreaterEqual(len(rows), 3)  # header + at least two attempts
        self.assertIn("SOLVED", (self.tmp / ".leanloop" / "logs").glob("run_*.json").__next__()
                      .read_text(encoding="utf-8"))

    def test_out_of_iterations_is_open(self):
        rc = self.run_cli("--backend", "stub", "--max-iter", "1")
        self.assertEqual(rc, 1)

    def test_budget_stop(self):
        rc = self.run_cli("--backend", "stub", "--budget", "0")
        self.assertEqual(rc, 4)

    def test_verify_accepts_the_saved_proof(self):
        self.run_cli("--backend", "stub")
        rc = L.main(["verify", "--project", str(self.tmp), "--lake", str(self.lake),
                     str(self.tmp / ".leanloop" / "proofs" / "01.lean")])
        self.assertEqual(rc, 0)

    def test_resume_skips_solved(self):
        self.run_cli("--backend", "stub")
        rc = self.run_cli("--backend", "stub", "--resume")
        self.assertEqual(rc, 0)


class TestAdditionalRegressions(unittest.TestCase):
    def test_last_target_audit_is_authoritative(self):
        clean = "'target' does not depend on any axioms"
        native = "'target' depends on axioms: [target._native.native_decide.ax_1_1]"
        self.assertIn("target._native.native_decide.ax_1_1",
                      L.audit(clean + "\n" + native, "target")[0])
        self.assertEqual(L.audit(native + "\n" + clean, "target")[0], set())

    def test_sorryax_cannot_be_whitelisted(self):
        allowed, patterns = L.parse_allowed("sorryAx")
        verdict, note = L.judge(0, "x", {"sorryAx"}, "omega", allowed, patterns)
        self.assertEqual(verdict, "LOGIC")
        self.assertIn("sorryAx", note)

    def test_uniformly_indented_plain_candidate(self):
        self.assertEqual(L.clean_candidate("  simp\n  omega"), "simp\nomega")

    def test_string_is_not_a_comment(self):
        self.assertIn('"-- not a comment"', L.strip_comments('x := "-- not a comment"'))

    def test_git_outside_path_is_found(self):
        if os.name != "nt":
            self.skipTest("Windows-only PATH repair")
        fake = Path(tempfile.mkdtemp(prefix="leanloop_git_"))
        try:
            (fake / "git.exe").write_text("", encoding="utf-8")
            with mock.patch.object(L.shutil, "which", return_value=None), \
                 mock.patch.object(L, "_GIT_CANDIDATES", (str(fake),)):
                env = L.lean_env(Path("C:/fake/lake.exe"))
            self.assertIn(str(fake), env["PATH"].split(os.pathsep))
        finally:
            shutil.rmtree(fake, ignore_errors=True)

    def test_empty_history_asks_for_a_tactic_block(self):
        txt = L.openai_user_content(
            "theorem t : True := by\n  -- ===PROOF===\n  sorry\n",
            [("", "model returned an empty tactic block")])
        self.assertIn("no tactic block", txt)
        self.assertIn("ONLY the Lean tactic block", txt)

    def test_normal_history_still_shows_the_error(self):
        txt = L.openai_user_content("src", [("omega", "unknown identifier 'foo'")])
        self.assertIn("Previous attempt", txt)
        self.assertIn("unknown identifier", txt)


class TestRunLoopAdvanced(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="leanloop_test_advanced_"))
        self.lake = write_project(self.tmp)

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def run_cli(self, *extra):
        argv = ["run", "--project", str(self.tmp), "--problems-dir",
                str(self.tmp / "Problems"), "--lake", str(self.lake)] + list(extra)
        return L.main(argv)

    def test_attempts_from_separate_runs_are_preserved(self):
        self.run_cli("--backend", "stub")
        self.run_cli("--backend", "stub")
        run_dirs = [p for p in (self.tmp / ".leanloop" / "attempts").iterdir() if p.is_dir()]
        self.assertEqual(len(run_dirs), 2)
        self.assertEqual(len(list((self.tmp / ".leanloop" / "logs").glob("run_*.json"))), 2)

    def test_non_default_target_is_auto_detected(self):
        (self.tmp / "Problems" / "01.lean").write_text(
            "theorem lemma_17 (n : Nat) : n + 0 = n := by\n  sorry\n", encoding="utf-8")
        self.assertEqual(self.run_cli("--backend", "stub"), 0)
        proof = (self.tmp / ".leanloop" / "proofs" / "01.lean").read_text(encoding="utf-8")
        self.assertIn("#print axioms lemma_17", proof)

    def test_repeated_candidate_skips_compile(self):
        def repeat_backend(pid, src, history, iteration, cfg):
            cand = "rfl" if iteration < 3 else "omega"
            return cand, 10, 2
        L.BACKENDS["repeat_test"] = repeat_backend
        try:
            self.assertEqual(self.run_cli("--backend", "repeat_test", "--max-iter", "3"), 0)
        finally:
            L.BACKENDS.pop("repeat_test", None)
        latest = sorted((self.tmp / ".leanloop" / "attempts").iterdir())[-1]
        log = (latest / "01" / "iter_02.log").read_text(encoding="utf-8")
        self.assertIn("Duplicate candidate", log)

    def test_timeout_has_distinct_exit_and_returns_promptly(self):
        slow = "import time\ntime.sleep(30)\n"
        if os.name == "nt":
            (self.tmp / "mock_lake.py").write_text(slow, encoding="utf-8")
        else:
            self.lake.write_text("#!/usr/bin/env python3\n" + slow, encoding="utf-8")
        started = __import__("time").monotonic()
        rc, out, _ = L.run_lean(self.lake, self.tmp, self.tmp / "x.lean", timeout=1)
        self.assertEqual(rc, 124)
        self.assertIn("process tree terminated", out)
        self.assertLess(__import__("time").monotonic() - started, 8)

    def test_verify_timeout_exits_three(self):
        slow = "import time\ntime.sleep(30)\n"
        if os.name == "nt":
            (self.tmp / "mock_lake.py").write_text(slow, encoding="utf-8")
        else:
            self.lake.write_text("#!/usr/bin/env python3\n" + slow, encoding="utf-8")
        started = __import__("time").monotonic()
        rc = L.main(["verify", "--project", str(self.tmp), "--lake", str(self.lake),
                     "--timeout", "1", str(self.tmp / "Problems" / "01.lean")])
        self.assertEqual(rc, 3)
        self.assertLess(__import__("time").monotonic() - started, 8)

    def test_verify_mismatch_exits_one(self):
        bad = self.tmp / "bad.lean"
        bad.write_text("theorem target (n : Nat) : n + 0 = n + 0 := by\n  rfl\n",
                       encoding="utf-8")
        rc = L.main(["verify", "--project", str(self.tmp), "--lake", str(self.lake),
                     "--expect", str(self.tmp / "Problems" / "01.lean"), str(bad)])
        self.assertEqual(rc, 1)

    def test_two_empty_replies_stop_the_problem(self):
        def empty_backend(pid, src, history, iteration, cfg):
            return "", 10, 10
        L.BACKENDS["empty_test"] = empty_backend
        try:
            rc = self.run_cli("--backend", "empty_test", "--max-iter", "5")
        finally:
            L.BACKENDS.pop("empty_test", None)
        self.assertEqual(rc, 1)
        latest = sorted((self.tmp / ".leanloop" / "attempts").iterdir())[-1]
        self.assertEqual(len(list((latest / "01").glob("iter_*.lean"))), 2)


class TestGuardedFilesystem(unittest.TestCase):
    """Host file policy may block deletes; writing must not depend on them."""

    def test_write_file_leaves_no_temp_sibling(self):
        tmp = Path(tempfile.mkdtemp(prefix="leanloop_write_"))
        try:
            target = tmp / "nested" / "x.lean"
            L.write_file(target, "theorem t : True := trivial\n")
            self.assertEqual(target.read_text(encoding="utf-8"),
                             "theorem t : True := trivial\n")
            self.assertEqual([p.name for p in target.parent.iterdir()], ["x.lean"])
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_blocked_delete_does_not_raise(self):
        with mock.patch("pathlib.Path.unlink", side_effect=OSError("blocked by policy")):
            L.try_unlink("C:/does/not/matter.tmp")


class TestNew(unittest.TestCase):
    def test_scaffolds_a_usable_project(self):
        tmp = Path(tempfile.mkdtemp(prefix="leanloop_new_"))
        try:
            self.assertEqual(L.main(["new", str(tmp / "proj")]), 0)
            p = tmp / "proj"
            self.assertTrue((p / "lakefile.toml").exists())
            self.assertTrue((p / "lean-toolchain").exists())
            self.assertTrue((p / "Problems" / "00_example.lean").exists())
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
