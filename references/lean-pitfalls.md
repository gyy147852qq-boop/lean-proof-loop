# Lean 4 / Lake traps that cost real hours

Everything here was hit on Windows + Lean 4.36/4.37 + Lake 5.0, 32 GB RAM, and is
already handled by `scripts/leanloop.py` or `scripts/build_mathlib.ps1`.

## 1. `lake` from PATH may be a shell wrapper

Some distributions (e.g. `D:\lean4\tools\bin\lake`) install a wrapper script that
fails inside a PowerShell pipeline with
`Cannot run a document in the middle of a pipeline`.
Use the real elan shim instead — `%USERPROFILE%\.elan\bin\lake.exe` — or set
`LEAN_LAKE` explicitly. `leanloop.py doctor` prints which one it will use.

## 2. `missing manifest` means the lakefile changed, not that Lean is broken

Adding `require mathlib` to `lakefile.toml` (or changing `lean-toolchain`)
invalidates `lake-manifest.json`, and every `lake env lean` then dies with:

```
error: missing manifest; use `lake update` to generate one
```

This is an **environment** failure, not a failed proof. Fix with:

```powershell
lake update        # rewrites lake-manifest.json for the current lakefile + toolchain
```

`leanloop.py` classifies it as `INFRA`, aborts instead of burning retries, and
`doctor` prints the exact command.

## 3. Mathlib build dies with `STATUS_NO_MEMORY` on 32 GB

Symptom:

```
error: failed to allocate 1554072 bytes for file '...\Lean\Parser\Basic.olean.private'
error: Lean exited with code 3221225725
error: failed to execute 'lean.exe': unknown error (error code: 4094)
```

`3221225725` = `0xC00000FD`, and the real cause is commit exhaustion
(`0xC0000017`). Measured on a 24-thread / 31.7 GB box:

| threads | peak commit | outcome |
|---|---|---|
| 24 (Lake default = core count) | 62.5 GB | dies after ~50 oleans, 8 min |
| 8 | ~24 GB | builds steadily |
| 8 with 20 GB already used by other work | ~14 GB headroom | still fine |

So: **set `LEAN_NUM_THREADS` to 8 or lower on a 32 GB machine** (Lake 5 has no
`-j` flag; the env var is the knob). `build_mathlib.ps1 -Jobs 8` does this, samples
commit memory every 20 s, and tells you to halve the jobs on OOM. The build is
incremental — re-running resumes.

Other Mathlib notes:

- Prefer `lake exe cache get` first (prebuilt oleans). Behind the GFW it often
  fails; the fallback is a source build of ~18k jobs.
- `lean-toolchain` must match the toolchain Mathlib was written for
  (`leanprover/lean4:v4.37.0-rc1` in late 2026). elan wants the release name, not
  the toolchain directory name: `leanprover/lean4:v4.36.0`, not `...v4.36.0`.
- GitHub direct download can drop to ~29 KB/s for the 686 MB toolchain tarball;
  a mirror (`gh-proxy.com`) is often 5 MB/s.

## 4. A stale `lean-toolchain` silently changes results

Proofs verified under 4.36 must be re-verified after a toolchain bump. `lake`
uses the toolchain named in `lean-toolchain`, so an unrelated Mathlib experiment
can change what "PASS" means. Pin the solver project separately from any
Mathlib playground.

## 5. Two lake processes on one project block each other

Running `recheck` while a Mathlib build holds `.lake` locks produced a 456 s
stall on a 1.5 s compile. A project that declares `require mathlib` with a `path`
dependency on a Mathlib clone that is *currently being built* waits on the same
lock: every `lake env lean` sits there until the build releases it. If a compile
hangs, check `Get-Process lake,lean` before assuming the proof is hard. A timeout
here is an `INFRA` result, not a proof failure — never feed it back to the model.

## 5b. elan prints a version notice before the real error

`lake` output often starts with `info: Version 4.5.0 of elan is available!`.
Judging on the first output line reports the wrong cause; pick the first line that
matches `error:` or an infra pattern instead.

## 6. `native_decide` is not kernel-pure, and its axiom has no fixed name

`native_decide` compiles and runs code, and the result is trusted by a generated
axiom. `#print axioms` then shows it and the default judge rejects it. That is
intentional: it is an L2 result.

The axiom is **generated per declaration**, so its name is not stable. On
Lean 4.36 a theorem called `target` yields:

```
'target' depends on axioms: [target._native.native_decide.ax_1_1]
```

Older notes said to pass `--allow-axioms Lean.ofReduceBool`; that name does not
appear on 4.36 and the flag silently fails to match. Use:

```powershell
python $L verify --project <项目> --allow-native-decide <证明.lean>
```

which whitelists the glob `*native_decide.ax_*`. `--allow-axioms` also accepts
globs, e.g. `--allow-axioms "MyLemma.ax_*"`.

## 7. `#print axioms` has two shapes

- `'foo' depends on axioms: [propext, Quot.sound]`
- `'foo' does not depend on any axioms`

A judge that only matches the first shape rejects perfectly good axiom-free
proofs. `leanloop.py` handles both.

## 8. `Nat.fib`, `List.Sorted`, … are Mathlib, not core

Core Lean has `omega`, `decide`, `simp`, `rfl`, `induction`, `cases`, `rw`,
`exact`. Anything about `Nat.fib`, `Nat.Prime`, reals, or lists beyond the basics
needs Mathlib. In core-only mode, define the objects yourself inside the problem
file.

## 9. Reasoning models return empty `content` on small budgets

`deepseek-flash` (and similar reasoners) spend the token budget on
`reasoning_content`; with `max_tokens=2048` you get `finish_reason=length` and an
empty `content`. Give 8192 and a lower reasoning effort (`reasoning_effort=low`),
or drop the parameter if the endpoint 400s on it. Two consecutive empty replies
are now terminal for that problem — see §28.

## 10. Splicing a candidate proof: dedent first, then re-indent to the hole

Models return blocks with their own relative indentation. Inserting them under
`by` without `textwrap.dedent` first makes the second tactic a parameter of the
first (`simp [fib] omega` → parse error). Dedent the whole block, then add the
**hole's own leading whitespace** — a hard-coded two spaces breaks any theorem
that is itself indented (e.g. a declaration inside an indented `section`), and
the correct proof is then rejected with `unexpected identifier; expected command`.

## 11. `#print axioms` only resolves inside the theorem's namespace

```lean
namespace Foo
theorem target : True := by trivial
end Foo

#print axioms target      -- error: unknown identifier 'target'
```

The audit line has to re-open the enclosing namespaces:

```lean
namespace Foo
#print axioms target
end Foo
```

`leanloop.py` scans the `namespace` / `section` stack at the declaration and
emits the audit block inside it. Without that, every namespaced theorem looks
like a compile error no matter how correct the proof is.

---

## 17. `lake env` is not free

`lake env` cold-starts Lake and can wait on the project lock. Putting it on the
hot path (once per compile) turned a 1 s timeout test into 35 s. Ask for
`LEAN_PATH` **lazily**: compile normally, and only when the output says
`unknown module prefix` probe once, cache the value, and retry exactly once.

Also: this skill's `scripts/leanloop.py` was rewritten by two sessions an hour
apart, each silently reverting the other's fixes; the installed file ended up
38 KB while the 48-case suite could only satisfy 13 cases. Record
`Get-FileHash` before editing and after installing, and confirm the bytes you
tested are the bytes on disk.

## 18. A timeout must kill the process tree, not just `lake`

`subprocess.run(timeout=...)` kills `lake`; `lean` is its child and keeps 1–2 GB
of Mathlib resident. A few timeouts on a 32 GB box look exactly like an OOM
later. Start the child in its own group (`CREATE_NEW_PROCESS_GROUP` /
`start_new_session=True`) and on timeout run `taskkill /T /F` (or `killpg`).
`TIMEOUT` is its own verdict: neither a wrong proof nor a broken environment, so
never feed it back as a compile error and never let it abort the batch.

## 19. An audit line can be planted earlier in the file

A statement file may already contain `#print axioms other` (reproducing a paper,
or a leftover from a previous problem). Reading the first axiom line then judges
the wrong declaration, and `native_decide` slips through as PASS. Two rules:

- keep only reports naming the target (bare or namespace-qualified), and
- make the **last** report authoritative: `splice` appends its own audit after
  the statement and the candidate, and `verify` re-audits in a private copy.
  Never skip the append just because the text already contains a `#print`.

`sorryAx` is never whitelisted, even if a user passes it to `--allow-axioms`.

## 20. Parallel budget accounting is not "check, then spend"

With `--jobs N`, a plain `if spent >= budget` lets N workers each start an
expensive call past the cap. Reserve a conservative upper bound per call under a
lock (input bytes as a token upper bound + `max_tokens` at the output price),
shrink `max_tokens` when the remainder is small, and settle the reservation with
the usage the server reports. Zero-priced local endpoints must still run at
`--budget 0`.

## 21. `--resume` is a scheduler hint, not a verdict

`CACHED` only means `proofs/<problem>.lean` exists. The file may have been
edited, or produced under another toolchain. Re-run `verify --expect` before any
submission; treat `CACHED` as "not attempted this run", never as `PASS`.

## 22. Run IDs must not be seconds

Two runs of the same problem started within the same second overwrite
`attempts/<problem>/` and `logs/cost_*.csv`, destroying the earlier attempt's
audit trail. Use a microsecond run id and write attempts under
`attempts/<run_id>/<problem>/`.

## 23. Host file policy may block deletes

Corporate EDR / sandbox file guards intercept `unlink` and `os.replace` (they
see the replace as a delete). Measured here: a 10 s block, then the Python
process exited `0xFFFFFFFF` with no diagnostic, which a judge honestly reports as
INFRA — but the batch dies. Write in place and `fsync` instead of temp-file +
replace, and make cleanup best-effort (`try_unlink` swallows every exception).

## 24. "Timeout" must not exit 1

`verify` used to fold TIMEOUT/INFRA into the same exit 1 as a wrong proof, so CI
could not tell "your proof is bad" from "the box is too slow" — and the exit-code
table in SKILL.md promised 3. Measured on a deliberately exponential `decide`
(`slowFib 30`): judge returned TIMEOUT in 3.5 s and the process tree was gone, but
the CLI returned 1. Keep 1 for MISMATCH/ERROR/OPEN, 3 for toolchain missing,
manifest missing, TIMEOUT and INFRA; pin both with a mock-lake regression.

## 25. Git missing from PATH turns Mathlib compiles into fake INFRA

Lake shells out to `git` while loading a package that has git dependencies. Here
Git lived at `C:\Program Files\Git\cmd` but was absent from PATH, so every
`lake env lean` inside a Mathlib project died with `failed to execute 'git': no
such file or directory (error code: 4058)` — an honest INFRA that blocks the whole
run. `lean_env` now prepends the usual Windows Git locations when `git` cannot be
resolved. Keep that repair; never read this failure as a bad proof.

## 26. elan may be a junction onto a removable drive

`C:\Users\<user>\.elan` was a junction to `F:\_from_D\C盘搬运\.elan`. When F:
dropped, `~/.elan/bin/lake.exe` disappeared mid-session and `Test-Path` started
returning False, while `D:\lean4\elan\bin\lake.exe` still had all three
toolchains. `find_lake` already falls back to the D: install, which is why the
loop kept working. Check `elan toolchain list` on the fallback before blaming
the toolchain.

## 27. Big-operator `in` notation may not parse

In Mathlib for Lean 4.37.0-rc1, `∑ i in Finset.range n, i` fails with
`unexpected token 'in'; expected ','`; `∑ i ∈ Finset.range n, i` and
`Finset.sum (Finset.range n) fun i => i` both compile. A statement that does not
parse is a fixture bug, not a model failure — compile the bare statement with
`sorry` before spending any API calls.

## 28. Empty content with tok_out == max_tokens means reasoning ate the budget

On a hard problem (`∑ 1/(i+1) ≤ 1 + Nat.log 2 n`) the backend returned empty
`content` five times; the CSV showed `tok_out` exactly 8192 every time. Raising
`--max-tokens 16384` produced empty content again, at exactly 16384 output
tokens — double the cost, no tactic. A prompt that says "reply with only the
tactic block" changes nothing: the model never reaches the answer.

Treat two consecutive EMPTY replies as terminal for that problem (`OPEN`, exit
code 1) instead of burning the remaining budget; measured $0.0099 vs $0.0229 for
five attempts. Lower `--reasoning-effort`, pick a non-reasoning model, or split
the problem instead of raising the ceiling.

## 29. `--jobs` makes the CSV `cum_usd` column non-monotonic

Three Mathlib problems with `--jobs 2` on a box with ~6.5 GB physically free:
3/3 solved on the first attempt, $0.000927, no INFRA. Two cold `lake env lean`
starts overlapped (~118 s each); the third problem waited for a free worker and
then compiled in 48 s on a warm page cache. `verify` re-accepted all three
(42 s / 39 s / 89 s).

Two things to know when reading the artifacts:

- `cum_usd` is the global running total behind one lock. Rows flush in
  completion order, so the column can go **down** between consecutive lines
  (M01 settled after M02 but printed first: 0.000408 then 0.000109). Never
  assert monotonicity; compare the final `spent_usd` in the JSON summary.
- The per-call reservation is what stops N workers from overshooting
  `--budget`. At 8192 reserved output tokens per call, a $0.05 cap covers three
  short problems but refuses the fourth if the first three stall at the ceiling.
  Size the cap as `jobs x max_iter x max_tokens`, not as the expected spend.

## 30. The missing piece is often a *bridge* lemma, not a name

Re-ran the harmonic upper bound
(`∑ x ∈ Finset.range n, (↑x + 1)⁻¹ ≤ 1 + ↑(Nat.log 2 n)`) with the "never invent
a lemma name" rule in the prompt. Round 1 still wrote
`rw [harmonic_eq_sum_range]`; Lean answered `Unknown identifier`.

Mathlib's real bridge is
`harmonic_eq_sum_Icc : harmonic n = ∑ i ∈ Finset.Icc 1 n, (↑i)⁻¹`
(`NumberTheory/Harmonic/Bounds.lean:19`), and the statement also has to compare
`Nat.log 2 n` with `Real.log n`. So `exact?` would not have rescued that round
either: the goal is a sum inequality and the missing step is a reindexing plus a
cast/log comparison — not a single lemma lookup.

A prompt rule can stop Lean from *trusting* a fabricated name; it cannot supply
library knowledge. That gap is retrieval (loogle, or a `#check` probe over
candidate names), not prompting. Rounds 2 and 3 of that run returned empty
`content` with `tok_out` exactly 8192, so the two-empty rule fired and the problem
closed at $0.0120 instead of $0.0229.
