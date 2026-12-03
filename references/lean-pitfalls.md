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

## 6. `native_decide` is not kernel-pure

`native_decide` compiles and runs code, and the result is trusted via
`Lean.ofReduceBool`. `#print axioms` then shows that axiom and the default judge
rejects it. That is intentional: it is an L2 result. If you accept the tradeoff:
`--allow-axioms Lean.ofReduceBool`.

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
or drop the parameter if the endpoint 400s on it.

## 10. Splicing a candidate proof: dedent first, then indent once

Models return blocks with their own relative indentation. Inserting them under
`by` without `textwrap.dedent` first makes the second tactic a parameter of the
first (`simp [fib] omega` → parse error). Dedent the whole block, then add a
uniform two spaces.
