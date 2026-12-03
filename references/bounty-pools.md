# Where Lean proofs actually pay, and what the money really costs

Snapshot from 2026-11/12. Verify current bounty amounts and rules on each site
before spending anything — these move.

## Pools, ranked by "can a single machine actually do it"

| pool | payout | verification | fit |
|---|---|---|---|
| conjectures.io | ~$2.7k avg, up to ~$3.5k | Lean kernel passes + human review; chat log required | **high** — machine-checked payment, prove *or* refute counts |
| Erdős problems (erdosproblems.com) | $25–$10,000, ~55 open | human review (database + journal) | medium — 46 are marked computable, suitable for search |
| OEIS conjectures / AlphaProof Nexus style sets | none | Lean | high as a **calibration set** (best hit rate ~9%) |
| SAIR competitions | per-track prizes | public dataset, reproducible eval | medium — fixed deadlines |
| Clay Millennium | $1M | peer review, years | no — needs new mathematics, not search |
| Beal | $1M | AMS + peer review | no — counterexample space already swept |

## The economics nobody advertises

- A single attempt costs **$0.0002–$0.005** on DeepSeek-class models
  (reasoning tokens dominate). 50 problems × 4 retries ≈ **$0.5–1**.
- That buys *attempts*, not *solutions*. Real open-conjecture hit rate is
  **1–3%** per problem, so expected cost per solved problem is 30–100× the naive
  number — usually far above the bounty.
- Treat it as: cheap pipeline practice + a lottery ticket, not income.

## Submission checklist (conjectures.io style)

1. **Verbatim statement.** Copy the platform's Lean statement character for
   character. A proof of a paraphrase does not count.
2. **Clean-container recompile.** The proof must build in a fresh project with
   only the declared toolchain/deps. `leanloop.py verify` in a throwaway project
   dir is the local analogue; do it before submitting.
3. **Chat log + credit.** They ask for the interaction log and one credit per
   problem.
4. **Dedupe first.** Search the literature and the bounty site's solved list.
   Announcing an already-known result reads as fraud (the 2025 "GPT-5 solved 10
   Erdős problems" episode was retrieval passed off as proof).
5. **Axiom hygiene.** Kernel-pure means `⊆ {propext, Quot.sound,
   Classical.choice}`. `native_decide` adds `Lean.ofReduceBool`; disclose it or
   avoid it.

## Picking a target that a 32 GB box can finish

- Prefer **finite / computable** statements: colourings, Ramsey-type bounds,
  small-case exhaustive checks, explicit constructions, counterexample hunts.
- Refutation is often cheaper than proof: one `decide`-checkable witness.
- Avoid anything needing analysis, algebraic geometry, or a new invariant —
  those need Mathlib depth plus mathematical insight, not a retry loop.
- Check whether the small cases are already known (OEIS first). Erdős #23's
  n=1/2/3, for example, are OEIS A389646 = 1/4/9.
