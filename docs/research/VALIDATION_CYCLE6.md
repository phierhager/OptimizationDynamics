# Cycle 6 validation — 16 December 2026

This continues `d0490fe` on the isolated `codex/resource-frontier` branch.
No Lean source, import, package pin or public mathematical signature changes
in this cycle. The cycle-5 full Lean build and independent kernel replay
remain the latest formal checks; they do not prove the new Python sampler.

## Completed checks

- Forty-four ordered-prox/codec/learning tests pass, including the saved
  pre-refactor 64-entry table, exhaustive small-word eager/lazy equality,
  exact crossing ties, complete small-tree depth-tail bounds, independent
  expected-regret bounds against full small-table enumeration, causality,
  deliberate bad float hints, forged certificates/counters, the comparison
  guard-bit counterexample, int64/big-integer boundaries and bundle-level
  rejection of inconsistent policy parameters or mean-bit summaries.
- Ruff formatting and `E,F,I,B,UP` checks pass for the ordered-prox research
  directory. No test-only dependency was added.
- `benchmark_lazy.py` generated eleven input cases and three modes per case
  at horizon 64 and cap 24. Local online timings are three-run medians with
  certificate construction; allocation peaks are separate one-run traced
  measurements. Complete input bytes, parameters, transcripts and audits
  are retained in `research/ordered_prox/results/lazy_frontiers.json`.
- A separate invocation of the standard-library-only `verify_lazy.py`
  accepted all 33 traces and 2,112 decisions, including pure-prefix
  certificates for every cap-word completion, leaf CDF radius/score tests,
  backend/requested-bit accounting and complete action packets.
- The same invocation independently reconstructed all eleven policy-expectation
  intervals through exact lower hulls and outward-rounded rational CDF/count
  bounds. Seven intervals collapse to a value; the other four have width
  below `1.1e-8`. This is not finite-table enumeration or Monte Carlo.
- CI now runs the standalone saved lazy-certificate audit before installing
  NumPy/SciPy. Existing saved-certificate audits remain in place.
- Separate invocations of the existing ordered, rational-codec, learning and
  finite-law adversary verifiers also passed. Their earlier timing results
  are not relabeled as fresh measurements.

## Scientific boundary

The written proof covers prefix purity, equal-law actor semantics, a
support-dependent expected-depth bound and rounded-query envelopes. The
checker verifies sufficient CDF-local leaf properties, rather than proving
the actor's canonical quantile generator or whole program in Lean. The
earlier Lean sigmoid Lipschitz theorem supplies one mathematical ingredient.

Observed mean requested bits fall by 63.87–93.55%, with unchanged worst-case
cap. Sparse alternating inputs run faster in this implementation; dense
quadratic inputs run slower. All action packets have 1,376 bits. Lazy traced
allocation is higher on all saved inputs. Both implementations already avoid
the literal table; its hypothetical 128 MiB array is a calculated comparison,
not a measured allocation or lower bound. No energy or physical entropy
measurement, confidence interval for expected bits, or state-of-the-art
sampler comparison is claimed.

The bibliography adds Han–Hoshi interval sampling, Saad–Lee's CDF sampling
with formal guarantees and Draper–Saad randomness recycling. Selected
author READMEs and metadata were read at pinned commits. Papers and proof
archives are not audited, and their implementations were not benchmarked.
A direct author-hosted PDF request returned HTTP 403; independent work
continued. No external theorem is silently used as a new formal assumption.

## Compatibility

Peer head `145d132b2d67a938b7859dc01fb850517093d361` was fetched read-only.
The new Peano/ODE files have no overlap with this cycle. Across the research
branch, only generated `OptimizationDynamics/All.lean` overlaps peer changes.
Local JSON/document links, whitespace and a saved-commit merge-tree check
are checked before the checkpoint is reported. A joint semantic build,
push, merge or publication is not claimed. The broader goal remains active.
