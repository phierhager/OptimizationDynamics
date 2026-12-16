# Cycle 5 validation — 16 December 2026

This continues `21e0d0c` on the isolated `codex/resource-frontier` branch.
Lean/mathlib pins are unchanged. The new modules are individually importable;
the default import closure remains unchanged.

## Completed checks

- `bash scripts/check_all.sh --lean-only` passed the full 4,236-job library,
  example and regression build, warnings as errors, environment/provenance
  linters, minimal imports, coverage, citations, bibliography and 146 statement
  pins. The axiom audit checked 5,202 declarations in 321 modules using only
  standard axioms. The generated `All` covers 320 modules; the default import
  closure remains at 28 modules.
- `lake env leanchecker OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation`
  passed independent kernel replay of the entire universal lower bound and
  its model/dependencies.
- Four new Lean regression examples passed: exact finite weighted regrets
  `5/4` and `7/4`, the universal one-atom statement at an arbitrary positive
  learning rate, and an impossible average-regret guarantee. Existing Lean
  regression suites also passed in the full build.
- Source JSON, local documentation links and `git diff --check` are checked
  before committing. The Python research implementation and saved benchmark
  data do not change; their previous 33 tests and exact replays are not
  relabeled as newly run performance measurements.

## Exact theorem boundary

The new model uses finite simplex weights, a CDF with explicit tie convention,
endpoint losses from a signed difference, and recursively evaluated finite
weighted expected loss. Lean checks the agreement with the original weighted
endpoint score comparison and the actual comparator totals.

The lower-bound theorem universally quantifies over all finite sites and
simplex weights, every positive constant learning rate, and positive `k`.
It constructs a bounded list of exactly `4k` losses and proves regret at
least `k/(M+2)`. It accepts no tail, heavy-atom, warm-up, contraction, or
regret premise. Both the finite-law trichotomy and all branches of the
adversary are proved. Exact `2^b` and `M≥1/(4ε)-2` consequences are checked.

The formal witness uses `k+1` equal fractional warm-up charges. The earlier
Python constructor uses unit charges and a final fractional charge; this
cycle does not formally verify that program. A measure-theoretic path-space
interoperability theorem, the larger-grid affine extension, and the matching
spectral/FTRL upper guarantee remain outside this Lean development.

## Literature and compatibility

The bounded prior-art search found a pinned formal source for established
FTL warm-up/alternation and another for variable-depth sampling models. Their
selected sections were read; no code was copied or ported, and neither
external archive was kernel-replayed. Primary Knuth–Yao/Cover–Thomas texts
and a comprehensive finite-law FPL priority audit remain pending. A code-search
absence is not treated as evidence of novelty.

The resource boundary matters: the finite-law result does not give a lower
bound on expected random bits for arbitrary algorithms. The research note
records classical variable-length Bernoulli sampling as a counterpoint,
while keeping its numerical comparison costs separate.

Peer head `5a39225424281a8e1bbfc128fa26a03b661b1469` was fetched read-only.
No scalar/finite-perturbation module overlaps it; only generated
`OptimizationDynamics/All.lean` overlaps changed paths. The saved research
commit receives a Git merge-tree compatibility check. A joint semantic build,
push, merge, or publication is not claimed. The broader goal remains active.
