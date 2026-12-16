# Cycle 2 validation — 16 December 2026

This continues research commit `43b19da` on `codex/resource-frontier` in the
same isolated worktree. Lean/mathlib pins are unchanged from cycle 1.

## Completed checks

- `bash scripts/check_all.sh --lean-only` passed the full 4,230-job library,
  example, and regression build, warnings as errors, environment/provenance
  linters, minimal imports, coverage, citations, bibliography, and statement pins.
  The axiom audit checked 5,091 declarations in 317 modules using only standard
  axioms. The default import still has its original 28-module closure.
- `lake env leanchecker OptimizationDynamics.Complexity.Precision.OrderedProx`
  passed independent kernel replay of the analytic precision result and dependencies.
- Ten new ordered-prox tests passed: independent logistic quadrature,
  entropy-objective equality, comparison with standard SciPy PAVA, exact
  zero-mass/refinement cases, dyadic inversion and repair, 70-digit objective-gap
  checks, exhaustive small bit budgets, the sharp-curvature construction,
  malformed data, and tampered certificates.
- All eight saved benchmark cases passed the standalone rational verifier.
  It imports no optimizer or transcendental implementation. It certifies the
  pooling conditions, feasible repaired logits, rounding/error envelope, and
  globally optimal unit-cost fractional bits for that envelope.
- New research code passed Ruff `E,F,I,B,UP` checks and formatting. Local
  documentation links and `git diff --check` passed.

The benchmark records Python 3.12.14, NumPy 2.3.5, and SciPy 1.17.0. Specialized
timings use three-run medians; the small generic SLSQP baseline uses one run.
Planning/serialization and exact verification are charged separately. The
standard SciPy PAVA baseline is faster than the rational pipeline.

## What is and is not formalized

Lean checks the binary log-partition derivative, sigmoid's `1/4` Lipschitz
constant, the `1/8` squared-logit error bound, and the composed rounding/repair
envelope. A two-pool inversion instance is checked end to end under the explicit
rounding and repair hypotheses.

The full spectral/cumulative-entropy identification, PAVA KKT interpretation,
sharp `l1` curvature theorem, and FTRL consequence have written mathematical
proofs in the research note; they are not yet full Lean developments. The
independent verifier supplies exact instance checks for the structural premises.
Neither the Python program nor the final float64 sigmoid outputs are formally
verified. The logit certificate excludes final transcendental/output rounding.

The envelope budget does not count integer/sign bits, plan metadata, complete
wire encoding, input construction, or hardware energy. It is not a proof of
optimality for actual rounding errors on a particular aligned input. No
state-of-the-art PAVA runtime improvement or unrestricted oracle-complexity
improvement is claimed.

## Compatibility and source status

The peer branch was rechecked read-only at
`a2458610c3ed6d7f64ee891d869d8ddd4f873a98`. Only the generated
`OptimizationDynamics/All.lean` overlaps its changed paths. Cycle 2 adds two
imports to that file and creates new subject modules; it does not edit the
peer's mathematical modules. Git merge-tree compatibility is checked on the
saved research commit; a joint semantic build of both branches is not claimed.

The bibliography now credits established cumulative paired entropy, PAVA, and
generalized isotonic regression. Their identification is not a priority claim.
The Ulam primary PDF and a full external novelty audit remain unresolved. No
external Lean archive was kernel-replayed, and the overall research goal
remains active.
