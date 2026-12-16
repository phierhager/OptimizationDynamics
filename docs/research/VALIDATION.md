# Validation checkpoint — 16 December 2026

Branch `codex/resource-frontier`, based on
`af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. Lean is pinned to 4.34.1;
mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Completed checks

- `bash scripts/check_all.sh --lean-only` passed: full library, examples,
  regression tests, warnings as errors, environment/provenance linters, minimal
  imports, default-import closure, citations, bibliography, and statement pins.
  The axiom audit checked 5,084 declarations in 315 modules using only
  `propext`, `Classical.choice`, and `Quot.sound`. All 146 pins remain current.
- `lake env leanchecker OptimizationDynamics.LowerBound.Precision.Scalarization`
  passed independent kernel replay of the new proof root and its dependencies.
- The existing Python tooling passed 41 pytest tests, Ruff checks/formatting,
  and strict mypy on its 15 source files.
- `python -m unittest discover -s research/precision -p 'test_*.py' -v`
  passed 14 research tests: enumeration of small optima, direct noisy-gradient
  trajectories, malformed witnesses, missing dual discovery, node limits,
  zero generators, MAX-CUT embedding, and the linear-versus-squared certificate gap.
- `python research/precision/verify.py research/precision/results/small_frontiers.json`
  independently rechecked all ten saved rational instances. Each is feasible
  and has cost equal to the ceiling of its global directional lower bound.
- Research Python passed Ruff checks for `E,F,I,B,UP` and Ruff formatting.
  Local documentation links and `git diff --check` passed.

The saved benchmark uses Python 3.12.14, NumPy 2.3.5, and SciPy 1.17.0.
Timings are single-run observations of discovery and exact search, not hardware
speed comparisons. Only the variable weighted-bit objective is optimized.

## Parallel development

The parallel branch was rechecked at
`abd2dc11636559488ecc781fd1d6e530a89cb8e9`. Its changed paths overlap this
contribution only in the generated `OptimizationDynamics/All.lean`, where
three imports were added. Git's merge-tree check reports a clean textual merge.
The peer branch was not changed, merged, or checked out. A combined semantic
build of both branches was not performed. Re-run the import generator after
integration to retain both sets of subject modules.

## Scope of the evidence

Lean checks the local mathematical certificate arguments and precision
obstructions, including the two-channel strengthening. It does not formally
verify the Python implementation, the numerical LP solver, or a hardware
quantizer. The rational verifier does not trust a saved search-completion flag.

The two-channel gap is an additional regression example outside the ten closed
linear-certificate benchmark instances: its linear lower bound cannot exceed
one, while its optimum is two. Exact search and a separate squared-error bound
resolve it. Structured squared certificates are not yet exported by the generic
JSON format.

External tensor formalizations were not replayed. Primary-source reading is
partial and the Ulam PDF remains inaccessible. Mathematical priority, scalable
certificate discovery, real rounding/storage costs, practical runtime and
energy improvements, and the full research goal remain open.
