# `ForMathlib` Upstream Staging Audit (`27.04`)

Automated audit and staging manifest for all **299** reusable Lean modules under
`OptimizationDynamics/ForMathlib/`, generated and enforced by
[`scripts/audit_formathlib_upstream.py`](../scripts/audit_formathlib_upstream.py) with tests in
[`scripts/tests/test_audit_formathlib_upstream.py`](../scripts/tests/test_audit_formathlib_upstream.py).

## 1. Repository-Wide Hygiene Summary

| Metric | Count | Status |
| --- | ---: | --- |
| Total `OptimizationDynamics/ForMathlib/**/*.lean` modules | 299 | Audited |
| Missing `SPDX-License-Identifier: Apache-2.0` header | 0 | Pass |
| Missing Lean `module` declaration | 0 | Pass |
| Forbidden code tokens (`sorry`/`admit`/`axiom`/`implemented_by`/`unsafe`) | 0 | Pass |
| **Pure mathlib-ready** (zero non-`ForMathlib` `OptimizationDynamics.*` imports) | **157** | Ready |
| **Metadata-only** (imports only `OptimizationDynamics.Meta.Provenance`) | **138** | Ready after stripping tags |
| **Mathematical upward imports** (depends on a downstream module) | **4** | Listed below |

*(All 4 raw regex matches for `admit`/`axiom` in `ForMathlib/` occur in ordinary English prose
inside docstrings; comment-stripped Lean code has **0** forbidden tokens.)*

## 2. Exact Mathematical Upward Import Blockers (4 / 299 Files)

Only four modules under `OptimizationDynamics/ForMathlib/` import a mathematical module outside
`OptimizationDynamics.ForMathlib.*`:

| `ForMathlib` Module | Upward Dependency |
| --- | --- |
| `Analysis/Calculus/WeakStarLimitingChainRule.lean` | `OptimizationDynamics.Prox.RobinsonUrsescu` |
| `Analysis/Convex/KKM.lean` | `OptimizationDynamics.Geometry.Simplex.Basic` |
| `Probability/Wasserstein/LpConvergence.lean` | `OptimizationDynamics.Game.Transport.PolishKantorovich` |
| `Topology/FixedPoint/FanGlicksberg.lean` | `OptimizationDynamics.Geometry.Simplex.Basic` |

Upstream PR ordering:
1. Submit the **157** `pure_mathlib_ready` modules directly in their matching `Mathlib/` paths.
2. Strip `@[main_result]`/`cite` attributes from the **138** `metadata_only` modules and submit.
3. Relocate or inline the 3 shared prerequisites (`Simplex.Basic`, `RobinsonUrsescu`,
   `PolishKantorovich`) to unblock the remaining **4** files.

## 3. Domain Category Breakdown (299 Modules)

| Mathlib Target Subtree | Modules |
| --- | ---: |
| `Probability/Ito` | 85 |
| `Probability/BrownianMotion` | 47 |
| `Analysis/ODE` | 26 |
| `Analysis/Calculus` | 21 |
| `Probability/Wasserstein` | 20 |
| `MeasureTheory/Integral` | 17 |
| `Probability/Martingale` | 15 |
| `Probability/Kernel` | 10 |
| `Analysis/Convex`, `MeasureTheory/MeasurableSpace` | 8 each |
| `Topology/FixedPoint` | 7 |
| `MeasureTheory/Measure` | 4 |
| `Analysis/InnerProductSpace`, `Analysis/Normed` | 3 each |
| `Analysis/SpecialFunctions`, `MeasureTheory/Function`, `Probability/Moments`, `Probability/Process`, `Topology/ContinuousMap` | 2 each |
| Remaining single-file categories (15 subtrees/files) | 15 |
| **Total** | **299** |

## 4. Reproducible Verification

```bash
python3 scripts/audit_formathlib_upstream.py --check
python3 scripts/audit_formathlib_upstream.py --json
```
