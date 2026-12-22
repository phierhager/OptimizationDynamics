# `ForMathlib` Upstream Staging Audit (`27.04`)

Automated audit and staging manifest for all **294** reusable Lean modules under
`OptimizationDynamics/Foundations/`, generated and enforced by
[`scripts/audit_formathlib_upstream.py`](../scripts/audit_formathlib_upstream.py) with tests in
[`scripts/tests/test_audit_formathlib_upstream.py`](../scripts/tests/test_audit_formathlib_upstream.py).

## 1. Repository-Wide Hygiene Summary

| Metric | Count | Status |
| --- | ---: | --- |
| Total `OptimizationDynamics/Foundations/**/*.lean` modules | 294 | Audited |
| Missing `SPDX-License-Identifier: Apache-2.0` header | 0 | Pass |
| Missing Lean `module` declaration | 0 | Pass |
| Forbidden code tokens (`sorry`/`admit`/`axiom`/`implemented_by`/`unsafe`) | 0 | Pass |
| **Pure mathlib-ready** (zero non-`ForMathlib` `OptimizationDynamics.*` imports) | **157** | Ready |
| **Metadata-only** (imports only `OptimizationDynamics.Meta.Provenance`) | **137** | Ready after stripping tags |
| **Mathematical upward imports** (depends on a downstream module) | **0** | Resolved |

*(All 4 raw regex matches for `admit`/`axiom` in `ForMathlib/` occur in ordinary English prose
inside docstrings; comment-stripped Lean code has **0** forbidden tokens.)*

## 2. Former Upward Import Blockers (Resolved — 0 Remaining)

The 4 former upward blockers (plus `KyFan.lean`, which depended on `KKM.lean`) were moved out of
`OptimizationDynamics/Foundations/` into their owning domain directories:

| Former `ForMathlib` Module | New Location |
| --- | --- |
| `Analysis/Calculus/WeakStarLimitingChainRule.lean` | `OptimizationDynamics/Prox/WeakStarLimitingChainRule.lean` |
| `Analysis/Convex/KKM.lean` | `OptimizationDynamics/Geometry/Simplex/KKM.lean` |
| `Analysis/Convex/KyFan.lean` | `OptimizationDynamics/Geometry/Simplex/KyFan.lean` |
| `Probability/Wasserstein/LpConvergence.lean` | `OptimizationDynamics/Game/Transport/LpConvergence.lean` |
| `Topology/FixedPoint/FanGlicksberg.lean` | `OptimizationDynamics/Geometry/Simplex/FanGlicksberg.lean` |

Upstream PR ordering:
1. Submit the **157** `pure_mathlib_ready` modules directly in their matching `Mathlib/` paths.
2. Strip `@[main_result]`/`cite` attributes from the **137** `metadata_only` modules and submit.

## 3. Domain Category Breakdown (294 Modules)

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
