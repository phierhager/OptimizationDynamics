# Infinite-Dimensional Static Games, General CE/CCE, and Continuous Bayesian Games (`10.02`, `10.03`, `10.05`)

This document summarizes the upgrade of roadmap entries `10.02`, `10.03`, and `10.05` from
`Partial` to `Checked`.

## Modules

| Entry | Module | Scope |
| :--- | :--- | :--- |
| `10.02` | `OptimizationDynamics/ForMathlib/Topology/FixedPoint/FanGlicksberg.lean`, `OptimizationDynamics/Game/StaticExistenceInfinite.lean` | Infinite-dimensional Fan–Glicksberg–Kakutani fixed-point theorem (`fan_glicksberg_fixedPoint`, `[glicksberg1952]`, `[fan1952]`) on arbitrary locally convex Hausdorff real TVS (no finite dimension, metrizability, or completeness); infinite-dimensional Debreu–Glicksberg–Fan quasiconvex Nash existence (`exists_isNashEquilibrium_of_quasiconvexOn_locallyConvex`); and noncompact coercive Nash existence (`exists_isNashEquilibrium_coercive_reflexive`, `exists_isNashEquilibrium_coercive_proper`). |
| `10.03` | `OptimizationDynamics/Game/CorrelatedInfinite.lean` | Direct Hart–Schmeidler finite-game CE existence via `schauder_fixedPoint` + `Minimax.sion_minimax` without Nash embedding (`exists_isCorrelatedEquilibrium_direct_sion`, `[hart1989]`); general measurable CE/CCE definitions (`IsMeasurableCE`, `IsMeasurableCCE`); infinite-action compact Hausdorff Borel CCE existence (`exists_isMeasurableCCE_compact`, requiring `[BorelSpace (∀ j, A j)]`, automatic for compact metric spaces); and full infinite-action compact-metric Borel-measurable CE existence against **all** Borel measurable swaps `φ : A i → A i` (`exists_isMeasurableCE_compact`, `[hart1989]`, `[aumann1974]`). |
| `10.05` | `OptimizationDynamics/Game/StaticExistenceInfinite.lean` | `probToWeakDual` embedding + Stone–Weierstrass joint weak-* continuity of product-measure integration (`continuous_integral_pi_probabilityMeasure`); `DistributionalBayesianGame` with uncountable compact Hausdorff type and action spaces (`[HasOuterApproxClosed (T i)]`, `[BorelSpace (T i)]`, `[BorelSpace (T i × A i)]`, automatic for all compact metric spaces) and correlated continuous information density; and Milgrom–Weber distributional Bayes–Nash equilibrium existence (`exists_distributional_bayesNash_compact`, `[milgrom1985]`). |

## Regression Tests

`OptimizationDynamicsTest/StaticInfiniteChecked.lean` provides concrete instantiations for:
* Direct Hart–Schmeidler Matching Pennies CE (`ex_matching_pennies_ce_direct`).
* Infinite-action Borel-measurable CE and CCE on `[0, 1] × [0, 1]` (`ex_unit_interval_measurable_ce`, `ex_unit_interval_measurable_cce`).
* Continuous-type, continuous-action Milgrom–Weber distributional Bayes–Nash equilibrium on `[0, 1] × [0, 1]` (`ex_continuous_bayesian_equilibrium`).

## Citations

* `[fan1952]`: Fan, K. (1952), *Fixed-point and minimax theorems in locally convex topological linear spaces*, PNAS 38(2), 121–126, `doi:10.1073/pnas.38.2.121`.
* `[glicksberg1952]`: Glicksberg, I. L. (1952), *A further generalization of the Kakutani fixed point theorem, with application to Nash equilibrium points*, Proc. AMS 3(1), 170–174, `doi:10.1090/S0002-9939-1952-0046638-5`.
* `[hart1989]`: Hart, S. and Schmeidler, D. (1989), *Existence of correlated equilibria*, Math. Oper. Res. 14(1), 18–25, `doi:10.1287/moor.14.1.18`.
* `[milgrom1985]`: Milgrom, P. R. and Weber, R. J. (1985), *Distributional strategies for games with incomplete information*, Math. Oper. Res. 10(4), 619–632, `doi:10.1287/moor.10.4.619`.
