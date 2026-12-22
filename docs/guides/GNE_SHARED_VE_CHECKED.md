# Generalized Nash Equilibria, Shared-Constraint Dynamics, and Variational Equilibria (`10.06`–`10.08`)

This document summarizes the Wave 5.5 upgrade of roadmap entries `10.06`, `10.07`, and `10.08`
from `Partial` to `Checked`, extending `OptimizationDynamics/Game/GeneralizedNash.lean`.

## Modules

| Entry | Module | Scope |
| :--- | :--- | :--- |
| `10.06` | `OptimizationDynamics/Game/GeneralizedNashQVI.lean` | `IsQVISolution`, `IsNonsmoothQVISolution`, `qvi_isGeneralizedNashEquilibrium`, `nonsmoothQVI_isGeneralizedNashEquilibrium`, Chan–Pang/Harker QVI existence (`exists_isQVISolution_of_compact`, `[harker1991]`), non-shared quasiconvex GNE existence (`exists_generalizedNash_of_compact_coupled`, `[facchinei2007]`), and infinite-dimensional Hilbert moving-set QVI/GNE uniqueness (`existsUnique_isQVISolution_movingSet_hilbert`, `existsUnique_generalizedNash_movingSet_hilbert`). |
| `10.07` | `OptimizationDynamics/Convergence/Game/SharedConstraintDynamics.lean` | Arbitrary complete real Hilbert spaces `H, Y` without Rosen diagonal strict concavity or potential structure: projected gradient play linear convergence (`sharedProjectedGrad_linear_rate`), primal–dual operator monotonicity & `(L + ‖A‖)`-Lipschitz continuity, common KKT shadow-price equivalence (`sharedConstraint_pd_vi_implies_kkt`), and Korpelevich primal–dual extragradient Fejér monotonicity, `O(1/N)` residual rate, `O(1/N)` ergodic primal–dual gap, `O(1/N)` equality-constraint feasibility rate, and Opial weak convergence (`[facchinei2007]`). |
| `10.08` | `OptimizationDynamics/Game/GeneralizedNashQVI.lean` | Noncompact coercive variational equilibrium existence in reflexive Banach spaces (pseudomonotone) and proper normed spaces (nonmonotone continuous), unique minimum-norm VE selection (`existsUnique_minNorm_variationalEquilibrium`), Tikhonov-regularized VE existence/uniqueness (`existsUnique_tikhonov_variationalEquilibrium`), and strong Hilbert-space convergence `x_k → xMin` (`tikhonov_variationalEquilibrium_strong_convergence`, `[facchinei2007]`). |

## Regression Tests

`OptimizationDynamicsTest/Game/GeneralizedNashChecked.lean` provides concrete instantiations for:
* Moving-set QVI uniqueness (`ex_movingSet_qvi_unique`).
* Shared-constraint projected gradient play geometric rate (`ex_shared_nonrosen_projected_grad_rate`).
* Shared-constraint primal–dual extragradient `O(1/N)` equality feasibility rate (`ex_shared_pd_extragradient_eq_rate`).
* Unbounded variational equilibrium minimum-norm selection (`ex_tikhonov_unbounded_ve`).

## Citations

* `[harker1991]`: Harker, P. T. (1991), *Generalized Nash games and quasi-variational inequalities*, Eur. J. Oper. Res. 54(1), 81–94, `doi:10.1016/0377-2217(91)90325-P`.
* `[facchinei2007]`: Facchinei, F. and Kanzow, C. (2007), *Generalized Nash equilibrium problems*, 4OR 5(3), 173–210, `doi:10.1007/s10288-007-0054-4`.
