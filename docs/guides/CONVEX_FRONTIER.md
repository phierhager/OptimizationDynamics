# Convex Optimization Frontier: Interior-Point, Adaptive/Accelerated, Cutting-Plane, and Robust Optimization

This guide documents the formalization of the remaining Section 5 convex optimization topics in `docs/RESEARCH_PROGRAM.md` (`5.05`–`5.07`, `5.09`, `5.15`, `5.17`–`5.24`).

## Modules

- `OptimizationDynamics.Convex.SelfConcordant` (`5.05`–`5.07`):
  - One-dimensional self-concordance (`IsSelfConcordant1D`) and sharp Dikin-interval bounds (`selfConcordant1D_hessian_sandwich`, `selfConcordant1D_lower`, `selfConcordant1D_upper`),
  - Multidimensional self-concordance (`IsSelfConcordantOn`), damped Newton decrease (`selfConcordant_dampedNewton_decrease`), Dikin-ball Hessian sandwich (`selfConcordant_hessian_sandwich`), and quadratic Newton convergence (`selfConcordant_newton_quadratic`),
  - Self-concordant barriers (`IsSelfConcordantBarrier`), 1D logarithmic barrier (`negLog_isSelfConcordantBarrier`), barrier additivity (`add_isSelfConcordantBarrier`), `m`-dimensional orthant barrier (`sum_negLog_isSelfConcordantBarrier`),
  - Primal-dual central paths and interior-point complexity (`barrier_gradient_bound`, `centralPath_duality_gap`, `orthantLP_primalDual_centralPath`, `shortStep_pathFollowing_complexity`).
- `OptimizationDynamics.Convergence.FrankWolfe.AwayStep` (`5.09`):
  - Polytope representation (`polytope`, `baryEval`, `activeSupport`), away-step / Frank–Wolfe direction rule (`awayStepFW`), active-support cardinality drop (`isDropStep_activeSupport_card`), and linear convergence `awayStepFW_linear_convergence` under pyramidal width and strong convexity (`[lacostejulien2015]`).
- `OptimizationDynamics.Convergence.ProximalPoint.Inexact` (`5.17`, `5.18`):
  - Quasi-Fejér monotonicity with summable perturbations,
  - Weak convergence and strong-monotonicity error-convolution bounds for inexact proximal point (`inexactProximalPoint_weak_convergence`, `inexactProximalPoint_strongly_monotone_bound`, `[rockafellar1976]`),
  - Weak convergence for inexact Krasnosel'skiĭ–Mann (`inexactAveraged_weak_convergence`), inexact forward–backward (`inexactForwardBackward_weak_convergence`), and inexact Douglas–Rachford (`inexactDouglasRachford_weak_convergence`, `[combettes2004]`).
- `OptimizationDynamics.Convergence.ProximalGradient.AdaptiveAndAccelerated` (`5.15`, `5.19`–`5.21`):
  - Adaptive gradient descent and composite proximal gradient without global Lipschitz constants (`gradientDescent_ergodic_gap_le_adaptive`, `proximalGradient_ergodic_gap_le_adaptive`, `[malitsky2020]`),
  - Adaptive Chambolle–Pock PDHG (`chambollePock_ergodic_saddle_gap_le_adaptive`, `[malitsky2018]`),
  - Chambolle–Dossal FISTA `O(1/k^2)` + weighted gap summability (`fista_objective_gap_le_chambolle_dossal`, `[chambolle2015]`) and fixed-restart linear convergence (`restartedFista_linear_convergence_of_strong_convexity`, `[odonoghue2015]`),
  - Universal Hölder-smooth descent and adaptive ergodic complexity (`proximalGradient_holder_descent_le`, `proximalGradient_inexact_quadratic_majorant_le`, `proximalGradient_universal_ergodic_gap_le`, `[nesterov2015]`).
- `OptimizationDynamics.Convex.CuttingPlane` (`5.22`):
  - Kelley outer-approximation model monotonicity, global lower bounds, Lipschitz gap control, and convergence on compact convex sets (`kelley_lowerBound_le`, `kelley_lowerBound_monotone`, `kelley_gap_le`, `kelley_converges`, `[kelley1960]`),
  - Ellipsoid positive-definiteness preservation (`ellipsoid_step_posDef`), exact Sherman–Morrison determinant reduction (`ellipsoid_step_det_eq`), exponential determinant contraction `exp(-1 / (n + 1))` (`ellipsoid_step_det_shrink`), half-space containment (`ellipsoid_step_contains_halfspace`), and ball-localization iteration bound (`ellipsoid_method_convergence`, `[khachiyan1980]`).
- `OptimizationDynamics.Convex.RobustOptimization` (`5.23`, `5.24`):
  - Support-function robust counterparts (`robust_support_counterpart`), Hilbert and matrix ellipsoidal SOCP counterparts (`robust_ellipsoidal_socp_counterpart`, `robust_ellipsoidal_matrix_socp`), and polyhedral LP counterparts (`robust_polyhedral_counterpart`, `[bental1998]`),
  - Discrete moment-constrained DRO duality (`moment_dro_duality`), `φ`-divergence DRO strong duality with multiplier attainment via geometric Hahn–Banach (`phiDivergence_dro_strong_duality`, `[bental2013]`), and finite-support Wasserstein-1 DRO Kantorovich–Rubinstein duality & Lipschitz regularization (`wasserstein_dro_lipschitz_regularization`, `wasserstein_dro_finite_duality`, `[esfahani2018]`).

## Regression Tests

- `OptimizationDynamicsTest.InexactSplitting`
- `OptimizationDynamicsTest.AwayStepFrankWolfe`
- `OptimizationDynamicsTest.AdaptiveProximal`
- `OptimizationDynamicsTest.SelfConcordant`
- `OptimizationDynamicsTest.CuttingPlaneRobust`
