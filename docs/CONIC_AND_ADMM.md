# Linear Programming, Conic Duality, Method of Multipliers, and ADMM

This note documents the formalization of Section 5 (`5.01`–`5.04`, `5.12`–`5.14`) convex optimization theory across finite-dimensional linear programming, general conic/SDP/SOCP duality, augmented Lagrangian methods, and full two-block ADMM.

## Modules

- `OptimizationDynamics.Convex.ConicDuality`:
  - `IsSelfDualCone`, `prodProperCone`, `nonnegOrthantCone` (`isSelfDualCone_nonnegOrthantCone`),
  - `IsConicPrimalFeasible`, `IsConicDualFeasible`, `conicPrimalValue`, `conicDualValue`,
  - `conic_weak_duality`, `conic_complementary_slackness`, `conic_optimal_of_complementary_slackness`,
  - `conic_strong_duality_of_primalSlater`, `conic_strong_duality_of_primalSlater_finiteDimensional`,
  - `conic_primal_attainment_of_dualSlater`,
  - `conicIneq_strong_duality_of_slater` (for inequality-constrained convex programs `A x ≤_C b`).
- `OptimizationDynamics.Convex.LinearProgramming`:
  - `conicSpan` and closedness of finitely generated cones (`isClosed_conicSpan` via Carathéodory linear-independence finite unions),
  - Farkas' lemma in equality and inequality forms (`farkas_lemma_eq`, `farkas_lemma_le`),
  - `lp_weak_duality`, `lp_complementary_slackness_iff`, `lp_strong_duality_attained`,
  - boundedness variants (`lp_strong_duality_of_primal_boundedBelow`, `lp_strong_duality_of_dual_boundedAbove`),
  - inequality LP strong duality (`lpIneq_strong_duality_attained`), LP saddle-point characterization (`lp_saddlePoint_iff_optimal`), and bridge `lp_to_conic_strong_duality`.
- `OptimizationDynamics.Convex.SecondOrderCone`:
  - `secondOrderCone`, `isSelfDualCone_secondOrderCone`, `mem_interior_secondOrderCone_iff`,
  - Jordan-algebra complementary slackness (`soc_complementary_slackness_jordan`: `t • s + r • u = 0`),
  - finite-product cones `piProperCone` (`isSelfDualCone_piProperCone`, `mem_interior_piProperCone_iff`),
  - `socp_strong_duality_of_primalSlater`, `socp_primal_attainment_of_dualSlater`, `socp_ineq_strong_duality_of_slater`.
- `OptimizationDynamics.Convex.Semidefinite`:
  - `SymMatrix n` (symmetric real matrices with Frobenius inner product `⟪A, B⟫ = (A * B).trace`),
  - `psdCone n`, `isSelfDualCone_psdCone`, `psd_complementary_slackness` (`A * B = 0` via spectral square roots),
  - `mem_interior_psdCone_iff` (`A ∈ interior (psdCone n) ↔ A.val.PosDef`),
  - `sdp_strong_duality_of_primalSlater`, `sdp_primal_attainment_of_dualSlater`, `sdp_ineq_strong_duality_of_slater`.
- `OptimizationDynamics.Dynamics.AugmentedLagrangian`:
  - `lagrangian`, `augmentedLagrangian`, `augmentedLagrangian_eq_sq`,
  - saddle-point equivalences (`isSaddlePointOn_lagrangian_iff`, `isSaddlePointOn_augmentedLagrangian_iff`),
  - `IsMethodOfMultipliersStep`, `isMethodOfMultipliersStep_iff_subdifferential`,
  - step/trajectory existence (`methodOfMultipliersStep_exists`, `methodOfMultipliers_trajectory_exists`).
- `OptimizationDynamics.Convergence.AugmentedLagrangian.Basic`:
  - `methodOfMultipliers_oneStep_saddle_bound`, `methodOfMultipliers_dual_fejer_monotone`,
  - `methodOfMultipliers_residual_antitone`, `methodOfMultipliers_residual_sq_summable`,
  - `methodOfMultipliers_last_iterate_residual_rate` (`O(1/√N)` non-ergodic residual rate),
  - `methodOfMultipliers_objective_tendsto`, `methodOfMultipliers_ergodic_rates` (`O(1/N)`),
  - `methodOfMultipliers_dual_weak_convergence` and finite-dimensional convergence `methodOfMultipliers_dual_tendsto_finite_dimensional`.
- `OptimizationDynamics.Dynamics.ADMM`:
  - `admmLagrangian`, `admmAugmentedLagrangian`, `admmLyapunov`,
  - `IsADMMStep` (two-block Gauss–Seidel primal updates + dual ascent for `A x + B z = c`),
  - `isSaddlePointOn_admmLagrangian_iff`, `isADMMStep_iff_subdifferential`,
  - `admmStep_exists`, `admm_trajectory_exists`.
- `OptimizationDynamics.Convergence.ADMM.Ergodic`:
  - `admm_oneStep_saddle_bound`, `admm_lyapunov_drop_of_saddle`, `admm_ergodic_rates` (`O(1/N)`).
- `OptimizationDynamics.Convergence.ADMM.Pointwise`:
  - `admm_lyapunov_succ_drop`, `admm_residuals_summable`,
  - `admm_residual_monotone` and `admm_last_iterate_residual_rate` (`O(1/√N)` non-ergodic rate),
  - `admm_objective_tendsto` (`f (x n) + g (z (n + 1)) → f xStar + g zStar`),
  - `admm_tendsto_finite_dimensional` (full primal-dual convergence `(x n, z n, y n) → (xLim, zLim, yLim)` under closed domains, continuity, and injective `A, B`).

## Proof Architecture & Design Choices

1. **Conic duality via Fenchel–Rockafellar (`ConicDuality`)**:
   Conic strong duality under Slater's condition is derived cleanly from `fenchel_rockafellar_strong_duality_interior` (after restricting the codomain to `range A` when `Y` is finite-dimensional, because `A x₀ = b` only needs openness onto `range A` rather than `Function.Surjective A`). Dual Slater primal attainment follows symmetrically by working on the dual operator.
2. **LP duality without simplex pivots (`LinearProgramming`)**:
   Finitely generated cones `conicSpan v` are shown closed in arbitrary real normed spaces by decomposing `conicSpan v` into a finite union over linearly independent index subsets `S ⊆ J` (using Carathéodory-style support reduction and closedness of finite-dimensional subspaces). This directly yields Farkas' lemma (`farkas_lemma_eq`, `farkas_lemma_le`), and applying `farkas_lemma_le` to a lifted primal-dual inequality system immediately produces attained primal-dual optimal pairs `lp_strong_duality_attained`.
3. **SOCP & SDP interiors and complementary slackness (`SecondOrderCone`, `Semidefinite`)**:
   - In `SecondOrderCone`, we avoid any Jordan-algebra boilerplate when proving self-duality (`isSelfDualCone_secondOrderCone`) via Cauchy–Schwarz, and characterize `interior` cleanly as `‖u‖ < t`. Jordan complementary slackness (`t • s + r • u = 0`) follows by splitting on boundary vs. zero cases.
   - In `Semidefinite`, `SymMatrix n` carries the Hilbert-space structure from Frobenius inner product (`‖A‖² = trace(Aᵀ A)`). Self-duality uses `dotProduct_mulVec` on rank-1 test vectors `x ⬝ᵥᵀ x` and spectral symmetry (`IsHermitian.eigenvectorBasis`); `A * B = 0` uses positive square roots `CFC.sqrt` (`‖sqrt(A) sqrt(B)‖² = trace(A B) = 0`); `interior` uses the minimum Rayleigh quotient on the unit sphere (`PosDef`).
4. **Method of Multipliers and Full Two-Block ADMM (`AugmentedLagrangian`, `ADMM`)**:
   - Rather than embedding ADMM solely inside Douglas–Rachford on an abstract dual inclusion (which obscures primal feasibility `A x + B z - c`, objective convergence, and `O(1/N)` ergodic bounds), we formalize the exact two-block augmented Lagrangian recursion directly via convex subdifferential variational inequalities (`isADMMStep_iff_subdifferential`).
   - One-step variational bounds immediately give both `admm_ergodic_rates` (via telescoping the Lyapunov function `admmLyapunov`) and He–Yuan monotone decrease (`admm_residual_monotone`, yielding `O(1/√N)` non-ergodic decay `admm_last_iterate_residual_rate`).
   - Full iterate convergence `admm_tendsto_finite_dimensional` establishes `FejerMonotone` convergence of `w n = (√(ρ/2) B (z n), (2ρ)⁻¹/² y n)` on `WithLp 2 (Y × Y)`, extracts bounded subsequences via coercivity of injective `A, B` on finite-dimensional spaces, passes to the saddle-point limit using continuity of `f, g` on closed `s, t`, and recovers norm convergence of `(x n, z n, y n)`.

## Regression Tests

- `OptimizationDynamicsTest.LinearProgramming`
- `OptimizationDynamicsTest.ConicDuality` (conic, SOCP, and SDP)
- `OptimizationDynamicsTest.ADMM` (Method of Multipliers and full 2-block ADMM)

## Primary References

- Farkas (1902), Gale–Kuhn–Tucker (1951), Dantzig (1963) for Farkas' lemma and LP strong duality.
- Rockafellar (1970, *Convex Analysis*) and Boyd & Vandenberghe (2004, *Convex Optimization*) for conic Slater duality and self-dual cones.
- Vandenberghe & Boyd (1996) for semidefinite programming duality and complementary slackness.
- Lobo, Vandenberghe, Boyd, & Lebret (1998) for second-order cone programming.
- Rockafellar (1976) for augmented Lagrangians and Method of Multipliers.
- Eckstein & Bertsekas (1992), Boyd et al. (2011), and He & Yuan (2012) for ADMM ergodic `O(1/N)` rates, non-ergodic `O(1/√N)` residual decay, objective convergence, and full iterate convergence.
