# Conic Augmented Lagrangian, Rockafellar Method of Multipliers, and Two-Block ADMM (`5.12`–`5.14`)

This document summarizes the Hilbert-space formalizations upgrading entries `5.12`, `5.13`, and
`5.14` to full generality without strong convexity, unique primal minimizers, finite dimension, or
injectivity of the coupling maps.

## Modules and Main Theorems

### 1. Conic / Inequality-Constrained Augmented Lagrangian & Inexact ALM (`5.12`, `5.13`)
- **Modules**:
  - [ConicGeometry.lean](../../OptimizationDynamics/Convergence/AugmentedLagrangian/ConicGeometry.lean)
  - [Conic.lean](../../OptimizationDynamics/Convergence/AugmentedLagrangian/Conic.lean)
- **Problem class**: $\min \{ f(x) \mid x \in s,\; g(x) \in K \}$ on arbitrary real Hilbert spaces
  `X, Y`, with convex `f` on convex `s`, nonempty closed convex cone `K ⊆ Y`, and `(-K)`-convex
  `g : X → Y` (`IsConeConvex K g s`). Unifies equality constraints (`K = {0}`), inequality
  constraints (`K = Iic 0`), and general conic constraints.
- **Core geometry & exact penalty**:
  - `moreau_cone_decomposition`, `infDist_cone_eq_norm_polar_proj`, `polarCone_polar_cone_eq`,
    `hasFDerivAt_half_norm_polar_proj_sq`, `convexOn_half_norm_polar_proj_sq`.
  - `conicAugmentedLagrangian_singleton_zero`: exact equality specialization to
    `augmentedLagrangian`.
  - `isSaddlePointOn_conic_lagrangian_iff`, `isSaddlePointOn_conic_augmented_lagrangian_iff`.
  - `conicExactPenalty_min_of_ge` ($c \ge \|\mu^*\|$) and
    `conicExactPenalty_min_iff_of_gt` ($c > \|\mu^*\|$) for $x \mapsto f(x) + c\,\mathrm{dist}(g(x), K)$.
- **Variable-penalty inexact conic Method of Multipliers**:
  - `IsConicALMStep`, `IsInexactConicALMStep`, `conicALM_subproblem_first_order`,
    `IsConicALMStep.to_inexact`.
  - `conicALM_one_step_saddle_bound`, `conicALM_dual_quasi_fejer`,
    `conicALM_residuals_summable`, `conicALM_objective_tendsto`.
  - `conicALM_dual_weak_convergence`: weak dual convergence in arbitrary real Hilbert spaces under
    $0 < \rho_{\min} \le \rho_n$ and $\sum \rho_n \delta_n < \infty$.
  - `conicALM_dual_tendsto_finite_dimensional`: strong dual convergence in finite-dimensional `Y`.
  - `conicALM_ergodic_rates`: $O(1 / \sum_{n=0}^{N-1} \rho_n)$ ergodic feasibility, saddle-gap, and
    two-sided objective bounds (specializing to $O(1/N)$ for constant penalty).
  - `conicALM_primal_weak_cluster_optimal`: weak subsequential primal optimality and saddle
    transfer without uniqueness or strong convexity.
  - `conicALM_value_inexact_ergodic_rates`: direct quasi-Fejér and ergodic bounds for pure
    function-value $\delta_n$-approximate minimizers without a subgradient hypothesis.

### 2. Rockafellar's Dual Proximal Point Analysis (`5.12`, `5.13`)
- **Module**: [Rockafellar.lean](../../OptimizationDynamics/Convergence/AugmentedLagrangian/Rockafellar.lean)
- **Main results**:
  - `dualNegSubdifferential_mem_zeros_iff`, `dualNegSubdifferential_mem_zeros_of_saddle`.
  - `rockafellar_dual_prox_of_exact_step`: exact dual step
    $\bar\mu = P_{K^\circ}(\mu + \rho g(\bar x))$ is the $\rho$-resolvent of $\partial(-d)$ at $\mu$.
  - `rockafellar_dual_prox_error_le`: Criterion (A) error bound
    $\|\mu' - \bar\mu\| \le \sqrt{2\rho\delta}$.
  - `rockafellar_alm_weak_convergence`: weak dual convergence and vanishing
    proximal/feasibility residuals under summable tolerances $\sum \varepsilon_n < \infty$ and
    $0 < \rho_{\min} \le \rho_n$.
  - `rockafellar_alm_linear_rate`: explicit linear contraction and
    error-convolution bound under dual strong monotonicity.
  - `rockafellar_alm_superlinear_rate`: Q-superlinear dual convergence when
    $\rho_n \to \infty$ and $\varepsilon_n / \|\mu_n - \mu^*\| \to 0$.

### 3. Full Two-Block ADMM Weak Convergence & Douglas–Rachford Equivalence (`5.14`)
- **Modules**:
  - [WeakConvergence.lean](../../OptimizationDynamics/Convergence/ADMM/WeakConvergence.lean)
  - [DouglasRachfordEquivalence.lean](../../OptimizationDynamics/Convergence/ADMM/DouglasRachfordEquivalence.lean)
- **Main results**:
  - `convexOn_lsc_weak_seq_le`: weak sequential lower semicontinuity from Mazur's theorem.
  - `infimalPostcomp`, `convexOn_infimal_postcomp`, `subdifferentialOn_infimal_postcomp`,
    `admm_image_reduction`: exact reduction of `A x + B z = c` to the `(id, id)` image problem on
    `Y × Y × Y`.
  - `admm_weak_convergence_of_bounded` & `admm_weak_convergence_of_coercive_maps`: weak convergence
    of `(A (x n), B (z n), y n)` to a saddle point in arbitrary real Hilbert spaces without strong
    convexity, injectivity, or finite dimension.
  - `admm_image_weak_convergence` & `admm_image_tendsto_finite_dimensional`: weak (arbitrary Hilbert
    space `Y`) and strong (finite-dimensional `Y`) convergence of `(A (x n), B (z n), y n)` without
    boundedness of `(x n, z n)`, injectivity of `A, B`, or strong convexity.
  - `admm_image_ergodic_rates`: explicit $O(1/N)$ ergodic feasibility and objective error bounds
    for the image averages `(A xBar, B zBar)`.
  - `isADMMStep_iff_is_admm_update`, `admm_step_eq_douglas_rachford_step`,
    `admm_shadow_eq_douglas_rachford_iterate`, `admm_shadow_weak_convergence`: exact
    Eckstein–Bertsekas equivalence between `IsADMMStep` and dual Douglas–Rachford splitting.
  - `IsRelaxedADMMStep`, `relaxedADMM_shadow_eq_mann_step`, `relaxedADMM_shadow_weak_convergence`:
    generalized (over-relaxed) ADMM as Krasnosel'skiĭ–Mann iteration of the reflected dual
    Douglas–Rachford operator, converging weakly for all relaxation factors $\alpha \in (0, 2)$.

## Regression Tests

- [ALMConicChecked.lean](../../OptimizationDynamicsTest/Convex/ALMConicChecked.lean)
