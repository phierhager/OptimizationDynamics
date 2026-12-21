# Section 2 Checked Nonsmooth Calculus, Weak-Star Limiting Calculus, and Measurable Correspondences

This guide documents the Lean 4 formalizations upgrading the remaining Section 2 entries
(`2.12`, `2.13`, `2.14`, `2.19`) to full `Checked` coverage on `work/p0-sec2-var-checked`.

## 1. Clarke Generalized Jacobians & Inverse Function (`2.12`)

- **Modules**:
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/ClarkeJacobian.lean`
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/ClarkeInverse.lean`
- **Main results** (`OptimizationDynamics.VariationalAnalysis`):
  - `clarkeJacobian_scalarization_eq`: Scalarization of the Clarke generalized Jacobian
    `∂_C(η ∘ G)(x₀) = {η ∘ A | A ∈ J_C G(x₀)}` for finite-dimensional codomains.
  - `upperHemicontinuousAt_clarkeJacobian`: Local compactness and upper hemicontinuity of `J_C G`.
  - `clarkeSubdiff_comp_clarkeJacobian`: Nonsmooth vector-inner chain rule
    `∂_C(f ∘ G)(x₀) ⊆ conv {ζ ∘ A | ζ ∈ ∂_C f(G x₀), A ∈ J_C G(x₀)}`.
  - `clarke_inverse_function`: Local invertible Lipschitz inverse `H` of a locally Lipschitz map
    `G : E → E` whenever every matrix in `J_C G(x₀)` is bijective.

## 2. Borwein–Preiss Variational Principle & Fuzzy Fréchet Sum Rules (`2.13`)

- **Modules**:
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/BorweinPreiss.lean`
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/FuzzyFrechetSum.lean`
- **Main results** (`OptimizationDynamics.VariationalAnalysis`):
  - `borwein_preiss_smooth_variational`: Hilbert-space Borwein–Preiss smooth variational
    principle yielding a `C¹` perturbation `Δ` with `‖Δ'‖ ≤ 11ε/δ` attaining a global minimum of
    `φ + Δ` near `x₀`.
  - `frechetSubdiff_fuzzy_sum_hilbert`: Infinite-dimensional Hilbert fuzzy Fréchet subdifferential
    sum rule for a locally Lipschitz `f` plus an lsc `φ` via infimal-penalization reduction to
    `borwein_preiss_smooth_variational`.
  - `frechetSubdiff_fuzzy_sum_finiteDimensional`: Finite-dimensional fuzzy Fréchet subdifferential
    sum rule for two arbitrary lsc extended-real functions `φ₁ + φ₂` with epigraphical separation.

## 3. Weak-Star Limiting Calculus & Chain Rule (`2.14`)

- **Modules**:
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/WeakStarLimitingCalculus.lean`
  - `OptimizationDynamics/ForMathlib/Analysis/Calculus/WeakStarLimitingChainRule.lean`
- **Main results** (`OptimizationDynamics.VariationalAnalysis`):
  - `weakStarLimitingSubdiff_add_subset`: Exact sum rule `∂_w*(f + φ)(x₀) ⊆ ∂_w* f(x₀) + ∂_w* φ(x₀)`
    on separable Hilbert spaces when `f` is locally Lipschitz.
  - `limitingNormalCone_inter_subset`: Finite-dimensional limiting normal-cone intersection rule
    under the basic normal qualification condition.
  - `weakStarLimitingNormalCone_inter_subset_of_errorBound`: Weak-star limiting normal-cone
    intersection rule on separable Hilbert spaces under a local metric error bound.
  - `weakStarLimitingSubdiff_comp_subset`: Weak-star limiting chain rule
    `∂_w*(φ ∘ g)(x₀) ⊆ {η ∘ Dg | η ∈ ∂_w* φ(g x₀)}` when `g` is strictly differentiable at `x₀`
    with surjective derivative `Dg` (via Robinson–Ursescu metric regularity + fuzzy sum rule on the
    graph-penalized product Hilbert space).

## 4. Banach-Space Aumann Integration & Filippov Selection (`2.19`)

- **Module**:
  - `OptimizationDynamics/ForMathlib/MeasureTheory/Integral/BanachAumann.lean`
- **Main results** (`OptimizationDynamics.Correspondence`):
  - `aumannIntegral_support_eq_integral_iSup`: Support-function interchange
    `sSup (ξ '' aumannIntegral μ M) = ∫ ω, sSup (ξ '' M ω) ∂μ` for integrably bounded,
    Effros-measurable, closed nonempty-valued correspondences into a separable Banach space
    (via Castaing representation and dominated convergence, without compact fibers or finite `μ`).
  - `mem_closure_aumannIntegral_iff_support`: Hahn–Banach separation characterization of membership
    in `closure (aumannIntegral μ M)` for a.e. convex-valued correspondences.
  - `filippov_measurable_selection_of_compact`: Filippov implicit measurable selection theorem for
    compactly contained correspondences into a Polish Borel space.
  - `filippov_measurable_selection`: Filippov implicit measurable selection theorem on `σ`-compact
    Polish Borel spaces.

## 5. Regression Tests

- `OptimizationDynamicsTest/ClarkeJacobianTest.lean` (`2.12`)
- `OptimizationDynamicsTest/FuzzyLimitingBanachAumann.lean` (`2.13`, `2.14`, `2.19`)
