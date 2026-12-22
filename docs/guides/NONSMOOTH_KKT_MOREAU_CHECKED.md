# Nonsmooth KKT Theory, Constraint Qualifications, and Extended-Real Moreau Stationarity

This guide documents the Lean 4 formalizations upgrading research program items `6.03`, `6.04`,
`6.11`, and `6.12` to `Checked` status at full Banach- and Hilbert-space generality.

## Module Overview

| Item | Module | Core Results |
| :--- | :--- | :--- |
| `6.03`, `6.04` | [`OptimizationDynamics.VI.KKT.ConstraintQualifications`](../../OptimizationDynamics/VI/KKT/ConstraintQualifications.lean) | Equality + inequality KKT theory, `dual_farkas_eq_ineq`, full hierarchy `LICQ ⇒ MFCQ ⇒ Abadie ⇒ Guignard` and `CRCQ ⇒ Abadie` (Janin 1984), multiplier existence/uniqueness, and Gauvin compactness on arbitrary real normed spaces |
| `6.03` | [`OptimizationDynamics.VI.KKT.ClarkeEqIneq`](../../OptimizationDynamics/VI/KKT/ClarkeEqIneq.lean) | Clarke equality-and-inequality KKT (`exists_clarke_eq_ineq_kkt_of_isLocalMinOn`) via finite-dimensional contraction on the equality tangent cone, and Zowe–Kurcyusz / Robinson regularity (`zowe_kurcyusz_tangent_linearization`, `isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ`) on real Banach spaces |
| `6.12` | [`OptimizationDynamics.Nonconvex.ERealMoreau`](../../OptimizationDynamics/Nonconvex/ERealMoreau.lean) | Extended-real `EReal`-valued `ρ`-weakly convex proper lsc functions on arbitrary complete real Hilbert spaces: affine minorants, norm-Cauchy proximal attainment & uniqueness, Lipschitz proximal map, `C¹` Moreau envelope with exact gradient Lipschitz constant `max λ⁻¹ (ρ / (1 - λρ))`, and weak-subdifferential near-stationarity |
| `6.11` | [`OptimizationDynamics.Nonconvex.DavisDrusvyatskiyStochastic`](../../OptimizationDynamics/Nonconvex/DavisDrusvyatskiyStochastic.lean) | Composite `Φ = f + r` weak convexity, deterministic proximal subgradient descent, Davis–Drusvyatskiy stochastic projected subgradient expected Moreau descent, `O(T^{-1/2})` squared / `O(T^{-1/4})` expected gradient norm rates, explicit `O(ε^{-4})` complexity, and diminishing-step harmonic bounds |

## Qualification Hierarchy (`6.03`, `6.04`)

All smooth constraint qualification implications are proved on **arbitrary real normed spaces `E`**
(requiring neither completeness nor finite dimensionality of `E`), because the equality and
active-inequality index sets `J`, `I` are finite and the implicit-curve map
`Θ(t, u) = (t, Φ(x + t • d + R u) - Φ(x))` lives in the finite-dimensional product `ℝ × (K → ℝ)`.

- **`IsLICQ.isMFCQ`**: `LICQ ⇒ MFCQ`.
- **`isMFCQ_iff_positive_linear_independence`**: Mangasarian–Fromovitz dual equivalence.
- **`isMFCQ_implies_isAbadieCQ`**: `MFCQ ⇒ Abadie` (strictly differentiable equalities,
  Fréchet differentiable inequalities).
- **`isCRCQ_implies_isAbadieCQ`**: `CRCQ ⇒ Abadie` (Janin 1984 constant-rank curve construction
  for `C¹` constraints).
- **`IsAbadieCQ.isGuignardCQ`**: `Abadie ⇒ Guignard`.
- **KKT existence, uniqueness, and compactness**:
  - `exists_isEqIneqKKT_of_guignardCQ`, `exists_isEqIneqKKT_of_abadieCQ`,
    `exists_isEqIneqKKT_of_mfcq`, `exists_isEqIneqKKT_of_licq`, `exists_isEqIneqKKT_of_crcq`.
  - `unique_isEqIneqKKT_of_licq`.
  - `isCompact_multiplierSet_of_mfcq` (Gauvin 1977).
- **Nonsmooth Clarke & abstract Banach-space regularity**:
  - `ker_subset_distClarkeTangentCone_eqSet` and `dualClarkeNormalCone_eqSet_subset_span`
    prove `⋂ j, ker (h' j) ⊆ T_C({h = 0}, x)` and `N_C({h = 0}, x) ⊆ span {h' j}` via a uniform
    finite-dimensional Banach contraction without assuming completeness of `E`.
  - `exists_clarke_eq_ineq_kkt_of_isLocalMinOn` combines that normal-cone inclusion with
    `VariationalAnalysis.exists_clarke_kkt_finset_of_isLocalMinOn`.
  - `zowe_kurcyusz_tangent_linearization` and `zowe_kurcyusz_first_order_necessary` apply
    `ConvexAnalysis.robinson_generalized_equation_stability` to abstract closed convex cone
    constraints `x ∈ s, g(x) ∈ K` on real Banach spaces `E`, `Y`.
  - `isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ` proves exact equivalence between Zowe–Kurcyusz
    regularity for `s = univ, K = {0}^J × (-ℝ_+^I)` and `IsMFCQ`.

## Extended-Real Moreau Envelopes & Davis–Drusvyatskiy Complexity (`6.11`, `6.12`)

Everything in `ERealMoreau` and `DavisDrusvyatskiyStochastic` holds on **arbitrary complete real
Hilbert spaces `H`** (no finite-dimensional assumption) and for **extended-real `EReal`-valued
proper lower semicontinuous functions**:

- `exists_affine_minorant_of_proper_lsc_convex`: Hahn–Banach separation on the closed convex
  epigraph plus Riesz representation.
- `existsUnique_prox_proper_lsc_convex` and `existsUnique_prox_proper_lsc_weaklyConvex`:
  norm-Cauchy parallelogram-law proof avoiding weak compactness.
- `lipschitz_erealProx_weaklyConvex`: `(1 - lam * ρ)⁻¹`-Lipschitz continuity.
- `hasGradientAt_erealMoreauEnv_weaklyConvex`: `∇M_{λf}(x) = λ⁻¹(x - prox_{λf}(x))`.
- `lipschitz_gradient_erealMoreauEnv_weaklyConvex`: exact Lipschitz constant
  `max lam⁻¹ (ρ / (1 - lam * ρ))`.
- `contDiff_erealMoreauEnv_weaklyConvex`: `ContDiff ℝ 1 (erealMoreauEnv lam f)`.
- `erealProx_near_stationary`: `∇M_{λf}(x) ∈ erealWeakSubdiff ρ f (prox_{λf}(x))` and
  `‖prox_{λf}(x) - x‖ = lam * ‖∇M_{λf}(x)‖`.
- `proxSubgrad_erealMoreau_one_step`: one-step Moreau descent for extended-real composite
  `Φ = f + r`.
- `stochProjSubgrad_erealMoreau_one_step_expected`: expected one-step Moreau descent for
  projected stochastic subgradient descent onto any nonempty closed convex set `C ⊆ H`.
- `davis_drusvyatskiy_const_step_rate` & `davis_drusvyatskiy_eps_complexity`:
  `O(T^{-1/2})` squared / `O(T^{-1/4})` expected Moreau gradient norm rate and explicit
  `O(ε^{-4})` sample/iteration complexity.
- `diminishing_step_sum_bounds`: harmonic upper bound `∑_{k<T} 1/(k+1) ≤ 1 + log T` and
  `√T ≤ ∑_{k<T} 1/√(k+1)`.

## Verification Tests

- [`OptimizationDynamicsTest/VI/ConstraintQualifications.lean`](../../OptimizationDynamicsTest/VI/ConstraintQualifications.lean):
  tests strictness (`MFCQ ∧ ¬LICQ`, `CRCQ ∧ ¬MFCQ`), KKT failure without CQ (`h(x) = x² = 0`),
  `LICQ`/`MFCQ` on `ℝ²`, and `isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ`.
- [`OptimizationDynamicsTest/Convex/ERealMoreauAndStochastic.lean`](../../OptimizationDynamicsTest/Convex/ERealMoreauAndStochastic.lean):
  tests nonconvex `1`-weakly convex `|x| - x²/2`, composite `(|x| - x²/2) + δ_[0, ∞)`, both
  regimes of `max(λ⁻¹, ρ/(1 - λρ))`, `davis_drusvyatskiy_eps_complexity`, and harmonic bounds.
