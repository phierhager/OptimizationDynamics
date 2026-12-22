# Wasserstein Gradient Flows, Barycenters, and Multidimensional Brenier Theory (`23.05`, `23.10`, `23.14`–`23.16`)

This guide documents the Lean 4 formalizations advancing Section 23 entries **`23.05`**, **`23.10`**, **`23.14`**, **`23.15`**, and **`23.16`** directly to **`Checked`** at full finite-dimensional, proper-metric, and Hilbert-space generality.

---

## 1. Multidimensional Brenier–McCann & Matrix Gaussian Transport (`23.05`, `23.10`)

**Module**: `OptimizationDynamics/Transport/MultidimBrenier.lean`

- **`OptimizationDynamics.brenier_mccann_existence`** (`[brenier1991]`, `exact`):
  For any `d : ℕ` and second-moment probability measures `μ, ν ∈ secondMomentProbabilities 0` on `EuclideanSpace ℝ (Fin d)` with `μ ≪ volume`:
  - constructs a convex potential `φ : EuclideanSpace ℝ (Fin d) → ℝ` (`ConvexOn ℝ univ φ`) that is differentiable everywhere (`Differentiable ℝ φ`, `HasGradientAt φ (gradient φ x) x`) via Rockafellar cyclical-monotonicity integration and Rademacher's theorem;
  - proves `(gradient φ)_# μ = ν`, optimality of `(id, gradient φ)_# μ` for `wassersteinTwoCost μ ν`, and **uniqueness** of the optimal coupling (`∃! π`);
  - proves **almost-everywhere uniqueness** of `gradient φ` as an optimal transport map: any measurable `T` with `μ.map T = ν` and optimal transport cost satisfies `T =ᵐ[μ] gradient φ`.

- **`OptimizationDynamics.wasserstein_barycenter_unique_of_abs_continuous`** (`[agueh2011]`, `exact`):
  Combines `brenier_mccann_existence` with `wasserstein_barycenter_unique_of_unique_map` to prove uniqueness of finite-weight Wasserstein barycenters in `EuclideanSpace ℝ (Fin d)` whenever at least one positively weighted marginal (`0 < w i₀`) satisfies `μ i₀ ≪ volume`.

- **`OptimizationDynamics.gaussian_matrix_brenier_transport`** (`[dowson1982]`, `generalizes`):
  For any `d : ℕ`, means `m₁, m₂ : EuclideanSpace ℝ (Fin d)`, and positive-definite covariance matrices `Sigma₁, Sigma₂ : Matrix (Fin d) (Fin d) ℝ`:
  - defines `S₁ := CFC.sqrt Sigma₁`, `R := CFC.sqrt (S₁ * Sigma₂ * S₁)`, and `A := S₁⁻¹ * R * S₁⁻¹`;
  - proves `A.PosDef` and the matrix Riccati identity `A * Sigma₁ * A = Sigma₂`;
  - exhibits the explicit convex quadratic potential `φ(x) = ⟪m₂, x⟫ + (1/2) ⟪A(x - m₁), x - m₁⟫` whose gradient `T(x) = m₂ + A(x - m₁)` pushes `multivariateGaussian m₁ Sigma₁` forward to `multivariateGaussian m₂ Sigma₂` and induces the unique `W₂`-optimal coupling;
  - proves the exact **Bures–Wasserstein trace formula**:
    `(wassersteinTwoCost μ₁ μ₂).toReal = ‖m₁ - m₂‖² + (Sigma₁ + Sigma₂ - 2 • R).trace`.

---

## 2. General Wasserstein Barycenters (`23.10`)

**Module**: `OptimizationDynamics/Dynamics/OptimalTransport/GeneralBarycenters.lean`

- **`OptimizationDynamics.exists_wasserstein_metric_barycenter_of_proper`** & **`OptimizationDynamics.exists_wasserstein_barycenter_of_proper`** (folklore):
  Existence of `W₂`-barycenters on arbitrary proper complete separable metric spaces (`ProperSpace X`, `CompleteSpace X`, `SecondCountableTopology X`), proved both in `WassersteinTwoProbability o` and on `Measure X` via Prokhorov/weak-narrow compactness and lower semicontinuity of `wassersteinTwoCost`.

- **`OptimizationDynamics.agueh_carlier_multimarginal_equivalence`** (`[agueh2011]`, `generalizes`):
  Proves exact equivalence between the Wasserstein barycenter problem and the Agueh–Carlier multimarginal optimal transport problem on general Hilbert spaces `H`, constructing an optimal coupling `γStar : ProbabilityMeasure (I → H)` whose barycentric pushforward `νStar := γStar.map (hilbertBarycentricMap w)` minimizes `wassersteinBarycenterObjective w μ` with exact objective equality.

- **`OptimizationDynamics.exists_wasserstein_barycenter_hilbert`** (`[agueh2011]`, `generalizes`):
  Unconditional existence of `W₂`-barycenters on arbitrary separable complete Hilbert spaces `H` (including non-proper / infinite-dimensional Hilbert spaces) by reducing to `agueh_carlier_multimarginal_equivalence` when `0 < ∑ i, w i` and handling the zero-weight degenerate case directly.

- **`OptimizationDynamics.wasserstein_barycenter_unique_of_unique_map`** (`[agueh2011]`, `generalizes`):
  Uniqueness of Wasserstein barycenters in any complete separable metric space `X` whenever some positively weighted marginal `μ i₀` admits only deterministic optimal plans against second-moment measures.

---

## 3. Wasserstein Gradient Flows (`23.14`–`23.16`)

**Module**: `OptimizationDynamics/Dynamics/OptimalTransport/WassersteinGradientFlow.lean`

- **`OptimizationDynamics.extended_metric_evi_contraction_and_uniqueness`** (`[ambrosio2008]`, `adapted`):
  Exponential `exp (-2 * κ * (b - a))` `dist²` contraction and initial-value uniqueness for extended-value metric Evolution Variational Inequalities (`IsExtendedMetricEVI φ κ u`).

- **`OptimizationDynamics.potential_mccann_geodesic_convex_of_lambda_convex`** & **`OptimizationDynamics.potential_strong_geodesic_convex_of_lambda_convex`** (`[ambrosio2008]`, `adapted`):
  Proves McCann displacement convexity (for any `κ : ℝ`, including `κ < 0`) along `W₂`-optimal couplings, and `StrongGeodesicConvexOn univ κ` in `wassersteinTwoAnchoredGeodesicSpace o` (for `κ : ℝ` with `0 ≤ κ`), for `λ`-convex potentials `V` with at most quadratic growth.

- **`OptimizationDynamics.exists_wasserstein_potential_gradient_flow`** (`[ambrosio2008]`, `adapted`):
  Constructs explicit JKO step maps `step τ` for `λ`-convex potential energies `φ(μ) = ∫ V dμ` (`κ ≥ 0`), proves `U := minimizingMovementLimit step μ₀` starts at `μ₀`, satisfies `IsMetricEVI φ univ κ U`, is non-increasing along `U`, and satisfies explicit `O(√τ)` JKO discrete-to-continuous error bounds.
  *(Implementation note: `minimizingMovementLimit` in `OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean` is `public` without `@[expose]`, so `IsMetricEVI` and the `O(√τ)` mesh estimates are established directly via the public convergence and mesh-comparison theorems exported by `Limit.lean`.)*

- **`OptimizationDynamics.interaction_strong_geodesic_convex`** & **`OptimizationDynamics.exists_wasserstein_interaction_gradient_flow`** (`[ambrosio2008]`, `adapted`):
  Proves `0`-strong geodesic convexity of the pairwise interaction energy `interactionEnergy W o μ = (1/2) ∬ W(x - y) dμ(x) dμ(y)` and constructs an `IsMetricEVI φ univ κ` gradient flow for the combined free energy `φ(μ) = ∫ V dμ + interactionEnergy W o μ`.

- **`OptimizationDynamics.wasserstein_lambda_convex_evi_contraction_and_equilibrium`** (`[ambrosio2008]`, `adapted`):
  Establishes EVI contraction, initial-value uniqueness, and exponential convergence `dist (U t) μStar ^ 2 ≤ Real.exp (-2 * κ * t) * dist (U 0) μStar ^ 2` to any global minimizer `μStar`.

---

## 4. Verification & Test Suite

**Test module**: `OptimizationDynamicsTest/Transport/WassersteinFlowsChecked.lean`

Exercises concrete non-vacuous instantiations:
1. 2D diagonal covariance Gaussian Brenier map + Bures–Wasserstein trace + Brenier–McCann potential + AC barycenter uniqueness (`test_multidim_brenier_and_barycenter_ac`).
2. 2D Wasserstein barycenter uniqueness unifying proper-space existence, Agueh–Carlier multimarginal coupling pushforward, and Hilbert-space existence (`test_general_barycenters_2d`).
3. Concrete `V(x) = x² / 2` potential and interaction gradient flows from `δ₁`, negative-curvature McCann convexity (`κ = -1`), and exponential convergence toward `δ₀` (`test_wasserstein_gradient_flows`, `test_extended_metric_evi_contraction`).
