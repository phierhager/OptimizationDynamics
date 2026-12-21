/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.ProximalAndNonconvexAS
import OptimizationDynamics.Convergence.StochasticOptimization.BiasedMarkovAndLower
import OptimizationDynamics.Convergence.StochasticOptimization.SubexpAndPLHighProbSGD

/-!
# Regression tests for `8.01`, `8.02`, and `8.09`

Concrete instantiations and `#print axioms` audits for all 17 `@[main_result]` declarations
across `ProximalAndNonconvexAS`, `BiasedMarkovAndLower`, and `SubexpAndPLHighProbSGD`.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped InnerProductSpace ENNReal NNReal

section Tests801

open OptimizationDynamics.StochasticOptimization
open OptimizationDynamics

/-- Concrete `8.01` convex composite proximal SGD test on `ℝ`:
`f(x) = x^2 / 2`, `g = 0`, `s = univ`, `P k = id`, `x₀ = 1`, `x* = 0`, `ξ = 0`. -/
theorem ex_proximal_sgd_convex_ergodic_real :
    let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    let g : ℝ → ℝ := fun _ ↦ 0
    let P : ℕ → ℝ → ℝ := fun _ y ↦ y
    let x := proxSGDIter P id (fun _ ↦ (1 : ℝ) / 2) (fun _ _ ↦ (0 : ℝ)) 1
    let xBar := fun ω : Unit ↦ (range 2).centerMass (fun _ ↦ (1 : ℝ) / 2) (fun k ↦ x (k + 1) ω)
    ∫ ω : Unit, (f + g) (xBar ω) - (f + g) 0 ∂(Measure.dirac ()) ≤
      (‖(1 : ℝ) - 0‖ ^ 2 + 2 * ∑ _k ∈ range 2, ((1 : ℝ) / 2) ^ 2 * 0) /
        (2 * ∑ _k ∈ range 2, ((1 : ℝ) / 2)) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  refine proximal_sgd_convex_ergodic_le (μ := Measure.dirac ()) (ℱ := ℱ)
    (f := fun z : ℝ ↦ z ^ 2 / 2) (g := fun _ ↦ 0) (F := id) (s := univ)
    (P := fun _ y ↦ y) (L := 1) (η := fun _ ↦ 1 / 2) (σSq := fun _ ↦ 0)
    (ξ := fun _ _ ↦ 0) (x₀ := 1) (xStar := 0) (T := 2)
    convex_univ (convexOn_const 0 convex_univ)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have h : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
    (fun z ↦ by
      convert ((hasDerivAt_pow 2 z).div_const 2).hasFDerivAt using 1
      apply ContinuousLinearMap.ext; intro v
      change v * z = v * (2 * z ^ 1 / 2); ring)
    LipschitzWith.id
    (fun _ y ↦ ⟨mem_univ y, fun z _ ↦ by
      simp only [one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, inv_one,
        sub_self, norm_zero, zero_pow, mul_zero, add_zero, Real.norm_eq_abs, sq_abs, one_mul,
        zero_add]
      positivity⟩)
    (mem_univ 1) (mem_univ 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const 0)
    (fun _ ↦ by
      rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun _ ↦ by simp [EventuallyLE.rfl])
    (fun _ ↦ integrable_dirac (by simp)) (integrable_dirac (by simp)) (by omega)

end Tests801

section Tests802

open OptimizationDynamics.StochasticOptimization
open OptimizationDynamics

/-- Concrete `8.02` sharp bias–variance lower bound test on `ℝ`:
`μs = 1`, `ηc = 1/2`, `ζ = 1`, `σ = 0`, `T = 2`. -/
theorem ex_biased_sgd_sharp_lower_bound_real :
    let F : ℝ → ℝ := fun x ↦ (1 : ℝ) • x
    let x := robbinsMonro F (fun _ ↦ (1 : ℝ) / 2)
      (fun _ _ ↦ (1 : ℝ) • (1 : ℝ) + (0 : ℝ)) (fun _ ↦ (0 : ℝ))
    (1 - (1 - ((1 : ℝ) / 2) * 1) ^ 2) ^ 2 * ((1 : ℝ) / 1) ^ 2 +
      (((1 : ℝ) / 2) * 0 ^ 2 / (2 * 1 - ((1 : ℝ) / 2) * 1 ^ 2)) *
        (1 - (1 - ((1 : ℝ) / 2) * 1) ^ (2 * 2)) ≤
      ∫ ω : Unit, ‖x 2 ω‖ ^ 2 ∂(Measure.dirac ()) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  exact biased_sgd_sharp_bias_variance_lower_bound (μ := Measure.dirac ()) (ℱ := ℱ)
    (μs := 1) (ηc := 1 / 2) (ζ := 1) (σ := 0) (u := (1 : ℝ)) (ξ := fun _ _ ↦ (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const (0 : ℝ))
    (fun _ ↦ by
      rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun _ ↦ by simp) 2

/-- Concrete `8.02` exact stationary nonconvex/PL bias-floor test on `ℝ`. -/
theorem ex_biased_sgd_nonconvex_bias_floor_real :
    let f : ℝ → ℝ := fun x ↦ ((1 : ℝ) / 2) * ‖x‖ ^ 2
    let F : ℝ → ℝ := fun x ↦ (1 : ℝ) • x
    let x₀ : ℝ := -((1 : ℝ) / 1) • (1 : ℝ)
    let x := robbinsMonro F (fun _ ↦ (1 : ℝ) / 3) (fun _ _ ↦ (1 : ℝ) • (1 : ℝ)) (fun _ ↦ x₀)
    ‖F (x 5 ())‖ = 1 ∧ f (x 5 ()) - f 0 = 1 ^ 2 / (2 * 1) ∧ ‖x 5 ()‖ = 1 / 1 :=
  biased_sgd_nonconvex_bias_floor_lower_bound (Ω := Unit) (μs := 1) (ζ := 1) (u := (1 : ℝ))
    (fun _ ↦ 1 / 3) (by norm_num) (by norm_num) (by norm_num) 5 ()

end Tests802

section AxiomAudit

open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_nonconvex_almost_sure_grad_tendsto_zero
open OptimizationDynamics.StochasticOptimization in
#print axioms proximal_sgd_convex_ergodic_le
open OptimizationDynamics.StochasticOptimization in
#print axioms proximal_sgd_convex_inv_sqrt_le
open OptimizationDynamics.StochasticOptimization in
#print axioms proximal_sgd_strongly_convex_mean_square_le
open OptimizationDynamics.StochasticOptimization in
#print axioms proximal_sgd_nonconvex_moreau_stationarity_le
open OptimizationDynamics.StochasticOptimization in
#print axioms proximal_sgd_nonconvex_mapping_le
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_state_dependent_const_step_le
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_state_dependent_diminishing_floor_le
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_markovian_drift_minorization_le
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_general_poisson_const_step_le
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_sharp_bias_variance_lower_bound
open OptimizationDynamics.StochasticOptimization in
#print axioms biased_sgd_nonconvex_bias_floor_lower_bound
open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_convex_subexp_high_prob_le
open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_nonconvex_subexp_high_prob_le
open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_pl_last_iterate_const_step_high_prob_le
open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_strongly_convex_last_iterate_high_prob_le
open OptimizationDynamics.StochasticOptimization in
#print axioms sgd_nonconvex_heavy_tailed_clipped_high_prob_le

end AxiomAudit
