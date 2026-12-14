/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Complexity.Interpolation.Smooth
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# An exact one-step performance estimate for gradient descent

With step 1/L, the worst-case objective gap after one step on a convex function
with L-Lipschitz gradient is L R² / 6 for initial distance at most R. The upper
bound uses three smooth-convex interpolation inequalities and an explicit
sum-of-squares certificate. The finite interpolation theorem realizes the
one-dimensional data attaining equality.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {F : H → H} {L : NNReal}

/-- A checked certificate for the one-step case of the exact fixed-step gradient
bound in [taylor2017], Section 4.1. The hypotheses keep the smooth objective,
its gradient, and the actual gradient step explicit. -/
@[main_result, cite taylor2017 "Section 4.1, the gradient method with unit normalized step"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Sharp one-step objective gap L R² / 6")]
theorem gradientDescent_one_step_worst_case_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {p : H} (hp : F p = 0) (x : H) :
    f (gradientStep (L : ℝ)⁻¹ F x) - f p ≤ (L : ℝ) * ‖x - p‖ ^ 2 / 6 := by
  let y := gradientStep (L : ℝ)⁻¹ F x
  let a := F x
  let b := F y
  let r := x - p
  let c : ℝ := (L : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr hL
  have hLc : (L : ℝ) * c = 1 := mul_inv_cancel₀ hL.ne'
  have hpx := smoothConvex_interpolationInequality hf hF hLip hL x p
  have hpy := smoothConvex_interpolationInequality hf hF hLip hL y p
  have hyx := smoothConvex_interpolationInequality hf hF hLip hL y x
  have hy : y = x - c • a := rfl
  have hx : x - y = c • a := by rw [hy]; abel
  have hpr : p - x = -r := by dsimp [r]; abel
  have hpr' : p - y = -r + c • a := by rw [hy]; dsimp [r]; abel
  simp only [hp, zero_sub, norm_neg, hpr, inner_neg_right, sub_neg_eq_add] at hpx
  simp only [hp, zero_sub, norm_neg, hpr', inner_add_right, inner_neg_right,
    real_inner_smul_right] at hpy
  rw [hx, real_inner_smul_right] at hyx
  change c * ‖a‖ ^ 2 / 2 ≤ f p - f x + ⟪a, r⟫_ℝ at hpx
  change c * ‖b‖ ^ 2 / 2 ≤ f p - f y - (-⟪b, r⟫_ℝ + c * ⟪b, a⟫_ℝ) at hpy
  rw [real_inner_comm a b] at hpy
  change (c * ‖a - b‖ ^ 2) / 2 ≤ f x - f y - c * ⟪b, a⟫_ℝ at hyx
  rw [norm_sub_sq_real, real_inner_comm a b] at hyx
  have hcert := mul_nonneg (show 0 ≤ c / 6 by positivity)
    (sq_nonneg ‖(3 / 2 : ℝ) • (a + b) - (L : ℝ) • r‖)
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hL.le,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)),
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, norm_add_sq_real,
    inner_add_left] at hcert
  have hgap := mul_nonneg (show 0 ≤ c / 8 by positivity) (sq_nonneg ‖a - b‖)
  rw [norm_sub_sq_real] at hgap
  change f y - f p ≤ (L : ℝ) * ‖r‖ ^ 2 / 6
  nlinarith only [hpx, hpy, hyx, hcert, hgap, hLc,
    congrArg (fun z : ℝ ↦ z * ⟪a, r⟫_ℝ) hLc,
    congrArg (fun z : ℝ ↦ z * ⟪b, r⟫_ℝ) hLc,
    congrArg (fun z : ℝ ↦ z * (L : ℝ) * ‖r‖ ^ 2) hLc]

/-- Feasible interpolation data attaining the sharp one-step bound of
[taylor2017], Section 4.1, already in dimension one. -/
@[main_result, cite taylor2017 "Section 4.1, piecewise linear-quadratic worst-case instance"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Sharp one-step objective gap L R² / 6")]
theorem gradientDescent_one_step_exact_worst_case {R : ℝ} (hR : 0 ≤ R) (hL : 0 < (L : ℝ)) :
    ∃ (f g : ℝ → ℝ), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      f (gradientStep (L : ℝ)⁻¹ g R) - f 0 = (L : ℝ) * R ^ 2 / 6 := by
  let pts : Fin 3 → ℝ := ![0, R, 2 * R / 3]
  let grads : Fin 3 → ℝ := ![0, (L : ℝ) * R / 3, (L : ℝ) * R / 3]
  let values : Fin 3 → ℝ := ![0, 5 * (L : ℝ) * R ^ 2 / 18, (L : ℝ) * R ^ 2 / 6]
  have hdata : ∀ i j, values j ≥ values i + ⟪grads i, pts j - pts i⟫_ℝ +
      (L : ℝ)⁻¹ * ‖grads j - grads i‖ ^ 2 / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pts, grads, values, Real.norm_eq_abs, abs_of_nonneg hR] <;>
      field_simp [hL.ne'] <;> nlinarith only [sq_nonneg ((L : ℝ) * R)]
  obtain ⟨f, g, hf, hg, hLip, hi⟩ :=
    (smoothConvex_interpolation_iff hL pts grads values).mpr hdata
  have hmin : f 0 = 0 ∧ g 0 = 0 := hi 0
  have hgrad : g R = (L : ℝ) * R / 3 := (hi 1).2
  have hout : f (2 * R / 3) = (L : ℝ) * R ^ 2 / 6 := (hi 2).1
  have hstep : gradientStep (L : ℝ)⁻¹ g R = 2 * R / 3 := by
    rw [gradientStep, hgrad, smul_eq_mul]
    field_simp [hL.ne']
    ring
  exact ⟨f, g, hf, hg, hLip, hmin.2, by rw [hstep, hout, hmin.1, sub_zero]⟩

@[deprecated (since := "2026-12-13")]
alias exists_gradientStep_sub_objective_eq_one_sixth :=
  gradientDescent_one_step_exact_worst_case

@[deprecated (since := "2026-12-13")]
alias gradientStep_sub_objective_le_one_sixth :=
  OptimizationDynamics.gradientDescent_one_step_worst_case_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias gradientDescent_oneStep_exactWorstCase :=
  OptimizationDynamics.gradientDescent_one_step_exact_worst_case

@[deprecated (since := "2026-12-13")]
alias gradientDescent_oneStep_worstCase_objectiveGap_le :=
  OptimizationDynamics.gradientDescent_one_step_worst_case_objective_gap_le

end OptimizationDynamics
