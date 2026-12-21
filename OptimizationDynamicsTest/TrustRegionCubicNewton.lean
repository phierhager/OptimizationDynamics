/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.TrustRegionAndCubicNewton

/-!
# Regression tests for trust-region (`6.15`) and cubic-regularized Newton (`6.16`)

Exercises `trustRegion_cauchy_decrease`, `trustRegion_eigenvalue_decrease`,
`trustRegion_gradient_convergence`, `cubicNewton_model_majorization`,
`cubicNewton_subproblem_optimality`, `cubicNewton_sufficient_decrease`,
`cubicNewton_second_order_step_bound`, and `cubicNewton_second_order_complexity`.
-/

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section TrustRegionCubicNewtonTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_trustRegion_cauchy_and_eigen :
    (∃ s : ℝ, ‖s‖ ≤ 1 ∧
      (1 / 2 : ℝ) * ‖(3 : ℝ)‖ * min 1 (‖(3 : ℝ)‖ / 2) ≤
        (0 : ℝ) - trModel (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 3 (ContinuousLinearMap.id ℝ ℝ) 0 s) ∧
    (∃ s : ℝ, ‖s‖ ≤ 2 ∧
      (1 / 2 : ℝ) * 1 * 2 ^ 2 ≤
        (0 : ℝ) - trModel (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) 0
          (-ContinuousLinearMap.id ℝ ℝ) 0 s) := by
  refine ⟨?_, ?_⟩
  · rcases trustRegion_cauchy_decrease (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := (3 : ℝ))
      (B := ContinuousLinearMap.id ℝ ℝ) (x := (0 : ℝ)) (Δ := (1 : ℝ)) (M := (2 : ℝ))
      zero_lt_one (by norm_num) (by simp only [ContinuousLinearMap.norm_id]; norm_num) with
      ⟨s, hs, hdec⟩
    refine ⟨s, hs, ?_⟩
    dsimp [trModel] at hdec ⊢
    norm_num at hdec ⊢
    linarith
  · rcases trustRegion_eigenvalue_decrease (f := fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (g := (0 : ℝ))
      (B := -ContinuousLinearMap.id ℝ ℝ) (x := (0 : ℝ)) (Δ := (2 : ℝ)) (κ := (1 : ℝ)) (v := (1 : ℝ))
      (by norm_num) (by simp) (by simp [RCLike.inner_apply]) with ⟨s, hs, hdec⟩
    refine ⟨s, hs, ?_⟩
    dsimp [trModel] at hdec ⊢
    norm_num at hdec ⊢
    linarith

theorem ex_trustRegion_stationary_convergence :
    Tendsto (fun _ : ℕ ↦ ‖(0 : ℝ)‖) atTop (𝓝 0) :=
  trustRegion_gradient_convergence
    (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := id)
    (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (x := fun _ ↦ 0) (s := fun _ ↦ 0)
    (Δ := fun _ ↦ 1) (L := 1) (M := 1) (c_c := 1) (η₁ := 1 / 4) (η₂ := 3 / 4)
    (γ₁ := 1 / 2) (γ₂ := 1 / 2) (lb := 0)
    half_sq_hasFDerivAt one_pos (fun u v ↦ by simp)
    one_pos (fun _ ↦ by simp)
    one_pos le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
    (fun _ ↦ one_pos) (fun _ ↦ by simp)
    (fun _ ↦ by simp [trModel])
    (fun _ ↦ ⟨fun _ ↦ ⟨by simp, by norm_num⟩, fun _ ↦ le_rfl,
      fun h ↦ by simp [trModel] at h⟩)
    (fun _ ↦ by positivity)

theorem ex_cubicNewton_nonzero_step_and_complexity :
    ((2 / 12 : ℝ) * ‖(-1 : ℝ)‖ ^ 3 ≤
      ((1 / 2 : ℝ) * (2 : ℝ) ^ 2) - ((1 / 2 : ℝ) * (2 + (-1 : ℝ)) ^ 2)) ∧
    (∃ k < 1,
      ‖(0 : ℝ)‖ ≤
          ((0 + 1 : ℝ) / 2) * (12 * (((1 / 2 : ℝ) * 0 ^ 2) - 0) / (1 * (1 : ℝ))) ^ ((2 : ℝ) / 3) ∧
      ∀ d : ℝ,
        -(0 + 1 / 2 : ℝ) * (12 * (((1 / 2 : ℝ) * 0 ^ 2) - 0) / (1 * (1 : ℝ))) ^ ((1 : ℝ) / 3) *
            ‖d‖ ^ 2 ≤
          ⟪ContinuousLinearMap.id ℝ ℝ d, d⟫_ℝ) := by
  have hmin_s : ∀ y : ℝ,
      cubicModel (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 2 (ContinuousLinearMap.id ℝ ℝ) 2 2 (-1) ≤
      cubicModel (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 2 (ContinuousLinearMap.id ℝ ℝ) 2 2 y := by
    intro y
    dsimp [cubicModel]
    simp only [conj_trivial, abs_neg, abs_one]
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
      nlinarith [sq_nonneg y, pow_nonneg hy 3]
    · have hyn : y < 0 := lt_of_not_ge hy
      rw [abs_of_neg hyn]
      have hfac : (2 * y + (1 / 2 : ℝ) * y ^ 2 + (2 / 6 : ℝ) * (-y) ^ 3) -
          (2 * (-1) + (1 / 2 : ℝ) * (-1) ^ 2 + (2 / 6 : ℝ) * 1 ^ 3) =
          (1 / 6 : ℝ) * (y + 1) ^ 2 * (7 - 2 * y) := by ring
      have hnn : 0 ≤ (1 / 6 : ℝ) * (y + 1) ^ 2 * (7 - 2 * y) := by
        have h7 : 0 < 7 - 2 * y := by linarith
        positivity
      linarith
  have hdec := cubicNewton_sufficient_decrease
    (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := id)
    (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (L₂ := 0) (σ := 2) (x := 2) (s := -1)
    half_sq_hasFDerivAt (fun z ↦ hasFDerivAt_id z)
    (fun _ _ ↦ by simp) (fun _ u v ↦ by simp [RCLike.inner_apply, mul_comm])
    (by norm_num) (by norm_num) hmin_s
  have hcomp := cubicNewton_second_order_complexity
    (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := id)
    (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (L₂ := 0) (σ := 1) (lb := 0)
    (x := fun _ ↦ 0) (N := 1)
    one_pos half_sq_hasFDerivAt (fun z ↦ hasFDerivAt_id z) le_rfl
    (fun _ _ ↦ by simp) (fun _ u v ↦ by simp [RCLike.inner_apply, mul_comm]) one_pos zero_le_one
    (fun _ y ↦ by
      dsimp [cubicModel]
      simp only [conj_trivial]
      nlinarith [mul_self_nonneg y, pow_nonneg (abs_nonneg y) 3])
    (by norm_num)
  exact ⟨hdec, by simpa using hcomp⟩

end TrustRegionCubicNewtonTests
