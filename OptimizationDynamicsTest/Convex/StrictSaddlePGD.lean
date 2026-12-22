/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.StrictSaddleAndPGD

/-!
# Regression tests for strict-saddle avoidance (`6.19`) and perturbed GD (`6.20`)

Exercises `gradientMap_local_diffeomorph`, `addHaar_preimage_eq_zero_of_local_diffeomorph`,
`strictSaddle_local_stable_measure_zero`, `strictSaddle_avoidance_ae`,
`pgd_large_gradient_descent`, `pgd_two_point_coupling_escape`, `pgd_ball_stuck_measure_le`,
and `pgd_second_order_complexity`.
-/

open Filter MeasureTheory Set Topology OptimizationDynamics
open scoped InnerProductSpace

section StrictSaddlePGDTests

private lemma half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (innerSL ℝ z) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_strictSaddle_avoidance_negQuad :
    (∃ G : ℝ ≃L[ℝ] ℝ,
      (G : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • (-ContinuousLinearMap.id ℝ ℝ) ∧
      HasStrictFDerivAt (fun z : ℝ ↦ z - (1 / 2 : ℝ) • (-z)) (G : ℝ →L[ℝ] ℝ) 0) ∧
    (volume {x : ℝ | Tendsto (fun n : ℕ ↦ (fun z : ℝ ↦ z - (1 / 2 : ℝ) • (-z))^[n] x)
      atTop (𝓝 0)} = 0) := by
  refine ⟨?_, ?_⟩
  · exact gradientMap_local_diffeomorph (E := ℝ)
      (g := fun z : ℝ ↦ -z) (B := -ContinuousLinearMap.id ℝ ℝ) (x := 0) (L := 1) (η := 1 / 2)
      (by norm_num) (by norm_num) (by simp)
      (hasStrictFDerivAt_id 0).neg
  · exact strictSaddle_avoidance_ae (E := ℝ) (μ := volume)
      (g := fun z : ℝ ↦ -z) (B := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ)
      (xStar := 0) (L := 1) (η := 1 / 2)
      (by norm_num) (by norm_num)
      (fun _ ↦ by simp)
      (fun x ↦ (hasStrictFDerivAt_id x).neg)
      (fun u v ↦ by simp [RCLike.inner_apply, mul_comm])
      ⟨1, one_ne_zero, by simp [RCLike.inner_apply]⟩

theorem ex_pgd_descent_and_stuck_measure :
    (∀ x : ℝ, (1 / 2 : ℝ) * (x - (1 / 2 : ℝ) • x) ^ 2 ≤
      (1 / 2 : ℝ) * x ^ 2 - ((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2) ∧
    volume (Set.Icc (0 : ℝ) (1 / 4)) ≤
      ENNReal.ofReal (√((Module.finrank ℝ ℝ : ℝ) + 1) * (1 / 4) / 1) *
        volume (Metric.closedBall (0 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · exact pgd_large_gradient_descent (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id)
      (L := 1) (η := 1 / 2) one_pos (by norm_num) (by norm_num)
      half_sq_hasFDerivAt (by simpa using LipschitzWith.id)
  · exact pgd_ball_stuck_measure_le (E := ℝ) (μ := volume)
      (xTilde := 0) (e₁ := 1) (r := 1) (δ₀ := 1 / 4) (K := Set.Icc (0 : ℝ) (1 / 4))
      one_pos (by norm_num) (by simp)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2])
      measurableSet_Icc
      (fun x hx y hy s hs ↦ by
        simp only [smul_eq_mul, mul_one] at hs
        rw [← hs, abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

theorem ex_pgd_two_point_coupling_escape :
    ∃ t ≤ 10, (1 / 8 : ℝ) < ‖(fun k : ℕ ↦ (1 / 10 : ℝ) * (2 : ℝ) ^ k) t - 0‖ ∨
      (1 / 8 : ℝ) < ‖(0 : ℝ) - 0‖ :=
  pgd_two_point_coupling_escape (E := ℝ)
    (g := fun z : ℝ ↦ -z) (B := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ)
    (xTilde := 0) (e₁ := 1)
    (u := fun k : ℕ ↦ (1 / 10 : ℝ) * (2 : ℝ) ^ k) (w := fun _ ↦ 0)
    (L := 1) (ρ := 0) (γ := 1) (δ := 1 / 10) (η := 1) (S := 1 / 8) (T := 10)
    le_rfl one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) (by simp)
    (fun k _ ↦ by ring) (fun _ _ ↦ by simp) (by simp)
    (fun z ↦ (hasFDerivAt_id z).neg)
    (fun _ ↦ by simp)
    (by simp)
    (fun u v ↦ by simp [RCLike.inner_apply, mul_comm])
    (by simp)
    (fun z ↦ by simp [RCLike.inner_apply]; ring_nf; exact le_rfl)
    (by norm_num)
    (by norm_num)

theorem ex_pgd_complexity_convexQuad :
    ∃ m < 1, id m ≤ 1 * max 1 1 ∧
      ‖id (0 : ℝ)‖ ≤ 1 ∧ ∀ z : ℝ, -√(1 * 1) * ‖z‖ ^ 2 ≤ ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ :=
  pgd_second_order_complexity (E := ℝ)
    (f := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (g := id)
    (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (x := fun _ ↦ 0) (k := id)
    (L := 1) (η := 1) (ε := 1) (ρ := 1) (fStar := 0) (Δ_esc := 1) (T_esc := 1) (M := 1)
    one_pos one_pos (by norm_num) one_pos one_pos
    half_sq_hasFDerivAt (by simpa using LipschitzWith.id)
    (fun z ↦ by positivity) rfl
    (fun _ _ h ↦ by simp at h; linarith)
    (fun _ _ _ hcurv ↦ by
      rcases hcurv with ⟨z, hz⟩
      simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial] at hz
      have hnn : 0 ≤ z * z := mul_self_nonneg z
      have hneg : -√(1 * 1) * ‖z‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
      exact False.elim (lt_irrefl (0 : ℝ) (lt_of_le_of_lt hnn (hz.trans_le hneg))))
    (by norm_num)

end StrictSaddlePGDTests
