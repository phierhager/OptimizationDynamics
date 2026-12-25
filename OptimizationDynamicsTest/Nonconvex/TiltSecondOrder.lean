/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.TiltSecondOrder

/-!
# Regression tests for Mordukhovich second-order subdifferential calculus and `C²` tilt stability

Exercises `secondOrderSubdiff_eq_of_c2`, `tiltStable_c2_iff_pos_def_of_finite_dim`, and
`tiltStable_c2_iff_secondOrderSubdiff_coercive` on `f x = x²` on `ℝ`.
-/

open OptimizationDynamics.Nonconvex Metric

section TiltSecondOrderTests

/-- For `f x = x²` on `ℝ`, the Mordukhovich limiting second-order subdifferential at `(0, 0)`
equals `{2 • y*}`, and `0` is tilt-stable by `tiltStable_c2_iff_pos_def_of_finite_dim`. -/
example :
    secondOrderSubdiff (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 0 (innerSL ℝ (1 : ℝ)) =
      {(innerSL ℝ (1 : ℝ)).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)} ∧
    ∃ κ > 0, IsTiltStableLocalMinAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 κ := by
  have hf : ∀ y ∈ ball (0 : ℝ) 1,
      HasFDerivAt (fun x : ℝ ↦ x ^ 2) (innerSL ℝ (2 * y)) y := fun y _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have heq : innerSL ℝ (2 * y) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * y) := by
      ext; simp [innerSL_apply_apply, mul_comm]
    rw [heq]; exact hd.hasFDerivAt
  have hg : ∀ y ∈ ball (0 : ℝ) 1,
      HasFDerivAt (fun x : ℝ ↦ 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) y := fun y _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have heq : (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ) := by
      ext; simp
    rw [heq]; exact hd.hasFDerivAt
  refine ⟨?_, ?_⟩
  · simpa using secondOrderSubdiff_eq_of_c2 (H := ℝ)
      (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * x)
      (B := fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (x₀ := 0) (r := 1) one_pos hf hg continuousAt_const (innerSL ℝ (1 : ℝ))
  · exact (tiltStable_c2_iff_pos_def_of_finite_dim (H := ℝ)
      (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * x)
      (B := fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (x₀ := 0) (r := 1) one_pos (by norm_num) hf hg continuousAt_const).mpr
      (fun d hd ↦ by
        simp only [RCLike.inner_apply, conj_trivial, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        nlinarith [mul_self_pos.mpr hd])

end TiltSecondOrderTests
