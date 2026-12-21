/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.BilevelAndImplicitDiff

/-!
# Regression tests for bilevel optimization (`6.22`–`6.24`)

Exercises `bilevel_lowerLevel_unique`, `bilevel_lowerLevel_lipschitz`,
`bilevel_hyperobjective_lipschitz`, `bilevel_lowerLevel_hasFDerivAt`,
`bilevel_hypergradient_eq`, `bilevel_hypergradient_lipschitz`,
`aid_hypergradient_error_bound`, and `bilevel_hypergradient_convergence`.
-/

open Finset Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

section BilevelImplicitDiffTests

theorem ex_bilevel_lowerLevel_sensitivity (x₁ x₂ : ℝ) :
    ‖x₁ - x₂‖ ≤ (1 / 1) * ‖x₁ - x₂‖ :=
  bilevel_lowerLevel_lipschitz (G := fun x y : ℝ ↦ y - x) (S := Set.univ) (yStar := id)
    (μ := 1) (L_xy := 1) one_pos zero_le_one
    (fun _ ↦ trivial)
    (fun x y _ ↦ by simp [id])
    (fun x y₁ _ y₂ _ ↦ by simp)
    (fun x₁ x₂ y ↦ by simp [Real.norm_eq_abs, abs_sub_comm])
    x₁ x₂

theorem ex_bilevel_implicit_diff_and_hypergrad :
    HasFDerivAt (fun x : ℝ ↦ -x)
      (-((ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ ℝ))) 0 ∧
    HasFDerivAt (fun x : ℝ ↦ (fun p : ℝ × ℝ ↦ p.1 + p.2) (x, -x))
      (innerSL ℝ ((1 : ℝ) - (ContinuousLinearMap.id ℝ ℝ).adjoint
        (((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).adjoint (1 : ℝ)))) 0 := by
  refine ⟨?_, ?_⟩
  · exact bilevel_lowerLevel_hasFDerivAt (G := fun x y : ℝ ↦ x + y) (yStar := fun x : ℝ ↦ -x)
      (x₀ := 0) (A := ContinuousLinearMap.id ℝ ℝ) (H := ContinuousLinearEquiv.refl ℝ ℝ) (C := 1)
      zero_le_one (Eventually.of_forall fun x ↦ by ring)
      (Eventually.of_forall fun x ↦ by simp)
      (by
        have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((ContinuousLinearMap.id ℝ ℝ).coprod (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ))
            (0, -0) := by
          refine ((hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv ?_
          ext <;> simp
        exact hf)
  · exact bilevel_hypergradient_eq (f := fun p : ℝ × ℝ ↦ p.1 + p.2) (yStar := fun x : ℝ ↦ -x)
      (x₀ := 0) (gx := 1) (gy := 1) (A := ContinuousLinearMap.id ℝ ℝ)
      (H := ContinuousLinearEquiv.refl ℝ ℝ)
      (by
        have h : (fun x : ℝ ↦ -x) = -id := rfl
        rw [h]
        exact (hasFDerivAt_id (0 : ℝ)).neg)
      (by
        have h : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((innerSL ℝ (1 : ℝ)).coprod (innerSL ℝ (1 : ℝ))) (0, -0) := by
          refine ((hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv ?_
          ext <;> simp [innerSL_apply_apply]
        exact h)

theorem ex_bilevel_aid_and_convergence :
    (let hypergrad : ℝ := 1 - (ContinuousLinearMap.id ℝ ℝ).adjoint
        (((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).adjoint 1)
      let res := ‖((ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ).adjoint) 1 - 1‖
      ‖aidHypergradient (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 - hypergrad‖ ≤
        (0 + 1 * 1⁻¹ * 0 + 1⁻¹ * 1 * 0 + 1 * 1 * 1⁻¹ ^ 2 * 0) * ‖(1 : ℝ) - 1‖ +
          (1 * 1⁻¹) * res) ∧
    (∃ k < 1, ‖id (0 : ℝ)‖ ^ 2 ≤
      2 * ((1 / 2 : ℝ) * 0 ^ 2 - (-1 : ℝ)) / (1 * (1 : ℕ)) +
        (∑ _ ∈ range 1, (0 : ℝ) ^ 2) / (1 : ℕ)) := by
  refine ⟨?_, ?_⟩
  · exact aid_hypergradient_error_bound (X := ℝ) (Y := ℝ)
      (gx := fun _ _ ↦ 1) (gy := fun _ _ ↦ 1)
      (A := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (H := fun _ _ ↦ ContinuousLinearEquiv.refl ℝ ℝ)
      (x := 0) (yStar := 1) (yHat := 1) (vHat := 1)
      (μ := 1) (M_y := 1) (M_xy := 1) (L_fx := 0) (L_fy := 0) (L_xy := 0) (L_yy := 0)
      one_pos zero_le_one
      (fun _ ↦ by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact bilevel_hypergradient_convergence (X := ℝ)
      (Φ := fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (hypergrad := id) (x := fun _ ↦ 0)
      (gHat := fun _ ↦ 0) (δ := fun _ ↦ 0)
      (L_Φ := 1) (α := 1) (lb := -1) (N := 1)
      one_pos one_pos (by norm_num) one_pos
      (fun z ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z z :=
          ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        convert hd.hasFDerivAt using 1
        ext; simp [innerSL_apply_apply])
      (by simpa using LipschitzWith.id) (fun z ↦ by linarith [sq_nonneg z]) (fun _ ↦ by simp)
      (fun _ ↦ by simp)

end BilevelImplicitDiffTests
