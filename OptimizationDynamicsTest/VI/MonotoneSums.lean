/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.Perturbation
import OptimizationDynamics.Operator.Minty

/-!
# Maximal monotone sum boundary examples

A clipped nonlinear perturbation has an actually constructed piecewise-linear resolvent.
A vertical graph, empty away from zero, permits a constant perturbation with Lipschitz
constant zero. Neither example supplies a resolvent for the sum to the maximality theorem.
-/

open Set OptimizationDynamics OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamicsTest.MonotoneSums

private def zeroGraph : SetValuedOperator ℝ := ofFunction (fun _ ↦ 0)

private theorem zero_monotone : zeroGraph.IsMonotone := by
  rintro x y u v rfl rfl
  simp

private theorem zero_maximal : zeroGraph.IsMaximallyMonotone := by
  apply zero_monotone.isMaximallyMonotone_of_isResolvent (γ := 1) (J := id) (by norm_num)
  intro z
  exact ⟨0, rfl, by simp⟩

private noncomputable def clip (x : ℝ) : ℝ := max x 0

private theorem clip_monotone : (ofFunction clip).IsMonotone := by
  rintro x y u v rfl rfl
  rw [Real.inner_apply]
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (max_le_max_right 0 hxy)) (sub_nonpos.mpr hxy)
  · exact mul_nonneg (sub_nonneg.mpr (max_le_max_right 0 hyx)) (sub_nonneg.mpr hyx)

private theorem clip_lipschitz : LipschitzWith 1 clip :=
  (LipschitzWith.id : LipschitzWith 1 (fun x : ℝ ↦ x)).max_const 0

example : ∃ J : ℝ → ℝ, (zeroGraph.add (ofFunction clip)).IsResolvent 1 J ∧
    ∀ z, J z = if 0 ≤ z then z / 2 else z := by
  have hB := zero_maximal.add_of_lipschitz clip_monotone clip_lipschitz
  obtain ⟨J, hJ⟩ := hB.exists_isResolvent (by norm_num : (0 : ℝ) < 1)
  refine ⟨J, hJ, fun z ↦ ?_⟩
  apply (hJ.apply_eq_iff_residual_mem hB.isMonotone (by norm_num)).mpr
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    simp only [inv_one, one_smul]
    refine ⟨0, rfl, clip (z / 2), rfl, ?_⟩
    dsimp [clip]
    rw [max_eq_left (by linarith)]
    linarith
  · rw [ite_eq_right hz]
    simp only [sub_self, smul_zero]
    refine ⟨0, rfl, clip z, rfl, ?_⟩
    simp [clip, max_eq_right (le_of_not_ge hz)]

private def pointGraph : SetValuedOperator ℝ := fun x ↦ {_u | x = 0}

private theorem point_maximal : pointGraph.IsMaximallyMonotone := by
  have hm : pointGraph.IsMonotone := by
    intro x y u v hx hy
    change x = 0 at hx
    change y = 0 at hy
    subst x
    subst y
    simp
  apply hm.isMaximallyMonotone_of_isResolvent (γ := 1) (J := fun _ ↦ 0) (by norm_num)
  intro z
  exact ⟨z, rfl, by simp⟩

example : ∃ J : ℝ → ℝ, (pointGraph.add (ofFunction (fun _ ↦ 5))).IsResolvent 1 J ∧
    ∀ z, J z = 0 := by
  have hm : (ofFunction (fun _ : ℝ ↦ (5 : ℝ))).IsMonotone := by
    rintro x y u v rfl rfl
    simp
  have hB := point_maximal.add_of_lipschitz hm (LipschitzWith.const 5)
  obtain ⟨J, hJ⟩ := hB.exists_isResolvent (by norm_num : (0 : ℝ) < 1)
  refine ⟨J, hJ, fun z ↦ ?_⟩
  apply (hJ.apply_eq_iff_residual_mem hB.isMonotone (by norm_num)).mpr
  simp only [inv_one, one_smul, sub_zero]
  refine ⟨z - 5, rfl, 5, rfl, ?_⟩
  ring

end OptimizationDynamicsTest.MonotoneSums
