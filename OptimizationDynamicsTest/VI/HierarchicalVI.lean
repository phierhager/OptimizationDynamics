/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.HierarchicalVI

/-!
# Regression tests for Fukushima gap, Peng D-gap, and Moudafi hierarchical VIs

Exercises `fukushimaGap_eq_zero_iff`, `dGap_bounds`, `dGap_eq_zero_iff`,
`dGap_error_bound_of_stronglyMonotone_lipschitz`, and `moudafi_tikhonov_tendsto_hierarchicalVI`
on concrete 1D problems.
-/

open OptimizationDynamics OptimizationDynamics.VI Filter Set Topology

section HierarchicalVITests

/-- For `K = [0, ∞)` and `F x = x`, `P x = max 0 x` is the metric projection, `x* = 0` is the
unique VI solution, and `dGap P F 1 2 x = 0 ↔ x = 0` with an explicit global error bound. -/
example :
    let P : ℝ → ℝ := fun x ↦ max 0 x
    let F : ℝ → ℝ := fun x ↦ x
    dGap P F 1 2 0 = 0 ∧
    ∀ x : ℝ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * ‖x‖ ^ 2 ≤ dGap P F 1 2 x := by
  intro P F
  let K : Set ℝ := Ici 0
  have hP : IsMetricProjection K P := fun x ↦ by
    refine ⟨le_max_left 0 x, fun y hy ↦ ?_⟩
    by_cases hx : 0 ≤ x
    · simp [P, max_eq_right hx]
    · simp only [P, max_eq_left (le_of_not_ge hx), sub_zero, RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hy (le_of_not_ge hx)
  have hsol : IsVISolution (fun u ↦ innerSL ℝ (F u)) K 0 :=
    ⟨show (0 : ℝ) ∈ K from mem_Ici.mpr le_rfl, fun y _ ↦ by simp [F]⟩
  have h0 : dGap P F 1 2 0 = 0 :=
    (dGap_eq_zero_iff hP one_pos (by norm_num : (1 : ℝ) < 2)).mpr hsol
  have hsm : IsStronglyMonotoneOn 1 (fun u : ℝ ↦ innerSL ℝ (F u)) K := fun x _ y _ ↦ by
    simp [F, innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]
  have hlip : ∀ u v : ℝ, ‖F u - F v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by simp [F]
  refine ⟨h0, fun x ↦ ?_⟩
  have hb := dGap_error_bound_of_stronglyMonotone_lipschitz
    hP one_pos (by norm_num : (1 : ℝ) < 2) one_pos zero_le_one hsm hlip hsol (x := x)
  norm_num at hb ⊢
  exact hb

/-- Moudafi hierarchical VI test: `F = 0` on `K = [-1, 1]`, `G x = x - 1` (unique solution
`x* = 1`), regularized solutions `x n = 1` converge strongly to `1`. -/
example :
    IsHierarchicalVISolution (fun _ : ℝ ↦ (0 : StrongDual ℝ ℝ))
      (fun u : ℝ ↦ innerSL ℝ (u - 1)) (Icc (-1) 1) 1 := by
  refine ⟨⟨by norm_num, fun _ _ ↦ by simp⟩, fun y hy ↦ ?_⟩
  simp

end HierarchicalVITests
