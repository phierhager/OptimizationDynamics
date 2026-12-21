/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Nonconvex.StrictSaddleGlobal

/-!
# Regression tests for global uncountable strict-saddle avoidance (`6.19`)

Exercises `strictSaddle_global_avoidance_ae` and `strictSaddle_c2_global_avoidance_ae`.
-/

open Filter MeasureTheory Set Topology OptimizationDynamics
open scoped InnerProductSpace

section StrictSaddleGlobalTests

private lemma neg_half_sq_hasFDerivAt (z : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (innerSL ℝ (-z)) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-z) z :=
    ((hasDerivAt_pow 2 z).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext; simp [innerSL_apply_apply]

theorem ex_strictSaddle_global_and_c2_avoidance :
    (volume {x : ℝ | ∃ xStar ∈ ({0} : Set ℝ),
      Tendsto (fun n : ℕ ↦ (fun z : ℝ ↦ z - (1 / 2 : ℝ) • (-z))^[n] x)
        atTop (𝓝 xStar)} = 0) ∧
    (volume {x : ℝ | ∃ xStar : ℝ, -xStar = 0 ∧
      (∃ v : ℝ, v ≠ 0 ∧ ⟪(-ContinuousLinearMap.id ℝ ℝ) v, v⟫_ℝ < 0) ∧
      Tendsto (fun n : ℕ ↦ (fun z : ℝ ↦ z - (1 / 2 : ℝ) • (-z))^[n] x)
        atTop (𝓝 xStar)} = 0) := by
  refine ⟨?_, ?_⟩
  · exact strictSaddle_global_avoidance_ae (E := ℝ) (μ := volume)
      (g := fun z : ℝ ↦ -z) (B := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ)
      (S := {0}) (L := 1) (η := 1 / 2)
      (by norm_num) (by norm_num)
      (fun _ ↦ by simp)
      (fun z ↦ (hasStrictFDerivAt_id z).neg)
      (fun _ _ ↦ ⟨fun u v ↦ by simp [RCLike.inner_apply, mul_comm],
        ⟨1, one_ne_zero, by simp [RCLike.inner_apply]⟩⟩)
  · exact strictSaddle_c2_global_avoidance_ae (E := ℝ) (μ := volume)
      (f := fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2)
      (g := fun z : ℝ ↦ -z) (B := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ)
      (L := 1) (η := 1 / 2)
      (by norm_num) (by norm_num)
      (fun _ ↦ by simp)
      neg_half_sq_hasFDerivAt
      (fun z ↦ (hasStrictFDerivAt_id z).neg)

end StrictSaddleGlobalTests
