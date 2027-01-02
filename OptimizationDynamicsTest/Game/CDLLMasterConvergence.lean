/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.MeanField.CDLLMasterConvergence

/-!
# Tests for `CDLLMasterConvergence`

Exercises:
1. `integral_empW2` on `Fin 2 → ℝ` gives exact sample average `(f x₀ + f x₁) / 2`.
2. `hasFDerivAt_empW2_update` on `η ↦ (1 / 2) ‖meanVec η‖²` recovers `N⁻¹ • meanVec (empW2 N x)`.
3. `cdll_lq_masterProj_laplacian_error_le` for `d = 2, N = 4, A = 3, K = 1, M = 2`.
4. `cdll_nash_value_error_le_zero` gives `e(t) ≤ (C_res / N) * (T - t)`.
-/

open MeasureTheory ProbabilityTheory Set
open OptimizationDynamics.CDLLMasterConvergence
open OptimizationDynamics.HilbertLions OptimizationDynamics.SecondOrderHilbertLions

example (x : Fin 2 → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂((empW2 2 x).toProbabilityMeasure : Measure ℝ) = (f (x 0) + f (x 1)) / 2 := by
  rw [integral_empW2, Fin.sum_univ_two]
  norm_num; ring

example (x : Fin 3 → ℝ) (j : Fin 3) :
    HasFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖meanVec (empW2 3 (Function.update x j z))‖ ^ 2)
      ((3 : ℝ)⁻¹ • innerSL ℝ (meanVec (empW2 3 x))) (x j) :=
  hasFDerivAt_empW2_update (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq (empW2 3 x)) j

example (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    let DxG : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ((1 : ℝ) - 3) • ContinuousLinearMap.id ℝ _
    let Hμμ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ ((3 : ℝ) - 2 * 1 + 2) • ContinuousLinearMap.id ℝ _
    |2 * (4 : ℝ)⁻¹ * OptimizationDynamics.ConsistentMasterEquation.euclTrace (DxG (x i)) +
      (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * ∑ j : Fin 4,
        OptimizationDynamics.ConsistentMasterEquation.euclTrace (Hμμ (x j) (x j)))| ≤
      (2 * (2 : ℝ) * |(1 : ℝ) - 3| + (2 : ℝ) * |(3 : ℝ) - 2 * 1 + 2|) / 4 := by
  simpa using cdll_lq_masterProj_laplacian_error_le (d := 2) (N := 4) 3 1 2 x i

example {e : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, e t ≤ ∫ _s in t..1, ((5 : ℝ) / 10)) :
    e 0 ≤ 1 / 2 := by
  have := cdll_nash_value_error_le_zero (N := 10) (T := 1) (C_res := 5) h 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this ⊢
  exact this

example (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    commonNoiseLap (fun y : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 3, ‖y j‖ ^ 2) x =
      12 := by
  rw [commonNoiseLap_sum_norm_sq]
  norm_num

example (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    HasFDerivAt (fun w ↦ meanVec (empW2 3 (Function.update x j w)))
      ((3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x j) :=
  hasFDerivAt_empW2_component_update (hasComponentLionsDerivativeAt_meanVec (empW2 3 x)) j

