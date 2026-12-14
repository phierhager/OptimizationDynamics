/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.ConvexOptimization
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Subgradient descent on absolute value

Check with `lake build OptimizationDynamicsExamples`.
The rational trajectory computes exactly and the same iterates, viewed as
real numbers, satisfy the subdifferential recursion and the objective bound.
-/

open OptimizationDynamics

namespace OptimizationDynamicsExamples

/-- The trajectory starting at one, with step `1/2` and zero subgradient at zero. -/
def absoluteValueIterate : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | _ => 0

private def selectedSubgradient (n : ℕ) : ℚ := if n < 2 then 1 else 0

example : (List.range 5).map absoluteValueIterate = [1, 1 / 2, 0, 0, 0] := rfl

private theorem absoluteValueDescent :
    IsSubgradientDescent (fun x : ℝ ↦ |x|) (fun _ ↦ (1 / 2 : ℝ))
      (fun n ↦ (absoluteValueIterate n : ℝ)) (fun n ↦ (selectedSubgradient n : ℝ)) := by
  constructor
  · intro n
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    rcases n with _ | _ | n
    · simpa [absoluteValueIterate, selectedSubgradient, Real.inner_apply] using le_abs_self y
    · norm_num [absoluteValueIterate, selectedSubgradient, Real.inner_apply]
      exact (le_abs_self y)
    · simp [absoluteValueIterate, selectedSubgradient]
  · intro n
    rcases n with _ | _ | n <;>
      norm_num [absoluteValueIterate, selectedSubgradient, subgradientStep, smul_eq_mul]

example : ∃ n < 4, |(absoluteValueIterate n : ℝ)| ≤ 1 / 2 := by
  have hr : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hh : IsSubgradientDescent (fun x : ℝ ↦ |x|) (fun _ ↦ 1 / (1 * Real.sqrt 4))
      (fun n ↦ (absoluteValueIterate n : ℝ)) (fun n ↦ (selectedSubgradient n : ℝ)) := by
    simpa only [hr, one_mul] using absoluteValueDescent
  obtain ⟨n, hn, h⟩ := hh.best_iterate_objective_gap_le (p := 0) (T := 4) (by decide)
    (G := 1) (R := 1) one_pos one_pos (by norm_num [absoluteValueIterate]) (by
      intro k _
      by_cases hk : k < 2 <;> simp [selectedSubgradient, hk])
  exact ⟨n, hn, by simpa [hr] using h⟩

end OptimizationDynamicsExamples
