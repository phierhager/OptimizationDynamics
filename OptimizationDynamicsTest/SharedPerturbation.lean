/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.LowerBound.OnlineLearning.SharedPerturbation

/-! Tie-sensitive trajectory regressions for shared scalar perturbations. -/

open OptimizationDynamics.ScalarPerturbation

example : pathRegret 0 1 [1, -1] = 0 := by
  norm_num [pathRegret, pathLossFrom, leftTotal, rightTotal]

example : pathRegret (1 / 2) 1 [1, -1] = 1 := by
  norm_num [pathRegret, pathLossFrom, leftTotal, rightTotal]

example (b : ℕ) (w z : Fin (2 ^ b) → ℝ) (hw : w ∈ OptimizationDynamics.simplex _)
    {η : ℝ} (hη : 0 < η) :
    ∃ ds : List ℝ, ds.length = 4 ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      1 / ((2 ^ b : ℕ) + 2 : ℝ) ≤ ∑ i, w i * pathRegret (z i) η ds := by
  simpa using shared_bit_pathRegret_lower_bound b w z hw hη (k := 1) (by omega)
