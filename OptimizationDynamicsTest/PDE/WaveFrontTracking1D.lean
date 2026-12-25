/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.WaveFrontTracking1D

/-!
# Regression tests for 1D wave-front tracking

Exercises `binary_wave_cancellation_eq`, `splitRarefaction_tv_eq`,
`splitRarefaction_burgers_speeds_strictMono`, and `splitRarefaction_burgers_total_entropy_error`.
-/

open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.WaveFrontTracking

section WaveFrontTracking1DTests

/-- Exact wave cancellation when `0 → 2 → 1` collides: `ΔTV = 2 * min 2 1 = 2`. -/
example : |(2 : ℝ) - 0| + |(1 : ℝ) - 2| - |(1 : ℝ) - 0| = 2 := by
  have h := (binary_wave_cancellation_eq 0 2 1).2 (by norm_num)
  norm_num at h ⊢

/-- Exact TV preservation of splitting `[0, 1]` into `4` rarefaction fronts. -/
example :
    ∑ j : Fin 4,
      |splitRarefactionStates 0 1 4 j.succ - splitRarefactionStates 0 1 4 j.castSucc| = 1 := by
  simpa using splitRarefaction_tv_eq (uL := 0) (uR := 1) (by norm_num) (k := 4) (by norm_num)

/-- Burgers rarefaction fan entropy production error shrinks as `O(1 / k)`. -/
example (c : ℝ) :
    -(1 / 16 : ℝ) ≤
      ∑ j : Fin 4,
        kruzkovJumpResidual burgersFlux
          (splitRarefactionStates 0 1 4 j.castSucc)
          (splitRarefactionStates 0 1 4 j.succ)
          ((splitRarefactionStates 0 1 4 j.castSucc +
            splitRarefactionStates 0 1 4 j.succ) / 2) c := by
  have h := splitRarefaction_burgers_total_entropy_error (uL := 0) (uR := 1)
    (by norm_num) (k := 4) (by norm_num) c
  norm_num at h ⊢
  exact h

end WaveFrontTracking1DTests
