/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation

/-! Actual-path sharp constants, affine tie reflection, and a terminal overshoot. -/

open OptimizationDynamics.ScalarPerturbation
open Periodic

public section

namespace OptimizationDynamicsTest.Periodic

example (z η : ℝ) (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - parityGap n ≤ fourRegret (Tracking.leftAt z η) z η n :=
  regret_lower_bound z η hη n

example : observeCell 0 0 = true ∧ observeCell 1 0 = false := by decide

example :
    summary (execute (observeCell 0) 1 (-1) (.probing true 1 0 0)) = (-2, 1) := by decide

example :
    summary (execute (observeCell 0) 3 0 (.initial false 0)) = (-1, 1) := by decide

theorem zero_observation (s : ℤ) :
    observeCell 0 s = decide ((0 : ℝ) ≤ 1 * (s : ℝ)) := by
  simp [observeCell]

example : fourRegret (observeCell 0) 0 1 6 = 13 / 6 := by
  rw [fourRegret_deficit 0 0 1 zero_observation]
  norm_num [weightedDeficit, pairDeficit, deficit, summary, execute,
    predict, delta, update, observeCell]

example : fourRegret (observeCell 0) 0 1 5 = 11 / 6 := by
  rw [fourRegret_deficit 0 0 1 zero_observation]
  norm_num [weightedDeficit, pairDeficit, deficit, summary, execute,
    predict, delta, update, observeCell]

end OptimizationDynamicsTest.Periodic
