/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stackelberg

/-!
# Regression tests for Stackelberg and bilevel games (`10.09`, `10.10`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.StackelbergGames

/-- Concrete bilevel problem on `[0, 1] × [0, 1]` with `followerBR x = {x / 2}`. -/
noncomputable def quadraticBilevel : BilevelProblem ℝ ℝ where
  leaderSet := Icc 0 1
  followerSet _ := Icc 0 1
  leaderLoss x y := (x - 1 / 2) ^ 2 + y
  followerLoss x y := (y - x / 2) ^ 2

example : ∃ p, quadraticBilevel.IsOptimisticStackelberg p := by
  refine quadraticBilevel.exists_isOptimisticStackelberg isCompact_Icc
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ isCompact_Icc ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (fun _ ↦ rfl) rfl ?_ ?_
  · exact (((continuous_fst.sub continuous_const).pow 2).add continuous_snd).continuousOn
  · exact ((continuous_snd.sub (continuous_fst.div_const 2)).pow 2).continuousOn

end OptimizationDynamicsTest.StackelbergGames
