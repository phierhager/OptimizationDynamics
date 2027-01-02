/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.ParabolicControl
import OptimizationDynamics.Meta.Provenance

/-! # Tests for non-autonomous parabolic PDE optimal control (`ParabolicControl`) -/

open Set OptimizationDynamics.OptimalControl.ParabolicControl

example :
    ∃! u : ℝ, u ∈ Icc (0 : ℝ) 2 ∧
      ∀ v ∈ Icc (0 : ℝ) 2,
        parabolicTrackingCost (ContinuousLinearMap.id ℝ ℝ) 0 (2 : ℝ) (0 : ℝ) 0 1 u ≤
        parabolicTrackingCost (ContinuousLinearMap.id ℝ ℝ) 0 (2 : ℝ) (0 : ℝ) 0 1 v :=
  parabolicTrackingCost_existsUnique (ContinuousLinearMap.id ℝ ℝ) 0 2 0
    le_rfl zero_lt_one ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 2)

example : (1 : ℝ) = max (0 : ℝ) (min (2 : ℝ) (-((-1 : ℝ) / 1))) :=
  (parabolic_box_projection_iff (ua := 0) (ub := 2) (g := -1) (α := 1) (u := 1)
    (by norm_num) zero_lt_one (by norm_num)).mp (fun w _ ↦ by simp)

example {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 2)
    (hvi : ∀ w ∈ Icc (0 : ℝ) 2, 0 ≤ (-3 : ℝ) * (w - u)) : u = 2 :=
  (parabolic_bang_bang_of_nonzero_adj (by norm_num) hu hvi).1 (by norm_num)

example :
    parabolicTrackingCost (ContinuousLinearMap.id ℝ ℝ) 0 (2 : ℝ) (0 : ℝ) 0 1 (1 : ℝ) = 1 := by
  unfold parabolicTrackingCost; norm_num
