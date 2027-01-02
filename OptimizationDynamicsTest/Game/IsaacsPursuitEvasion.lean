/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.IsaacsPursuitEvasion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Smoke tests for Isaacs pursuit–evasion, Apollonius circle, and Lady-in-the-Lake escape:
1. **Exact capture time** at `vP = 3, vE = 1, r = 0, p = 4, e = 0` (`V = 2`).
2. **Exact Apollonius circle** at `p = 0, e = 3, k = 1/2`: center `c = 4`, radius `R = 2`,
   farthest escape point `z* = 6` (`|6 - 3| = 3 = ½ |6 - 0|`, time `6 / 2 = 3`).
3. **Lady-in-the-Lake threshold:** radial dash succeeds at `γ = 4 < π + 1` and fails at `γ = 5`.
-/

open OptimizationDynamics.Game.Differential

/-- **Exact capture time** `V(4, 0) = 2` for `vP = 3, vE = 1, r = 0`. -/
example : captureTime 3 1 0 (4 : ℝ) 0 = 2 := by
  norm_num [captureTime]

/-- **Exact Apollonius circle in `ℝ`:** for `p = 0, e = 3, k = 1/2`,
center `= 4`, radius `= 2`, and `z* = 6` is the farthest escape point! -/
example :
    apolloniusCenter (0 : ℝ) 3 (1 / 2) = 4 ∧
    apolloniusRadius (0 : ℝ) 3 (1 / 2) = 2 ∧
    (6 : ℝ) ∈ apolloniusSet 0 3 (1 / 2) ∧
    (∀ z ∈ apolloniusSet (0 : ℝ) 3 (1 / 2), ‖z - 3‖ ≤ ‖(6 : ℝ) - 3‖) := by
  have hc : apolloniusCenter (0 : ℝ) 3 (1 / 2) = 4 := by
    norm_num [apolloniusCenter]
  have hr : apolloniusRadius (0 : ℝ) 3 (1 / 2) = 2 := by
    norm_num [apolloniusRadius]
  have hf := apollonius_farthest_escape_point (0 : ℝ) 3 (vP := 2) (vE := 1) one_pos (by norm_num)
  norm_num at hf
  exact ⟨hc, hr, hf.1, fun z hz ↦ by
    have := hf.2.1 z hz; norm_num at this ⊢; exact this⟩

/-- **Lady-in-the-Lake:** radial dash strictly succeeds at `γ = 4` (`< π + 1`) and fails at
`γ = 5` (`> π + 1`). -/
example :
    (1 - 1 / (4 : ℝ)) / 1 < Real.pi / (4 * 1) ∧
    Real.pi / (5 * 1) ≤ (1 - 1 / (5 : ℝ)) / 1 :=
  ⟨((lady_in_lake_radial_escape (vE := 1) (γ := 4) one_pos (by norm_num)).2).mpr
      (by linarith [Real.pi_gt_three]),
   lady_in_lake_radial_fails_above (vE := 1) (γ := 5) one_pos (by linarith [Real.pi_lt_four])⟩
