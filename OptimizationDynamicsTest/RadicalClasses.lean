/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Certificates.RadicalClasses
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Positive and rejected square certificates, and the nonidentical-radical tie. -/

open OptimizationDynamics.Certificates.RadicalClasses

example : (2 : ℝ) * Real.sqrt 8 = 4 * Real.sqrt 2 :=
  sqrt_proportional_of_square 8 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ¬ ((18 : ℝ) * 2 = 5 * 5) := by norm_num

example : (2 : ℝ) * Real.sqrt 18 - 2 * Real.sqrt 2 - 2 * Real.sqrt 8 = 0 := by
  have h8 := sqrt_proportional_of_square 8 2 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 := sqrt_proportional_of_square 18 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith
