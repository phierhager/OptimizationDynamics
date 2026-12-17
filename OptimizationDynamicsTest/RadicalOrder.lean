/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Certificates.RadicalOrder
import Mathlib.Tactic.NormNum

/-!
# Weighted-root order and the necessity of nonnegative coefficients
-/

open OptimizationDynamics.Certificates.RadicalOrder

example : 2 * Real.sqrt 2 ≤ Real.sqrt 8 := by
  have h := (weighted_sqrt_le_iff 2 1 2 8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr (by norm_num)
  simpa using h

example : ¬ (((-2 : ℝ) * Real.sqrt 1 ≤ Real.sqrt 1) ↔
    (-2 : ℝ) ^ 2 * 1 ≤ 1 ^ 2 * 1) := by norm_num
