/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Certificates.SignedBounds
import Mathlib.Tactic.NormNum

/-! Regression examples for the sign of interval product bounds. -/

open OptimizationDynamics.Certificates.SignedBounds

example : lowerTerm (-1) 1 2 = -2 := by norm_num [lowerTerm]
example : lowerTerm 2 1 2 = 2 := by norm_num [lowerTerm]
example : lowerTerm 0 1 2 = 0 := by norm_num [lowerTerm]

-- The lower endpoint is unsafe for a negative coefficient.
example : ¬ ((-1 : ℝ) * 1 ≤ (-1 : ℝ) * 2) := by norm_num

#check nonneg_sum_of_signed_lower
