/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.RationalRoot

/-!
# Rational enclosure boundary and exact-square regression checks
-/

open OptimizationDynamics.Precision.RationalRoot

example : (1 : ℝ) + 2 / 3 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have h := near_square_enclosure 1 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example (r : ℝ) (hr : 0 < r) :
    r + 0 / (2 * r + 1) ≤ Real.sqrt (r * r) ∧
      Real.sqrt (r * r) ≤ r + 0 / (2 * r) := by
  have h := near_square_enclosure r 0 hr (by norm_num) (by linarith)
  simpa using h

-- A remainder outside the seed range need not satisfy the lower enclosure.
example : ¬ (1 + (100 : ℝ) / 3 ≤ Real.sqrt 101) := by
  intro h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 101 by norm_num)
  nlinarith [Real.sqrt_nonneg 101]
