/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Precision.HalfOpenRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Strict endpoint examples and the required nonempty charged set. -/

open scoped BigOperators
open OptimizationDynamics.Precision.SelectiveRounding

example (x : ℝ) : Int.fract x < 1 := by
  have h := sum_fract_lt_card ({0} : Finset ℕ) {0} (fun _ ↦ x)
    (by intro i hi; exact hi) (by simp) (by simp)
  simpa using h

-- A strict upper endpoint requires a nonempty charged set.
example : ¬ ((∑ i ∈ (∅ : Finset ℕ), Int.fract (i : ℝ)) < (0 : ℝ)) := by simp
