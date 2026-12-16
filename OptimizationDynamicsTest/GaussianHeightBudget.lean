/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.HeightBudget
import Mathlib.Tactic.NormNum

/-!
# Coordinate-size multiplier bounds and a norm-five bit-budget example
-/

open GaussianInt

example (a z : GaussianInt) (hz : z ≠ 0)
    (hbudget : coordSize (a * z) ≤ coordSize z) : a.norm < 8 := by
  simpa using norm_lt_of_coordSize_budget a z 0 hz (by simpa using hbudget)

example (a z : GaussianInt) (hz : z ≠ 0)
    (hbudget : coordSize (a * z) ≤ coordSize z + 1) : a.norm < 32 := by
  simpa using norm_lt_of_coordSize_budget a z 1 hz hbudget

-- A norm-five multiplier can preserve the coordinate bit length. Restricting
-- candidate searches to units and norm-two multipliers would be incomplete.
example : coordSize ((⟨2, 1⟩ : GaussianInt) * ⟨9, 3⟩) = coordSize ⟨9, 3⟩ := by
  decide
