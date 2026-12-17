/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Analysis.Real.Sqrt

/-!
# Rational enclosures from a near-square seed

A checked integer part and remainder give a classical rational enclosure
without computing a fractionally scaled integer root. The exact width can
be compared with a numerical error budget before any dyadic refinement.
This is elementary square-root arithmetic, with no originality claim.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.RationalRoot

/-- Classical rational square-root bounds and their exact interval width.
The seed remainder must lie within the next integer-square boundary. -/
@[main_result, folklore]
theorem near_square_enclosure (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (hrem : d ≤ 2 * r) :
    r + d / (2 * r + 1) ≤ Real.sqrt (r * r + d) ∧
      Real.sqrt (r * r + d) ≤ r + d / (2 * r) ∧
      (r + d / (2 * r)) - (r + d / (2 * r + 1)) =
        d / ((2 * r) * (2 * r + 1)) := by
  have hq : 0 ≤ r * r + d := by positivity
  have hs := Real.sqrt_nonneg (r * r + d)
  have heq := Real.sq_sqrt hq
  have hlo : r ≤ Real.sqrt (r * r + d) := by nlinarith
  have hhi : Real.sqrt (r * r + d) ≤ r + 1 := by nlinarith
  have hp : 0 < 2 * r := by linarith
  have hp' : 0 < 2 * r + 1 := by linarith
  have hl : d / (2 * r + 1) ≤ Real.sqrt (r * r + d) - r := by
    apply (div_le_iff₀ hp').mpr
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.sqrt (r * r + d) + r ≤ 2 * r + 1 by linarith)
      (sub_nonneg.mpr hlo)
    nlinarith
  have hu : Real.sqrt (r * r + d) - r ≤ d / (2 * r) := by
    apply (le_div_iff₀ hp).mpr
    have hmul := mul_le_mul_of_nonneg_left
      (show 2 * r ≤ Real.sqrt (r * r + d) + r by linarith)
      (sub_nonneg.mpr hlo)
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp
  ring

end OptimizationDynamics.Precision.RationalRoot
