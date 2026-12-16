/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend

/-!
# Relative geometric approximation and selection certificates

The rational polygon factor has reciprocal excess `1/(2N²)`. This module
checks its arithmetic and the scalar objective-certificate composition.
The planar polygon/zonotope representation and graph encoding are written
proofs in `docs/research/mean_width_selection.md`, not assumed formal ports.
-/

@[expose] public section

namespace OptimizationDynamics.MeanWidthBudget

/-- Rational factor used by the inscribed-circle approximation. -/
noncomputable def factor (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2 + 1)

@[folklore]
theorem factor_pos {n : ℕ} (hn : 0 < n) : 0 < factor n := by
  unfold factor
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- The rational inradius factor is below the exact first-edge squared
distance `N²/(N²+1)`; no trigonometric oracle is needed. -/
@[folklore]
theorem factor_sq_le (n : ℕ) :
    factor n ^ 2 ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) := by
  unfold factor
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_pow]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((n : ℝ) ^ 2)]

/-- Exact relative excess of the reciprocal factor. -/
@[folklore]
theorem reciprocal_excess {n : ℕ} (hn : 0 < n) :
    1 / factor n - 1 = 1 / (2 * (n : ℝ) ^ 2) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  unfold factor
  field_simp
  ring

/-- A two-receiver example has singleton price one and joint price `8/5`.
No nonnegative perimeter multiplier exposes cardinality one. -/
@[main_result, folklore]
theorem cardinality_one_unsupported (penalty : ℝ) :
    min 0 ((8 / 5 : ℝ) * penalty - 2) < penalty - 1 := by
  by_cases h : penalty ≤ 1
  · have hb : (8 / 5 : ℝ) * penalty - 2 < penalty - 1 := by nlinarith
    exact (min_le_right _ _).trans_lt hb
  · have hb : (0 : ℝ) < penalty - 1 := by linarith
    exact (min_le_left _ _).trans_lt hb

/-- A feasible lower certificate and relative geometric sandwich imply a
guarantee for the selected discrete object against every competitor. -/
@[main_result, folklore]
theorem selection_certificate {ι : Type*} (truth approximate reward : ι → ℝ)
    (penalty lower epsilon c : ℝ) (chosen : ι)
    (hc : 0 < c) (hpenalty : 0 ≤ penalty)
    (houter : ∀ i, approximate i ≤ truth i)
    (hinner : ∀ i, c * truth i ≤ approximate i)
    (hdual : ∀ i, lower ≤ penalty * approximate i - reward i)
    (hwidth : penalty * approximate chosen / c - reward chosen - lower ≤ epsilon)
    (i : ι) : penalty * truth chosen - reward chosen ≤
      penalty * truth i - reward i + epsilon := by
  have hu : penalty * truth chosen ≤ penalty * approximate chosen / c := by
    apply (le_div_iff₀ hc).mpr
    have h := mul_le_mul_of_nonneg_left (hinner chosen) hpenalty
    nlinarith
  have hl := (hdual i).trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (houter i) hpenalty) (reward i))
  linarith

end OptimizationDynamics.MeanWidthBudget
