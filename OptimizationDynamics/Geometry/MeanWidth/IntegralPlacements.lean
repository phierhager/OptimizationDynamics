/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Analysis.Real.Sqrt

/-!
# Integral chords from equal-norm Gaussian squares

The classical equal-norm chord identity recognizes placements whose edge
lengths remain exact at every integral scale, including all dyadic scales.
This file proves the local arithmetic identity; it does not claim a new
integral-point construction or a formal proof of a quota-selection program.
Input coordinate heights and the integer scale still have to be represented.
-/

@[expose] public section

namespace OptimizationDynamics.MeanWidth.IntegralPlacements

/-- Squaring two equal-norm planar vectors gives an integral determinant
formula for their squared chord length. -/
@[folklore]
theorem square_chord_squared (a b c d : ℝ)
    (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    ((a ^ 2 - b ^ 2) - (c ^ 2 - d ^ 2)) ^ 2 + (2 * a * b - 2 * c * d) ^ 2 =
      4 * (a * d - b * c) ^ 2 := by
  calc
    _ = 4 * (a * d - b * c) ^ 2 + (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)) ^ 2 := by
      ring
    _ = _ := by rw [hnorm]; ring

/-- The equal-norm squared vectors have chord length twice the absolute
determinant of the original vectors. -/
@[folklore]
theorem square_chord_length (a b c d : ℝ)
    (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    Real.sqrt (((a ^ 2 - b ^ 2) - (c ^ 2 - d ^ 2)) ^ 2 +
      (2 * a * b - 2 * c * d) ^ 2) = 2 * |a * d - b * c| := by
  rw [square_chord_squared a b c d hnorm]
  calc
    _ = Real.sqrt ((2 * (a * d - b * c)) ^ 2) := by congr 1; ring
    _ = _ := by rw [Real.sqrt_sq_eq_abs, abs_mul]; norm_num

/-- Every integer scale, hence every dyadic precision, rounds these integer
chords exactly. No fractional edge-precision bits are needed for this class. -/
@[main_result, folklore]
theorem integer_chord_floor (a b c d scale : ℤ)
    (hnorm : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    ⌊(scale : ℝ) * Real.sqrt
      ((((a : ℝ) ^ 2 - (b : ℝ) ^ 2) - ((c : ℝ) ^ 2 - (d : ℝ) ^ 2)) ^ 2 +
        (2 * (a : ℝ) * b - 2 * (c : ℝ) * d) ^ 2)⌋ = scale * (2 * |a * d - b * c|) := by
  have hr : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
    exact_mod_cast hnorm
  rw [square_chord_length _ _ _ _ hr]
  have hi : (2 : ℝ) * |(a : ℝ) * d - (b : ℝ) * c| = ((2 * |a * d - b * c| : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hi, ← Int.cast_mul, Int.floor_intCast]

end OptimizationDynamics.MeanWidth.IntegralPlacements
