/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Nat.Size

public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Height

/-!
# Finite Gaussian searches under a coordinate bit budget

A nonzero Gaussian integer constrains multipliers that preserve its maximum
coordinate bit length. With `extra` additional bits the multiplier norm is
less than `2 * (2^(extra+1))^2`. Applied to a maximal-size point, this bounds
all multipliers of an integer frame in a bit-height budget. Primitive frame
similarities have Gaussian multipliers by their Bézout identity.

The norm/maximum-coordinate estimates and binary-size bounds are classical.
The finite-search application is a locally derived resource statement; its
external mathematical priority is unresolved. No bound for arbitrary
compressed encodings or unrestricted optimization algorithms is asserted.
-/

@[expose] public section

namespace GaussianInt

private theorem height_nonneg (z : GaussianInt) : 0 ≤ coordHeight z :=
  (abs_nonneg z.re).trans (le_max_left _ _)

private theorem height_sq_le_norm (z : GaussianInt) : (coordHeight z) ^ 2 ≤ z.norm := by
  rcases le_total |z.re| |z.im| with h | h
  · rw [coordHeight, max_eq_right h, sq_abs]
    simp only [Zsqrtd.norm]
    nlinarith [sq_nonneg z.re]
  · rw [coordHeight, max_eq_left h, sq_abs]
    simp only [Zsqrtd.norm]
    nlinarith [sq_nonneg z.im]

private theorem norm_le_two_height_sq (z : GaussianInt) : z.norm ≤ 2 * (coordHeight z) ^ 2 := by
  have hr : |z.re| ≤ coordHeight z := le_max_left _ _
  have hi : |z.im| ≤ coordHeight z := le_max_right _ _
  have hn := height_nonneg z
  have h1 := mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hn (abs_nonneg z.re))
  have h2 := mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hn (abs_nonneg z.im))
  simp only [Zsqrtd.norm]
  nlinarith [sq_abs z.re, sq_abs z.im]

private theorem norm_lt_of_height_lt_mul (a z : GaussianInt) (k : ℤ)
    (hz : z ≠ 0)
    (hbudget : coordHeight (a * z) < k * coordHeight z) : a.norm < 2 * k ^ 2 := by
  have hp := GaussianInt.norm_pos.mpr hz
  have hn := height_nonneg (a * z)
  have hh := height_nonneg z
  have hsq : (coordHeight (a * z)) ^ 2 < (k * coordHeight z) ^ 2 := by
    have hm := mul_pos (sub_pos.mpr hbudget)
      (by nlinarith : 0 < k * coordHeight z + coordHeight (a * z))
    nlinarith
  have hu := norm_le_two_height_sq (a * z)
  have hl := mul_le_mul_of_nonneg_left (height_sq_le_norm z) (by positivity : 0 ≤ 2 * k ^ 2)
  rw [Zsqrtd.norm_mul] at hu
  have hfinal : a.norm * z.norm < (2 * k ^ 2) * z.norm := by nlinarith
  exact (mul_lt_mul_iff_left₀ hp).mp (by simpa only [mul_comm] using hfinal)

private theorem size_budget {m n extra : ℕ} (hn : 0 < n)
    (hsize : m.size ≤ n.size + extra) : m < 2 ^ (extra + 1) * n := by
  have hp := Nat.size_pos.mpr hn
  have hl : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    m < 2 ^ (n.size + extra) := Nat.size_le.mp hsize
    _ = 2 ^ (extra + 1) * 2 ^ (n.size - 1) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (extra + 1) * n := Nat.mul_le_mul_left _ hl

/-- Bit length of the largest absolute integer coordinate. -/
def coordSize (z : GaussianInt) : ℕ := (coordHeight z).natAbs.size

/-- A coordinate bit budget gives a complete finite bound on Gaussian multipliers. -/
@[main_result, original "Finite coordinate-bit-budget search; \
  classical norm bounds, priority unresolved"]
theorem norm_lt_of_coordSize_budget (a z : GaussianInt) (extra : ℕ) (hz : z ≠ 0)
    (hbudget : coordSize (a * z) ≤ coordSize z + extra) :
    a.norm < 2 * ((2 : ℤ) ^ (extra + 1)) ^ 2 := by
  have hn := height_nonneg (a * z)
  have hh := height_nonneg z
  have hpos : 0 < coordHeight z := by
    have hp := GaussianInt.norm_pos.mpr hz
    have hu := norm_le_two_height_sq z
    nlinarith
  have hnpos : 0 < (coordHeight z).natAbs := by
    have hc : (0 : ℤ) < ((coordHeight z).natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs, abs_of_nonneg hh] using hpos
    exact_mod_cast hc
  have hb := size_budget hnpos hbudget
  have hc : (coordHeight (a * z)).natAbs < 2 ^ (extra + 1) * (coordHeight z).natAbs := hb
  have hcast : ((coordHeight (a * z)).natAbs : ℤ) <
      (2 : ℤ) ^ (extra + 1) * ((coordHeight z).natAbs : ℤ) := by
    exact_mod_cast hc
  simp only [Int.natCast_natAbs, abs_of_nonneg hn, abs_of_nonneg hh] at hcast
  exact norm_lt_of_height_lt_mul a z _ hz hcast

end GaussianInt
