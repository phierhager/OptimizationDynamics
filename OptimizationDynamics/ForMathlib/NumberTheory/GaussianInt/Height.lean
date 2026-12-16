/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Coordinate height of primitive anchored Gaussian frames

Height means the maximum absolute integer coordinate of one point. A finite
Bézout identity makes a Gaussian frame primitive. Every complex similarity
carrying that frame to another integer frame then has a Gaussian-integer
multiplier, which cannot decrease any point's coordinate height.

The minimization domain fixes the anchor at zero and requires integer
coordinates. The conclusion is not a total-storage or wire-length bound;
zero coordinates and global scale metadata matter for those resources.
-/

@[expose] public section

open scoped BigOperators

namespace GaussianInt

/-- Maximum absolute integer coordinate, measured relative to the anchor. -/
def coordHeight (z : GaussianInt) : ℤ := max |z.re| |z.im|

private theorem coordHeight_nonneg (z : GaussianInt) : 0 ≤ coordHeight z :=
  (abs_nonneg z.re).trans (le_max_left _ _)

private theorem coordHeight_mul_le (a z : GaussianInt) :
    coordHeight (a * z) ≤ (|a.re| + |a.im|) * coordHeight z := by
  have hr : |z.re| ≤ coordHeight z := le_max_left _ _
  have hi : |z.im| ≤ coordHeight z := le_max_right _ _
  apply max_le
  · calc
      _ = |a.re * z.re + -(a.im * z.im)| := by
        simp only [Zsqrtd.re_mul, neg_mul, one_mul]
      _ ≤ |a.re * z.re| + |-(a.im * z.im)| := abs_add_le _ _
      _ = |a.re| * |z.re| + |a.im| * |z.im| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ |a.re| * coordHeight z + |a.im| * coordHeight z :=
        add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
      _ = _ := by ring
  · calc
      _ = |a.re * z.im + a.im * z.re| := rfl
      _ ≤ |a.re * z.im| + |a.im * z.re| := abs_add_le _ _
      _ = |a.re| * |z.im| + |a.im| * |z.re| := by rw [abs_mul, abs_mul]
      _ ≤ |a.re| * coordHeight z + |a.im| * coordHeight z :=
        add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
      _ = _ := by ring

private theorem abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have h : 1 ≤ |x| := by
      have hp : 0 < |x| := abs_pos.mpr hx
      omega
    nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)]

/-- Nonzero Gaussian-integer multiplication cannot decrease coordinate height. -/
@[folklore]
theorem coordHeight_le_mul (a z : GaussianInt) (ha : a ≠ 0) :
    coordHeight z ≤ coordHeight (a * z) := by
  have hn := GaussianInt.norm_nonneg a
  have hp := GaussianInt.norm_pos.mpr ha
  have hlin : |a.re| + |a.im| ≤ a.norm := by
    have hr := abs_le_sq a.re
    have hi := abs_le_sq a.im
    simp only [Zsqrtd.norm]
    nlinarith
  have hm : star a * (a * z) = (a.norm : GaussianInt) * z := by
    rw [Zsqrtd.norm_eq_mul_conj]
    ring
  have hscale : coordHeight ((a.norm : GaussianInt) * z) = a.norm * coordHeight z := by
    simp only [coordHeight, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
      Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero, abs_mul, abs_of_nonneg hn]
    rw [mul_max_of_nonneg _ _ hn]
  have hbound := coordHeight_mul_le (star a) (a * z)
  rw [hm, hscale] at hbound
  simp only [Zsqrtd.re_star, Zsqrtd.im_star, abs_neg] at hbound
  have hh := mul_le_mul_of_nonneg_right hlin (coordHeight_nonneg (a * z))
  exact (mul_le_mul_iff_right₀ hp).mp (hbound.trans hh)

/-- A primitive anchored Gaussian frame simultaneously minimizes every point's
coordinate height among integer frames in its complex similarity orbit. -/
@[main_result, original "Primitive Gaussian height minimization; external priority unresolved"]
theorem primitive_coordinate_height_minimal {ι : Type*} [Fintype ι]
    (q y coefficients : ι → GaussianInt) (alpha : ℂ) (halpha : alpha ≠ 0)
    (hprimitive : ∑ i, coefficients i * q i = 1)
    (hsimilarity : ∀ i, (y i : ℂ) = alpha * (q i : ℂ)) :
    ∀ i, coordHeight (q i) ≤ coordHeight (y i) := by
  let multiplier : GaussianInt := ∑ i, coefficients i * y i
  have hm : (multiplier : ℂ) = alpha := by
    calc
      _ = ∑ i, (coefficients i : ℂ) * (alpha * (q i : ℂ)) := by
        change GaussianInt.toComplex (∑ i, coefficients i * y i) = _
        rw [map_sum]
        simp_rw [map_mul]
        simp_rw [hsimilarity]
      _ = alpha * ∑ i, (coefficients i : ℂ) * (q i : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = alpha * ((∑ i, coefficients i * q i : GaussianInt) : ℂ) := by
        congr 1
        rw [map_sum]
        simp_rw [map_mul]
      _ = alpha := by rw [hprimitive]; simp
  have hnonzero : multiplier ≠ 0 := by
    intro hzero
    apply halpha
    simpa only [hzero, GaussianInt.toComplex_zero] using hm.symm
  intro i
  have hmap : y i = multiplier * q i := by
    apply GaussianInt.toComplex_injective
    simpa only [GaussianInt.toComplex_mul, hm] using hsimilarity i
  rw [hmap]
  exact coordHeight_le_mul multiplier (q i) hnonzero

end GaussianInt
