/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Complex.Exponential

/-! # A native cubic remainder for the imaginary exponential

The native exponential-series remainder, specialized to order three, controls
the characteristic-function quadratic approximation without a new series proof.
-/

@[expose] public section

namespace Complex

/-- The native exponential remainder gives a cubic error for the imaginary
exponential's quadratic approximation on the original unit interval. -/
theorem norm_exp_mul_I_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖exp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have hz : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
  have h := exp_bound hz (n := 3) (by norm_num)
  have hp : (∑ k ∈ Finset.range 3, ((x : ℂ) * I) ^ k / k.factorial) =
      1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, mul_pow, I_sq, sub_eq_add_neg, neg_div]
  rw [hp] at h
  norm_num at h
  nlinarith [show 0 ≤ |x| ^ 3 by positivity]

end Complex

namespace Real

/-- The native quadratic exponential remainder controls the error when the
quadratic characteristic factor is compensated by its inverse exponential. -/
theorem abs_exp_mul_one_sub_sub_one_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |exp q * (1 - q) - 1| ≤ 2 * q ^ 2 := by
  have hr := abs_exp_sub_one_sub_id_le (show |q| ≤ 1 by simpa only [abs_of_nonneg hq])
  have hs : |1 - q| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hq1)]
    exact sub_le_self _ hq
  calc
    _ = |(exp q - 1 - q) * (1 - q) - q ^ 2| := by congr 1; ring
    _ ≤ |exp q - 1 - q| * |1 - q| + q ^ 2 := by
      calc
        _ ≤ |(exp q - 1 - q) * (1 - q)| + |q ^ 2| := abs_sub _ _
        _ = _ := by
          congr 1
          · exact abs_mul _ _
          · exact abs_of_nonneg (sq_nonneg q)
    _ ≤ q ^ 2 * 1 + q ^ 2 := add_le_add
      (mul_le_mul hr hs (abs_nonneg _) (sq_nonneg _)) le_rfl
    _ = _ := by ring

end Real
