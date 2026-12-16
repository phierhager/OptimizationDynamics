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
