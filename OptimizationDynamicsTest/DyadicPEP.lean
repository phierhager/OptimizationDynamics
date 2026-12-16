/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.DyadicBracket
public import OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation

/-! Minimum ordinary precision, terminal exceptions and a large sparse power. -/

public section

namespace OptimizationDynamicsTest.DyadicPEP

open OptimizationDynamics.Precision.DyadicBracket
open OptimizationDynamics.ScalarPerturbation.Geometric

/-- Every ordinary dyadic enclosure of the two T=32 bounds at accuracy 2^-10
requires eleven fractional grid bits. This is not a bound for symbolic reals. -/
theorem thirty_two_minimum {a b : ℤ} {q : ℕ}
    (ha : (a : ℚ) / scale q ≤ 91 / 6)
    (hb : (31063 / 2048 : ℚ) ≤ (b : ℚ) / scale q)
    (hw : ((b - a : ℤ) : ℚ) / scale q ≤ 1 / scale 10) : 11 ≤ q := by
  apply precision_minimum (p := 11) (k := 10) (by norm_num) (Or.inr rfl) _ ha hb hw
  intro _
  norm_num [scale]

example : (31061 / 2048 : ℚ) ≤ 91 / 6 ∧
    (31063 / 2048 : ℚ) - 31061 / 2048 = 1 / scale 10 := by norm_num [scale]

/-- The rounded ordinary endpoint still bounds every actual public plan. -/
theorem thirty_two_rounded_upper (p : Plan 32) :
    expectedRegret p ≤ (3883 / 256 : ℝ) := by
  have h := expected_regret_le_closed 29 p
  norm_num [coefficient] at h
  exact h.trans (by norm_num)

/-- One extra bit is genuinely necessary in a terminal zero-bit case. -/
example {a b : ℤ} {q : ℕ} (ha : (a : ℚ) / scale q ≤ 5 / 6)
    (hb : (11 / 8 : ℚ) ≤ (b : ℚ) / scale q)
    (hw : ((b - a : ℤ) : ℚ) / scale q ≤ 1 / scale 0) : 1 ≤ q := by
  apply precision_minimum (p := 1) (k := 0) (by norm_num) (Or.inr rfl) _ ha hb hw
  intro _
  norm_num [scale]

/-- A billion-round certificate is checked without expanding its huge power. -/
theorem billion_sparse_enclosure :
    (2999999995 : ℚ) / 6 + 7 / (3 * scale 333333334) ≤
      (9223372021482489079908706987 : ℚ) / scale 64 := by
  apply (sparse_upper_iff 2999999995 9223372021482489079908706987 7 64 333333334).mpr
  have hp : (2 : ℚ) ^ 68 ≤ (2 : ℚ) ^ 333333334 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbudget : 6 * (9223372021482489079908706987 : ℚ) -
      (2999999995 : ℚ) * scale 64 = 2 := by norm_num [scale]
  simp only [Int.cast_ofNat]
  rw [hbudget]
  change 2 * 7 * (2 : ℚ) ^ 64 ≤ 2 * (2 : ℚ) ^ 333333334
  have hs : 2 * 7 * (2 : ℚ) ^ 64 ≤ 2 * (2 : ℚ) ^ 68 := by norm_num
  exact hs.trans (mul_le_mul_of_nonneg_left hp (by norm_num))

end OptimizationDynamicsTest.DyadicPEP
