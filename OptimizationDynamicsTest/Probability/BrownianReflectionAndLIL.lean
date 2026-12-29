/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianReflectionAndLIL

/-! # Tests for Brownian Reflection Principle, Arcsine Law & Khintchine LIL

Verifies exact `arcsinePdf_cdf` at `x = 1/2` (`1/2`) and `x = 1` (`1`), exact
`maxPdf_integral_eq_one` at `t = 4`, exact `hitPdf_integral_eq_one` at `a = 1`, and
`lil_exp_tail_summable` at `q = 2, ε = 1/10`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.Probability.BrownianReflectionAndLIL

namespace OptimizationDynamicsTest.Probability.BrownianReflectionAndLIL

/-- Exact normalization of Lévy's arcsine density on `[0, 1]`. -/
theorem arcsine_total_mass : ∫ u in (0 : ℝ)..1, arcsinePdf u = 1 :=
  arcsinePdf_integral_eq_one

/-- Exact arcsine CDF at `x = 1/2`: `P(g_t ≤ t / 2) = 1 / 2`. -/
theorem arcsine_cdf_half : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), arcsinePdf u = 1 / 2 := by
  rw [arcsinePdf_cdf (by norm_num) (by norm_num)]
  have h : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [h, ← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  field_simp [Real.pi_pos.ne']; ring

/-- Exact normalization of `maxPdf 4` and `hitPdf 1`. -/
theorem max_and_hit_normalizations :
    (∫ m in Set.Ioi (0 : ℝ), maxPdf 4 m = 1) ∧
    (∫ t in Set.Ioi (0 : ℝ), hitPdf 1 t = 1) :=
  ⟨maxPdf_integral_eq_one (by norm_num), hitPdf_integral_eq_one one_pos⟩

/-- Geometric-grid `p`-series summability for Khintchine's LIL at `q = 2, ε = 1/10`. -/
theorem lil_tail_summable_check :
    Summable fun n : ℕ ↦ Real.exp (-(lilThreshold 2 (1 / 10) n) ^ 2 / (2 * (2 : ℝ) ^ n)) :=
  lil_exp_tail_summable (by norm_num) (by norm_num)

end OptimizationDynamicsTest.Probability.BrownianReflectionAndLIL
