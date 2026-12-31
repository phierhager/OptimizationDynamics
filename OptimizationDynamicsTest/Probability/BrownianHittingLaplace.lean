/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianHittingLaplace

/-! # Tests for Brownian Hitting-Time Laplace Transform, Infinite Mean & Arcsine Convolution

Verifies `hitPdf_laplace_eq` at `(a, lam) = (1, 1/2)` (`exp(-1)`) and `(2, 2)` (`exp(-4)`),
`hitPdf_mean_eq_top` at `a = 1`, and `arcsine_last_zero_conv` at `t = 5`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.Probability.BrownianReflectionAndLIL
open OptimizationDynamics.Probability.BrownianHittingLaplace
open MeasureTheory
open scoped NNReal

namespace OptimizationDynamicsTest.Probability.BrownianHittingLaplace

/-- Exact hitting-time Laplace transform at `a = 1, lam = 1/2`: `exp(-1)`. -/
theorem laplace_one_half :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * t) * hitPdf 1 t = Real.exp (-1) := by
  have h := hitPdf_laplace_eq (a := 1) (lam := 1 / 2) one_pos (by norm_num)
  norm_num at h ⊢; exact h

/-- Exact hitting-time Laplace transform at `a = 2, lam = 2`: `exp(-4)`. -/
theorem laplace_two_two :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * hitPdf 2 t = Real.exp (-4) := by
  have h := hitPdf_laplace_eq (a := 2) (lam := 2) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h ⊢; exact h

/-- Infinite mean hitting time at `a = 1`. -/
theorem mean_hit_one_top :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * hitPdf 1 t) = ⊤ :=
  hitPdf_mean_eq_top one_pos

/-- Exact last-zero arcsine convolution at `t = 5`. -/
theorem arcsine_conv_five :
    ∫ s in Set.Ioo (0 : ℝ) 5, (Real.pi * Real.sqrt (s * (5 - s)))⁻¹ = 1 :=
  arcsine_last_zero_conv (by norm_num)

/-- Unconditional hitting-time Laplace transform on `wienerMeasure` at `(a, λ) = (1, 1/2)`. -/
theorem wiener_laplace_one_half :
    ∫ ω : C(ℝ≥0, ℝ),
      (if bmHitTime 1 ω = ⊤ then 0 else Real.exp (-(1 / 2) * (bmHitTime 1 ω).toReal))
      ∂ProbabilityTheory.wienerMeasure = Real.exp (-1) := by
  have h := wiener_hitting_laplace_eq (a := 1) (lam := 1 / 2) one_pos (by norm_num)
  norm_num at h ⊢; exact h

/-- Almost-sure finiteness and infinite mean of `bmHitTime 1` on `wienerMeasure`. -/
theorem wiener_hit_one_finite_inf_mean :
    ProbabilityTheory.wienerMeasure {ω : C(ℝ≥0, ℝ) | bmHitTime 1 ω < ⊤} = 1 ∧
    ∫⁻ ω : C(ℝ≥0, ℝ), bmHitTime 1 ω ∂ProbabilityTheory.wienerMeasure = ⊤ :=
  ⟨wiener_hitting_time_lt_top_ae one_pos, wiener_hitting_mean_eq_top one_pos⟩

end OptimizationDynamicsTest.Probability.BrownianHittingLaplace
