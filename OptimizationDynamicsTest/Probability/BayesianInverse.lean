/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.BayesianInverse

/-!
# Regression tests for Bayesian inverse problems

Exercises `gaussian_conjugate_square_completion`, `gaussPostMean_zero_eq_tikhonovSol`,
`hellingerDist_self`, and `stuart_hellinger_wellposed`.
-/

open MeasureTheory ProbabilityTheory OptimizationDynamics.InverseProblems.Bayesian

section BayesianInverseTests

/-- Concrete 1D Gaussian conjugate square-completion check for `m₀ = 0`, `v₀ = 1`, `vN = 1`,
`k = 1`: `v_post = 1/2`, `m_post = y/2`. -/
example (y x : ℝ) :
    x ^ 2 / 2 + (x - y) ^ 2 / 2 = (x - y / 2) ^ 2 + y ^ 2 / 4 := by
  have h := gaussian_conjugate_square_completion (m₀ := 0) (k := 1) (y := y)
    (v₀ := 1) (vN := 1) one_ne_zero one_ne_zero x
  have hvp : (gaussPostVar 1 1 1 : ℝ) = 1 / 2 := by
    unfold gaussPostVar; norm_num
  have hmp : gaussPostMean 0 1 1 1 y = y / 2 := by
    unfold gaussPostMean; rw [hvp]; norm_num; ring
  dsimp only at h
  rw [hvp, hmp] at h
  norm_num at h ⊢
  linarith

/-- Zero-mean Gaussian posterior mean matches `tikhonovSol` for `K = id : ℝ →L[ℝ] ℝ`, `α = 1`. -/
example (y : ℝ) :
    gaussPostMean 0 1 1 1 y =
      OptimizationDynamics.InverseProblems.tikhonovSol (ContinuousLinearMap.id ℝ ℝ) one_pos y := by
  have h := gaussPostMean_zero_eq_tikhonovSol (k := 1) (y := y)
    (v₀ := 1) (vN := 1) one_ne_zero one_ne_zero
  simpa using h

/-- Hellinger distance vanishes at identical densities. -/
example (μ₀ : Measure ℝ) (ρ : ℝ → ℝ) : hellingerDist μ₀ ρ ρ = 0 :=
  hellingerDist_self μ₀ ρ

end BayesianInverseTests
