/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LargeDeviationsCramer

/-! # Tests for Cramér's Large Deviations Theorem on `ℝ`

Verifies exact closed-form rate functions for standard Gaussian `N(0, 1)`, fair Bernoulli
`Ber(1/2)` (binary KL divergence `log 2 - H(x)`), and unit Exponential `Exp(1)`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.Probability.LargeDeviationsCramer

namespace OptimizationDynamicsTest.Probability.LargeDeviationsCramer

/-- Exact standard Gaussian rate function `I(x) = x² / 2`. -/
theorem std_gaussian_rate (x : ℝ) :
    (⨆ θ : ℝ, θ * x - (0 * θ + 1 ^ 2 * θ ^ 2 / 2)) = x ^ 2 / 2 := by
  have h := gaussian_rate_eq (m := 0) (σ := 1) (x := x) one_pos
  norm_num at h ⊢; exact h

/-- Exact fair Bernoulli rate function at `x = 3/4`: `(3/4) log(3/2) + (1/4) log(1/2)`. -/
theorem fair_bernoulli_rate_three_quarters :
    (⨆ θ : ℝ, θ * (3 / 4 : ℝ) - Real.log (1 - 1 / 2 + 1 / 2 * Real.exp θ)) =
      (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
  have h := bernoulli_rate_eq (p := 1 / 2) (x := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- Exact unit Exponential rate function vanishes at mean `x = 1` and equals `1 - log 2` at `2`. -/
theorem unit_exponential_rate_checks :
    (⨆ θ : {t : ℝ // t < 1}, θ.1 * 1 + Real.log (1 - θ.1 / 1)) = 0 ∧
    (⨆ θ : {t : ℝ // t < 1}, θ.1 * 2 + Real.log (1 - θ.1 / 1)) = 1 - Real.log 2 := by
  refine ⟨?_, ?_⟩
  · have h := exponential_rate_eq (lam := 1) (x := 1) one_pos one_pos
    simpa using h
  · have h := exponential_rate_eq (lam := 1) (x := 2) one_pos (by norm_num)
    norm_num at h ⊢; exact h

end OptimizationDynamicsTest.Probability.LargeDeviationsCramer
