/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanUniform

/-!
# Tests for Mertens–Neyman Adaptive Discount Strategies and Uniform Value Theorem

Concrete smoke tests:
1. Puiseux expansion `v(λ) = 1/2 + 2 √λ` (`M = 2, p = 1`) satisfies `|v(λ) - v(μ)| ≤ 2 |√λ - √μ|`.
2. Exact `1/2`-Puiseux step variation bound at `M = 2, L = 4`.
3. Vigeral (2013) value has total variation `≥ 10` on `100` disjoint intervals in `(0, 1/100]`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeyman

open OptimizationDynamics.Game.Stochastic.MertensNeyman

/-- Concrete Puiseux Hölder verification for `v(λ) = 1/2 + 2 √λ`. -/
theorem sqrt_puiseux_holder {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |(1 / 2 + 2 * lam ^ ((1 : ℝ) / 2)) - (1 / 2 + 2 * μ ^ ((1 : ℝ) / 2))| ≤
      2 * |lam ^ ((1 : ℝ) / 2) - μ ^ ((1 : ℝ) / 2)| := by
  have h := puiseux_sum_holder (K := 1) (1 / 2) ![2] ![1] (M := 2) (by norm_num)
    hlam0 hlam1 hμ0 hμ1
  simpa using h

/-- Concrete step variation bound at `M = 2, L = 4`. -/
theorem step_var_m2_l4 {z₁ z₂ : ℝ} (hz₁ : 4 ≤ z₁) (hz₂ : 4 ≤ z₂) :
    |z₁ ^ (-(1 / 2 : ℝ)) - z₂ ^ (-(1 / 2 : ℝ))| ≤
      (1 / 2 : ℝ) * (4 : ℝ) ^ (-(1 + 1 / 2 : ℝ)) * |z₁ - z₂| :=
  puiseux_rpow_step_bound (M := 2) (L := 4) (by norm_num) (by norm_num) hz₁ hz₂

/-- Vigeral (2013) has total variation `≥ 10` on `100` disjoint subintervals of `(0, 1/100]`. -/
theorem vigeral_tv_ge_ten :
    (10 : ℝ) ≤ ∑ k ∈ Finset.range 100,
      |vigeralVal (Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi))) -
       vigeralVal (Real.exp (-((2 * (k : ℝ) + 7 / 2) * Real.pi)))| := by
  have h := (vigeral_unbounded_variation 100).2
  norm_num at h; exact h

end OptimizationDynamics.Test.Game.Stochastic.MertensNeyman
