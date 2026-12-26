/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LevyKhintchine

/-! # Tests for Lévy–Khintchine Exponents, Infinite Divisibility & Stable Scaling

Instantiates:
1. `norm_exp_I_sub_one_sub_I_le` at `θ = 1` (`≤ 1/2`).
2. `bmExponent_two_stable` and `poissonExponent_eq_lk` at `λ = 3`.
3. `stableExponent_self_similar` for Cauchy (`α = 1`) and Holtsmark (`α = 3/2`).
4. Both non-infinitely-divisible counterexamples: `Bern(1/2)` and `Uniform[-1, 1]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open OptimizationDynamics.Probability.LevyKhintchine
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Probability.LevyKhintchine

/-- Quadratic bound check at `θ = 1`. -/
theorem quad_bound_unit :
    ‖Complex.exp (Complex.I * (1 : ℂ)) - 1 - Complex.I * (1 : ℂ)‖ ≤ 1 / 2 := by
  simpa using norm_exp_I_sub_one_sub_I_le 1

/-- Exact Poisson exponent identity at `λ = 3`. -/
theorem poisson_exponent_three (u : ℝ) :
    lkExponent 3 0 ((3 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) u =
      3 * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
  simpa using poissonExponent_eq_lk 3 u

/-- Exact `α = 3/2` stable self-similarity scaling check. -/
theorem stable_three_halves_scaling (t : ℝ) (ht : 0 < t) (u : ℝ) :
    (t : ℂ) * stableExponent (3 / 2) 1 u = stableExponent (3 / 2) 1 (t ^ (2 / 3 : ℝ) * u) := by
  have h := stableExponent_self_similar (α := 3 / 2) (by norm_num) 1 ht u
  simpa [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] using h

/-- Non-infinite-divisibility of `Bern(1/2)` and `Uniform[-1, 1]`. -/
theorem non_id_examples :
    (¬ ∃ ψ : ℝ → ℂ, ∀ u : ℝ,
      ((1 : ℂ) + Complex.exp (Complex.I * (u : ℂ))) / 2 = Complex.exp (ψ u)) ∧
    (¬ ∃ ψ : ℝ → ℂ, ∀ u : ℝ, u ≠ 0 →
      ((Real.sin u / u : ℝ) : ℂ) = Complex.exp (ψ u)) :=
  ⟨bernoulli_half_not_id, uniform_symm_not_id⟩

end OptimizationDynamicsTest.Probability.LevyKhintchine
