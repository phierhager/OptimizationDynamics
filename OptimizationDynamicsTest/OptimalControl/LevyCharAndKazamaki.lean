/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.LevyCharAndKazamaki

/-! # Tests for Kazamaki's Criterion, DDS Time Change & Lévy Counterexamples

Instantiates:
1. `kazamaki_exponent_identity` and `kazamaki_lp_holder_bound` at `a = 1/2` (exact `s = 4/3 > 1`,
   `p = 3`, `q = 3/2`).
2. `ddsTime_clock_eq` on `A(t) = t²` giving exact `A(τ_s) = s`, and `ddsTime_linear_clock` on
   `A(t) = 3 * t` giving `τ_s = s / 3`.
3. `zero_qv_drift_not_martingale` at `θ = 1, t = 2`.
4. `compensated_poisson_not_gaussian_at_two_pi` at `λ = 1, t = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.LevyCharAndKazamaki
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.LevyCharAndKazamaki

/-- Exact Kazamaki scaling exponent check at `a = 1/2`: `s = 4/3 > 1`, `p = 3`, `q = 3/2`. -/
theorem kazamaki_half_exponents :
    (1 / ((1 / 2 : ℝ) * (2 - 1 / 2)) = 4 / 3) ∧
    ((2 - 1 / 2 : ℝ) / (1 / 2) = 3) ∧
    ((2 - 1 / 2 : ℝ) / (2 - 2 * (1 / 2)) = 3 / 2) := by
  norm_num

/-- Exact DDS inverse clock identity on the quadratic clock `A(t) = t²` (`s : ℝ≥0`). -/
theorem ddsTime_quadratic_clock (s : ℝ≥0) :
    (ddsTime (fun t : ℝ≥0 ↦ t ^ 2) s) ^ 2 = s :=
  ddsTime_clock_eq (A := fun t : ℝ≥0 ↦ t ^ 2)
    (continuous_pow 2)
    (by simp)
    (fun s ↦ ⟨s + 1, by
      show s < (s + 1) ^ 2
      have h1 : (s : ℝ) < ((s : ℝ) + 1) ^ 2 := by nlinarith [s.coe_nonneg]
      exact h1⟩)
    s

/-- Exact DDS linear clock check on `A(t) = 3 * t`. -/
theorem ddsTime_triple_clock (s : ℝ≥0) :
    ddsTime (fun t : ℝ≥0 ↦ 3 * t) s = s / 3 :=
  ddsTime_linear_clock (by norm_num : (0 : ℝ≥0) < 3) s

/-- Concrete zero-QV drift failure at `θ = 1, t = 2`. -/
theorem zero_qv_drift_example :
    1 < ‖Complex.exp (Complex.I * (((1 : ℝ) * 2 : ℝ) : ℂ) +
      (((1 / 2 : ℝ) * (1 : ℝ) ^ 2 * 2 : ℝ) : ℂ))‖ :=
  zero_qv_drift_not_martingale one_ne_zero (by norm_num)

/-- Concrete compensated Poisson vs Gaussian mismatch at `λ = 1, t = 1, θ = 2π`. -/
theorem compensated_poisson_mismatch_unit :
    ‖Complex.exp ((((1 : ℝ) * 1 : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I) - 1 - 2 * Real.pi * Complex.I))‖ ≠
      Real.exp (-((1 / 2 : ℝ) * (1 * 1) * (2 * Real.pi) ^ 2)) :=
  (compensated_poisson_not_gaussian_at_two_pi zero_lt_one zero_lt_one).2.2

end OptimizationDynamicsTest.OptimalControl.LevyCharAndKazamaki
