/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime

/-! # Tests for Tanaka's Formula, Brownian Local Time & Occupation Time

Instantiates `tanaka_expected_local_time_zero` at `t = 2π` (`E[L_{2π}^0] = 1`),
`tanakaMoll_second_integral_eq_two`, `tanakaMoll_approx_abs`, and
`tanakaMoll_second_tail_integral`.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.TanakaLocalTime

/-- Exact expected Brownian local time at `t = 2π`: `E[L_{2π}^0] = 1`. -/
theorem expected_local_time_two_pi :
    (1 / 2 : ℝ) * ∫ w : ℝ, |w| ∂(gaussianReal 0 (Real.toNNReal (2 * Real.pi))) = 1 := by
  have h := tanaka_expected_local_time_zero (Real.toNNReal (2 * Real.pi))
  rw [Real.coe_toNNReal _ (by positivity), div_self (by positivity), Real.sqrt_one] at h
  exact h

/-- Exact unit-2 Dirac mass of `tanakaMollSecond 3 1`. -/
theorem moll_second_mass_two :
    ∫ x : ℝ, tanakaMollSecond 3 1 x = 2 :=
  tanakaMoll_second_integral_eq_two 3 one_pos

/-- Exact uniform error bound `0 ≤ φ_{1/10}(x) - |x - 3| ≤ 1/10`. -/
theorem moll_uniform_tenth (x : ℝ) :
    0 ≤ tanakaMoll 3 (1 / 10) x - |x - 3| ∧ tanakaMoll 3 (1 / 10) x - |x - 3| ≤ 1 / 10 :=
  tanakaMoll_approx_abs 3 (by norm_num) x

/-- Exact tail mass outside `(-∞, 1]` at `a = 0, ε = 1, δ = 1`. -/
theorem moll_second_tail_one :
    ∫ x in Set.Ioi (1 : ℝ), tanakaMollSecond 0 1 x = 1 - 1 / Real.sqrt 2 := by
  have h := tanakaMoll_second_tail_integral 0 one_pos one_pos
  norm_num at h ⊢
  exact h

end OptimizationDynamicsTest.OptimalControl.TanakaLocalTime
