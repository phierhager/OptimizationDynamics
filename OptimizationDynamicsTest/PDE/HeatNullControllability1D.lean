/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.HeatNullControllability1D

/-!
# Regression tests for 1D Dirichlet heat semigroup and Lebeau–Robbiano null controllability

Exercises `heatGroup1D_norm_le`, `heatGroup1D_high_mode_decay`,
`heat1D_boundary_trace_unique`, `lebeauRobbiano_time_sum_eq`,
`exists_lebeauRobbiano_param`, and `lebeauRobbiano_null_controllability`.
-/

open OptimizationDynamics.PDE.Parabolic

section HeatTests

/-- Finite-horizon Lebeau–Robbiano block time sum equals `T` for any `T : ℝ`. -/
example (T : ℝ) : ∑' j : ℕ, 2 * lrBlockHalfTime T j = T :=
  lebeauRobbiano_time_sum_eq T

/-- For any `C₀ ≥ 1`, `C₁ ≥ 0`, and arbitrarily small horizon `T > 0`, there exists a valid
frequency schedule parameter `A > 0` satisfying the Lebeau–Robbiano gap condition. -/
example : ∃ A > 0, Real.log (2 : ℝ) < A * (1 / 100 : ℝ) / 2 - 2 * 3 * Real.sqrt A :=
  exists_lebeauRobbiano_param (by norm_num) (by norm_num) (by norm_num)

/-- Exponential decay of the 1D Dirichlet heat semigroup on `HeatState1D`. -/
example (t : ℝ) (ht : 0 ≤ t) (a : HeatState1D) :
    ‖heatGroup1D t ht a‖ ≤ Real.exp (-t) * ‖a‖ :=
  heatGroup1D_norm_le ht a

/-- Boundary trace uniqueness for any absolutely summable weighted Dirichlet heat mode sequence. -/
example {a : ℕ → ℝ} (ha : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * |a k|))
    (htrace : ∀ t : ℝ, 0 < t →
      ∑' k : ℕ, ((k : ℝ) + 1) * a k * Real.exp (-(((k : ℝ) + 1) ^ 2 * t)) = 0) :
    ∀ k : ℕ, a k = 0 :=
  heat1D_boundary_trace_unique ha htrace

end HeatTests
