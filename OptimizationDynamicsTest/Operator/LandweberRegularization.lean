/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.LandweberRegularization

/-!
# Regression tests for Landweber iterative regularization

Exercises `landweber_exact_residual_rate` and `landweber_morozov_terminates` on the scalar
identity operator `K = id` on `ℝ`.
-/

open OptimizationDynamics.Operator.Landweber

section LandweberTests

/-- On `K = id` with `ω = 1 / 2`, exact residual decays as `‖x_k - x*‖ ≤ |x₀ - x*| / √((k+1)/2)`. -/
example (xstar x₀ : ℝ) (k : ℕ) :
    let K := ContinuousLinearMap.id ℝ ℝ
    let x := landweberSeq K (K xstar) (1 / 2) x₀
    ‖K (x k) - K xstar‖ ≤ ‖x₀ - xstar‖ / √((1 / 2 : ℝ) * ((k : ℝ) + 1)) := by
  intro K x
  have hstep : (1 / 2 : ℝ) * ‖K‖ ^ 2 ≤ 1 := by
    have : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [K])
    nlinarith [norm_nonneg K]
  exact landweber_exact_residual_rate K xstar x₀ (by norm_num) hstep k

/-- Finite Morozov termination for `K = id`, `ω = 1 / 2`, `δ = 1`, `τ = 3`. -/
example (xstar x₀ : ℝ) {yδ : ℝ} (hn : ‖yδ - xstar‖ ≤ 1) :
    let K := ContinuousLinearMap.id ℝ ℝ
    ∃ k : ℕ, ‖K (landweberSeq K yδ (1 / 2) x₀ k) - yδ‖ ≤ 3 * 1 := by
  intro K
  have hstep : (1 / 2 : ℝ) * ‖K‖ ^ 2 ≤ 1 := by
    have : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [K])
    nlinarith [norm_nonneg K]
  exact landweber_morozov_terminates K (by norm_num) hstep one_pos (by norm_num) hn

end LandweberTests
