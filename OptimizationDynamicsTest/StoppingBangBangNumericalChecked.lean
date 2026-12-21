/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.OptimalStopping
import OptimizationDynamics.OptimalControl.BangBang
import OptimizationDynamics.OptimalControl.NumericalControl
import Mathlib.Tactic.NormNum

/-! # Tests for optimal stopping, bang-bang control, and numerical optimal control

Concrete non-vacuous checks for `13.32` (`OptimalStopping`), `13.33` (`BangBang`), and
`13.34` (`NumericalControl`), plus `#print axioms` audits for every `@[main_result]` declaration.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace OptimizationDynamicsTest.StoppingBangBangNumericalChecked

open OptimizationDynamics.OptimalControl

/-! ### 1. Optimal stopping (`13.32`) -/

/-- One-dimensional free-boundary smooth-fit sanity check:
`u(x) = exp x` on `(-∞, 1)` matched to `g(x) = exp 1 * x` on `[1, ∞)` with `r = 1/2, μ = 0, σ = 1`
satisfies `½ u'' - ½ u = 0`, `u(1) = g(1)`, `u'(1) = g'(1)`, `u ≥ g`, and `½ g'' - ½ g ≤ 0`
for `x > 1`. -/
example :
    let V := freeBoundaryCandidate 1 Real.exp (fun x : ℝ ↦ Real.exp 1 * x)
    (∀ x, HasDerivAt V (if x < 1 then Real.exp x else Real.exp 1) x) ∧
      (∀ x, Real.exp 1 * x ≤ V x) := by
  have h := free_boundary_smooth_fit_vi 1 (1 / 2) 0 1
    Real.exp (fun x ↦ Real.exp 1 * x)
    Real.exp (fun _ ↦ Real.exp 1)
    Real.exp (fun _ ↦ 0)
    Real.hasDerivAt_exp
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul (Real.exp 1))
    (fun x _ ↦ Real.hasDerivAt_exp x)
    (fun x _ ↦ hasDerivAt_const x (Real.exp 1))
    (by simp) (by simp)
    (fun x _ ↦ by
      have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg 1)
      have h3 : Real.exp 1 * Real.exp (x - 1) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      linarith)
    (fun x _ ↦ by ring)
    (fun x hx ↦ by
      have : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith)
  exact ⟨h.1, h.2.1⟩

/-! ### 2. Bang-bang control (`13.33`) -/

/-- Extreme points of the unit box `[0, 1]^2` are its 4 vertices. -/
example :
    Set.extremePoints ℝ (boxControlSet (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) =
      boxVertices (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :=
  extremePoints_boxControlSet (fun _ ↦ by norm_num)

/-- Nontrivial exponential polynomial `e^{0·t} - e^{1·t}` has strictly fewer than 2 real zeros. -/
example (S : Finset ℝ)
    (hS : ∀ t ∈ S, (∑ i : Fin 2, (![1, -1] i) * Real.exp ((![0, 1] i) * t)) = 0) :
    S.card < 2 :=
  exp_sum_zeros_card_lt ![0, 1] ![1, -1]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    ⟨0, by simp⟩ S hS

/-! ### 3. Direct and indirect numerical optimal control (`13.34`) -/

/-- Exact Newton step for `R(p) = p^2 - 1` around `p* = 1` converges quadratically. -/
example : Tendsto (fun k ↦ (newtonShootingStep (fun p : ℝ ↦ p ^ 2 - 1)
      (fun p ↦ (2 * p)⁻¹ • ContinuousLinearMap.id ℝ ℝ))^[k] (1.1 : ℝ)) atTop (𝓝 1) := by
  have h := indirect_shooting_newton_convergence
    (P := ℝ)
    (fun p ↦ p ^ 2 - 1)
    (fun p ↦ (2 * p) • ContinuousLinearMap.id ℝ ℝ)
    (fun p ↦ (2 * p)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (p_star := 1) (by norm_num)
    (β := 1) (L_R := 2) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun p hp ↦ by
      have hge : 3 / 4 ≤ p := by
        have := Metric.mem_closedBall.mp hp; rw [Real.dist_eq, abs_le] at this; linarith
      ext; simp; field_simp [show p ≠ 0 by linarith])
    (fun p hp ↦ by
      have hge : 3 / 4 ≤ p := by
        have := Metric.mem_closedBall.mp hp; rw [Real.dist_eq, abs_le] at this; linarith
      have hpos : 0 < 2 * p := by linarith
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
      calc (2 * p)⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ ≤ 1 := by norm_num)
    (fun p _ ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
      have : (1 ^ 2 - 1) - (p ^ 2 - 1) - 2 * p * (1 - p) = (1 - p) ^ 2 := by ring
      rw [this, abs_of_nonneg (sq_nonneg _), sq_abs]
      nlinarith [sq_nonneg (1 - p)])
    (p₀ := 1.1) (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num)
  exact h.2.2

/-! ### 4. Axiom audits -/

#print axioms OptimizationDynamics.OptimalControl.snell_envelope_supermartingale
#print axioms OptimizationDynamics.OptimalControl.snell_envelope_least_supermartingale
#print axioms OptimizationDynamics.OptimalControl.snell_envelope_stopped_martingale
#print axioms OptimizationDynamics.OptimalControl.snell_envelope_optimal_stopping_attainment
#print axioms OptimizationDynamics.OptimalControl.snell_envelope_condexp_optimality
#print axioms OptimizationDynamics.OptimalControl.continuous_time_vi_verification
#print axioms OptimizationDynamics.OptimalControl.continuous_time_vi_verification_of_supermartingale
#print axioms OptimizationDynamics.OptimalControl.free_boundary_smooth_fit_vi
#print axioms OptimizationDynamics.OptimalControl.ltv_hamiltonian_max_extreme_point
#print axioms OptimizationDynamics.OptimalControl.ltv_bang_bang_principle_polytope
#print axioms OptimizationDynamics.OptimalControl.ltv_bang_bang_principle_box
#print axioms OptimizationDynamics.OptimalControl.ltv_reachable_set_compact_convex
#print axioms OptimizationDynamics.OptimalControl.ltv_boundary_maximum_principle
#print axioms OptimizationDynamics.OptimalControl.ltv_optimal_control_bang_bang_and_unique
#print axioms OptimizationDynamics.OptimalControl.ltv_switching_times_unique_of_normal
#print axioms OptimizationDynamics.OptimalControl.exp_sum_zeros_card_lt
#print axioms OptimizationDynamics.OptimalControl.euler_state_error_le
#print axioms OptimizationDynamics.OptimalControl.euler_bolza_cost_error_le
#print axioms OptimizationDynamics.OptimalControl.direct_transcription_value_convergence
#print axioms OptimizationDynamics.OptimalControl.direct_transcription_strong_accumulation
#print axioms OptimizationDynamics.OptimalControl.indirect_shooting_sensitivity
#print axioms OptimizationDynamics.OptimalControl.indirect_shooting_newton_convergence

end OptimizationDynamicsTest.StoppingBangBangNumericalChecked
