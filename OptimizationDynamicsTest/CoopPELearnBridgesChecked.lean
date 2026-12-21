/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.CoopPursuitApproxLearn
import OptimizationDynamics.Game.Differential.CrossFieldHJBridges
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Verification tests for cooperative differential games, pursuit–evasion, approximation,
learning, and HJI/HJB cross-field bridges (`19.17`–`19.20`, `26.18`–`26.19`) -/

open Set MeasureTheory Filter Topology OptimizationDynamics.OptimalControl
open OptimizationDynamics.DifferentialGame
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamicsTest.CoopPELearnBridgesChecked

/-- Witness (`19.17`): exact 2-player Shapley efficiency and symmetry on an additive game
`v(S) = |S|`. -/
example :
    let v : Finset (Fin 2) → ℝ → ℝ → ℝ := fun S _ _ ↦ (S.card : ℝ)
    ∑ i : Fin 2, dgShapleyValue v 0 0 i = 2 ∧
    dgShapleyValue v 0 0 0 = dgShapleyValue v 0 0 1 := by
  intro v
  have h := coop_dg_shapley_and_dynamic_core_stability v 0 0 0 0
    (fun _ _ ↦ by simp [v]) (fun _ _ _ ↦ 1) (fun _ _ ↦ 0)
    (fun _ ↦ intervalIntegrable_const) (fun _ ↦ by simp)
    ⟨by norm_num [v], fun S ↦ by
      have : S.card ≤ 2 := Finset.card_le_univ S
      simp [v]⟩
    (by simp [v]) (fun S ↦ by simp [v])
  refine ⟨by simpa [v] using h.1, h.2.2.1 0 1 fun S hS ↦ ?_⟩
  have h0 : (0 : Fin 2) ∉ S := fun hh ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS hh)).2).1 rfl
  have h1 : (1 : Fin 2) ∉ S := fun hh ↦ (Finset.mem_erase.mp (hS hh)).1 rfl
  simp [v, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1]

/-- Witness (`19.18`): isotropic linear pursuit–evasion on `ℝ` with `x₀ = 2`, `rₚ = 3`, `rₑ = 1`
satisfies exact capture bound `x(t) ≤ 2 - 2 t`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    let x₀ : ℝ := 2
    let e : ℝ := (‖x₀‖)⁻¹ • x₀
    let u_opt : ℝ → ℝ := fun _ ↦ (-3 : ℝ) • e
    ⟪e, x₀ + ∫ s in 0..t, (u_opt s - (1 : ℝ))⟫_ℝ ≤ 2 - 2 * t := by
  have h := (pursuit_evasion_isotropic_linear_capture_iff (2 : ℝ) (by norm_num)
    (rₚ := 3) (rₑ := 1) (by norm_num) (by norm_num)).1 (by norm_num)
    t ht (fun _ ↦ 1) intervalIntegrable_const (Eventually.of_forall fun _ ↦ by norm_num)
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    using h

/-- Witness (`19.19`): Euler discretization of `ẋ = 0` with step `h = 0.1` satisfies the explicit
exponential Grönwall error bound. -/
example : ∀ k ≤ (5 : ℕ),
    ‖(1 : ℝ) - (fun _ ↦ (1 : ℝ)) k‖ ≤
      ((1 : ℝ) * (0.1 : ℝ) / 1) * (Real.exp (1 * (k : ℝ) * (0.1 : ℝ)) - 1) := by
  intro k hk
  exact (diff_game_euler_trajectory_error_bound (E := ℝ) (U := Unit)
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ ())
    (t₀ := 0) (h := 0.1) (C := 1) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) 5 rfl
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ a b ↦ by simp) k hk).2

/-- Witness (`19.20`): continuous-time fictitious play decay `g(t) ≤ (1 / t) * g(1)` for
`g(t) = 1 / t` on `[1, 2]`. -/
example : ∀ t ∈ Icc (1 : ℝ) 2, (1 / t) ≤ (1 / t) * (1 / 1) :=
  diff_game_continuous_fictitious_play_zero_sum (fun t ↦ 1 / t) (fun t ↦ -1 / t ^ 2)
    (t₀ := 1) (T := 2) zero_lt_one (by norm_num)
    (fun t ht ↦ by
      have hne : t ≠ 0 := by linarith [ht.1]
      convert (hasDerivAt_id' t).inv hne using 1
      ext s; simp [one_div])
    (fun t ht ↦ by
      have hpos : 0 < t := by linarith [ht.1]
      field_simp [hpos.ne']; linarith)

/-- Witness (`26.19`): discrete-time Bellman DP operator monotonicity on `ℝ`. -/
example (V₁ V₂ : ℝ → ℝ) (x : ℝ) (hle : ∀ y, V₁ y ≤ V₂ y)
    (hbdd : BddBelow ((fun u : ℝ ↦ (1 : ℝ) * u ^ 2 + V₁ (x + (1 : ℝ) • u)) '' Icc 0 1)) :
    discreteBellmanOp (fun (_ : ℝ) _ (u : ℝ) ↦ u) (fun _ _ u ↦ u ^ 2) (Icc 0 1) 1 0 V₁ x ≤
      discreteBellmanOp (fun (_ : ℝ) _ (u : ℝ) ↦ u) (fun _ _ u ↦ u ^ 2) (Icc 0 1) 1 0 V₂ x := by
  have h := hjb_time_discretized_bellman_operator_convergence (H := ℝ) (U := ℝ)
    (fun _ _ u ↦ u) (fun _ _ u ↦ u ^ 2) (Icc 0 1) ⟨0, by norm_num⟩ (h := 1) (C := 0) 0
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
  exact h.1 0 V₁ V₂ x hle hbdd

end OptimizationDynamicsTest.CoopPELearnBridgesChecked

open OptimizationDynamics.DifferentialGame in
#print axioms coop_dg_pareto_efficiency_and_idp
open OptimizationDynamics.DifferentialGame in
#print axioms coop_dg_shapley_and_dynamic_core_stability
open OptimizationDynamics.DifferentialGame in
#print axioms pursuit_evasion_barrier_and_lyapunov_capture
open OptimizationDynamics.DifferentialGame in
#print axioms pursuit_evasion_isotropic_linear_capture_iff
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_euler_trajectory_error_bound
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_discrete_value_convergence
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_continuous_fictitious_play_zero_sum
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_potential_gradient_play_convergence
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_dummy_opponent_reduces_to_hjb
open OptimizationDynamics.DifferentialGame in
#print axioms diff_game_hji_saddle_bridges_bellman_and_coupled_hj
open OptimizationDynamics.DifferentialGame in
#print axioms hjb_continuous_value_iff_dpp_and_viscosity
open OptimizationDynamics.DifferentialGame in
#print axioms hjb_time_discretized_bellman_operator_convergence
