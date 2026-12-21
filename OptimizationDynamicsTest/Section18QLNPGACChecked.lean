/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.MultiAgentQLearning
import OptimizationDynamics.Game.Stochastic.MultiAgentNPG
import OptimizationDynamics.Game.Stochastic.MultiAgentActorCritic

/-!
# Verification tests for Section 18 (`18.01, 18.02, 18.03, 18.04, 18.06, 18.07`)

Concrete non-vacuous witnesses and `#print axioms` checks for all 14 `@[main_result]` theorems
covering independent, minimax, Nash, and correlated Q-learning, multi-agent natural policy
gradient, and networked decentralized multi-agent actor–critic.
-/

open Finset MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.MARL
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamicsTest.Section18QLNPGAC

/-- Witness 1 (`18.01`): Matching Pennies greedy best-response updates cycle with period 4 and
constant Nash gap `2`. -/
theorem test_independent_q_cycle_witness :
    let u : Bool → Bool → ℝ := fun a b ↦ if a = b then -1 else 1
    let step : Bool × Bool → Bool × Bool := fun ⟨a, b⟩ ↦ (b, !a)
    let traj : ℕ → Bool × Bool := fun t ↦ step^[t] (false, false)
    traj 4 = traj 0 ∧ traj 1 ≠ traj 0 ∧
      max (u (traj 0).1 (traj 0).2 - u (traj 0).2 (traj 0).2)
        (u (traj 0).1 (!(traj 0).1) - u (traj 0).1 (traj 0).2) = 2 := by
  have h := independent_q_learning_nonconvergence_witness
  exact ⟨h.1 0, h.2.1 0, h.2.2 0⟩

/-- Witness 2 (`18.04`): the correlated-equilibrium polytope of a 2-player, 2-action zero-sum
stage game is convex and compact. -/
theorem test_correlated_q_polytope_witness :
    let Q : Fin 2 → (Fin 2 → Bool) → ℝ := fun i a ↦
      if i = 0 then (if a 0 = a 1 then -1 else 1) else (if a 0 = a 1 then 1 else -1)
    Convex ℝ (cePolytope Q) ∧ IsCompact (cePolytope Q) := by
  let Q : Fin 2 → (Fin 2 → Bool) → ℝ := fun i a ↦
    if i = 0 then (if a 0 = a 1 then -1 else 1) else (if a 0 = a 1 then 1 else -1)
  let C : Set ((Fin 2 → Bool) → ℝ) := {fun _ ↦ (1 / 4 : ℝ)}
  have h := correlated_q_learning_operator_contraction (ι := Fin 2) (S := Unit)
    (A := fun _ ↦ Bool) Q C ⟨fun _ ↦ 1 / 4, rfl⟩
    (fun ν hν ↦ by
      subst hν
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      simp)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (γ := 0) (p := 2) le_rfl le_rfl (fun _ ↦ 0) (by ext k; simp)
  exact ⟨h.1, h.2.1⟩

/-- Witness 3 (`18.06`): off-diagonal Fisher cross-block vanishes identically for a 2-player
uniform product policy on `Bool × Bool`. -/
theorem test_ma_npg_fisher_block_diag_witness :
    ∑ a : Fin 2 → Bool, (∏ _k : Fin 2, (1 / 2 : ℝ)) *
      (if a 0 then (1 : ℝ) else -1) * (if a 1 then (1 : ℝ) else -1) = 0 := by
  have h := (ma_npg_independent_fisher_block_diagonal (ι := Fin 2) (S := Unit)
    (A := fun _ ↦ Bool) (fun _ _ _ ↦ 1 / 2) (fun _ _ b ↦ if b then 1 else -1)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (Measure.dirac ())).1 0 1 (by decide) ()
  exact h

/-- Witness 4 (`18.07`): exact average-mixing matrix `W i j = 1/2` on `Fin 2` preserves global
average and contracts disagreement with `ρ = 0`. -/
theorem test_ma_ac_consensus_witness (z : Fin 2 → ℝ) :
    agentAvg (consensusMix (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) z) = agentAvg z ∧
      ∑ i : Fin 2, ‖consensusMix (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) z i - agentAvg z‖ ^ 2 ≤ 0 := by
  have h := ma_ac_consensus_contraction_rate (ι := Fin 2) (E := ℝ)
    (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by simp) (ρ := 0) (fun x ↦ by
      have heq (i : Fin 2) : consensusMix (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) x i = agentAvg x := by
        simp [consensusMix, agentAvg, Fin.sum_univ_two]
        ring
      simp_rw [heq]
      simp)
  refine ⟨h.1 z, ?_⟩
  simpa using (h.2 1 z).2

/-! ### Axiom checks for all 14 `@[main_result]` theorems -/

#print axioms OptimizationDynamics.MARL.independent_q_learning_best_response_contraction
#print axioms OptimizationDynamics.MARL.independent_q_learning_nonconvergence_witness
#print axioms OptimizationDynamics.MARL.minimax_q_operator_contraction
#print axioms OptimizationDynamics.MARL.minimax_q_learning_finite_time_bound
#print axioms OptimizationDynamics.MARL.nash_q_learning_contraction_of_unique_nash
#print axioms OptimizationDynamics.MARL.correlated_q_learning_operator_contraction
#print axioms OptimizationDynamics.MARL.ma_npg_independent_fisher_block_diagonal
#print axioms OptimizationDynamics.MARL.ma_npg_zero_sum_entropy_linear_rate
#print axioms OptimizationDynamics.MARL.ma_npg_potential_global_rate
#print axioms OptimizationDynamics.MARL.ma_npg_min_nash_gap_with_approx_error
#print axioms OptimizationDynamics.MARL.ma_ac_consensus_contraction_rate
#print axioms OptimizationDynamics.MARL.ma_ac_networked_critic_tracking_error
#print axioms OptimizationDynamics.MARL.ma_ac_decentralized_gradient_bias_le
#print axioms OptimizationDynamics.MARL.ma_ac_finite_time_stationarity_rate

end OptimizationDynamicsTest.Section18QLNPGAC
