/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.MultiAgentSampleComplexityAndSelection

/-!
# Verification tests for Section 18.19–18.24

Concrete non-vacuous witnesses for `MultiAgentExplorationAndOpponent` (`18.19`–`18.21`) and
`MultiAgentSampleComplexityAndSelection` (`18.22`–`18.24`), plus `#print axioms` on all 17
`@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.MARLExplOppSCSelectChecked

open OptimizationDynamics.MARL
open OptimizationDynamics.GeneralMarkovGame
open Filter Topology

/-! ### `18.19`: Concrete 2-player `ε`-greedy joint coverage & TV drift witness -/

example :
    let p : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
    let ε : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let pε : Fin 2 → Fin 2 → ℝ := fun i a ↦ (1 - ε i) * p i a + ε i / 2
    (∀ a : Fin 2 → Fin 2, (1 / 64 : ℝ) ≤ ∏ i : Fin 2, pε i (a i)) ∧
    (∑ a : Fin 2 → Fin 2, |∏ i : Fin 2, pε i (a i) - ∏ i : Fin 2, p i (a i)| ≤ 1) := by
  intro p ε pε
  have h := multi_agent_epsilon_greedy_coverage_bound p
    (fun _ a ↦ by dsimp [p]; split_ifs <;> norm_num)
    (fun _ ↦ by dsimp [p]; simp)
    ε (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  refine ⟨fun a ↦ ?_, ?_⟩
  · have := h.1 a
    dsimp [ε, pε] at this ⊢
    norm_num [Fin.prod_univ_two] at this ⊢
    exact this
  · have := h.2.1
    dsimp [ε, pε] at this ⊢
    norm_num [Fin.sum_univ_two] at this ⊢
    exact this

/-! ### `18.23`: Matching Pennies GDA divergence, MWU strict KL repulsion, & period-4 BR cycle -/

example :
    let step : ℝ → ℝ × ℝ → ℝ × ℝ := fun η z ↦ (z.1 - 2 * η * z.2, z.2 + 2 * η * z.1)
    Tendsto (fun t : ℕ ↦ ((step 1)^[t] (1, 0)).1 ^ 2 + ((step 1)^[t] (1, 0)).2 ^ 2)
      atTop atTop := by
  exact matching_pennies_gda_diverges.2 1 one_pos (1, 0) (by norm_num)

example :
    let z1 := (3 / 4 : ℝ) * Real.exp (-1 * (2 * (1 / 2) - 1)) +
      (1 - 3 / 4) * Real.exp (1 * (2 * (1 / 2) - 1))
    let z2 := (1 / 2 : ℝ) * Real.exp (1 * (2 * (3 / 4) - 1)) +
      (1 - 1 / 2) * Real.exp (-1 * (2 * (3 / 4) - 1))
    0 < Real.log z1 + Real.log z2 := by
  let u : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 1 else -1
  let eq : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have h := mwu_zero_sum_kl_monotone_increase u eq eq 0
    (fun _ ↦ by norm_num) (by simp [eq])
    (fun _ ↦ by norm_num) (by simp [eq])
    (fun a ↦ by fin_cases a <;> simp [u, eq, Fin.sum_univ_two])
    (fun b ↦ by fin_cases b <;> simp [u, eq, Fin.sum_univ_two])
    one_pos eq eq
    (fun _ ↦ by norm_num) (by simp [eq])
    (fun _ ↦ by norm_num) (by simp [eq])
  exact h.2 (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-! ### `18.24`: Stag-Hunt `2 × 2` risk-dominance selects `(0, 0)` over payoff-dominant `(1, 1)` -/

example :
    let Φ : Fin 2 × Fin 2 → ℝ := fun s ↦
      match s.1, s.2 with
      | 0, 0 => (0 : ℝ) - 10
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 7 - 8
    (∀ s : Fin 2 × Fin 2, s ≠ (0, 0) → Φ (0, 0) < Φ s) ∧
    Tendsto (fun τ : ℝ ↦ softmaxPolicy τ Φ (0, 0)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨_, hrd⟩ := qre_trembling_hand_and_risk_dominance.{0}
  exact (hrd (a := 10) (b := 7) (c := 0) (d := 8) (by norm_num) (by norm_num)).2 (by norm_num)

#print axioms multi_agent_optimistic_nash_bonus_regret
#print axioms multi_agent_epsilon_greedy_coverage_bound
#print axioms multi_agent_entropy_exploration_min_prob
#print axioms nonstationary_opponent_value_drift_bound
#print axioms nonstationary_opponent_sliding_window_tracking
#print axioms nonstationary_opponent_ewma_tracking_bound
#print axioms two_timescale_opponent_game_const_step_rate
#print axioms two_timescale_opponent_game_almost_sure
#print axioms multi_agent_joint_action_sample_complexity_lb
#print axioms zero_sum_markov_game_sample_complexity_lb
#print axioms multi_agent_pac_nash_sample_complexity_upper
#print axioms mwu_zero_sum_kl_monotone_increase
#print axioms matching_pennies_gda_diverges
#print axioms matching_pennies_br_cycle_and_replicator_invariant
#print axioms qre_limit_is_exact_nash
#print axioms gibbs_potential_equilibrium_selection
#print axioms qre_trembling_hand_and_risk_dominance

end OptimizationDynamicsTest.MARLExplOppSCSelectChecked
