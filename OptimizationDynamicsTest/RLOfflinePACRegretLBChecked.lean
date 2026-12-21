/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.RL.OfflineConcentrability
import OptimizationDynamics.Convergence.RL.OptimismAndPACMDP
import OptimizationDynamics.Convergence.RL.RLRegretBounds
import OptimizationDynamics.LowerBound.RLSampleComplexity

/-!
# Verification witnesses and print checks for Section 15 (`15.24`–`15.29`)
-/

open OptimizationDynamics.RL OptimizationDynamics.RLLowerBound

-- `15.25`: concrete `ε`-greedy concentrability witness on `Fin 3` with `ε = 1/2`
example (π₀ π : Fin 3 → ℝ) (hπ₀ : ∀ a, 0 ≤ π₀ a) (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (a : Fin 3) :
    π a / ((1 - 1 / 2) * π₀ a + (1 / 2) / (Fintype.card (Fin 3) : ℝ)) ≤
      (Fintype.card (Fin 3) : ℝ) / (1 / 2) :=
  (concentrability_epsilon_greedy_bound (by norm_num) (by norm_num)).1 π₀ π hπ₀ hπ hs a

-- `15.27`: concrete escape-or-accurate dichotomy witness on `Fin 1`
example : (0.1 : ℝ) / (2 * 5) ≤ (0.04 : ℝ) :=
  (pac_mdp_escape_or_accurate (S := Fin 1) (rhat := fun _ ↦ 0.5) (rK := fun _ ↦ 0.5)
    (Phat := fun _ _ ↦ 1) (PK := fun _ _ ↦ 1) (Vstar := fun _ ↦ 1) (Vhat := fun _ ↦ 1)
    (VK := fun _ ↦ 1) (Vpi := fun _ ↦ 0.85) (γ := 0.5) (εr := 0) (εP := 0) (ε := 0.1)
    (Vmax := 5) (pEsc := 0.04) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ ↦ by simp) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (s := 0) (by norm_num)).2 (by norm_num) (by norm_num)

-- `15.28`: concrete visitation inverse-sqrt sum witness on `Fin 2`
example (n : Fin 2 → ℕ) :
    ∑ i : Fin 2, ∑ j ∈ Finset.range (n i), (Real.sqrt (j + 1 : ℝ))⁻¹ ≤
      2 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (∑ i : Fin 2, (n i : ℝ))) :=
  visitation_inverse_sqrt_sum_le n

-- `15.29`: concrete multi-state tabular MDP minimax regret lower bound witness (`S = 2, A = 2`)
example (pol : Fin 2 → OptimizationDynamics.BanditLowerBound.Policy 2) :
    ∃ ν : Fin 2 → Fin 2 → ℝ,
      (∀ s a, ν s a ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) ∧
      (1 / (16 * Real.sqrt 2)) * Real.sqrt ((2 : ℝ) * (2 : ℝ) * ((2 : ℝ) * (4 : ℝ))) ≤
        ∑ s : Fin 2, OptimizationDynamics.BanditLowerBound.expectedRegret 2 (pol s) (ν s) 4 :=
  mdp_contextual_minimax_regret_lower_bound (by norm_num) (by norm_num) pol

-- Standard-foundation checks for all 21 `@[main_result]` declarations (`15.24`–`15.29`)
#print axioms OptimizationDynamics.RL.single_policy_concentrability_le_all_policy
#print axioms OptimizationDynamics.RL.concentrability_lp_change_of_measure_le
#print axioms OptimizationDynamics.RL.concentrability_discounted_bellman_amplification
#print axioms OptimizationDynamics.RL.concentrability_epsilon_greedy_bound
#print axioms OptimizationDynamics.RL.offline_fqi_error_propagation
#print axioms OptimizationDynamics.RL.offline_pevi_suboptimality_le
#print axioms OptimizationDynamics.RL.offline_pevi_high_prob_bound
#print axioms OptimizationDynamics.RL.optimistic_vi_upper_bound
#print axioms OptimizationDynamics.RL.optimistic_vi_regret_decomposition
#print axioms OptimizationDynamics.RL.optimistic_vi_hoeffding_bonus
#print axioms OptimizationDynamics.RL.pac_mdp_simulation_lemma
#print axioms OptimizationDynamics.RL.pac_mdp_escape_or_accurate
#print axioms OptimizationDynamics.RL.pac_mdp_sample_complexity_bound
#print axioms OptimizationDynamics.RL.visitation_inverse_sqrt_sum_le
#print axioms OptimizationDynamics.RL.visitation_inverse_sum_le
#print axioms OptimizationDynamics.RL.ucbvi_episodic_regret_bound
#print axioms OptimizationDynamics.RL.ucrl2_avg_reward_regret_bound
#print axioms OptimizationDynamics.RLLowerBound.rl_kl_divergence_lower_bound_le_cam
#print axioms OptimizationDynamics.RLLowerBound.mdp_contextual_minimax_regret_lower_bound
#print axioms OptimizationDynamics.RLLowerBound.rl_episodic_minimax_regret_lower_bound
#print axioms OptimizationDynamics.RLLowerBound.mdp_discounted_pac_sample_complexity_lower_bound
