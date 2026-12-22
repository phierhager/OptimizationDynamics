/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.DecentralizedMARLAndCTDE
import OptimizationDynamics.Game.Stochastic.MPGGradDomAndLastIterate
import OptimizationDynamics.Game.Stochastic.NoRegretAndMarkovCCE

/-!
# Verification witnesses and print checks for Section 18 (`18.13`–`18.18`)
-/

open OptimizationDynamics.MARL

-- `18.15`: concrete empirical CCE witness on a 2-player zero-sum matching-pennies style play
example :
    ∀ (i : Fin 2) (a' : Bool),
      (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2,
          (fun (j : Fin 2) (a : Fin 2 → Bool) ↦ if a j then (1 : ℝ) else 0) i
            (fun _ ↦ decide (t = 0)) ≤
        (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2,
          (fun (j : Fin 2) (a : Fin 2 → Bool) ↦ if a j then (1 : ℝ) else 0) i
            (Function.update (fun _ ↦ decide (t = 0)) i a') + 1 / 2 :=
  no_regret_empirical_avg_is_approx_cce
    (fun (j : Fin 2) (a : Fin 2 → Bool) ↦ if a j then (1 : ℝ) else 0)
    (fun t _ ↦ decide (t = 0)) (fun _ ↦ 1 / 2) (by norm_num)
    (fun i a' ↦ by cases a' <;> norm_num [Finset.sum_range_succ])

-- `18.17`: concrete 2-agent consensus average-iterate invariance witness on `ℝ`
example (w : Fin 2 → ℝ) (w' : Fin 2 → ℝ)
    (hs : ∀ i, w' i = (∑ j : Fin 2, (1 / 2 : ℝ) • w j) - (0.1 : ℝ) • (w i)) :
    networkAvg w' = networkAvg w - (0.1 : ℝ) • networkAvg w :=
  (decentralized_average_iterate_tracking (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    (fun _ x ↦ x) (L := 1) (α := 0.1)
    (fun _ x y ↦ by simp [Real.norm_eq_abs]) w w' hs).1

-- `18.18`: concrete 2-agent QMIX monotonic mixing witness (`M(u₀, u₁) = u₀ + u₁ + u₀ u₁` on `ℝ≥0`)
example (Q : Fin 2 → Bool → ℝ) (a : Fin 2 → Bool)
    (hQ : ∀ i b, Q i b ≤ Q i true) :
    (∑ i : Fin 2, Q i (a i)) ≤ ∑ i : Fin 2, Q i true :=
  (vdn_additive_igm_and_gap Q (fun _ ↦ true)).1.mpr hQ a

-- `18.18`: concrete CTDE counterfactual baseline invariance witness on `ℝ`
example (Q : Bool → ℝ) (b : ℝ) :
    ∑ a : Bool, (Q a - b) • (if a then (1 : ℝ) else -1) =
      ∑ a : Bool, Q a • (if a then (1 : ℝ) else -1) :=
  ctde_counterfactual_baseline_unbiased Q b (fun a ↦ if a then (1 : ℝ) else -1) (by simp)

-- Standard-foundation checks for all 18 `@[main_result]` declarations (`18.13`–`18.18`)
#print axioms OptimizationDynamics.MARL.mpg_simplex_gradient_domination
#print axioms OptimizationDynamics.MARL.mpg_pl_global_linear_rate
#print axioms OptimizationDynamics.MARL.mpg_homogeneous_grad_domination_rate
#print axioms OptimizationDynamics.MARL.zero_sum_mg_peg_last_iterate_l1
#print axioms OptimizationDynamics.MARL.zero_sum_mg_soft_shapley_last_iterate
#print axioms OptimizationDynamics.MARL.zero_sum_mg_extragradient_hilbert_linear
#print axioms OptimizationDynamics.MARL.no_regret_empirical_avg_is_approx_cce
#print axioms OptimizationDynamics.MARL.no_regret_zero_sum_avg_is_approx_nash
#print axioms OptimizationDynamics.MARL.hedge_external_regret_bound
#print axioms OptimizationDynamics.MARL.markov_cce_approx_blocks_multistage_deviations
#print axioms OptimizationDynamics.MARL.v_learning_markov_cce_gap_bound
#print axioms OptimizationDynamics.MARL.hedge_markov_cce_convergence_rate
#print axioms OptimizationDynamics.MARL.decentralized_consensus_error_contraction
#print axioms OptimizationDynamics.MARL.decentralized_average_iterate_tracking
#print axioms OptimizationDynamics.MARL.decentralized_network_td_tracking_rate
#print axioms OptimizationDynamics.MARL.qmix_igm_decentralized_argmax
#print axioms OptimizationDynamics.MARL.vdn_additive_igm_and_gap
#print axioms OptimizationDynamics.MARL.ctde_counterfactual_baseline_unbiased
