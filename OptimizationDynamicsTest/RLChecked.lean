/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.RL.ProjectedBellmanLFA
import OptimizationDynamics.Convergence.RL.QLearningSARSA

/-!
# Verification tests for Section 15.06–15.10

Concrete non-vacuous witnesses for `ProjectedBellmanLFA` (`15.06`–`15.08`) and `QLearningSARSA`
(`15.09`–`15.10`), plus `#print axioms` on all 16 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.RLChecked

open OptimizationDynamics.RL.ProjectedBellmanLFA
open OptimizationDynamics.RL.QLearningSARSA

/-! ### `15.06`–`15.08`: TD(λ), projected Bellman, and off-policy divergence witness -/

example : ‖tdLambdaModulus (4 / 5) (1 / 2)‖ = 2 / 3 := by
  rw [tdLambdaModulus]
  norm_num

example : ∃ (φ ν : Fin 2 → ℝ) (γ c : ℝ),
    (∀ i, 0 < ν i) ∧ 0 < γ ∧ γ < 1 ∧ 0 < c ∧
    (∑ i : Fin 2, ν i * φ i * (γ * φ 1 - φ i)) = c := by
  obtain ⟨φ, ν, γ, c, hν, hγ0, hγ1, hc, hsum, -, -⟩ :=
    lfa_off_policy_baird_divergence_counterexample
  exact ⟨φ, ν, γ, c, hν, hγ0, hγ1, hc, hsum⟩

/-! ### `15.09`–`15.10`: Concrete 2-state, 2-action MDP Q-learning & SARSA witness -/

noncomputable def twoStateMDP : FiniteDiscountedMDP (Fin 2) (Fin 2) where
  reward s a := if s = 0 ∧ a = 1 then 1 else 0
  trans _ a s' := if s' = a then 1 else 0
  discount := 1 / 2
  trans_nonneg _ a s' := by split_ifs <;> norm_num
  trans_sum _ a := by fin_cases a <;> simp
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

example : ∃ QStar : Fin 2 × Fin 2 → ℝ,
    bellmanQOpt twoStateMDP QStar = QStar ∧
    ∀ Q, bellmanQOpt twoStateMDP Q = Q → Q = QStar :=
  (bellman_q_optimality_contraction twoStateMDP).2

example : let Q : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 0
    let π : StationaryPolicy (Fin 2) (Fin 2) :=
      { prob := fun _ a ↦ if a = 0 then 9 / 10 else 1 / 10
        prob_nonneg := fun _ a ↦ by fin_cases a <;> norm_num
        prob_sum := fun _ ↦ by simp; norm_num }
    ∑ a : Fin 2, π.prob 0 a * (maxQ (Function.curry Q) 0 - Q (0, a)) ≤ 2 * (1 / 5 : ℝ) * 1 := by
  intro Q π
  refine glie_epsilon_greedy_gap_bound π Q 0 0 (by norm_num) ?_ ?_ ?_
  · refine le_antisymm (Finset.le_sup' (fun b : Fin 2 ↦ Q (0, b)) (Finset.mem_univ 0)) ?_
    refine Finset.sup'_le _ _ fun b _ ↦ by fin_cases b <;> norm_num [Q]
  · intro a ha; fin_cases a
    · exact (ha rfl).elim
    · norm_num [π]
  · intro a; fin_cases a <;> norm_num [Q]

#print axioms td_lambda_contraction
#print axioms td_lambda_unique_fixed_point
#print axioms eligibility_trace_equivalence
#print axioms projected_bellman_contraction_and_fixed_point
#print axioms projected_bellman_error_bound
#print axioms projected_bellman_lambda_one_optimal
#print axioms lfa_projected_bellman_coercivity
#print axioms lfa_td_fixed_point_existence_and_approx
#print axioms lfa_td_on_policy_almost_sure_convergence
#print axioms lfa_off_policy_baird_divergence_counterexample
#print axioms bellman_q_optimality_contraction
#print axioms q_learning_asynchronous_almost_sure_convergence
#print axioms sarsa_policy_bellman_contraction
#print axioms sarsa_fixed_policy_almost_sure_convergence
#print axioms sarsa_glie_almost_sure_convergence
#print axioms glie_epsilon_greedy_gap_bound

end OptimizationDynamicsTest.RLChecked
