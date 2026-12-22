/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.RL.ImportanceSampling
import OptimizationDynamics.Convergence.RL.MonteCarloEval
import OptimizationDynamics.Convergence.RL.OffPolicyCoverage
import OptimizationDynamics.Convergence.RL.TemporalDifference

/-!
# Verification witnesses and print checks for Section 15 (`15.01`–`15.05`)
-/

open OptimizationDynamics.RL

-- `15.02`: concrete `ε`-greedy coverage witness on `Fin 3` with `ε = 1/2`
example (π₀ π : Fin 3 → ℝ) (hπ₀ : ∀ a, 0 ≤ π₀ a) (hπ : ∀ a, 0 ≤ π a) (hs : ∑ a, π a = 1)
    (a : Fin 3) :
    π a ≤ ((Fintype.card (Fin 3) : ℝ) / (1 / 2)) *
      ((1 - 1 / 2) * π₀ a + (1 / 2) / (Fintype.card (Fin 3) : ℝ)) :=
  (coverage_exploring_starts_lower_bound (MeasureTheory.Measure.dirac ())
    (MeasureTheory.Measure.dirac ()) (by norm_num) (by norm_num)).2 π₀ π hπ₀ hπ hs a

-- `15.04`: concrete incremental Monte Carlo update witness
example :
    let V : ℕ → ℝ := Nat.rec 10 fun k val ↦ val + ((k + 1 : ℝ)⁻¹) * ((k : ℝ) - val)
    V 4 = (4 : ℝ)⁻¹ * ∑ k ∈ Finset.range 4, (k : ℝ) :=
  mc_incremental_update_eq_average (fun k ↦ (k : ℝ)) 10 (n := 4) (by norm_num)

-- `15.05`: concrete tabular `2`-state symmetric Markov chain `L²(d)` contraction witness
example (v : Fin 2 → ℝ) :
    ∑ _s : Fin 2, (1 / 2 : ℝ) * (∑ s' : Fin 2, (1 / 2 : ℝ) * v s') ^ 2 ≤
      ∑ s : Fin 2, (1 / 2 : ℝ) * (v s) ^ 2 :=
  td0_tabular_l2_d_contraction (fun _ _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) v

-- Standard-foundation checks for all 19 `@[main_result]` declarations (`15.01`–`15.05`)
#print axioms OptimizationDynamics.RL.off_policy_importance_ratio_unbiased
#print axioms OptimizationDynamics.RL.off_policy_bellman_unbiased
#print axioms OptimizationDynamics.RL.on_policy_zero_importance_variance_eq
#print axioms OptimizationDynamics.RL.coverage_ratio_second_moment_le
#print axioms OptimizationDynamics.RL.coverage_exploring_starts_lower_bound
#print axioms OptimizationDynamics.RL.coverage_necessary_for_unbiased_is
#print axioms OptimizationDynamics.RL.ordinary_is_unbiased_and_variance_le
#print axioms OptimizationDynamics.RL.per_decision_is_unbiased_eq
#print axioms OptimizationDynamics.RL.per_decision_is_variance_le_ordinary
#print axioms OptimizationDynamics.RL.weighted_is_bias_and_consistency_le
#print axioms OptimizationDynamics.RL.weighted_is_ae_tendsto
#print axioms OptimizationDynamics.RL.mc_policy_eval_unbiased_and_mse_le
#print axioms OptimizationDynamics.RL.mc_policy_eval_hoeffding_le
#print axioms OptimizationDynamics.RL.mc_policy_eval_discounted_sample_complexity
#print axioms OptimizationDynamics.RL.mc_incremental_update_eq_average
#print axioms OptimizationDynamics.RL.td0_expected_operator_contraction
#print axioms OptimizationDynamics.RL.td0_tabular_l2_d_contraction
#print axioms OptimizationDynamics.RL.td0_robbins_monro_ae_convergence
#print axioms OptimizationDynamics.RL.td0_const_step_l2_rate
