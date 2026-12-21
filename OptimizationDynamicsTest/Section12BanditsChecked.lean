/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.KLUCB
import OptimizationDynamics.Convergence.OnlineLearning.ThompsonSampling
import OptimizationDynamics.Convergence.OnlineLearning.Exp3HighProb

/-!
# Verification and Axiom Checks for `12.10`, `12.11`, and `12.12`

Concrete instantiations and `#print axioms` checks for all 13 `@[main_result]` declarations in
`ThompsonSampling`, `KLUCB`, and `Exp3HighProb`.
-/

namespace OptimizationDynamicsTest.Section12BanditsChecked

open OptimizationDynamics.OnlineLearning

/-! ## Concrete instantiations -/

/-- Binary KL divergence vanishes on the diagonal `p = 1/2`. -/
example : bernoulliKL (1 / 2) (1 / 2) = 0 :=
  bernoulliKL_self (by norm_num) (by norm_num)

/-- Concrete Pinsker dominance check for `μ_a = 1/4`, `μ* = 3/4`. -/
example : ((3 / 4 : ℝ) - 1 / 4) / bernoulliKL (1 / 4) (3 / 4) ≤ 1 / (2 * ((3 / 4 : ℝ) - 1 / 4)) :=
  kl_ucb_pinsker_dominates_ucb1 (by norm_num) (by norm_num) (by norm_num)

/-- Concrete finite Cauchy–Schwarz check on `Fin 3`. -/
example : (∑ k ∈ Finset.range 3, ((k : ℝ) + 1)) ^ 2 ≤
    ((Finset.range 3).card : ℝ) * ∑ k ∈ Finset.range 3, ((k : ℝ) + 1) ^ 2 :=
  sq_sum_le_card_mul_sum_sq_ts (Finset.range 3) (fun k ↦ (k : ℝ) + 1)

/-! ## Axiom checks for all 13 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.OnlineLearning.kl_ucb_chernoff_tail_le
#print axioms OptimizationDynamics.OnlineLearning.kl_ucb_expected_pulls_le
#print axioms OptimizationDynamics.OnlineLearning.kl_ucb_regret_le
#print axioms OptimizationDynamics.OnlineLearning.kl_ucb_pinsker_dominates_ucb1

#print axioms OptimizationDynamics.OnlineLearning.ts_bayesian_regret_of_info_ratio
#print axioms OptimizationDynamics.OnlineLearning.ts_bayesian_regret_entropy_bound
#print axioms OptimizationDynamics.OnlineLearning.ts_information_ratio_le_half_card
#print axioms OptimizationDynamics.OnlineLearning.ts_finite_action_bayesian_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ts_sequential_prob_bayesian_regret_le

#print axioms OptimizationDynamics.OnlineLearning.exp3p_realized_loss_freedman_bound
#print axioms OptimizationDynamics.OnlineLearning.exp3p_biased_estimator_concentration
#print axioms OptimizationDynamics.OnlineLearning.exp3p_deterministic_ew_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp3p_high_prob_regret_le

end OptimizationDynamicsTest.Section12BanditsChecked
