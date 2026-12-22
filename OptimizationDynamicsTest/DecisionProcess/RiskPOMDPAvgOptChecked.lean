/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.DecisionProcess.General.RiskSensitive
import OptimizationDynamics.DecisionProcess.General.POMDP
import OptimizationDynamics.DecisionProcess.General.BeliefDynamics
import OptimizationDynamics.DecisionProcess.General.AverageRewardOptimality

/-!
# Checked tests for risk-sensitive MDPs, POMDPs, belief dynamics, and ACOE (`14.34`–`14.37`)

Concrete non-vacuous witnesses for roadmap entries `14.34`, `14.35`, `14.36`, and `14.37`,
together with `#print axioms` checks on all 21 `@[main_result]` declarations.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.RiskPOMDPAvgOptChecked

/-! ### `14.35` & `14.36`: Concrete two-state, two-action, two-observation POMDP witness -/

noncomputable def demoT : Bool → Bool → Bool → ℝ
  | _, false, true => 3 / 4
  | _, false, false => 1 / 4
  | _, true, true => 1 / 4
  | _, true, false => 3 / 4

noncomputable def demoObs : Bool → Bool → ℝ
  | true, true => 4 / 5
  | true, false => 1 / 5
  | false, true => 1 / 5
  | false, false => 4 / 5

lemma demoT_stoch : OptimizationDynamics.POMDP.IsStochasticTransition demoT := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · cases s <;> cases a <;> cases s' <;> norm_num [demoT]
  · cases s <;> cases a <;> norm_num [demoT, Fintype.sum_bool]

lemma demoObs_stoch : OptimizationDynamics.POMDP.IsStochasticObs demoObs := by
  refine ⟨fun s' o ↦ ?_, fun s' ↦ ?_⟩
  · cases s' <;> cases o <;> norm_num [demoObs]
  · cases s' <;> norm_num [demoObs, Fintype.sum_bool]

noncomputable def demoPOMDP : OptimizationDynamics.POMDP.FinitePOMDP Bool Bool Bool where
  transition := demoT
  isStochastic_transition := demoT_stoch
  obs := demoObs
  isStochastic_obs := demoObs_stoch
  cost s a := if s then (if a then 0 else 1) else (if a then 1 else 0)
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

def demoBelief (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    OptimizationDynamics.POMDP.BeliefState Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_eq_one := by simp

-- Exercise `14.36` Dobrushin `ℓ¹` contraction with `δ = 1 / 2`!
example :
    OptimizationDynamics.POMDP.BeliefState.l1Dist
      (OptimizationDynamics.POMDP.predictBelief demoT_stoch (demoBelief 1 (by norm_num) le_rfl)
        false)
      (OptimizationDynamics.POMDP.predictBelief demoT_stoch (demoBelief 0 le_rfl (by norm_num))
        false) ≤
      (1 - 1 / 2) * OptimizationDynamics.POMDP.BeliefState.l1Dist
        (demoBelief 1 (by norm_num) le_rfl) (demoBelief 0 le_rfl (by norm_num)) := by
  refine OptimizationDynamics.POMDP.belief_filter_l1_stability_transition demoT_stoch false ?_ _ _
  intro s₁ s₂
  cases s₁ <;> cases s₂ <;> norm_num [demoT, Fintype.sum_bool]

-- Exercise `14.35` concavity of `optimalBeliefValue`!
example :
    (1 / 2 : ℝ) * demoPOMDP.optimalBeliefValue (demoBelief 1 (by norm_num) le_rfl) +
      (1 - 1 / 2) * demoPOMDP.optimalBeliefValue (demoBelief 0 le_rfl (by norm_num)) ≤
    demoPOMDP.optimalBeliefValue
      (OptimizationDynamics.POMDP.BeliefState.mix (1 / 2) (by norm_num) (by norm_num)
        (demoBelief 1 (by norm_num) le_rfl) (demoBelief 0 le_rfl (by norm_num))) :=
  demoPOMDP.pomdp_optimal_value_concave _ _ (by norm_num) (by norm_num)

/-! ### `14.34` & `14.37`: Concrete `GeneralMDP Bool Bool` with Doeblin minorization -/

noncomputable def demoKernel : Kernel (Bool × Bool) Bool :=
  Kernel.const (Bool × Bool)
    (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false)

instance : IsMarkovKernel demoKernel := ⟨fun _ ↦ ⟨by
  simp only [demoKernel, Kernel.const_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩⟩

noncomputable def demoMDP : OptimizationDynamics.GeneralMDP Bool Bool :=
  OptimizationDynamics.GeneralMDP.ofCompactAction
    ⟨demoKernel, inferInstance⟩
    (fun s a ↦ if s = a then 0 else 1)
    (measurable_of_countable _)
    ⟨1, fun s a ↦ by split_ifs <;> norm_num⟩
    ⟨1 / 2, by norm_num⟩
    (by change (1 / 2 : ℝ) < 1; norm_num)

lemma demoMDP_setwise : demoMDP.SetwiseContinuousInAction :=
  fun _ _ ↦ continuous_of_discreteTopology

lemma demoMDP_doeblin :
    demoMDP.HasDoeblinMinorization (1 / 2) (Measure.dirac true) := by
  refine ⟨by norm_num, by norm_num, Measure.dirac.isProbabilityMeasure, fun _ _ B _ ↦ ?_⟩
  change ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac true B ≤
    (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false) B
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact le_self_add

example :
    demoMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology) demoMDP_setwise ≤
      demoMDP.riskSensitiveOptimalValueBM (by norm_num : (0 : ℝ) < 1)
        (fun _ ↦ continuous_of_discreteTopology) demoMDP_setwise :=
  (demoMDP.risk_sensitive_optimal_value_mono_beta (by norm_num : (0 : ℝ) < 1)
    (le_rfl : (1 : ℝ) ≤ 1) (fun _ ↦ continuous_of_discreteTopology) demoMDP_setwise).1

example :
    ∃ (gstar : ℝ) (hstar : OptimizationDynamics.BoundedMeasurable Bool),
      hstar false = 0 ∧ demoMDP.IsACOESolution gstar hstar := by
  obtain ⟨gstar, hstar, _, _, h0, hacoe, _⟩ :=
    demoMDP.acoe_exists_and_rvi_converges (fun _ ↦ continuous_of_discreteTopology)
      demoMDP_setwise demoMDP_doeblin false
  exact ⟨gstar, hstar, h0, hacoe⟩

end OptimizationDynamicsTest.RiskPOMDPAvgOptChecked

/-! ### Axiom checks for all 20 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.GeneralMDP.entropic_risk_sup_lipschitz_and_jensen
#print axioms OptimizationDynamics.GeneralMDP.risk_sensitive_bellman_contracting
#print axioms OptimizationDynamics.GeneralMDP.risk_sensitive_optimal_policy_exists
#print axioms OptimizationDynamics.GeneralMDP.risk_sensitive_optimal_value_mono_beta
#print axioms OptimizationDynamics.GeneralMDP.risk_sensitive_certainty_equiv_recursion
#print axioms OptimizationDynamics.POMDP.belief_markov_update_eq
#print axioms OptimizationDynamics.POMDP.belief_update_martingale_eq
#print axioms OptimizationDynamics.POMDP.belief_state_is_sufficient_statistic
#print axioms OptimizationDynamics.POMDP.belief_filter_l1_stability_transition
#print axioms OptimizationDynamics.POMDP.belief_update_tv_stability
#print axioms OptimizationDynamics.POMDP.belief_update_disintegration_consistency
#print axioms OptimizationDynamics.POMDP.FinitePOMDP.pomdp_value_pwlc_step
#print axioms OptimizationDynamics.POMDP.FinitePOMDP.pomdp_belief_bellman_contracting
#print axioms OptimizationDynamics.POMDP.FinitePOMDP.pomdp_optimal_value_concave
#print axioms OptimizationDynamics.POMDP.FinitePOMDP.pomdp_finite_horizon_belief_eq
#print axioms OptimizationDynamics.POMDP.pomdp_value_of_information_bounds
#print axioms OptimizationDynamics.GeneralMDP.acoe_verification_and_optimality
#print axioms OptimizationDynamics.GeneralMDP.undiscounted_bellman_span_contracting
#print axioms OptimizationDynamics.GeneralMDP.acoe_gain_uniqueness
#print axioms OptimizationDynamics.GeneralMDP.acoe_bias_uniqueness_under_minorization
#print axioms OptimizationDynamics.GeneralMDP.acoe_exists_and_rvi_converges
