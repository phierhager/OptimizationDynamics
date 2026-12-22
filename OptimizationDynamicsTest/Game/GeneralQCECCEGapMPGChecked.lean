/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap
import OptimizationDynamics.Game.Stochastic.GeneralDynamicCEAndMPG

/-! # Verification tests for general action-values, CE/CCE, Nash gap, and MPG (17.09–17.27) -/

open MeasureTheory ProbabilityTheory Set OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

namespace OptimizationDynamicsTest.GeneralQCECCEGapMPGChecked

/-- Continuous compact action space `[0, 1]`. -/
private abbrev Act := Set.Icc (0 : ℝ) 1

/-- Concrete 2-player team game on state space `ℝ` and compact continuous action spaces `[0, 1]`. -/
private noncomputable def teamGameReal : GeneralMarkovGame (Fin 2) ℝ (fun _ ↦ Act) where
  transition := Kernel.deterministic (fun p ↦ p.1) measurable_fst
  isMarkov_transition := inferInstance
  admissible _ _ := univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := ⟨⟨0, by norm_num⟩, trivial⟩
  isEffrosMeasurable_admissible _ := by
    intro U _
    by_cases hU : U.Nonempty
    · simp [hU]
    · simp [Set.not_nonempty_iff_eq_empty.mp hU]
  cost _ _ _ := 0
  measurable_cost _ := measurable_const
  bounded_cost _ := ⟨0, fun _ _ ↦ by norm_num⟩
  continuous_cost_right _ _ := continuous_const
  setwiseContinuous_transition v s := by
    simp only [Kernel.deterministic_apply, integral_dirac]
    exact continuous_const
  discount _ := ⟨1 / 2, by norm_num⟩
  discount_lt_one _ := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)

/-- Witness (`17.09`, `17.26`, `17.27`): team game on `ℝ` with continuous action space `[0, 1]`
is a general MPG with nonnegative policy-space Nash gap. -/
example :
    let κ : StationaryProfile (Fin 2) ℝ (fun _ ↦ Act) :=
      ⟨fun _ ↦ Kernel.const ℝ (Measure.dirac (⟨0, by norm_num⟩ : Act)), fun _ ↦ inferInstance⟩
    teamGameReal.IsGeneralMarkovPotential
      (fun κ' ↦ ∫ s, teamGameReal.stationaryValue κ' 0 s ∂(Measure.dirac (0 : ℝ)))
      (Measure.dirac (0 : ℝ)) ∧
    0 ≤ teamGameReal.nashGap (Measure.dirac (0 : ℝ)) κ := by
  intro κ
  have hpot := (teamGameReal.general_mpg_of_common_cost_and_team_opt).1
    (fun _ _ ↦ 0) ⟨1 / 2, by norm_num⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hadm : ∀ i s, κ.kernel i s (teamGameReal.admissible i s) = 1 := fun _ _ ↦ by
    simp [teamGameReal]
  exact ⟨hpot.2 (Measure.dirac 0),
    (teamGameReal.policy_space_nash_gap_nonneg_and_zero_iff (Measure.dirac 0) κ hadm).2.1⟩

end OptimizationDynamicsTest.GeneralQCECCEGapMPGChecked

open OptimizationDynamics.GeneralMarkovGame in
#print axioms player_action_value_bellman_and_marginal
open OptimizationDynamics.GeneralMarkovGame in
#print axioms player_action_value_continuity_and_bound
open OptimizationDynamics.GeneralMarkovGame in
#print axioms player_action_value_performance_difference
open OptimizationDynamics.GeneralMarkovGame in
#print axioms policy_space_nash_gap_nonneg_and_zero_iff
open OptimizationDynamics.GeneralMarkovGame in
#print axioms policy_space_nash_gap_sup_deviations
open OptimizationDynamics.GeneralMarkovGame in
#print axioms policy_space_nash_gap_bound_from_advantage
open OptimizationDynamics.GeneralMarkovGame in
#print axioms dynamic_ce_bellman_obedience_and_bound
open OptimizationDynamics.GeneralMarkovGame in
#print axioms dynamic_ce_mixture_and_mpe_embedding
open OptimizationDynamics.GeneralMarkovGame in
#print axioms markov_cce_blocks_multistage_deviations
open OptimizationDynamics.GeneralMarkovGame in
#print axioms markov_cce_one_stage_convex_compact
open OptimizationDynamics.GeneralMarkovGame in
#print axioms general_mpg_nash_gap_eq_potential_drop
open OptimizationDynamics.GeneralMarkovGame in
#print axioms general_mpg_potential_nash_gap_bound
open OptimizationDynamics.GeneralMarkovGame in
#print axioms general_mpg_of_common_cost_and_team_opt
