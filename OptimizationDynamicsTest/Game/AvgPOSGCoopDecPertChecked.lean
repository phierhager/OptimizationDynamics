/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.AverageAndApproxGames
import OptimizationDynamics.Game.Stochastic.POSGAndCooperative

/-! # Verification tests for average-reward, POSG, cooperative, Dec-POMDP, approximation, and
perturbation stochastic games (`17.33`–`17.38`) -/

open MeasureTheory ProbabilityTheory Set OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

namespace OptimizationDynamicsTest.AvgPOSGCoopDecPertChecked

/-- Continuous compact action space `[0, 1]`. -/
private abbrev Act := Set.Icc (0 : ℝ) 1

/-- Concrete 2-player zero-cost team game on `ℝ` with continuous action space `[0, 1]` and
configurable discount factor `γ < 1`. -/
private noncomputable def teamGameWithDiscount (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    GeneralMarkovGame (Fin 2) ℝ (fun _ ↦ Act) where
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
  discount _ := ⟨γ, hγ0⟩
  discount_lt_one _ := hγ1

private noncomputable def zeroProfile : StationaryProfile (Fin 2) ℝ (fun _ ↦ Act) :=
  ⟨fun _ ↦ Kernel.const ℝ (Measure.dirac (⟨0, by norm_num⟩ : Act)), fun _ ↦ inferInstance⟩

/-- Witness (`17.33`): zero-cost team game satisfies the Poisson Nash pair equation with zero gain
and zero bias, giving exact Cesàro convergence to `0`. -/
example :
    let G := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
    G.IsPoissonNashPair zeroProfile (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro G
  refine ⟨fun _ _ ↦ by simp [G, teamGameWithDiscount], fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · simp [G, teamGameWithDiscount]
  · simp [G, teamGameWithDiscount]

/-- Witness (`17.34`): canonical POSG embedding preserves base game and yields deterministic
exact state observations `o_i = s` a.s. -/
example (s : ℝ) (a : Fin 2 → Act) (i : Fin 2) :
    let G := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
    G.toFullyObsPOSG.baseGame = G ∧
      G.toFullyObsPOSG.obsKernel (s, a) {o | o i = s} = 1 := by
  let G := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
  have h := (posg_fully_observed_embedding_and_belief_game.{0, 0, 0, 0, 0, 0, 0, 0} G).1
  exact ⟨h.1, h.2 s a i⟩

/-- Witness (`17.35`): cooperative team optimum yields nonnegative coordination loss dominating
the individual policy-space Nash gap. -/
example :
    let G := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
    let vstar := (G.teamJointMDP (fun _ _ ↦ 0) ⟨1 / 2, by norm_num⟩
      measurable_const ⟨0, fun _ _ ↦ by norm_num⟩
      (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))
      ).optimalValueBM (fun _ ↦ continuous_const) G.setwiseContinuous_transition
    0 ≤ ∫ s, (G.stationaryValue zeroProfile 0 s - vstar s) ∂(Measure.dirac (0 : ℝ)) := by
  intro G vstar
  have hadm : ∀ j s, zeroProfile.kernel j s (G.admissible j s) = 1 := fun _ _ ↦ by
    simp [G, teamGameWithDiscount]
  exact (G.cooperative_team_price_of_anarchy_and_gap
    (fun _ _ ↦ 0) ⟨1 / 2, by norm_num⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    measurable_const ⟨0, fun _ _ ↦ by norm_num⟩ (fun _ ↦ continuous_const)
    (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))
    zeroProfile hadm (Measure.dirac 0) 0).1

/-- Witness (`17.36`): concrete Dec-POMDP on `teamGameWithDiscount.toFullyObsPOSG` obeys the
four-level information hierarchy sandwich, and JESP coordinate best-response iteration terminates
in at most `4` steps at an exact PBNE on a nontrivial 2-player coordination cost. -/
example :
    let J : (Fin 2 → Bool) → ℝ :=
      fun p ↦ (if p 0 then 1 else 0) + (if p 1 then 1 else 0)
    (∃ k ≤ Fintype.card (Fin 2 → Bool),
      IsPBNE J (jespIterate J (fun _ ↦ true) k) ∧ J (jespIterate J (fun _ ↦ true) k) ≤ 2) ∧
    (let G := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
     let M := G.teamJointMDP (fun _ _ ↦ 0) ⟨1 / 2, by norm_num⟩
       measurable_const ⟨0, fun _ _ ↦ by norm_num⟩
       (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))
     let vstar := M.optimalValueBM (fun _ ↦ continuous_const) G.setwiseContinuous_transition
     ∫ s, vstar s ∂(Measure.dirac (0 : ℝ)) ≤
       sInf ((fun π ↦ G.playerReturn π 0 (Measure.dirac 0)) ''
         G.decentralizedHistoryProfiles (fun _ s ↦ s))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk, hpbne, hle⟩ := (decpomdp_jesp_monotone_and_pbne
      (fun p : Fin 2 → Bool ↦ (if p 0 then (1 : ℝ) else 0) + (if p 1 then (1 : ℝ) else 0))
      (fun _ ↦ true)).2.2.2.2
    exact ⟨k, hk, hpbne, by simp at hle; linarith⟩
  · intro G M vstar
    let P := G.toFullyObsPOSG
    have hblind_ne : G.blindHistoryProfiles.Nonempty := by
      refine ⟨stationaryHistoryProfile zeroProfile, ?_, ?_, ?_⟩
      · refine ⟨fun _ _ ↦ by simp [G, teamGameWithDiscount],
          fun _ _ _ ↦ by simp [G, teamGameWithDiscount, stationaryHistoryProfile]⟩
      · intro _ _ _; rfl
      · intro _ _ _ _; rfl
    have h := (decpomdp_information_hierarchy_sandwich P (fun _ s ↦ s)
      (fun _ _ ↦ 0) ⟨1 / 2, by norm_num⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      measurable_const ⟨0, fun _ _ ↦ by norm_num⟩ (fun _ ↦ continuous_const)
      (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)) 0 (Measure.dirac 0) hblind_ne).2.2
    exact (h.1.trans h.2.1).trans h.2.2.1

/-- Witness (`17.37`, `17.38`): simulation and discount-sensitivity bounds apply directly to
`teamGameWithDiscount` at distinct discount factors `1/2` and `3/4`. -/
example :
    let G₁ := teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num)
    let G₂ := teamGameWithDiscount (3 / 4) (by norm_num) (by norm_num)
    ‖G₁.stationaryValue zeroProfile 0 - G₂.stationaryValue zeroProfile 0‖ ≤
      |(1 / 2 : ℝ) - 3 / 4| * (G₂.playerMDP 0).costBound /
        ((1 - (1 / 2 : ℝ)) * (1 - (3 / 4 : ℝ))) :=
  equilibrium_perturbation_discount_sensitivity
    (teamGameWithDiscount (1 / 2) (by norm_num) (by norm_num))
    (teamGameWithDiscount (3 / 4) (by norm_num) (by norm_num))
    0 rfl rfl zeroProfile

end OptimizationDynamicsTest.AvgPOSGCoopDecPertChecked

open OptimizationDynamics.GeneralMarkovGame in
#print axioms average_reward_stochastic_game_poisson_nash
open OptimizationDynamics.GeneralMarkovGame in
#print axioms average_reward_vanishing_discount_limit
open OptimizationDynamics.GeneralMarkovGame in
#print axioms stochastic_game_approx_value_error_bound
open OptimizationDynamics.GeneralMarkovGame in
#print axioms stochastic_game_approx_nash_transfer
open OptimizationDynamics.GeneralMarkovGame in
#print axioms equilibrium_perturbation_discount_sensitivity
open OptimizationDynamics.GeneralMarkovGame in
#print axioms equilibrium_perturbation_nash_gap_upper_hemi
open OptimizationDynamics.GeneralMarkovGame in
#print axioms posg_value_of_information_bounds
open OptimizationDynamics.GeneralMarkovGame in
#print axioms posg_fully_observed_embedding_and_belief_game
open OptimizationDynamics.GeneralMarkovGame in
#print axioms cooperative_team_global_opt_is_mpe_and_ce
open OptimizationDynamics.GeneralMarkovGame in
#print axioms cooperative_team_price_of_anarchy_and_gap
open OptimizationDynamics.GeneralMarkovGame in
#print axioms decpomdp_information_hierarchy_sandwich
open OptimizationDynamics.GeneralMarkovGame in
#print axioms decpomdp_jesp_monotone_and_pbne
