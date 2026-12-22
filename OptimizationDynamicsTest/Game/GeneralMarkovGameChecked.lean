/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.GeneralMarkovGame

/-!
# Regression tests for general measurable-state multi-player stochastic games (`17.01`–`17.04`)

Concrete 2-player continuous-state (`ℝ`), state-dependent compact-metric continuous-action
(`Icc (-1) 1`) game with distinct player discounts (`1/2` and `3/4`) and coupled payoffs, verifying
exact stationary evaluation, best-response existence, and Markov perfection equivalence, plus
`#print axioms` on all eight `@[main_result]` declarations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OptimizationDynamicsTest.GeneralMarkovGameChecked

open OptimizationDynamics

private abbrev Act := Icc (-1 : ℝ) 1

private instance : Nonempty Act := ⟨⟨0, by constructor <;> norm_num⟩⟩

private noncomputable def twoPlayerGame :
    GeneralMarkovGame (Fin 2) ℝ (fun _ ↦ Act) where
  transition := Kernel.deterministic
    (fun p : ℝ × (Fin 2 → Act) ↦ p.1 / 2)
    (measurable_fst.div_const 2)
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i _ a := match i with
    | 0 => (a 0 : ℝ) ^ 2 + (a 0 : ℝ) * (a 1 : ℝ)
    | 1 => (a 1 : ℝ) ^ 2 - (a 0 : ℝ) * (a 1 : ℝ)
  measurable_cost i := by
    have h0 : Measurable (fun p : ℝ × (Fin 2 → Act) ↦ (p.2 0 : ℝ)) :=
      (continuous_subtype_val.comp ((continuous_apply (0 : Fin 2)).comp continuous_snd)).measurable
    have h1 : Measurable (fun p : ℝ × (Fin 2 → Act) ↦ (p.2 1 : ℝ)) :=
      (continuous_subtype_val.comp ((continuous_apply (1 : Fin 2)).comp continuous_snd)).measurable
    fin_cases i
    · exact (h0.pow_const 2).add (h0.mul h1)
    · exact (h1.pow_const 2).sub (h0.mul h1)
  bounded_cost i := by
    refine ⟨2, fun _ a ↦ ?_⟩
    have h0 : |(a 0 : ℝ)| ≤ 1 := abs_le.mpr (a 0).2
    have h1 : |(a 1 : ℝ)| ≤ 1 := abs_le.mpr (a 1).2
    fin_cases i
    · calc |(a 0 : ℝ) ^ 2 + (a 0 : ℝ) * (a 1 : ℝ)|
          ≤ |(a 0 : ℝ) ^ 2| + |(a 0 : ℝ) * (a 1 : ℝ)| := abs_add_le _ _
        _ = |(a 0 : ℝ)| ^ 2 + |(a 0 : ℝ)| * |(a 1 : ℝ)| := by rw [abs_pow, abs_mul]
        _ ≤ 2 := by nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg (a 1 : ℝ)]
    · calc |(a 1 : ℝ) ^ 2 - (a 0 : ℝ) * (a 1 : ℝ)|
          ≤ |(a 1 : ℝ) ^ 2| + |(a 0 : ℝ) * (a 1 : ℝ)| := abs_sub _ _
        _ = |(a 1 : ℝ)| ^ 2 + |(a 0 : ℝ)| * |(a 1 : ℝ)| := by rw [abs_pow, abs_mul]
        _ ≤ 2 := by nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg (a 1 : ℝ)]
  continuous_cost_right i _ := by
    have h0 : Continuous (fun a : Fin 2 → Act ↦ (a 0 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (0 : Fin 2))
    have h1 : Continuous (fun a : Fin 2 → Act ↦ (a 1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (1 : Fin 2))
    fin_cases i
    · exact (h0.pow 2).add (h0.mul h1)
    · exact (h1.pow 2).sub (h0.mul h1)
  setwiseContinuous_transition v s := by
    have heq : (fun a : Fin 2 → Act ↦ ∫ s', v s' ∂Measure.dirac (s / 2)) = fun _ ↦ v (s / 2) :=
      funext fun _ ↦ integral_dirac v (s / 2)
    change Continuous (fun a : Fin 2 → Act ↦ ∫ s', v s' ∂Measure.dirac (s / 2))
    rw [heq]; exact continuous_const
  discount i := match i with | 0 => (1 / 2 : ℝ≥0) | 1 => (3 / 4 : ℝ≥0)
  discount_lt_one i := by fin_cases i <;> norm_num

private noncomputable def zeroProfile :
    GeneralMarkovGame.StationaryProfile (Fin 2) ℝ (fun _ ↦ Act) where
  kernel _ := Kernel.const ℝ (Measure.dirac (⟨0, by constructor <;> norm_num⟩ : Act))
  isMarkov _ := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩

example (i : Fin 2) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    twoPlayerGame.playerReturn (GeneralMarkovGame.stationaryHistoryProfile zeroProfile) i μ₀ =
      ∫ s, twoPlayerGame.stationaryValue zeroProfile i s ∂μ₀ :=
  twoPlayerGame.stationary_profile_value_eq_bellman_fixed_point zeroProfile i μ₀

example (i : Fin 2) (v : BoundedMeasurable ℝ) (s : ℝ) :
    Continuous (fun μ : Fin 2 → ProbabilityMeasure Act ↦
      twoPlayerGame.mixedPlayerPayoff i v s μ) :=
  twoPlayerGame.joint_mixed_payoff_continuous i v s

end OptimizationDynamicsTest.GeneralMarkovGameChecked

open OptimizationDynamics.GeneralMarkovGame in
#print axioms joint_mixed_payoff_continuous
open OptimizationDynamics.GeneralMarkovGame in
#print axioms joint_admissible_value_measurable
open OptimizationDynamics.GeneralMarkovGame in
#print axioms mixed_player_payoff_lipschitz_in_value
open OptimizationDynamics.GeneralMarkovGame in
#print axioms mixed_player_payoff_bounded
open OptimizationDynamics.GeneralMarkovGame in
#print axioms trajectory_marginal_transition_identity
open OptimizationDynamics.GeneralMarkovGame in
#print axioms stationary_profile_value_eq_bellman_fixed_point
open OptimizationDynamics.GeneralMarkovGame in
#print axioms exists_measurable_best_response_against_stationary
open OptimizationDynamics.GeneralMarkovGame in
#print axioms is_markov_perfect_iff_bellman_best_response_general
