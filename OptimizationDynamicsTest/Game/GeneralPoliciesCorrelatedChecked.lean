/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.GeneralPoliciesAndCorrelated
import OptimizationDynamics.Game.Stochastic.GeneralTransitionsAndValues

/-!
# Verification tests for general policies, correlated equilibria, and transitions (`17.05`–`17.08`)

Instantiates all theorems from `GeneralPoliciesAndCorrelated.lean` and
`GeneralTransitionsAndValues.lean` on a continuous-state (`ℝ`), compact-metric continuous-action
(`Icc (-1 : ℝ) 1`) two-player stochastic game with distinct player discounts (`1/2`, `3/4`) and
prints axioms for every `@[main_result]` declaration.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest

open OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

private abbrev Act : Fin 2 → Type
  | 0 => Set.Icc (-1 : ℝ) 1
  | 1 => Set.Icc (-1 : ℝ) 1

private instance (i : Fin 2) : MetricSpace (Act i) :=
  match i with
  | 0 => inferInstanceAs (MetricSpace (Set.Icc (-1 : ℝ) 1))
  | 1 => inferInstanceAs (MetricSpace (Set.Icc (-1 : ℝ) 1))

private instance (i : Fin 2) : CompactSpace (Act i) :=
  match i with
  | 0 => inferInstanceAs (CompactSpace (Set.Icc (-1 : ℝ) 1))
  | 1 => inferInstanceAs (CompactSpace (Set.Icc (-1 : ℝ) 1))

private instance (i : Fin 2) : MeasurableSpace (Act i) :=
  match i with
  | 0 => inferInstanceAs (MeasurableSpace (Set.Icc (-1 : ℝ) 1))
  | 1 => inferInstanceAs (MeasurableSpace (Set.Icc (-1 : ℝ) 1))

private instance (i : Fin 2) : BorelSpace (Act i) :=
  match i with
  | 0 => inferInstanceAs (BorelSpace (Set.Icc (-1 : ℝ) 1))
  | 1 => inferInstanceAs (BorelSpace (Set.Icc (-1 : ℝ) 1))

private instance (i : Fin 2) : Nonempty (Act i) :=
  match i with
  | 0 => ⟨⟨0, by norm_num⟩⟩
  | 1 => ⟨⟨0, by norm_num⟩⟩

private noncomputable def branchProb (a : ∀ i : Fin 2, Act i) : ℝ :=
  (2 + ((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) + ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)) / 4

private lemma branchProb_nonneg (a : ∀ i : Fin 2, Act i) : 0 ≤ branchProb a := by
  dsimp only [branchProb]; linarith [(a 0).2.1, (a 1).2.1]

private lemma branchProb_le_one (a : ∀ i : Fin 2, Act i) : branchProb a ≤ 1 := by
  dsimp only [branchProb]; linarith [(a 0).2.2, (a 1).2.2]

private lemma continuous_branchProb : Continuous branchProb := by
  have h0 : Continuous (fun a : ∀ j : Fin 2, Act j ↦ ((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply (0 : Fin 2))
  have h1 : Continuous (fun a : ∀ j : Fin 2, Act j ↦ ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply (1 : Fin 2))
  exact ((continuous_const.add h0).add h1).div_const 4

private noncomputable def testTransition : Kernel (ℝ × (∀ i : Fin 2, Act i)) ℝ :=
  ⟨fun p ↦
    ENNReal.ofReal (branchProb p.2) • Measure.dirac (p.1 / 2 + 1) +
      ENNReal.ofReal (1 - branchProb p.2) • Measure.dirac (p.1 / 2 - 1), by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hbp : Measurable (fun p : ℝ × (∀ i : Fin 2, Act i) ↦ branchProb p.2) :=
      continuous_branchProb.measurable.comp measurable_snd
    have hm1 : Measurable (fun p : ℝ × (∀ i : Fin 2, Act i) ↦
        Measure.dirac (p.1 / 2 + 1) E) :=
      (Kernel.deterministic (fun p : ℝ × (∀ i : Fin 2, Act i) ↦ p.1 / 2 + 1)
        ((measurable_fst.div_const 2).add measurable_const)).measurable_coe hE
    have hm2 : Measurable (fun p : ℝ × (∀ i : Fin 2, Act i) ↦
        Measure.dirac (p.1 / 2 - 1) E) :=
      (Kernel.deterministic (fun p : ℝ × (∀ i : Fin 2, Act i) ↦ p.1 / 2 - 1)
        ((measurable_fst.div_const 2).sub measurable_const)).measurable_coe hE
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp hbp |>.mul hm1).add
      (ENNReal.measurable_ofReal.comp (measurable_const.sub hbp) |>.mul hm2)⟩

private instance : IsMarkovKernel testTransition :=
  ⟨fun p ↦ ⟨by
    change (ENNReal.ofReal (branchProb p.2) • Measure.dirac (p.1 / 2 + 1) +
      ENNReal.ofReal (1 - branchProb p.2) • Measure.dirac (p.1 / 2 - 1)) Set.univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (branchProb_nonneg p.2) (sub_nonneg.mpr (branchProb_le_one p.2))]
    simp⟩⟩

private noncomputable def testGame : GeneralMarkovGame (Fin 2) ℝ Act where
  transition := testTransition
  isMarkov_transition := inferInstance
  admissible _ _ := Set.univ
  isCompact_admissible _ _ := isCompact_univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost i _ a := match i with
    | 0 => ((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) * ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)
    | 1 => -((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) + ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)
  measurable_cost i := by
    have h0 : Measurable (fun p : ℝ × (∀ j : Fin 2, Act j) ↦
        ((p.2 0 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)
    have h1 : Measurable (fun p : ℝ × (∀ j : Fin 2, Act j) ↦
        ((p.2 1 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)
    fin_cases i
    · exact h0.mul h1
    · exact h0.neg.add h1
  bounded_cost i := by
    refine ⟨2, fun _ a ↦ ?_⟩
    have h0 : |((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 1 := abs_le.mpr (a 0).2
    have h1 : |((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 1 := abs_le.mpr (a 1).2
    fin_cases i
    · change |((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) * ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg ((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)]
    · change |-((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) + ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ 2
      calc |-((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ) + ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)|
          ≤ |-((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)| + |((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)| :=
            abs_add_le _ _
        _ = |((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)| + |((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)| := by
            rw [abs_neg]
        _ ≤ 2 := by linarith
  continuous_cost_right i _ := by
    have h0 : Continuous (fun a : ∀ j : Fin 2, Act j ↦ ((a 0 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (0 : Fin 2))
    have h1 : Continuous (fun a : ∀ j : Fin 2, Act j ↦ ((a 1 : Set.Icc (-1 : ℝ) 1) : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (1 : Fin 2))
    fin_cases i
    · exact h0.mul h1
    · exact h0.neg.add h1
  setwiseContinuous_transition v s := by
    have heq : (fun a : ∀ j : Fin 2, Act j ↦ ∫ s', v s' ∂testTransition (s, a)) = fun a ↦
        branchProb a * v (s / 2 + 1) + (1 - branchProb a) * v (s / 2 - 1) := funext fun a ↦ by
      change ∫ s', v s' ∂(ENNReal.ofReal (branchProb a) • Measure.dirac (s / 2 + 1) +
        ENNReal.ofReal (1 - branchProb a) • Measure.dirac (s / 2 - 1)) = _
      rw [integral_add_measure
            ((v.integrable _).smul_measure ENNReal.ofReal_ne_top)
            ((v.integrable _).smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal (branchProb_nonneg a),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (branchProb_le_one a)),
          integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    rw [heq]
    exact (continuous_branchProb.mul continuous_const).add
      ((continuous_const.sub continuous_branchProb).mul continuous_const)
  discount i := match i with
    | 0 => ⟨1 / 2, by norm_num⟩
    | 1 => ⟨3 / 4, by norm_num⟩
  discount_lt_one i := by
    fin_cases i
    · change ((⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ) < 1; norm_num
    · change ((⟨3 / 4, by norm_num⟩ : ℝ≥0) : ℝ) < 1; norm_num

private noncomputable def zeroStationary : StationaryProfile (Fin 2) ℝ Act where
  kernel i := match i with
    | 0 => Kernel.deterministic (fun _ : ℝ ↦ (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1))
        measurable_const
    | 1 => Kernel.deterministic (fun _ : ℝ ↦ (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1))
        measurable_const
  isMarkov i := by fin_cases i <;> infer_instance

example (m n : ℕ) :
    testGame.inducedNStepKernel (CorrelatedStationaryPolicy.ofStationary zeroStationary) (m + n) =
      (testGame.inducedNStepKernel (CorrelatedStationaryPolicy.ofStationary zeroStationary) n).comp
        (testGame.inducedNStepKernel (CorrelatedStationaryPolicy.ofStationary zeroStationary) m) :=
  (testGame.chapman_kolmogorov_stationary
    (CorrelatedStationaryPolicy.ofStationary zeroStationary) m n).1

example (s : ℝ) :
    IsCompact (testGame.OneStageCE (fun j ↦ testGame.stationaryValue zeroStationary j) s) :=
  (testGame.one_stage_correlated_eq_convex_compact
    (fun j ↦ testGame.stationaryValue zeroStationary j) s).2

example (i : Fin 2) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    testGame.correlatedPlayerReturn
      (CorrelatedHistoryPolicy.ofCorrelatedStationary
        (CorrelatedStationaryPolicy.ofStationary zeroStationary)) i μ₀ =
      ∫ s, testGame.correlatedStationaryValue
        (CorrelatedStationaryPolicy.ofStationary zeroStationary) i s ∂μ₀ :=
  testGame.correlated_stationary_eval_eq_return
    (CorrelatedStationaryPolicy.ofStationary zeroStationary) i μ₀

section Axioms
open OptimizationDynamics.GeneralMarkovGame
#print axioms independent_mixed_payoff_multilinear_and_convex
#print axioms independent_history_marginal_disintegration
#print axioms correlated_stationary_eval_eq_return
#print axioms markov_correlated_eq_implies_coarse_correlated_eq
#print axioms markov_perfect_embed_correlated_eq
#print axioms one_stage_correlated_eq_convex_compact
#print axioms chapman_kolmogorov_stationary
#print axioms chapman_kolmogorov_nonstationary
#print axioms induced_transition_tv_nonexpansive
#print axioms player_return_occupation_integral
#print axioms player_return_horizon_unfolding
#print axioms player_return_initial_law_decomposition
#print axioms stationary_value_lipschitz_in_policy_tv
end Axioms

end OptimizationDynamicsTest
