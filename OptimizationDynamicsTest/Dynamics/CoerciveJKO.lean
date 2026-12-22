/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.CoerciveJKO
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.Tactic.NormNum

/-!
# Noncompact-state JKO with nonconvex hard energy and infinite input energy

On the native real line, the energy is finite only at two endpoint Dirac laws.
Its actual finite weak sublevels are proved compact, and weak lower
semicontinuity is derived. The input Dirac at one half has infinite energy and a
finite second moment. General coercive existence constructs an actual finite
minimizer over the entire original measure domain. Independent classification
and exact Dirac transport calculations check all minimizers and the attained 1/8.
-/

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics Set
open scoped ENNReal
namespace OptimizationDynamicsTest.CoerciveJKO
private def left : ProbabilityMeasure ℝ := (Measure.dirac 0).toProbabilityMeasure
private def right : ProbabilityMeasure ℝ := (Measure.dirac 1).toProbabilityMeasure
private def E (ν : Measure ℝ) : ℝ≥0∞ := by
  classical
  exact if ν = Measure.dirac 0 ∨ ν = Measure.dirac 1 then 0 else ∞

private lemma E_lsc : LowerSemicontinuous (fun ν : ProbabilityMeasure ℝ ↦ E ν) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  by_cases hr : r = ∞
  · subst r
    simp
  · have heq : (fun ν : ProbabilityMeasure ℝ ↦ E ν) ⁻¹' Iic r =
        ({left, right} : Set (ProbabilityMeasure ℝ)) := by
      ext ν
      have hiff : ((ν : Measure ℝ) = Measure.dirac 0 ∨
          (ν : Measure ℝ) = Measure.dirac 1) ↔ ν = left ∨ ν = right := by
        constructor
        · rintro (h | h)
          · exact Or.inl (ProbabilityMeasure.toMeasure_injective h)
          · exact Or.inr (ProbabilityMeasure.toMeasure_injective h)
        · rintro (rfl | rfl) <;> simp [left, right]
      simp only [mem_preimage, mem_Iic, E, mem_insert_iff, mem_singleton_iff]
      split_ifs with h
      · simp only [zero_le, true_iff]
        exact hiff.mp h
      · simp only [top_le_iff, hr, false_iff]
        exact fun hn ↦ h (hiff.mpr hn)
    rw [heq]
    exact (Set.toFinite _).isClosed


private lemma E_compact (M : ℝ≥0∞) (hM : M < ∞) :
    IsCompact {ν : ProbabilityMeasure ℝ | E (ν : Measure ℝ) ≤ M} := by
  have heq : {ν : ProbabilityMeasure ℝ | E (ν : Measure ℝ) ≤ M} = {left, right} := by
    ext ν
    by_cases h : (ν : Measure ℝ) = Measure.dirac 0 ∨ (ν : Measure ℝ) = Measure.dirac 1
    · rcases h with h | h
      · have hv : ν = left := ProbabilityMeasure.toMeasure_injective h
        simp [E, hv, left, right]
      · have hv : ν = right := ProbabilityMeasure.toMeasure_injective h
        simp [E, hv, left, right]
    · have hL : ν ≠ left := fun hn ↦ h (Or.inl (congrArg ProbabilityMeasure.toMeasure hn))
      have hR : ν ≠ right := fun hn ↦ h (Or.inr (congrArg ProbabilityMeasure.toMeasure hn))
      simp only [mem_ofPred_eq, E, ite_eq_right h, top_le_iff, mem_insert_iff,
        mem_singleton_iff, hL, hR, or_self]
      constructor
      · exact fun he ↦ hM.ne he
      · exact False.elim
  rw [heq]
  exact (Set.toFinite _).isCompact

private def initial : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.dirac 0 (1 / 2)

example : E (initial.toProbabilityMeasure : Measure ℝ) = ∞ := by
  have hL : (initial.toProbabilityMeasure : Measure ℝ) ≠ Measure.dirac 0 := by
    intro h
    have he := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
    norm_num [initial, WassersteinTwoProbability.dirac] at he
  have hR : (initial.toProbabilityMeasure : Measure ℝ) ≠ Measure.dirac 1 := by
    intro h
    have he := congrArg (fun μ : Measure ℝ ↦ μ {1}) h
    norm_num [initial, WassersteinTwoProbability.dirac] at he
  simp [E, hL, hR]

example : ∃ ν : Measure ℝ,
    IsExtendedJKOStep 0 1 E (initial.toProbabilityMeasure : Measure ℝ) ν ∧
      E ν < ∞ ∧ extendedJKOObjective 1 E (initial.toProbabilityMeasure : Measure ℝ) ν < ∞ := by
  exact exists_finite_isExtendedJKOStep_of_compact_energy_sublevels
    0 E_lsc E_compact (by norm_num) initial
    (WassersteinTwoProbability.dirac 0 0) (by simp [E, WassersteinTwoProbability.dirac])

private lemma classify {ν : Measure ℝ} (hν : IsExtendedJKOStep 0 1 E
    (initial.toProbabilityMeasure : Measure ℝ) ν) :
    ν = Measure.dirac 0 ∨ ν = Measure.dirac 1 := by
  have hb := hν.2.2.2 (WassersteinTwoProbability.dirac 0 0).mem_secondMomentProbabilities
  change extendedJKOObjective 1 E (initial.toProbabilityMeasure : Measure ℝ) ν ≤
    extendedJKOObjective 1 E (initial.toProbabilityMeasure : Measure ℝ) (Measure.dirac 0) at hb
  by_contra hn
  change E ν + _ ≤ _ at hb
  rw [E, ite_eq_right hn, top_add] at hb
  have hf : extendedJKOObjective 1 E (initial.toProbabilityMeasure : Measure ℝ)
      (Measure.dirac 0) < ∞ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨by simp [E], ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    exact wassersteinTwoCost_lt_top 0 (WassersteinTwoProbability.dirac 0 0).finiteMoment
      initial.finiteMoment
  exact (hb.trans_lt hf).false

example {ν : Measure ℝ} (hν : IsExtendedJKOStep 0 1 E
    (initial.toProbabilityMeasure : Measure ℝ) ν) :
    extendedJKOObjective 1 E (initial.toProbabilityMeasure : Measure ℝ) ν = 1 / 8 := by
  rcases classify hν with rfl | rfl <;>
    norm_num [extendedJKOObjective, E, initial, WassersteinTwoProbability.dirac,
      wassersteinTwoCost_dirac, edist_dist, Real.dist_eq]
  all_goals rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  all_goals norm_num [pow_two, ← ENNReal.mul_inv]

end OptimizationDynamicsTest.CoerciveJKO
