/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.CompactJKO
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.Tactic.NormNum

/-!
# Nonconvex extended JKO minimizers on the native compact unit interval

The energy is zero at the two endpoint Dirac probabilities and infinite at every
other measure. Its weak lower semicontinuity is derived from the native closed
finite sublevels. A half-endpoint mixture has infinite energy but the general
compact-state existence theorem constructs a finite minimizer on the entire
original second-moment measure domain. Independent exact transport calculations
prove both endpoint laws minimize with objective 1/4 and classify all minimizers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics Set
open scoped ENNReal
namespace OptimizationDynamicsTest.CompactJKO

private def left : ProbabilityMeasure unitInterval := (Measure.dirac 0).toProbabilityMeasure
private def right : ProbabilityMeasure unitInterval := (Measure.dirac 1).toProbabilityMeasure
private def initial : Measure unitInterval :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure initial := ⟨by
  norm_num [initial, Measure.add_apply, Measure.smul_apply]
  simpa only [one_div] using ENNReal.add_halves 1⟩

private def E (ν : Measure unitInterval) : ℝ≥0∞ := by
  classical
  exact if ν = Measure.dirac 0 ∨ ν = Measure.dirac 1 then 0 else ∞

private lemma E_lsc : LowerSemicontinuous (fun ν : ProbabilityMeasure unitInterval ↦ E ν) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  by_cases hr : r = ∞
  · subst r
    simp
  · have heq : (fun ν : ProbabilityMeasure unitInterval ↦ E ν) ⁻¹' Iic r =
        ({left, right} : Set (ProbabilityMeasure unitInterval)) := by
      ext ν
      have hiff : ((ν : Measure unitInterval) = Measure.dirac 0 ∨
          (ν : Measure unitInterval) = Measure.dirac 1) ↔ ν = left ∨ ν = right := by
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

private lemma initial_ne_left : initial ≠ Measure.dirac 0 := by
  intro h
  have he := congrArg (fun μ : Measure unitInterval ↦ μ {0}) h
  norm_num [initial, Measure.add_apply, Measure.smul_apply, zero_ne_one] at he

private lemma initial_ne_right : initial ≠ Measure.dirac 1 := by
  intro h
  have he := congrArg (fun μ : Measure unitInterval ↦ μ {1}) h
  norm_num [initial, Measure.add_apply, Measure.smul_apply, zero_ne_one] at he

example : E initial = ∞ := by simp [E, initial_ne_left, initial_ne_right]

example : ∃ ν : Measure unitInterval,
    IsExtendedJKOStep 0 1 E initial ν ∧ E ν < ∞ ∧ extendedJKOObjective 1 E initial ν < ∞ := by
  exact exists_finite_isExtendedJKOStep_of_compact 0 E_lsc (by norm_num)
    initial.toProbabilityMeasure left (by simp [E, left])

private lemma cost_left : wassersteinTwoCost (Measure.dirac 0) initial = 1 / 2 := by
  rw [wassersteinTwoCost_comm, wassersteinTwoCost_dirac_right]
  simp [initial, lintegral_add_measure, lintegral_smul_measure, edist_dist,
    Subtype.dist_eq]

private lemma cost_right : wassersteinTwoCost (Measure.dirac 1) initial = 1 / 2 := by
  rw [wassersteinTwoCost_comm, wassersteinTwoCost_dirac_right]
  simp [initial, lintegral_add_measure, lintegral_smul_measure, edist_dist,
    Subtype.dist_eq, Real.dist_eq]

private lemma objective_left : extendedJKOObjective 1 E initial (Measure.dirac 0) = 1 / 4 := by
  norm_num [extendedJKOObjective, E, cost_left]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [← ENNReal.mul_inv]

private lemma objective_right : extendedJKOObjective 1 E initial (Measure.dirac 1) = 1 / 4 := by
  norm_num [extendedJKOObjective, E, cost_right]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [← ENNReal.mul_inv]

private lemma left_minimizes : IsExtendedJKOStep 0 1 E initial (Measure.dirac 0) := by
  refine ⟨by norm_num, ⟨inferInstance, secondMoment_lt_top_of_compact 0 initial⟩,
    ⟨inferInstance, secondMoment_lt_top_of_compact 0 (Measure.dirac 0)⟩, ?_⟩
  intro ρ _
  change extendedJKOObjective 1 E initial _ ≤ extendedJKOObjective 1 E initial ρ
  by_cases h : ρ = Measure.dirac 0 ∨ ρ = Measure.dirac 1
  · rcases h with rfl | rfl
    · exact le_rfl
    · rw [objective_left, objective_right]
  · change _ ≤ E ρ + _
    rw [E, ite_eq_right h, top_add]
    exact le_top

private lemma right_minimizes : IsExtendedJKOStep 0 1 E initial (Measure.dirac 1) := by
  refine ⟨by norm_num, ⟨inferInstance, secondMoment_lt_top_of_compact 0 initial⟩,
    ⟨inferInstance, secondMoment_lt_top_of_compact 0 (Measure.dirac 1)⟩, ?_⟩
  intro ρ _
  change extendedJKOObjective 1 E initial _ ≤ extendedJKOObjective 1 E initial ρ
  by_cases h : ρ = Measure.dirac 0 ∨ ρ = Measure.dirac 1
  · rcases h with rfl | rfl
    · rw [objective_left, objective_right]
    · exact le_rfl
  · change _ ≤ E ρ + _
    rw [E, ite_eq_right h, top_add]
    exact le_top

example : ∃ ν ρ : Measure unitInterval,
    IsExtendedJKOStep 0 1 E initial ν ∧ IsExtendedJKOStep 0 1 E initial ρ ∧ ν ≠ ρ := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, left_minimizes, right_minimizes, ?_⟩
  intro h
  have he := congrArg (fun μ : Measure unitInterval ↦ μ {0}) h
  norm_num [zero_ne_one] at he

example {ν : Measure unitInterval} (hν : IsExtendedJKOStep 0 1 E initial ν) :
    ν = Measure.dirac 0 ∨ ν = Measure.dirac 1 := by
  have hb := hν.2.2.2 left_minimizes.2.2.1
  change extendedJKOObjective 1 E initial ν ≤
    extendedJKOObjective 1 E initial (Measure.dirac 0) at hb
  rw [objective_left] at hb
  by_contra hn
  change E ν + _ ≤ _ at hb
  rw [E, ite_eq_right hn, top_add] at hb
  norm_num at hb

end OptimizationDynamicsTest.CompactJKO
