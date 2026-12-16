/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.ExtendedJKO
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite initial potential energy and actual JKO regularization

Map the native geometric probability with parameter 7/8 by n ↦ 2^n. Its weighted
second moments form a convergent geometric series, while its weighted fourth
moments grow geometrically. The actual probability therefore has finite second
moment and infinite quartic energy. The constructed extended JKO step has finite
energy, is unique over original measures, and differs from the original input.
The old all-real Bochner-default optimizer is checked to fail the extended problem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics Set
open scoped ENNReal
namespace OptimizationDynamicsTest.ExtendedPotential

private def p : unitInterval := ⟨7 / 8, by norm_num⟩
private lemma p_ne_zero : p ≠ 0 := by
  intro h
  have := congrArg (fun t : unitInterval ↦ (t : ℝ)) h
  norm_num [p] at this

private def law : Measure ℝ := (geometricMeasure p).map (fun n ↦ (2 : ℝ) ^ n)
private instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure ((geometricMeasure p).map (fun n ↦ (2 : ℝ) ^ n)))
private lemma hm : Measurable (fun n : ℕ ↦ (2 : ℝ) ^ n) := measurable_of_countable _

private lemma weight (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖a ^ n‖ = ((1 / 8 : ℝ) * a) ^ n * (7 / 8) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha n)]
  change (1 - 7 / 8 : ℝ) ^ n * (7 / 8) * a ^ n = _
  norm_num only [show (1 - 7 / 8 : ℝ) = 1 / 8 by norm_num]
  rw [mul_pow]
  ring

private lemma square (n : ℕ) : dist ((2 : ℝ) ^ n) 0 ^ 2 = (4 : ℝ) ^ n := by
  rw [Real.dist_eq, sub_zero, sq_abs, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

private lemma fourth (n : ℕ) : dist ((2 : ℝ) ^ n) 0 ^ 4 = (16 : ℝ) ^ n := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n),
    ← pow_mul, Nat.mul_comm n 4, pow_mul]
  norm_num

private lemma square_integrable : Integrable (fun x : ℝ ↦ dist x 0 ^ 2) law := by
  change Integrable (fun x : ℝ ↦ dist x 0 ^ 2) ((geometricMeasure p).map _)
  apply (integrable_map_measure
    (by fun_prop : Measurable (fun x : ℝ ↦ dist x 0 ^ 2)).aestronglyMeasurable
    hm.aemeasurable).mpr
  change Integrable (fun n ↦ dist ((2 : ℝ) ^ n) 0 ^ 2) (geometricMeasure p)
  simp_rw [square]
  apply (integrable_geometricMeasure_iff p_ne_zero).mpr
  simp_rw [weight 4 (by norm_num)]
  norm_num only [show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num]
  exact (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).summable.mul_right _

private lemma fourth_not_integrable : ¬ Integrable (fun x : ℝ ↦ dist x 0 ^ 4) law := by
  intro hi
  have hcomp := hi.comp_measurable hm
  change Integrable (fun n ↦ dist ((2 : ℝ) ^ n) 0 ^ 4) (geometricMeasure p) at hcomp
  simp_rw [fourth] at hcomp
  have hs := (integrable_geometricMeasure_iff p_ne_zero).mp hcomp
  simp_rw [weight 16 (by norm_num)] at hs
  norm_num only [show (1 / 8 : ℝ) * 16 = 2 by norm_num] at hs
  have hbad : Summable (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
    (summable_mul_right_iff (by norm_num : (7 / 8 : ℝ) ≠ 0)).mp hs
  have hc := summable_geometric_iff_norm_lt_one.mp hbad
  norm_num at hc

private def initial : WassersteinTwoProbability (0 : ℝ) :=
  ⟨law.toProbabilityMeasure, by
    change (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) < ∞
    have hf := (hasFiniteIntegral_iff_ofReal (.of_forall fun x : ℝ ↦ sq_nonneg (dist x 0))).mp
      square_integrable.hasFiniteIntegral
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hf⟩

private lemma infinite_energy : (∫⁻ x, ENNReal.ofReal (dist x (0 : ℝ) ^ 4) ∂law) = ∞ := by
  by_contra h
  have hi : Integrable (fun x : ℝ ↦ dist x 0 ^ 4) law :=
    ⟨(by fun_prop : Measurable (fun x : ℝ ↦ dist x 0 ^ 4)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ pow_nonneg dist_nonneg 4)).mpr
        (lt_top_iff_ne_top.mpr h)⟩
  exact fourth_not_integrable hi

example : (∫ x, dist x (0 : ℝ) ^ 4 ∂law) = 0 := integral_undef fourth_not_integrable


private def V (x : ℝ) : ℝ := dist x 0 ^ 4
private lemma V_continuous : Continuous V :=
  ((continuous_id : Continuous (fun x : ℝ ↦ x)).dist continuous_const).pow 4
private lemma V_convex : ConvexOn ℝ univ V :=
  (convexOn_univ_dist (0 : ℝ)).pow (fun _ _ ↦ dist_nonneg) 4
private lemma V_nonneg (x : ℝ) : 0 ≤ V x := pow_nonneg dist_nonneg 4

private def actual : WassersteinTwoProbability (0 : ℝ) :=
  potentialJKOStep V_continuous V_convex zero_lt_one initial

private lemma actual_step : IsExtendedJKOStep 0 1 (extendedPotentialEnergy V) law
    (actual.toProbabilityMeasure : Measure ℝ) :=
  isExtendedJKOStep_potentialJKOStep V_continuous V_convex V_nonneg zero_lt_one initial

private lemma actual_energy_finite :
    extendedPotentialEnergy V (actual.toProbabilityMeasure : Measure ℝ) < ∞ :=
  extendedPotentialEnergy_potentialJKOStep_lt_top V_continuous V_convex V_nonneg
    zero_lt_one initial

-- The actual input is a probability of finite second moment and infinite quartic energy.
example : (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) < ∞ ∧ extendedPotentialEnergy V law = ∞ :=
  ⟨initial.finiteMoment, infinite_energy⟩

-- The constructor starts from that infinite-energy input without an energy-finiteness witness.
example : IsExtendedJKOStep 0 1 (extendedPotentialEnergy V) law
    (actual.toProbabilityMeasure : Measure ℝ) ∧
      extendedPotentialEnergy V (actual.toProbabilityMeasure : Measure ℝ) < ∞ :=
  ⟨actual_step, actual_energy_finite⟩

private lemma actual_ne_input : (actual.toProbabilityMeasure : Measure ℝ) ≠ law := by
  intro h
  have hf := actual_energy_finite
  rw [h, show extendedPotentialEnergy V law = ∞ from infinite_energy] at hf
  exact (lt_irrefl ∞) hf

-- A real Bochner default for a nonintegrable potential produces a different minimization
-- problem. The original all-real predicate really does accept the unchanged input here.
private lemma old_step : IsJKOStep 0 1 (fun ρ ↦ ∫ x, V x ∂ρ) law law := by
  refine ⟨zero_lt_one, initial.mem_secondMomentProbabilities,
    initial.mem_secondMomentProbabilities, ?_⟩
  intro ρ _
  change (∫ x, V x ∂law) + (wassersteinTwoCost law law).toReal / (2 * 1) ≤ _
  rw [show (∫ x, V x ∂law) = 0 from integral_undef fourth_not_integrable,
    wassersteinTwoCost_self]
  simp only [ENNReal.toReal_zero, zero_div, zero_add]
  exact add_nonneg (integral_nonneg V_nonneg) (by positivity)

-- The actual extended-energy objective excludes this old-default optimizer.
example : IsJKOStep 0 1 (fun ρ ↦ ∫ x, V x ∂ρ) law law ∧
    ¬ IsExtendedJKOStep 0 1 (extendedPotentialEnergy V) law law := by
  refine ⟨old_step, fun h ↦ ?_⟩
  have he := eq_potentialJKOStep_of_isExtendedJKOStep V_continuous V_convex V_nonneg
    zero_lt_one initial law h
  exact actual_ne_input he.symm

-- Uniqueness ranges over original measures, not merely a preselected finite-energy subset.
example : ∃! ν : Measure ℝ, IsExtendedJKOStep 0 1 (extendedPotentialEnergy V) law ν :=
  existsUnique_extended_jko_potential V_continuous V_convex V_nonneg zero_lt_one initial

example (σ : WassersteinTwoProbability (0 : ℝ))
    (hσ : Integrable V (σ.toProbabilityMeasure : Measure ℝ)) :
    (dist actual σ ^ 2 - dist initial σ ^ 2) / 2 +
        (∫ x, V x ∂(actual.toProbabilityMeasure : Measure ℝ)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure ℝ)) - dist actual initial ^ 2 / 2 := by
  simpa only [actual, mul_one] using potentialJKOStep_discrete_evi_of_integrable
    V_continuous V_convex V_nonneg zero_lt_one initial σ hσ

-- For a quadratic potential, every P2 measure has a finite integral and the APIs agree.
example (μ ν : WassersteinTwoProbability (0 : ℝ)) :
    IsExtendedJKOStep 0 1 (extendedPotentialEnergy (fun x : ℝ ↦ dist x 0 ^ 2))
      (μ.toProbabilityMeasure : Measure ℝ) (ν.toProbabilityMeasure : Measure ℝ) ↔
        IsJKOStep 0 1 (fun ρ ↦ ∫ x, dist x (0 : ℝ) ^ 2 ∂ρ)
          (μ.toProbabilityMeasure : Measure ℝ) (ν.toProbabilityMeasure : Measure ℝ) :=
  isExtendedJKOStep_iff_isJKOStep_potential (by fun_prop)
    ((convexOn_univ_dist (0 : ℝ)).pow (fun _ _ ↦ dist_nonneg) 2)
    (fun _ ↦ sq_nonneg _) 1 (fun _ ↦ by simp only [one_mul, Pi.pow_apply]; linarith)
    zero_lt_one μ ν

end OptimizationDynamicsTest.ExtendedPotential
