/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.Potential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructed JKO transport for a nonsmooth original potential

The absolute-value potential is continuous and convex with a quadratic bound.
Independent completed-square comparisons identify its selected point prox at
positive, negative and threshold inputs. The constructed probability step from a
non-Dirac two-atom law has exactly the predicted thresholded atoms and energy.
Its original measure-space optimality, uniqueness and discrete EVI are checked.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics Set
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinPotential

private lemma abs_convex : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma abs_quad_bound (x : ℝ) : |x| ≤ 1 * (1 + dist x 0 ^ 2) := by
  simp only [one_mul, Real.dist_eq, sub_zero, sq_abs]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private def prox (x : ℝ) : ℝ := potentialProxMap continuous_abs abs_convex zero_lt_one x

private lemma prox_one : prox 1 = 0 := by
  have h := potentialProxMap_objective_le continuous_abs abs_convex zero_lt_one (1 : ℝ) 0
  change |prox 1| + dist (prox 1) 1 ^ 2 / (2 * 1) ≤
    |(0 : ℝ)| + dist (0 : ℝ) 1 ^ 2 / (2 * 1) at h
  norm_num [Real.dist_eq, sq_abs] at h
  have hs : prox 1 ^ 2 = 0 := by nlinarith [le_abs_self (prox 1), sq_nonneg (prox 1)]
  exact sq_eq_zero_iff.mp hs

private lemma prox_three : prox 3 = 2 := by
  have h := potentialProxMap_objective_le continuous_abs abs_convex zero_lt_one (3 : ℝ) 2
  change |prox 3| + dist (prox 3) 3 ^ 2 / (2 * 1) ≤
    |(2 : ℝ)| + dist (2 : ℝ) 3 ^ 2 / (2 * 1) at h
  norm_num [Real.dist_eq, sq_abs] at h
  have hs : (prox 3 - 2) ^ 2 = 0 := by
    nlinarith [le_abs_self (prox 3), sq_nonneg (prox 3 - 2)]
  linarith [sq_eq_zero_iff.mp hs]

private lemma prox_neg_three : prox (-3) = -2 := by
  have h := potentialProxMap_objective_le continuous_abs abs_convex zero_lt_one (-3 : ℝ) (-2)
  change |prox (-3)| + dist (prox (-3)) (-3) ^ 2 / (2 * 1) ≤
    |(-2 : ℝ)| + dist (-2 : ℝ) (-3) ^ 2 / (2 * 1) at h
  norm_num [Real.dist_eq, sq_abs] at h
  have hs : (prox (-3) + 2) ^ 2 = 0 := by
    nlinarith [neg_le_abs (prox (-3)), sq_nonneg (prox (-3) + 2)]
  linarith [sq_eq_zero_iff.mp hs]

example : prox 1 = 0 ∧ prox 3 = 2 ∧ prox (-3) = -2 :=
  ⟨prox_one, prox_three, prox_neg_three⟩

private def law : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private lemma half_sum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private instance : IsProbabilityMeasure law := ⟨by norm_num [law]; exact half_sum⟩

private lemma second_moment : (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) = 5 := by
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 5 := by ring
    _ = 5 := by rw [half_sum, one_mul]

private def initial : WassersteinTwoProbability (0 : ℝ) :=
  ⟨law.toProbabilityMeasure, by
    change (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) < ∞
    rw [second_moment]
    norm_num⟩

private def step : WassersteinTwoProbability (0 : ℝ) :=
  potentialJKOStep continuous_abs abs_convex zero_lt_one initial

private lemma step_law : (step.toProbabilityMeasure : Measure ℝ) =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 := by
  have hm : Measurable prox :=
    (lipschitzWith_potentialProxMap continuous_abs abs_convex zero_lt_one).continuous.measurable
  change law.map prox = _
  rw [law, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac, Measure.map_dirac, prox_one, prox_three]

-- The actual new probability is non-Dirac and records thresholding at both atoms.
example : step.toProbabilityMeasure.toMeasure {0} = 1 / 2 ∧
    step.toProbabilityMeasure.toMeasure {2} = 1 / 2 := by
  rw [step_law]
  norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

example : (∫ x, |x| ∂(step.toProbabilityMeasure : Measure ℝ)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall abs_nonneg)
    continuous_abs.aestronglyMeasurable, step_law]
  norm_num [lintegral_add_measure, lintegral_smul_measure]

private lemma actual_step : IsJKOStep 0 1 (fun ρ ↦ ∫ x, |x| ∂ρ)
    (initial.toProbabilityMeasure : Measure ℝ) (step.toProbabilityMeasure : Measure ℝ) :=
  isJKOStep_potentialJKOStep continuous_abs abs_convex abs_nonneg 1 abs_quad_bound
    zero_lt_one initial

-- The constructed result is the original JKO predicate on the entire original domain.
example (ρ : Measure ℝ) (hρ : ρ ∈ secondMomentProbabilities (0 : ℝ)) :
    (∫ x, |x| ∂(step.toProbabilityMeasure : Measure ℝ)) +
        (wassersteinTwoCost (step.toProbabilityMeasure : Measure ℝ)
          (initial.toProbabilityMeasure : Measure ℝ)).toReal / (2 * 1) ≤
      (∫ x, |x| ∂ρ) +
        (wassersteinTwoCost ρ (initial.toProbabilityMeasure : Measure ℝ)).toReal / (2 * 1) :=
  actual_step.2.2.2 hρ

example (ν : WassersteinTwoProbability (0 : ℝ))
    (hν : IsJKOStep 0 1 (fun ρ ↦ ∫ x, |x| ∂ρ) (initial.toProbabilityMeasure : Measure ℝ)
      (ν.toProbabilityMeasure : Measure ℝ)) : ν = step :=
  eq_potentialJKOStep_of_isJKOStep continuous_abs abs_convex abs_nonneg 1 abs_quad_bound
    zero_lt_one initial ν hν

example (σ : WassersteinTwoProbability (0 : ℝ)) :
    (dist step σ ^ 2 - dist initial σ ^ 2) / 2 +
        (∫ x, |x| ∂(step.toProbabilityMeasure : Measure ℝ)) ≤
      (∫ x, |x| ∂(σ.toProbabilityMeasure : Measure ℝ)) - dist step initial ^ 2 / 2 := by
  simpa only [step, mul_one] using potentialJKOStep_discrete_evi continuous_abs abs_convex
    abs_nonneg 1 abs_quad_bound zero_lt_one initial σ

end OptimizationDynamicsTest.WassersteinPotential
