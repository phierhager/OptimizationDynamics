/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual second-moment metric, native measures and the original JKO domain

A two-atom probability has squared W2 distance five to the origin and W1 distance
two under the derived inclusion. Rebasing preserves the metric but changes its
second moment to 9605. Native set equivalence and zero-energy JKO uniqueness
exercise the entire original measure domain. Incomplete rational states require
no completeness certificate to construct the metric.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics Set
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinTwoMetric

private def law : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private lemma half_sum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private instance : IsProbabilityMeasure law := ⟨by norm_num [law]; exact half_sum⟩

private lemma law_first_moment : (∫⁻ x, edist x (0 : ℝ) ∂law) = 2 := by
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 2 := by ring
    _ = 2 := by rw [half_sum, one_mul]

private lemma law_second_moment : (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) = 5 := by
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 5 := by ring
    _ = 5 := by rw [half_sum, one_mul]

private def mixed : WassersteinTwoProbability (0 : ℝ) :=
  ⟨law.toProbabilityMeasure, by
    change (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) < ∞
    rw [law_second_moment]
    norm_num⟩

private lemma mixed_sq_distance :
    dist mixed (WassersteinTwoProbability.dirac (0 : ℝ) 0) ^ 2 = 5 := by
  rw [WassersteinTwoProbability.dist_sq_eq_cost]
  change (wassersteinTwoCost law (Measure.dirac 0)).toReal = 5
  rw [wassersteinTwoCost_dirac_right, law_second_moment]
  norm_num

example : dist mixed (WassersteinTwoProbability.dirac (0 : ℝ) 0) ^ 2 = 5 := mixed_sq_distance

-- The first-moment proof is derived from the supplied second moment.
example : dist mixed.toWassersteinOneProbability
    (WassersteinOneProbability.dirac (0 : ℝ) 0) = 2 := by
  rw [WassersteinOneProbability.dist_eq]
  change (wassersteinOneEDist law (Measure.dirac 0)).toReal = 2
  rw [wassersteinOneEDist_dirac_right, law_first_moment]
  norm_num

example : (mixed.rebase 100).toProbabilityMeasure = mixed.toProbabilityMeasure ∧
    dist (mixed.rebase 100) (WassersteinTwoProbability.dirac (100 : ℝ) 0) ^ 2 = 5 := by
  refine ⟨rfl, ?_⟩
  have hd : WassersteinTwoProbability.rebaseIsometryEquiv (0 : ℝ) 100
      (WassersteinTwoProbability.dirac (0 : ℝ) 0) =
      WassersteinTwoProbability.dirac (100 : ℝ) 0 := by
    apply WassersteinTwoProbability.ext
    rfl
  rw [← hd, show mixed.rebase 100 =
    WassersteinTwoProbability.rebaseIsometryEquiv (0 : ℝ) 100 mixed from rfl,
    (WassersteinTwoProbability.rebaseIsometryEquiv (0 : ℝ) 100).isometry.dist_eq]
  exact mixed_sq_distance

-- The basepoint changes the moment itself, while preserving its finiteness.
example : (∫⁻ x, edist x (100 : ℝ) ^ 2 ∂law) = 9605 := by
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 9605 := by ring
    _ = 9605 := by rw [half_sum, one_mul]

-- The equivalence includes every measure in the original JKO feasible set.
example (σ : Measure ℝ) (hσ : σ ∈ secondMomentProbabilities (0 : ℝ)) :
    (((WassersteinTwoProbability.equivSecondMomentProbabilities (0 : ℝ)).symm
      ⟨σ, hσ⟩).toProbabilityMeasure : Measure ℝ) = σ := rfl

-- No completeness of the state space is needed to construct the metric.
example : dist (WassersteinTwoProbability.dirac (0 : ℚ) 0)
    (WassersteinTwoProbability.dirac (0 : ℚ) 1) = 1 := by
  rw [(WassersteinTwoProbability.isometry_dirac (0 : ℚ)).dist_eq]
  norm_num

example : LipschitzWith 1
    (WassersteinTwoProbability.toWassersteinOneProbability (o := (0 : ℝ))) :=
  WassersteinTwoProbability.lipschitzWith_toWassersteinOneProbability 0

example : Continuous (fun μ : WassersteinTwoProbability (0 : ℝ) ↦ μ.toProbabilityMeasure) :=
  WassersteinTwoProbability.continuous_toProbabilityMeasure 0

-- In the original measure API, a zero-energy JKO step is attained by its input.
example (μ : WassersteinTwoProbability (0 : ℝ)) :
    IsJKOStep 0 1 (fun _ ↦ 0) (μ.toProbabilityMeasure : Measure ℝ)
      (μ.toProbabilityMeasure : Measure ℝ) := by
  rw [isJKOStep_iff_isMinOn_wassersteinTwoProbability]
  refine ⟨zero_lt_one, ?_⟩
  intro σ _
  simp only [mem_ofPred_eq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
    zero_add]
  positivity

-- Every original-domain competitor is covered, so that optimizer is unique.
example (μ ν : WassersteinTwoProbability (0 : ℝ))
    (h : IsJKOStep 0 1 (fun _ ↦ 0) (μ.toProbabilityMeasure : Measure ℝ)
      (ν.toProbabilityMeasure : Measure ℝ)) : ν = μ := by
  have hmin := (isJKOStep_iff_isMinOn_wassersteinTwoProbability (fun _ ↦ 0) μ ν).mp h
  have hle := hmin.2 (Set.mem_univ μ)
  simp only [mem_ofPred_eq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_div,
    zero_add] at hle
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := ν) (y := μ)]

end OptimizationDynamicsTest.WassersteinTwoMetric
