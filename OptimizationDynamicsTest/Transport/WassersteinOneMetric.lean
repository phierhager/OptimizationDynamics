/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.One
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual W1 metric values, moment basepoints and infinite extended distances

A two-atom probability has distance two to the origin Dirac probability.
Changing the moment basepoint preserves that measure and distance. Dirac points
make the real-line W1 space unbounded, and the same metric construction works
over the incomplete space of rationals. A genuine extended two-point space shows
why the real separation theorem needs its finite-cost hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinOneMetric

private def law : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private lemma half_sum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private instance : IsProbabilityMeasure law := ⟨by norm_num [law]; exact half_sum⟩

private lemma law_moment_zero : (∫⁻ x, edist x (0 : ℝ) ∂law) = 2 := by
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 2 := by ring
    _ = 2 := by rw [half_sum, one_mul]

private def mixed : WassersteinOneProbability (0 : ℝ) :=
  ⟨law.toProbabilityMeasure, by
    change (∫⁻ x, edist x (0 : ℝ) ∂law) < ∞
    rw [law_moment_zero]
    norm_num⟩

private lemma mixed_distance :
    dist mixed (WassersteinOneProbability.dirac (0 : ℝ) 0) = 2 := by
  rw [WassersteinOneProbability.dist_eq]
  change (wassersteinOneEDist law (Measure.dirac 0)).toReal = 2
  rw [wassersteinOneEDist_dirac_right, law_moment_zero]
  norm_num

-- The metric has a separately calculated non-Dirac value.
example : dist mixed (WassersteinOneProbability.dirac (0 : ℝ) 0) = 2 := mixed_distance

-- Set evaluation independently distinguishes the underlying probabilities.
example : mixed.toProbabilityMeasure ≠
    (WassersteinOneProbability.dirac (0 : ℝ) 0).toProbabilityMeasure := by
  intro h
  have hm := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) {1}) h
  norm_num [mixed, law, WassersteinOneProbability.dirac] at hm

example : (WassersteinOneProbability.rebaseIsometryEquiv (0 : ℝ) 100 mixed).toProbabilityMeasure =
    mixed.toProbabilityMeasure ∧
    dist (WassersteinOneProbability.rebaseIsometryEquiv (0 : ℝ) 100 mixed)
      (WassersteinOneProbability.dirac (100 : ℝ) 0) = 2 := by
  refine ⟨rfl, ?_⟩
  have hd : WassersteinOneProbability.rebaseIsometryEquiv (0 : ℝ) 100
      (WassersteinOneProbability.dirac (0 : ℝ) 0) =
      WassersteinOneProbability.dirac (100 : ℝ) 0 := by
    apply WassersteinOneProbability.ext
    rfl
  rw [← hd, (WassersteinOneProbability.rebaseIsometryEquiv (0 : ℝ) 100).isometry.dist_eq]
  exact mixed_distance

-- The actual W1 metric is unbounded on this family of real Dirac probabilities.
example (R : ℝ) : ∃ μ : WassersteinOneProbability (0 : ℝ),
    R < dist (WassersteinOneProbability.dirac (0 : ℝ) 0) μ := by
  refine ⟨WassersteinOneProbability.dirac 0 (|R| + 1), ?_⟩
  rw [(WassersteinOneProbability.isometry_dirac (0 : ℝ)).dist_eq,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  linarith [le_abs_self R]

-- Completeness of the state space is not an input to constructing the metric.
example : dist (WassersteinOneProbability.dirac (0 : ℚ) 0)
    (WassersteinOneProbability.dirac (0 : ℚ) 1) = 1 := by
  rw [(WassersteinOneProbability.isometry_dirac (0 : ℚ)).dist_eq]
  norm_num

example : Continuous (fun μ : WassersteinOneProbability (0 : ℝ) ↦ μ.toProbabilityMeasure) :=
  WassersteinOneProbability.continuous_toProbabilityMeasure 0

-- Two distinct points at infinite distance form a genuine extended metric space.
private inductive GapPoint
  | left
  | right
  deriving DecidableEq

private instance : EMetricSpace GapPoint where
  edist a b := if a = b then 0 else ∞
  edist_self _ := by simp
  edist_comm _ _ := by simp [eq_comm]
  edist_triangle a b c := by
    by_cases hac : a = c
    · simp [hac]
    · by_cases hab : a = b
      · subst b; simp
      · simp [hac, hab]
  eq_of_edist_eq_zero {a b} h := by
    by_cases hab : a = b
    · exact hab
    · simp [hab] at h

private instance : MeasurableSpace GapPoint := borel GapPoint
private instance : BorelSpace GapPoint := ⟨rfl⟩

private lemma gap_infinite : wassersteinOneEDist (Measure.dirac GapPoint.left)
    (Measure.dirac GapPoint.right) = ∞ := by
  rw [wassersteinOneEDist_dirac]
  change (if GapPoint.left = GapPoint.right then 0 else ∞) = ∞
  simp

private lemma gap_measures_ne :
    Measure.dirac GapPoint.left ≠ Measure.dirac GapPoint.right := by
  intro h
  have hh := congrArg (fun μ : Measure GapPoint ↦ μ {GapPoint.left}) h
  simp [Measure.dirac_apply' _ (measurableSet_singleton GapPoint.left)] at hh

-- The extended separation theorem still identifies exactly the equal measures.
example : wassersteinOneEDist (Measure.dirac GapPoint.left) (Measure.dirac GapPoint.right) ≠ 0 := by
  exact fun h ↦ gap_measures_ne (wassersteinOneEDist_eq_zero_iff.mp h)

-- The unconditional real-valued equivalence is false even for probabilities.
example : wassersteinOneDist (Measure.dirac GapPoint.left) (Measure.dirac GapPoint.right) = 0 ∧
    Measure.dirac GapPoint.left ≠ Measure.dirac GapPoint.right := by
  refine ⟨?_, gap_measures_ne⟩
  rw [wassersteinOneDist, gap_infinite, ENNReal.toReal_top]

end OptimizationDynamicsTest.WassersteinOneMetric
