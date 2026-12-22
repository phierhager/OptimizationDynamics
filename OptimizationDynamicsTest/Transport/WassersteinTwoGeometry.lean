/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic transport geometry and necessary hypotheses

Independent Dirac calculations distinguish squared cost from W2. A non-Dirac
probability has W1 equal to two and squared W2 equal to five. Infeasible and
empty coupling cases exercise the extended triangle, and a mass-two joint law
refutes the unnormalized L1/L2 comparison.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinTwoGeometry

-- Squared transport cost does not satisfy the ordinary triangle inequality.
example : ¬ wassersteinTwoCost (Measure.dirac (0 : ℝ)) (Measure.dirac 3) ≤
    wassersteinTwoCost (Measure.dirac (0 : ℝ)) (Measure.dirac 1) +
      wassersteinTwoCost (Measure.dirac (1 : ℝ)) (Measure.dirac 3) := by
  norm_num [wassersteinTwoCost_dirac, edist_dist, Real.dist_eq]

-- The canonical square-root distance has the sharp triangle on the same points.
example : wassersteinTwoEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) = 3 ∧
    wassersteinTwoEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) =
      wassersteinTwoEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) +
        wassersteinTwoEDist (Measure.dirac (1 : ℝ)) (Measure.dirac 3) := by
  norm_num [wassersteinTwoEDist_dirac, edist_dist, Real.dist_eq]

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

example : wassersteinOneEDist law (Measure.dirac 0) = 2 ∧
    wassersteinTwoCost law (Measure.dirac 0) = 5 := by
  rw [wassersteinOneEDist_dirac_right, wassersteinTwoCost_dirac_right,
    law_first_moment, law_second_moment]
  exact ⟨rfl, rfl⟩

-- W2 is strictly larger than W1 for this two-atom probability.
example : wassersteinOneEDist law (Measure.dirac 0) <
    wassersteinTwoEDist law (Measure.dirac 0) := by
  rw [wassersteinOneEDist_dirac_right, law_first_moment, wassersteinTwoEDist,
    wassersteinTwoCost_dirac_right, law_second_moment]
  by_contra h
  have hpow := pow_le_pow_left' (le_of_not_gt h) 2
  have hsqrt : ((5 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = 5 := by
    simpa only [one_div, Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) (5 : ℝ≥0∞)
  rw [hsqrt] at hpow
  norm_num at hpow

-- The optimizer is the actual constant-map measure, not an assumed minimizer.
example : IsCoupling (law.map (fun x ↦ (x, (0 : ℝ)))) law (Measure.dirac 0) ∧
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂law.map (fun x ↦ (x, (0 : ℝ)))) = 5 := by
  obtain ⟨hc, hv⟩ := isCoupling_optimal_two_dirac_right law 0
  exact ⟨hc, hv.trans (by rw [wassersteinTwoCost_dirac_right, law_second_moment])⟩

private lemma dirac_to_zero_infeasible (π : Measure (ℝ × ℝ)) :
    ¬ IsCoupling π (Measure.dirac 0) 0 := by
  intro h
  have hm := h.measure_univ_eq
  norm_num at hm

private lemma zero_to_dirac_infeasible (π : Measure (ℝ × ℝ)) :
    ¬ IsCoupling π 0 (Measure.dirac 3) := by
  intro h
  have hm := h.measure_univ_eq
  norm_num at hm

private lemma infeasible_costs : wassersteinTwoCost (Measure.dirac (0 : ℝ)) 0 = ∞ ∧
    wassersteinTwoCost 0 (Measure.dirac (3 : ℝ)) = ∞ := by
  constructor
  · simp only [wassersteinTwoCost, iInf_eq_top]
    exact fun π h ↦ False.elim (dirac_to_zero_infeasible π h)
  · simp only [wassersteinTwoCost, iInf_eq_top]
    exact fun π h ↦ False.elim (zero_to_dirac_infeasible π h)

-- Triangle covers infeasible middle marginals with both leg costs infinite.
example : wassersteinTwoEDist (Measure.dirac (0 : ℝ)) 0 = ∞ ∧
    wassersteinTwoEDist 0 (Measure.dirac (3 : ℝ)) = ∞ ∧
    wassersteinTwoEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) ≤
      wassersteinTwoEDist (Measure.dirac (0 : ℝ)) 0 +
        wassersteinTwoEDist 0 (Measure.dirac (3 : ℝ)) := by
  refine ⟨?_, ?_, wassersteinTwoEDist_triangle⟩ <;>
    simp only [wassersteinTwoEDist, infeasible_costs.1, infeasible_costs.2,
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

example : wassersteinTwoEDist (0 : Measure ℝ) 0 = 0 := wassersteinTwoEDist_self _

example : wassersteinTwoEDist (0 : Measure Empty) 0 ≤
    wassersteinTwoEDist (0 : Measure Empty) 0 + wassersteinTwoEDist (0 : Measure Empty) 0 :=
  wassersteinTwoEDist_triangle

-- Probability normalization is essential for the supporting L1/L2 comparison.
example : ¬ (∫⁻ _ : Unit, edist (0 : ℝ) 1 ∂((2 : ℝ≥0∞) • Measure.dirac ())) ≤
    (∫⁻ _ : Unit, edist (0 : ℝ) 1 ^ 2 ∂((2 : ℝ≥0∞) • Measure.dirac ())) ^
      (1 / 2 : ℝ) := by
  norm_num [lintegral_smul_measure, edist_dist, Real.dist_eq]
  by_contra h
  have hpow := pow_le_pow_left' (le_of_not_gt h) 2
  have hsqrt : ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    simpa only [one_div, Nat.cast_ofNat] using
      ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) (2 : ℝ≥0∞)
  rw [hsqrt] at hpow
  norm_num at hpow

end OptimizationDynamicsTest.WassersteinTwoGeometry
