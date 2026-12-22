/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OptimalTransport.Variational
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Independent anchored-Wasserstein and original-JKO calculations

An explicit non-Dirac optimal affine curve supplies an independently calculated
anchor. The new glued construction is forced to pass through that actual law.
A quadratic JKO minimizer is proved optimal against every original feasible
measure before checking its discrete EVI and finite-integral domain.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics Set AffineMap
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinAnchored

private def halfTime : unitInterval := ⟨1 / 2, by norm_num⟩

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

private def mixed : WassersteinTwoProbability (0 : ℝ) :=
  ⟨law.toProbabilityMeasure, by
    change (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂law) < ∞
    rw [second_moment]
    norm_num⟩

private def origin : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.dirac 0 0

private def zeroPlan : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨law.map (fun x ↦ (x, 0)), (isCoupling_optimal_two_dirac_right law 0).1.isProbabilityMeasure⟩

private lemma zeroPlan_coupling : IsCoupling (zeroPlan : Measure (ℝ × ℝ))
    (mixed.toProbabilityMeasure : Measure ℝ) (origin.toProbabilityMeasure : Measure ℝ) :=
  (isCoupling_optimal_two_dirac_right law 0).1

private lemma zeroPlan_cost : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(zeroPlan : Measure (ℝ × ℝ))) =
    wassersteinTwoCost (mixed.toProbabilityMeasure : Measure ℝ)
      (origin.toProbabilityMeasure : Measure ℝ) :=
  (isCoupling_optimal_two_dirac_right law 0).2

private def curve (t : unitInterval) : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.couplingInterpolation mixed origin zeroPlan zeroPlan_coupling t

private lemma curve_midpoint_law :
    ((curve halfTime).toProbabilityMeasure : Measure ℝ) = law.map (fun x ↦ x / 2) := by
  change (law.map (fun x ↦ (x, 0))).map
    (fun p ↦ AffineMap.lineMap p.1 p.2 (1 / 2 : ℝ)) = _
  rw [Measure.map_map (measurable_lineMap_pair _) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, AffineMap.lineMap_apply_ring]
  ring

private def anchor : WassersteinTwoProbability (0 : ℝ) := curve halfTime

private lemma endpoint_sq : dist mixed origin ^ 2 = 5 := by
  rw [WassersteinTwoProbability.dist_sq_eq_cost]
  change (wassersteinTwoCost law (Measure.dirac 0)).toReal = 5
  rw [wassersteinTwoCost_dirac_right, second_moment]
  norm_num

private lemma explicit_curve_dist (s t : unitInterval) :
    dist (curve s) (curve t) = dist (s : ℝ) (t : ℝ) * dist mixed origin :=
  WassersteinTwoProbability.couplingInterpolation_dist_eq mixed origin zeroPlan
    zeroPlan_coupling zeroPlan_cost s t

private lemma left_anchor_sq : dist mixed anchor ^ 2 = 5 / 4 := by
  have h := explicit_curve_dist 0 halfTime
  change dist (WassersteinTwoProbability.couplingInterpolation mixed origin zeroPlan
    zeroPlan_coupling 0) anchor = _ at h
  rw [WassersteinTwoProbability.couplingInterpolation_zero] at h
  rw [h, mul_pow, endpoint_sq]
  norm_num [halfTime, Real.dist_eq]

private lemma right_anchor_sq : dist origin anchor ^ 2 = 5 / 4 := by
  have h := explicit_curve_dist 1 halfTime
  change dist (WassersteinTwoProbability.couplingInterpolation mixed origin zeroPlan
    zeroPlan_coupling 1) anchor = _ at h
  rw [WassersteinTwoProbability.couplingInterpolation_one] at h
  rw [h, mul_pow, endpoint_sq]
  norm_num [halfTime, Real.dist_eq]

private lemma glued_midpoint :
    WassersteinTwoProbability.anchoredInterpolation anchor mixed origin halfTime = anchor := by
  have h := WassersteinTwoProbability.anchoredInterpolation_dist_sq_le
    anchor mixed origin halfTime
  rw [left_anchor_sq, right_anchor_sq, endpoint_sq] at h
  norm_num [halfTime] at h
  exact h

-- The actual glued probability passes through the independently located two-atom law.
example : (WassersteinTwoProbability.anchoredInterpolation anchor mixed origin
    halfTime).toProbabilityMeasure.toMeasure {1 / 2} = 1 / 2 ∧
    (WassersteinTwoProbability.anchoredInterpolation anchor mixed origin
      halfTime).toProbabilityMeasure.toMeasure {3 / 2} = 1 / 2 := by
  rw [glued_midpoint]
  change (curve halfTime).toProbabilityMeasure.toMeasure _ = _ ∧
    (curve halfTime).toProbabilityMeasure.toMeasure _ = _
  rw [curve_midpoint_law]
  constructor <;>
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] <;>
    norm_num [law, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

example : (wassersteinTwoAnchoredGeodesicSpace (0 : ℝ)).dsq mixed origin = 5 :=
  endpoint_sq

example : (wassersteinTwoAnchoredGeodesicSpace (0 : ℝ)).interp anchor mixed origin 1 = origin :=
  wassersteinTwoAnchoredGeodesicSpace_interp_one _ _ _

private def V (x : ℝ) : ℝ := dist x 0 ^ 2

private lemma V_convex : ConvexOn ℝ univ V :=
  (convexOn_univ_dist (0 : ℝ)).pow (fun _ _ ↦ dist_nonneg) 2

private lemma square_integrable (ρ : WassersteinTwoProbability (0 : ℝ)) (c : ℝ) :
    Integrable (fun x ↦ dist x c ^ 2) (ρ.toProbabilityMeasure : Measure ℝ) := by
  refine ⟨(by fun_prop : Measurable (fun x : ℝ ↦ dist x c ^ 2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using
    (WassersteinTwoProbability.secondMoment_lt_top_iff ρ.toProbabilityMeasure 0 c).mp
      ρ.finiteMoment

private lemma cost_to_atom (ρ : WassersteinTwoProbability (0 : ℝ)) (c : ℝ) :
    (wassersteinTwoCost (ρ.toProbabilityMeasure : Measure ℝ) (Measure.dirac c)).toReal =
      ∫ x, dist x c ^ 2 ∂(ρ.toProbabilityMeasure : Measure ℝ) := by
  rw [wassersteinTwoCost_dirac_right,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (square_integrable ρ c).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]

private lemma quadratic_global_lower (ρ : WassersteinTwoProbability (0 : ℝ)) :
    (3 : ℝ) ≤ (∫ x, V x ∂(ρ.toProbabilityMeasure : Measure ℝ)) +
      (wassersteinTwoCost (ρ.toProbabilityMeasure : Measure ℝ) (Measure.dirac 3)).toReal / 2 := by
  have hp (x : ℝ) : (3 : ℝ) ≤ V x + dist x 3 ^ 2 / 2 := by
    dsimp [V]
    rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    nlinarith [sq_nonneg (x - 1)]
  have hi := integral_mono (integrable_const (3 : ℝ))
    ((square_integrable ρ 0).add ((square_integrable ρ 3).div_const 2)) hp
  rw [integral_add' (square_integrable ρ 0) ((square_integrable ρ 3).div_const 2),
    integral_div] at hi
  rw [cost_to_atom]
  simpa only [integral_const, probReal_univ, one_smul, V] using hi

private def initial : WassersteinTwoProbability (0 : ℝ) := WassersteinTwoProbability.dirac 0 3
private def minimizer : WassersteinTwoProbability (0 : ℝ) := WassersteinTwoProbability.dirac 0 1

-- This constructs optimality against every original second-moment probability,
-- not merely against other Dirac measures.
private lemma actual_jko : IsJKOStep 0 1 (fun ρ ↦ ∫ x, V x ∂ρ)
    (initial.toProbabilityMeasure : Measure ℝ) (minimizer.toProbabilityMeasure : Measure ℝ) := by
  refine ⟨zero_lt_one, initial.mem_secondMomentProbabilities,
    minimizer.mem_secondMomentProbabilities, ?_⟩
  intro ρ hρ
  let σ : WassersteinTwoProbability (0 : ℝ) := ⟨⟨ρ, hρ.1⟩, hρ.2⟩
  have hb := quadratic_global_lower σ
  change (3 : ℝ) ≤ (∫ x, V x ∂ρ) + (wassersteinTwoCost ρ (Measure.dirac 3)).toReal / 2 at hb
  change (∫ x, V x ∂Measure.dirac 1) +
    (wassersteinTwoCost (Measure.dirac 1) (Measure.dirac 3)).toReal / (2 * 1) ≤
      (∫ x, V x ∂ρ) + (wassersteinTwoCost ρ (Measure.dirac 3)).toReal / (2 * 1)
  norm_num [integral_dirac, V, wassersteinTwoCost_dirac, edist_dist, Real.dist_eq]
  simpa only [V, Real.dist_eq, sub_zero, sq_abs] using hb

example : IsJKOStep 0 1 (fun ρ ↦ ∫ x, V x ∂ρ)
    (initial.toProbabilityMeasure : Measure ℝ) (minimizer.toProbabilityMeasure : Measure ℝ) :=
  actual_jko

-- The derived convexity domain contains the genuine non-Dirac law used above.
example : Integrable V (mixed.toProbabilityMeasure : Measure ℝ) ∧
    (wassersteinTwoAnchoredGeodesicSpace (0 : ℝ)).GeodesicConvexOn
      {ρ | Integrable V (ρ.toProbabilityMeasure : Measure ℝ)}
      (fun ρ ↦ ∫ x, V x ∂(ρ.toProbabilityMeasure : Measure ℝ)) :=
  ⟨square_integrable mixed 0,
    (wassersteinTwoAnchoredGeodesicSpace_potential_domain 0 (V := V) (by
      change Measurable (fun x : ℝ ↦ dist x 0 ^ 2)
      fun_prop) V_convex
      (fun _ ↦ sq_nonneg _)).2⟩

example (σ : WassersteinTwoProbability (0 : ℝ)) :
    (dist minimizer σ ^ 2 - dist initial σ ^ 2) / 2 +
        (∫ x, V x ∂(minimizer.toProbabilityMeasure : Measure ℝ)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure ℝ)) - dist minimizer initial ^ 2 / 2 := by
  simpa only [mul_one] using actual_jko.discrete_evi_potential (V := V) (by
    change Measurable (fun x : ℝ ↦ dist x 0 ^ 2)
    fun_prop) V_convex
    (fun _ ↦ sq_nonneg _) (square_integrable minimizer 0) σ (square_integrable σ 0)

-- The Hilbert hypothesis cannot be replaced by an arbitrary real Banach norm:
-- the native product norm on ℝ × ℝ violates the underlying anchored inequality.
example : ¬ dist (AffineMap.lineMap ((1 : ℝ), (1 : ℝ)) (1, -1) (1 / 2 : ℝ)) 0 ^ 2 ≤
    (1 / 2 : ℝ) * dist ((1 : ℝ), (1 : ℝ)) 0 ^ 2 +
      (1 / 2 : ℝ) * dist ((1 : ℝ), (-1 : ℝ)) 0 ^ 2 -
        (1 / 2 : ℝ) * (1 - 1 / 2) * dist ((1 : ℝ), (1 : ℝ)) (1, -1) ^ 2 := by
  norm_num [Prod.dist_eq, AffineMap.lineMap_apply_module, Real.dist_eq]

end OptimizationDynamicsTest.WassersteinAnchored
