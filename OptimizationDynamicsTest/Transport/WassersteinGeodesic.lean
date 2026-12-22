/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.Geodesic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Actual displacement laws and necessary optimality/convexity hypotheses

A two-atom probability transported to zero has an explicitly calculated
non-Dirac midpoint and squared distance five quarters. A nonoptimal reflected
self-coupling instead collapses at the midpoint and fails constant speed, while
the actual selected self-geodesic is constant. Explicit Dirac curves also guard
the convexity requirement on the original potential.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set AffineMap
open scoped ENNReal

namespace OptimizationDynamicsTest.WassersteinGeodesic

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

-- The actual midpoint is still non-Dirac and contains both independently located atoms.
example : (curve halfTime).toProbabilityMeasure.toMeasure {1 / 2} = 1 / 2 ∧
    (curve halfTime).toProbabilityMeasure.toMeasure {3 / 2} = 1 / 2 := by
  rw [curve_midpoint_law]
  constructor <;>
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] <;>
    norm_num [law, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

private lemma endpoint_sq : dist mixed origin ^ 2 = 5 := by
  rw [WassersteinTwoProbability.dist_sq_eq_cost]
  change (wassersteinTwoCost law (Measure.dirac 0)).toReal = 5
  rw [wassersteinTwoCost_dirac_right, second_moment]
  norm_num

example : dist (curve halfTime) origin ^ 2 = 5 / 4 := by
  have h := WassersteinTwoProbability.couplingInterpolation_dist_eq mixed origin zeroPlan
    zeroPlan_coupling zeroPlan_cost halfTime 1
  rw [WassersteinTwoProbability.couplingInterpolation_one] at h
  change dist (curve halfTime) origin = _ at h
  rw [h, mul_pow, endpoint_sq]
  norm_num [halfTime, Real.dist_eq]

-- Rebasing preserves the actual selected curve, not just endpoint distances.
example (t : unitInterval) :
    (WassersteinTwoProbability.displacementInterpolation mixed origin t).rebase 100 =
      WassersteinTwoProbability.displacementInterpolation (mixed.rebase 100)
        (origin.rebase 100) t :=
  WassersteinTwoProbability.rebase_displacementInterpolation mixed origin 100 t

private lemma reflect_law : law.map (fun x ↦ 4 - x) = law := by
  rw [law, Measure.map_add _ _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    Measure.map_smul _ (by fun_prop), Measure.map_dirac, Measure.map_dirac]
  norm_num [law, add_comm]

private lemma cross_coupling : IsCoupling (law.map (fun x ↦ (x, 4 - x))) law law := by
  simpa only [reflect_law] using
    isCoupling_map_prodMk law (T := fun x ↦ 4 - x) (by fun_prop)

private def crossPlan : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨law.map (fun x ↦ (x, 4 - x)), cross_coupling.isProbabilityMeasure⟩

private lemma crossPlan_coupling : IsCoupling (crossPlan : Measure (ℝ × ℝ))
    (mixed.toProbabilityMeasure : Measure ℝ) (mixed.toProbabilityMeasure : Measure ℝ) :=
  cross_coupling

private def crossCurve (t : unitInterval) : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.couplingInterpolation mixed mixed crossPlan crossPlan_coupling t

private lemma cross_midpoint : crossCurve halfTime = WassersteinTwoProbability.dirac 0 2 := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  change (law.map (fun x ↦ (x, 4 - x))).map
    (fun p ↦ AffineMap.lineMap p.1 p.2 (1 / 2 : ℝ)) = Measure.dirac 2
  rw [Measure.map_map (measurable_lineMap_pair _) (by fun_prop)]
  have heq : (fun x : ℝ ↦ AffineMap.lineMap x (4 - x) (1 / 2 : ℝ)) = fun _ ↦ 2 := by
    funext x
    rw [AffineMap.lineMap_apply_ring]
    ring
  change law.map (fun x ↦ AffineMap.lineMap x (4 - x) (1 / 2 : ℝ)) = _
  rw [heq, Measure.map_const, measure_univ, one_smul]

private lemma cross_distance : dist mixed (crossCurve halfTime) ^ 2 = 1 := by
  rw [cross_midpoint, WassersteinTwoProbability.dist_sq_eq_cost]
  change (wassersteinTwoCost law (Measure.dirac 2)).toReal = 1
  rw [wassersteinTwoCost_dirac_right]
  have hm : (∫⁻ x, edist x (2 : ℝ) ^ 2 ∂law) = 1 := by
    norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
    exact half_sum
  rw [hm]
  norm_num

-- A genuine but nonoptimal self-coupling does not give a constant-speed endpoint geodesic.
example : ¬ ∀ s t : unitInterval, dist (crossCurve s) (crossCurve t) =
    dist (s : ℝ) (t : ℝ) * dist mixed mixed := by
  intro h
  have hh := h 0 halfTime
  change dist (WassersteinTwoProbability.couplingInterpolation mixed mixed crossPlan
    crossPlan_coupling 0) (crossCurve halfTime) = _ at hh
  rw [WassersteinTwoProbability.couplingInterpolation_zero, dist_self, mul_zero] at hh
  have hs := cross_distance
  rw [hh] at hs
  norm_num at hs

-- The selected optimal-plan construction gives the correct constant curve instead.
example (t : unitInterval) :
    WassersteinTwoProbability.displacementInterpolation mixed mixed t = mixed := by
  apply (dist_eq_zero.mp ?_).symm
  have h := WassersteinTwoProbability.displacementInterpolation_dist mixed mixed 0 t
  simpa only [WassersteinTwoProbability.displacementInterpolation_zero, dist_self, mul_zero] using h

private def leftAtom : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.dirac 0 (-1)

private def rightAtom : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.dirac 0 1

private def atomPlan : ProbabilityMeasure (ℝ × ℝ) := diracProba (-1, 1)

private lemma atomPlan_coupling : IsCoupling (atomPlan : Measure (ℝ × ℝ))
    (leftAtom.toProbabilityMeasure : Measure ℝ) (rightAtom.toProbabilityMeasure : Measure ℝ) := by
  constructor <;> simp [atomPlan, diracProba, leftAtom, rightAtom, WassersteinTwoProbability.dirac]

private lemma atomPlan_cost :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(atomPlan : Measure (ℝ × ℝ))) =
      wassersteinTwoCost (leftAtom.toProbabilityMeasure : Measure ℝ)
        (rightAtom.toProbabilityMeasure : Measure ℝ) := by
  change (∫⁻ p, edist p.1 p.2 ^ 2 ∂Measure.dirac ((-1 : ℝ), 1)) =
    wassersteinTwoCost (Measure.dirac (-1)) (Measure.dirac 1)
  rw [lintegral_dirac, wassersteinTwoCost_dirac]

private def atomCurve (t : unitInterval) : WassersteinTwoProbability (0 : ℝ) :=
  WassersteinTwoProbability.couplingInterpolation leftAtom rightAtom atomPlan atomPlan_coupling t

-- This explicit affine law is proved to be an actual W2 geodesic before testing its energy.
example (s t : unitInterval) : dist (atomCurve s) (atomCurve t) =
    dist (s : ℝ) (t : ℝ) * 2 := by
  have h := WassersteinTwoProbability.couplingInterpolation_dist_eq leftAtom rightAtom atomPlan
    atomPlan_coupling atomPlan_cost s t
  change dist (atomCurve s) (atomCurve t) = _ at h
  have hd : dist leftAtom rightAtom = 2 := by
    change dist (WassersteinTwoProbability.dirac (0 : ℝ) (-1))
      (WassersteinTwoProbability.dirac (0 : ℝ) 1) = 2
    rw [(WassersteinTwoProbability.isometry_dirac (0 : ℝ)).dist_eq]
    norm_num [Real.dist_eq]
  rw [h, hd]

private lemma atom_midpoint : atomCurve halfTime = WassersteinTwoProbability.dirac 0 0 := by
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac ((-1 : ℝ), 1)).map
    (fun p ↦ AffineMap.lineMap p.1 p.2 (1 / 2 : ℝ)) = Measure.dirac 0
  rw [Measure.map_dirac]
  congr 1
  norm_num [AffineMap.lineMap_apply_ring]

-- The nonnegative convex squared-distance potential has a strictly smaller midpoint energy.
example : (∫⁻ x, ENNReal.ofReal (dist x (0 : ℝ) ^ 2)
    ∂((atomCurve halfTime).toProbabilityMeasure : Measure ℝ)) <
      (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (dist x (0 : ℝ) ^ 2)
        ∂(leftAtom.toProbabilityMeasure : Measure ℝ)) +
      (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (dist x (0 : ℝ) ^ 2)
        ∂(rightAtom.toProbabilityMeasure : Measure ℝ)) := by
  rw [atom_midpoint]
  norm_num [leftAtom, rightAtom, WassersteinTwoProbability.dirac, Real.dist_eq]

-- A nonnegative continuous nonconvex potential can increase along the actual affine geodesic.
example : Continuous (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ (x ^ 2 - 1) ^ 2) ∧ ¬ (∫⁻ x, ENNReal.ofReal ((x ^ 2 - 1) ^ 2)
    ∂((atomCurve halfTime).toProbabilityMeasure : Measure ℝ)) ≤
      (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal ((x ^ 2 - 1) ^ 2)
        ∂(leftAtom.toProbabilityMeasure : Measure ℝ)) +
      (1 / 2 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal ((x ^ 2 - 1) ^ 2)
        ∂(rightAtom.toProbabilityMeasure : Measure ℝ)) := by
  refine ⟨by fun_prop, fun _ ↦ sq_nonneg _, ?_⟩
  rw [atom_midpoint]
  norm_num [leftAtom, rightAtom, WassersteinTwoProbability.dirac]

end OptimizationDynamicsTest.WassersteinGeodesic
