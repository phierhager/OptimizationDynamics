/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.Gluing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Actual measure gluing, continuous laws and infinite-cost junk values

The constructed joint law is calculated on Dirac pairs. A continuous uniform
law gives an actual nonzero joint with two prescribed deterministic pair
relations. Empty and zero-mass cases are checked. Sharp Dirac W1 triangles and
a false real triangle through an infeasible zero middle marginal distinguish
the extended cost from its finite-domain real form.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OptimizationDynamicsTest.MeasureGluing

private lemma dirac_condKernel (b c : ℝ) :
    (Measure.dirac (b, c)).condKernel b = Measure.dirac c := by
  ext s hs
  have hb : (Measure.dirac (b, c)).fst {b} ≠ 0 := by simp [Measure.fst]
  rw [Measure.condKernel_apply_of_ne_zero hb]
  by_cases hc : c ∈ s <;> simp [Measure.fst, hs, hc]

example (a b c : ℝ) :
    gluingMeasure (Measure.dirac (a, b)) (Measure.dirac (b, c)) =
      Measure.dirac ((a, b), c) := by
  ext s hs
  rw [gluingMeasure, Measure.dirac_compProd_apply hs, Kernel.comap_apply, dirac_condKernel]
  by_cases hm : ((a, b), c) ∈ s <;> simp [hs, measurable_prodMk_left hs, hm]

private def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw :=
  ⟨by norm_num [unitLaw, Real.volume_Icc]⟩

private def leftPair : Measure (ℝ × ℝ) := unitLaw.map (fun x ↦ (x, x))
private def rightPair : Measure (ℝ × ℝ) := unitLaw.map (fun x ↦ (x, 2 * x))

private lemma leftPair_coupling : IsCoupling leftPair unitLaw unitLaw := by
  simpa only [leftPair, id_eq, Measure.map_id] using isCoupling_map_prodMk unitLaw aemeasurable_id

private lemma rightPair_coupling :
    IsCoupling rightPair unitLaw (unitLaw.map (fun x ↦ 2 * x)) :=
  isCoupling_map_prodMk unitLaw (by fun_prop)

private instance : IsProbabilityMeasure leftPair := leftPair_coupling.isProbabilityMeasure
private instance : IsProbabilityMeasure rightPair := rightPair_coupling.isProbabilityMeasure

-- This actual joint has mass one and preserves both deterministic correlations
-- over a continuous law. Neither a joint law nor its conditional kernel is supplied.
example : (gluingMeasure leftPair rightPair) univ = 1 ∧
    ∀ᵐ z ∂gluingMeasure leftPair rightPair, z.1.1 = z.1.2 ∧ z.2 = 2 * z.1.1 := by
  constructor
  · simp only [gluingMeasure, measure_univ]
  · have hleft : ∀ᵐ z ∂leftPair, z.1 = z.2 := by
      apply (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_fst measurable_snd)).2
      exact .of_forall fun _ ↦ rfl
    have hright : ∀ᵐ z ∂rightPair, z.2 = 2 * z.1 := by
      apply (ae_map_iff (by fun_prop)
        (measurableSet_eq_fun measurable_snd (by fun_prop))).2
      exact .of_forall fun _ ↦ rfl
    have h₁ := ae_of_ae_map (μ := gluingMeasure leftPair rightPair)
      measurable_fst.aemeasurable (by rw [gluingMeasure_map_fst]; exact hleft)
    have h₂ := ae_of_ae_map (μ := gluingMeasure leftPair rightPair)
      (by fun_prop : AEMeasurable (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2, z.2)) _)
      (by rw [gluingMeasure_map_right leftPair_coupling rightPair_coupling]; exact hright)
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact ⟨hz₁, by rw [hz₁]; exact hz₂⟩

-- The nonempty constructor has a genuine zero-mass specialization.
example : gluingMeasure (0 : Measure (ℝ × ℝ)) (0 : Measure (ℝ × ℝ)) = 0 := by
  simp [gluingMeasure]

-- Empty final spaces are handled by the general existence theorem, without
-- manufacturing a point at which to normalize a conditional probability.
example : ∃ Γ : Measure ((ℝ × ℝ) × Empty), Γ.map Prod.fst = 0 ∧
    Γ.map (fun z ↦ (z.1.2, z.2)) = (0 : Measure (ℝ × Empty)) := by
  exact exists_gluingMeasure (p := (0 : Measure ℝ)) (q := 0) (r := 0)
    (π := 0) (ρ := 0) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩

-- A sharp real Dirac triangle, using the extended theorem on finite legs.
example : wassersteinOneDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) ≤
    wassersteinOneDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) +
      wassersteinOneDist (Measure.dirac (1 : ℝ)) (Measure.dirac 3) := by
  apply wassersteinOneDist_triangle
  · rw [wassersteinOneEDist_dirac]
    exact edist_ne_top _ _
  · rw [wassersteinOneEDist_dirac]
    exact edist_ne_top _ _

private lemma infeasible_left : ¬∃ π, IsCoupling π (Measure.dirac (0 : ℝ)) (0 : Measure ℝ) := by
  rintro ⟨π, hπ⟩
  have hz : π = 0 := (Measure.map_eq_zero_iff measurable_snd.aemeasurable).mp hπ.map_snd
  have hh := hπ.map_fst
  rw [hz, Measure.map_zero] at hh
  have hmass := congrArg (fun μ : Measure ℝ ↦ μ univ) hh
  simp at hmass

private lemma infeasible_right : ¬∃ π, IsCoupling π (0 : Measure ℝ) (Measure.dirac (3 : ℝ)) := by
  rintro ⟨π, hπ⟩
  have hz : π = 0 := (Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp hπ.map_fst
  have hh := hπ.map_snd
  rw [hz, Measure.map_zero] at hh
  have hmass := congrArg (fun μ : Measure ℝ ↦ μ univ) hh
  simp at hmass

private lemma left_infinite : wassersteinOneEDist (Measure.dirac (0 : ℝ)) 0 = ∞ := by
  simp only [wassersteinOneEDist, iInf_eq_top]
  exact fun π h ↦ (infeasible_left ⟨π, h⟩).elim

private lemma right_infinite : wassersteinOneEDist 0 (Measure.dirac (3 : ℝ)) = ∞ := by
  simp only [wassersteinOneEDist, iInf_eq_top]
  exact fun π h ↦ (infeasible_right ⟨π, h⟩).elim

-- The extended triangle handles infeasible legs with cost infinity.
example : wassersteinOneEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) ≤
    wassersteinOneEDist (Measure.dirac (0 : ℝ)) 0 +
      wassersteinOneEDist 0 (Measure.dirac (3 : ℝ)) := wassersteinOneEDist_triangle

-- Dropping extended-leg finiteness makes the real triangle false: both
-- infeasible leg costs have toReal = 0 while the endpoint distance is three.
example : ¬wassersteinOneDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) ≤
    wassersteinOneDist (Measure.dirac (0 : ℝ)) 0 +
      wassersteinOneDist 0 (Measure.dirac (3 : ℝ)) := by
  rw [wassersteinOneDist, wassersteinOneDist, wassersteinOneDist,
    left_infinite, right_infinite, wassersteinOneEDist_dirac]
  norm_num [edist_dist, Real.dist_eq]

end OptimizationDynamicsTest.MeasureGluing
