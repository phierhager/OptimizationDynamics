/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual general transport minimizers and lower-semicontinuous costs

The chosen optimizer for a hard diagonal constraint has mass one and preserves
the diagonal relation over a continuous uniform law. Other checks exercise
infinite optimal value, distinct source and target types, separately computed
non-Dirac W1/W2 values, and failure of weak integral lower semicontinuity when the
cost is merely measurable.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace OptimizationDynamicsTest.PolishTransport

private def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw :=
  ⟨by norm_num [unitLaw, Real.volume_Icc]⟩

private def hardCost (z : ℝ × ℝ) : ℝ≥0∞ := if z.1 = z.2 then 0 else ∞

private lemma hardCost_lsc : LowerSemicontinuous hardCost := by
  have ho : IsOpen {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have heq : hardCost = {z : ℝ × ℝ | z.1 ≠ z.2}.indicator (fun _ ↦ (∞ : ℝ≥0∞)) := by
    funext z
    by_cases h : z.1 = z.2 <;> simp [hardCost, h]
  rw [heq]
  exact ho.lowerSemicontinuous_indicator (show (0 : ℝ≥0∞) ≤ ∞ from zero_le)

private def selected : ProbabilityMeasure (ℝ × ℝ) :=
  optimalProbabilityCoupling unitLaw.toProbabilityMeasure unitLaw.toProbabilityMeasure
    hardCost hardCost_lsc

private lemma selected_cost_zero : (∫⁻ z, hardCost z ∂(selected : Measure (ℝ × ℝ))) = 0 := by
  have hc : IsCoupling (unitLaw.map (fun x ↦ (x, x))) unitLaw unitLaw := by
    simpa only [Measure.map_id, id_eq] using isCoupling_map_prodMk unitLaw (T := id) aemeasurable_id
  have hz : (∫⁻ z, hardCost z ∂unitLaw.map (fun x ↦ (x, x))) = 0 := by
    rw [lintegral_map hardCost_lsc.measurable (by fun_prop)]
    simp [hardCost]
  exact le_antisymm ((optimalProbabilityCoupling_minimal unitLaw.toProbabilityMeasure
    unitLaw.toProbabilityMeasure hardCost hardCost_lsc _ hc).trans_eq hz) zero_le

-- The actual selected optimizer retains a nonzero continuous law and the hard constraint.
example : (selected : Measure (ℝ × ℝ)) univ = 1 ∧
    ∀ᵐ z ∂(selected : Measure (ℝ × ℝ)), z.1 = z.2 := by
  refine ⟨measure_univ, ?_⟩
  have hz := (lintegral_eq_zero_iff hardCost_lsc.measurable).mp selected_cost_zero
  filter_upwards [hz] with z hz
  by_contra hne
  simp [hardCost, hne] at hz

-- Infinite costs are included, rather than silently converted to zero.
example : ∃ π : ProbabilityMeasure (ℝ × ℝ),
    IsCoupling (π : Measure (ℝ × ℝ)) (Measure.dirac 0) (Measure.dirac 1) ∧
      (∫⁻ _z, (∞ : ℝ≥0∞) ∂(π : Measure (ℝ × ℝ))) = ∞ := by
  let π := optimalProbabilityCoupling (diracProba (0 : ℝ)) (diracProba (1 : ℝ))
    (fun _ ↦ ∞) lowerSemicontinuous_const
  refine ⟨π, isCoupling_optimalProbabilityCoupling _ _ _ _, ?_⟩
  simp

-- Distinct source and target types use the same general cost and coupling API.
example : ∃ π : Measure (Unit × ℝ), IsCoupling π (Measure.dirac ()) (Measure.dirac 3) ∧
    (∫⁻ z, edist (0 : ℝ) z.2 ^ 2 ∂π) = 9 := by
  have hC : Continuous (fun z : Unit × ℝ ↦ edist (0 : ℝ) z.2 ^ 2) := by fun_prop
  let π := optimalProbabilityCoupling (diracProba ()) (diracProba (3 : ℝ)) _
    hC.lowerSemicontinuous
  have hc := isCoupling_optimalProbabilityCoupling (diracProba ()) (diracProba (3 : ℝ)) _
    hC.lowerSemicontinuous
  refine ⟨π, hc, ?_⟩
  rw [hc.lintegral_eq_of_dirac_right (by fun_prop)]
  norm_num [edist_dist, Real.dist_eq]

private def law : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private lemma half_sum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private instance : IsProbabilityMeasure law := ⟨by norm_num [law]; exact half_sum⟩

-- The general theorem produces a plan of mass one with independently calculated cost two.
example : ∃ π : Measure (ℝ × ℝ), IsCoupling π law (Measure.dirac 0) ∧ π univ = 1 ∧
    (∫⁻ z, edist z.1 z.2 ∂π) = 2 := by
  obtain ⟨π, hπ, hv⟩ := exists_optimal_wassersteinOneCoupling law (Measure.dirac 0)
  refine ⟨π, hπ, by rw [hπ.measure_univ]; exact measure_univ, ?_⟩
  rw [hv, wassersteinOneEDist_dirac_right]
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 2 := by ring
    _ = 2 := by rw [half_sum, one_mul]

example : ∃ π : Measure (ℝ × ℝ), IsCoupling π law (Measure.dirac 0) ∧ π univ = 1 ∧
    (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) = 5 := by
  obtain ⟨π, hπ, hv⟩ := exists_optimal_wassersteinTwoCoupling law (Measure.dirac 0)
  refine ⟨π, hπ, by rw [hπ.measure_univ]; exact measure_univ, ?_⟩
  rw [hv, wassersteinTwoCost_dirac_right]
  norm_num [law, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 5 := by ring
    _ = 5 := by rw [half_sum, one_mul]

-- A measurable upward jump cost refutes integral lower semicontinuity on weak probabilities.
example : ¬ LowerSemicontinuous (fun μ : ProbabilityMeasure ℝ ↦
    ∫⁻ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(μ : Measure ℝ)) := by
  intro h
  have ho := (h.isOpen_preimage (1 / 2)).preimage continuous_diracProba
  have heq : (fun x : ℝ ↦ diracProba x) ⁻¹'
      (fun μ : ProbabilityMeasure ℝ ↦
        ∫⁻ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(μ : Measure ℝ)) ⁻¹'
          Ioi (1 / 2 : ℝ≥0∞) = {0} := by
    ext x
    change ((1 / 2 : ℝ≥0∞) <
      ∫⁻ y, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(diracProba x : Measure ℝ)) ↔
        x = 0
    rw [show (diracProba x : Measure ℝ) = Measure.dirac x from rfl, lintegral_dirac]
    by_cases hx : x = 0 <;> norm_num [Set.indicator_apply, hx]
  rw [heq] at ho
  exact not_isOpen_singleton (0 : ℝ) ho

end OptimizationDynamicsTest.PolishTransport
