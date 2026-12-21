/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The layer-cake argument is adapted from Mathlib/MeasureTheory/Measure/Portmanteau.lean
at mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612.
Copyright (c) 2021 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import OptimizationDynamics.Meta.Provenance

/-!
# Weak lower semicontinuity of actual extended cost integrals

The native layer-cake Portmanteau argument extends from continuous real costs to
nonnegative lower-semicontinuous ones. Finite truncations and monotone convergence
include general ENNReal costs, including infinity. Native weak metrizability turns
the sequential sublevel argument into lower semicontinuity without replacing the
probability-measure topology or assuming integral lower semicontinuity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω]

private theorem lintegral_le_liminf_of_lowerSemicontinuous_real
    {μ : ProbabilityMeasure Ω} {μs : ℕ → ProbabilityMeasure Ω}
    (hweak : Tendsto μs atTop (𝓝 μ)) {f : Ω → ℝ}
    (hf : LowerSemicontinuous f) (hn : 0 ≤ f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure Ω) ≤
      atTop.liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure Ω)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hn) hf.measurable.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), atTop.liminf (fun i ↦ (μs i : Measure Ω) {x | t < f x}) :=
      lintegral_mono fun t ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
        (hf.isOpen_preimage t)
    _ ≤ _ := lintegral_liminf_le (fun n ↦ Antitone.measurable (fun s t hst ↦
      measure_mono (fun x hx ↦ lt_of_le_of_lt hst hx)))

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] in
private theorem lowerSemicontinuous_toReal_min_nat {C : Ω → ℝ≥0∞}
    (hC : LowerSemicontinuous C) (n : ℕ) :
    LowerSemicontinuous (fun x ↦ (min (C x) (n : ℝ≥0∞)).toReal) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have hfinite (x : Ω) : min (C x) (n : ℝ≥0∞) ≠ ∞ :=
    (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne
  by_cases hr : r < 0
  · convert isOpen_univ (X := Ω) using 1
    ext x
    simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
    exact hr.trans_le ENNReal.toReal_nonneg
  · by_cases hn : ENNReal.ofReal r < (n : ℝ≥0∞)
    · convert hC.isOpen_preimage (ENNReal.ofReal r) using 1
      ext x
      simp only [mem_preimage, mem_Ioi,
        ← ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hr) (hfinite x), lt_min_iff, hn,
        and_true]
    · convert isOpen_empty (X := Ω) using 1
      ext x
      simp only [mem_preimage, mem_Ioi,
        ← ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hr) (hfinite x), lt_min_iff, hn,
        and_false, mem_empty_iff_false]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] in
private theorem lintegral_eq_iSup_toReal_min_nat (μ : Measure Ω) {C : Ω → ℝ≥0∞}
    (hC : Measurable C) :
    (∫⁻ x, C x ∂μ) =
      ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (C x) (n : ℝ≥0∞)).toReal ∂μ := by
  have hfinite (n : ℕ) (x : Ω) : min (C x) (n : ℝ≥0∞) ≠ ∞ :=
    (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne
  simp_rw [ENNReal.ofReal_toReal (hfinite _ _)]
  rw [← lintegral_iSup (fun n ↦ hC.min measurable_const)
    (fun n m hnm x ↦ min_le_min_left _ (Nat.cast_le.mpr hnm))]
  congr 1
  funext x
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

/-- The actual integral of an extended nonnegative lower-semicontinuous cost
is lower semicontinuous on native weak probability measures. The state space
is separable and pseudo-metrizable, with measurable opens and the native
Portmanteau approximation hypotheses. Costs and integrals may be infinite;
no optimizer or finite moment is assumed. Native Portmanteau, layer cake and
monotone truncation prove the claim. -/
@[main_result, folklore]
theorem lowerSemicontinuous_lintegral_probability
    [PseudoMetrizableSpace Ω] [SeparableSpace Ω]
    {C : Ω → ℝ≥0∞} (hC : LowerSemicontinuous C) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, C x ∂(μ : Measure Ω)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  apply IsSeqClosed.isClosed
  intro μs μ hmem hweak
  change (∫⁻ x, C x ∂(μ : Measure Ω)) ≤ r
  rw [lintegral_eq_iSup_toReal_min_nat _ hC.measurable]
  refine iSup_le fun n ↦ ?_
  have hlim := lintegral_le_liminf_of_lowerSemicontinuous_real hweak
    (lowerSemicontinuous_toReal_min_nat hC n) (fun _ ↦ ENNReal.toReal_nonneg)
  apply hlim.trans
  apply liminf_le_of_frequently_le'
  exact (Eventually.of_forall fun i ↦ (lintegral_mono (fun x ↦
    ENNReal.ofReal_toReal_le.trans (min_le_left (C x) (n : ℝ≥0∞)))).trans (hmem i)).frequently

/-- Sublevels of an actual extended potential integral are weakly closed. -/
theorem isClosed_lintegral_probability_sublevel
    [PseudoMetrizableSpace Ω] [SeparableSpace Ω]
    {C : Ω → ℝ≥0∞} (hC : LowerSemicontinuous C) (r : ℝ≥0∞) :
    IsClosed {μ : ProbabilityMeasure Ω | (∫⁻ x, C x ∂(μ : Measure Ω)) ≤ r} :=
  (lowerSemicontinuous_lintegral_probability hC).isClosed_preimage r

end MeasureTheory
