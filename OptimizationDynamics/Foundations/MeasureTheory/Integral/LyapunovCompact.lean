/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannPurification
import OptimizationDynamics.Foundations.MeasureTheory.Integral.Lyapunov
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of finite-dimensional vector integral ranges

The measurable-set integral range of an integrable vector map is exactly the raw Aumann
integral of the moving two-point fibers `{0, f ω}`. On a finite atomless source, purification
therefore proves compactness of this range. Together with simultaneous splitting, this is
the compact convex range theorem for finite-dimensional indefinite Bochner integrals.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} {f : Ω → E}

/-- Two-point selection integrals are exactly measurable-set integrals, including for
almost-everywhere strongly measurable maps that are not everywhere measurable. -/
theorem aumannIntegral_zero_pair_eq_range_setIntegral (hf : Integrable f μ) :
    aumannIntegral μ (fun ω ↦ {0, f ω}) =
      {y | ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = y} := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    let fm : Ω → E := hf.aestronglyMeasurable.mk f
    let gm : Ω → E := hg.1.aestronglyMeasurable.mk g
    have hfm : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgm : Measurable gm := hg.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let A : Set Ω := {ω | gm ω = fm ω}
    have hA : MeasurableSet A := measurableSet_eq_fun hgm hfm
    refine ⟨A, hA, ?_⟩
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hg.2, hf.aestronglyMeasurable.ae_eq_mk,
      hg.1.aestronglyMeasurable.ae_eq_mk] with ω hgω hfω hgmω
    change f ω = fm ω at hfω
    change g ω = gm ω at hgmω
    have hAω : ω ∈ A ↔ g ω = f ω := by change gm ω = fm ω ↔ _; rw [← hfω, ← hgmω]
    by_cases hω : g ω = f ω
    · rw [indicator_of_mem (hAω.mpr hω), hω]
    · rw [indicator_of_notMem (fun h ↦ hω (hAω.mp h))]
      have hg0 : g ω = 0 := by
        simpa only [mem_insert_iff, mem_singleton_iff, hω, or_false] using hgω
      exact hg0.symm
  · rintro y ⟨A, hA, rfl⟩
    refine ⟨A.indicator f, ⟨hf.indicator hA, Eventually.of_forall fun ω ↦ ?_⟩,
      integral_indicator hA⟩
    by_cases hω : ω ∈ A <;> simp [hω]

end OptimizationDynamics.Correspondence

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}

/-- **Lyapunov compact range theorem.** The measurable-set integral range of a Bochner
integrable map into any finite-dimensional real normed space is compact over a finite
intrinsically atomless measure. No target measurable structure or supplied event is needed. -/
@[main_result, folklore]
theorem isCompact_range_setIntegral (hμ : IsAtomless μ) (hf : Integrable f μ) :
    IsCompact {y | ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = y} := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let fm : Ω → E := hf.aestronglyMeasurable.mk f
  have hfm : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfeq : f =ᵐ[μ] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfmi : Integrable fm μ := hf.congr hfeq
  have hM : OptimizationDynamics.Correspondence.IsEffrosMeasurable
      (fun ω ↦ ({0, fm ω} : Set E)) :=
    (OptimizationDynamics.Correspondence.isEffrosMeasurable_const {0}).union
      (OptimizationDynamics.Correspondence.isEffrosMeasurable_singleton hfm)
  have hb : ∀ᵐ ω ∂μ, ∀ x ∈ ({0, fm ω} : Set E), ‖x‖ ≤ ‖fm ω‖ :=
    Eventually.of_forall fun ω x hx ↦ by
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx) with rfl | rfl
      · simpa only [norm_zero] using norm_nonneg (fm ω)
      · exact le_rfl
  have hc := OptimizationDynamics.Correspondence.isCompact_aumannIntegral_of_isAtomless hμ hM
    (Eventually.of_forall fun _ ↦ (isCompact_singleton.insert _).isClosed) hfmi.norm hb
  have hMeq : (fun ω ↦ ({0, f ω} : Set E)) =ᵐ[μ] (fun ω ↦ {0, fm ω}) :=
    hfeq.mono fun ω hω ↦ by change ({0, f ω} : Set E) = {0, fm ω}; rw [hω]
  rwa [← OptimizationDynamics.Correspondence.aumannIntegral_congr hMeq,
    OptimizationDynamics.Correspondence.aumannIntegral_zero_pair_eq_range_setIntegral hf] at hc

/-- The compact convex range theorem, stated for actual measurable-set integrals. -/
theorem isCompact_convex_range_setIntegral (hμ : IsAtomless μ) (hf : Integrable f μ) :
    IsCompact {y | ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = y} ∧
      Convex ℝ {y | ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = y} :=
  ⟨isCompact_range_setIntegral hμ hf, convex_range_setIntegral hμ hf⟩

end MeasureTheory
