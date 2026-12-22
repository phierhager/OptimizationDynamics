/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Topology.Order.Berge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge

/-!
# Attained linear maxima and the Aumann integral

For integrably bounded nonempty compact-valued measurable correspondences in separable
Banach spaces, a measurable pointwise linear maximizer is integrable. Its integral actually
maximizes that linear functional on the raw Aumann integral, and the maximum is the integral
of the pointwise maxima. No closure or supplied maximizing selection is used.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {M : Ω → Set E}

/-- **Attained linear interchange for the raw Aumann integral.** An actual measurable
pointwise maximizer is constructed, is integrable, and its integral maximizes the continuous
linear functional on all selection integrals. The pointwise value is integrable and its
integral equals that attained maximum. The source measure is arbitrary. -/
@[main_result, folklore]
theorem exists_aumannIntegral_linear_maximizer (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (hb : IsIntegrablyBounded μ M)
    (L : E →L[ℝ] ℝ) :
    Integrable (ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2)) μ ∧
      ∃ f : Ω → E, Measurable f ∧ f ∈ integrableSelections μ M ∧
        (∀ ω, f ω ∈ ParametricOptimization.maximizers M (fun p : Ω × E ↦ L p.2) ω) ∧
        IsMaxOn (fun y ↦ L y) (aumannIntegral μ M) (∫ ω, f ω ∂μ) ∧
        L (∫ ω, f ω ∂μ) =
          ∫ ω, ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2) ω ∂μ := by
  obtain ⟨f, hfm, hfmax⟩ := ParametricOptimization.exists_measurable_maximizer
    (F := fun (_ : Ω) (x : E) ↦ L x) hc hne hM (fun _ ↦ measurable_const)
    (fun _ ↦ L.continuous)
  have hmem (ω : Ω) : f ω ∈ M ω :=
    ((ParametricOptimization.mem_maximizers _ _).mp (hfmax ω)).1
  have hval (ω : Ω) : L (f ω) =
      ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2) ω :=
    ((ParametricOptimization.mem_maximizers _ _).mp (hfmax ω)).2
  have hfi : Integrable f μ := hb.integrable hfm.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hmem)
  have hvi : Integrable (ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2)) μ :=
    (L.integrable_comp hfi).congr (Eventually.of_forall hval)
  have hint : L (∫ ω, f ω ∂μ) =
      ∫ ω, ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2) ω ∂μ :=
    (L.integral_comp_comm hfi).symm.trans (integral_congr_ae (Eventually.of_forall hval))
  refine ⟨hvi, f, hfm, ⟨hfi, Eventually.of_forall hmem⟩, hfmax, ?_, hint⟩
  rintro _ ⟨g, hg, rfl⟩
  change L (∫ ω, g ω ∂μ) ≤ L (∫ ω, f ω ∂μ)
  rw [← L.integral_comp_comm hg.1, hint]
  apply integral_mono_ae (L.integrable_comp hg.1) hvi
  filter_upwards [hg.2] with ω hω
  exact ParametricOptimization.le_maximumValue_const (F := fun (_ : Ω) (x : E) ↦ L x)
    (hc ω) (fun _ ↦ L.continuous.continuousOn) ω hω

/-- **Linear support interchange.** The supremum of a continuous linear functional on the
raw Aumann integral equals the integral of the pointwise compact maximum values. The supremum
is attained by the constructed integrable maximizing selection. -/
@[main_result, folklore]
theorem sSup_linear_aumannIntegral (hc : ∀ ω, IsCompact (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : IsEffrosMeasurable M) (hb : IsIntegrablyBounded μ M) (L : E →L[ℝ] ℝ) :
    sSup (L '' aumannIntegral μ M) =
      ∫ ω, ParametricOptimization.maximumValue M (fun p : Ω × E ↦ L p.2) ω ∂μ := by
  obtain ⟨_, f, _, hf, _, hmax, hval⟩ := exists_aumannIntegral_linear_maximizer hc hne hM hb L
  have hgreatest : IsGreatest (L '' aumannIntegral μ M) (L (∫ ω, f ω ∂μ)) := by
    refine ⟨⟨_, integral_mem_aumannIntegral hf, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hgreatest.csSup_eq.trans hval

end OptimizationDynamics.Correspondence
