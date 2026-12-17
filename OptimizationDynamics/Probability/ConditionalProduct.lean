/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-!
# Original product conditional expectation under first-factor information

For an original product probability and any sub-sigma-algebra on its first
factor, native Fubini and conditional-expectation uniqueness identify the
original conditional expectation of every integrable jointly weakly measurable
real function. The original probability measures and integrability determine
the answer; no conditional-expectation or conditional-law witness is assumed.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace OptimizationDynamics

/-- Native conditional expectation on an original product probability, given any
sub-sigma-algebra of the first factor. Joint measurability for that weaker product space and
original integrability derive the conditional expectation by Fubini; no conditional-law
certificate is supplied. -/
@[main_result, folklore]
theorem condExp_prod_fst {Ω S : Type*} [mS : MeasurableSpace S]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (f : Ω × S → ℝ)
    (hf : Integrable f (P.prod μ))
    (hfm : StronglyMeasurable[m.prod mS] f) :
    (fun z : Ω × S ↦ ∫ s, f (z.1, s) ∂μ) =ᵐ[P.prod μ]
      (P.prod μ)[f | m.comap Prod.fst] := by
  have hm' : m.comap (Prod.fst : Ω × S → Ω) ≤ mΩ.prod mS :=
    (MeasurableSpace.comap_mono hm).trans measurable_fst.comap_le
  have hg0 : StronglyMeasurable[m] (fun ω ↦ ∫ s, f (ω, s) ∂μ) := by
    let : MeasurableSpace Ω := m
    exact hfm.integral_prod_right'
  have hgm : StronglyMeasurable[m.comap (Prod.fst : Ω × S → Ω)]
      (fun z : Ω × S ↦ ∫ s, f (z.1, s) ∂μ) :=
    hg0.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hg : Integrable (fun z : Ω × S ↦ ∫ s, f (z.1, s) ∂μ) (P.prod μ) :=
    hf.integral_prod_left.comp_fst μ
  apply ae_eq_condExp_of_forall_setIntegral_eq hm' hf
    (fun _ _ _ ↦ hg.integrableOn) ?_ hgm.aestronglyMeasurable
  intro A hA _
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have he : (Prod.fst : Ω × S → Ω) ⁻¹' B = B ×ˢ (univ : Set S) := by
    ext z
    simp
  rw [he, setIntegral_prod _ hg.integrableOn, setIntegral_prod _ hf.integrableOn]
  simp


end OptimizationDynamics
