/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.WeakSpace
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannCompact

/-!
# Raw Aumann compactness under integrable envelopes

An integrable scalar norm envelope suffices for weak compactness and norm closedness of
the raw Aumann integral in a complete real Hilbert space, for an arbitrary source measure.
The proof uses the envelope as a density, reducing to the existing uniformly bounded
finite-measure theorem. Zero density is handled explicitly using a feasible selection;
when no selection exists, the raw integral is empty. No correspondence measurability,
target separability, source finiteness, or supplied selection is required.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Bornology Metric
open scoped NNReal ENNReal

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {M : Ω → Set E}

section ChangeMeasure

variable [NormedSpace ℝ E]

/-- Changing measure by a measurable nonnegative density and inversely rescaling fibers
preserves the actual selection integrals. The envelope forces selections to vanish where
the density vanishes; feasibility of zero there is stated explicitly. -/
theorem aumannIntegral_eq_withDensity_preimage {ρ : Ω → ℝ≥0} (hρ : Measurable ρ)
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ (ρ ω : ℝ))
    (hz : ∀ᵐ ω ∂μ, ρ ω = 0 → (0 : E) ∈ M ω) :
    aumannIntegral μ M = aumannIntegral (μ.withDensity fun ω ↦ (ρ ω : ℝ≥0∞))
      (fun ω ↦ (fun x : E ↦ (ρ ω : ℝ) • x) ⁻¹' M ω) := by
  apply Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    let g : Ω → E := fun ω ↦ (ρ ω : ℝ)⁻¹ • f ω
    have heq : (fun ω ↦ (ρ ω : ℝ) • g ω) =ᵐ[μ] f := by
      filter_upwards [hb, hf.2] with ω hbω hfω
      by_cases hω : ρ ω = 0
      · have hfz : f ω = 0 := norm_le_zero_iff.mp (by simpa [hω] using hbω _ hfω)
        simp [g, hω, hfz]
      · simp [g, smul_smul, NNReal.coe_ne_zero.mpr hω]
    refine ⟨g, ⟨(integrable_withDensity_iff_integrable_coe_smul hρ).mpr
      (hf.1.congr heq.symm), ?_⟩, ?_⟩
    · apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
      filter_upwards [heq, hf.2] with ω heqω hfω _
      change (ρ ω : ℝ) • g ω ∈ M ω
      rwa [heqω]
    · change (∫ ω, g ω ∂μ.withDensity fun ω ↦ (ρ ω : ℝ≥0∞)) = ∫ ω, f ω ∂μ
      rw [integral_withDensity_eq_integral_smul hρ]
      exact integral_congr_ae heq
  · rintro _ ⟨g, hg, rfl⟩
    let f : Ω → E := fun ω ↦ (ρ ω : ℝ) • g ω
    refine ⟨f, ⟨(integrable_withDensity_iff_integrable_coe_smul hρ).mp hg.1, ?_⟩, ?_⟩
    · have hmem := (ae_withDensity_iff hρ.coe_nnreal_ennreal).mp hg.2
      filter_upwards [hmem, hz] with ω hmemω hzω
      by_cases hω : ρ ω = 0
      · simpa [f, hω] using hzω hω
      · exact hmemω (by simpa only [Ne, ENNReal.coe_eq_zero] using hω)
    · exact (integral_withDensity_eq_integral_smul hρ g).symm

end ChangeMeasure

section Hilbert

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Integrably bounded raw weak compactness.** Almost-sure closed convex fibers with an
integrable real norm envelope have a weakly compact raw Aumann integral in a real Hilbert
space. The source measure is arbitrary, and no measurable correspondence or selector is
assumed. -/
@[main_result, folklore]
theorem isCompact_toWeakSpace_image_aumannIntegral_of_integrable_bound {b : Ω → ℝ}
    (hbi : Integrable b μ) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    IsCompact (toWeakSpace ℝ E '' aumannIntegral μ M) := by
  by_cases hne : (integrableSelections μ M).Nonempty
  swap
  · rw [aumannIntegral, Set.not_nonempty_iff_eq_empty.mp hne, image_empty, image_empty]
    exact isCompact_empty
  obtain ⟨f, hf⟩ := hne
  let b' := hbi.aestronglyMeasurable.mk b
  let ρ : Ω → ℝ≥0 := fun ω ↦ ‖b' ω‖₊
  have hρ : Measurable ρ := hbi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.nnnorm
  have hρi : Integrable (fun ω ↦ (ρ ω : ℝ)) μ :=
    (hbi.congr hbi.aestronglyMeasurable.ae_eq_mk).norm
  have hbρ : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ (ρ ω : ℝ) := by
    filter_upwards [hb, hbi.aestronglyMeasurable.ae_eq_mk] with ω hbω heq x hx
    exact (hbω x hx).trans (by simpa [ρ, b', ← heq] using le_abs_self (b ω))
  let ν := μ.withDensity fun ω ↦ (ρ ω : ℝ≥0∞)
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [lintegral_coe_eq_integral ρ hρi]
    exact ENNReal.ofReal_ne_top)
  have hz : ∀ᵐ ω ∂μ, ρ ω = 0 → (0 : E) ∈ M ω := by
    filter_upwards [hbρ, hf.2] with ω hbω hfω hzero
    have hfz : f ω = 0 := norm_le_zero_iff.mp (by simpa [hzero] using hbω _ hfω)
    rwa [hfz] at hfω
  rw [aumannIntegral_eq_withDensity_preimage hρ hbρ hz]
  apply isCompact_toWeakSpace_image_aumannIntegral_of_uniform_bound (R := 1)
  · apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
    filter_upwards [hc] with ω hcω _
    exact hcω.preimage (continuous_const.smul continuous_id)
  · apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
    filter_upwards [hconv] with ω hcω _
    exact hcω.smul_preimage (ρ ω : ℝ)
  · apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
    filter_upwards [hbρ] with ω hbω hneω x hx
    have hpos : 0 < (ρ ω : ℝ) := NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (by simpa only [Ne, ENNReal.coe_eq_zero] using hneω))
    have h := hbω ((ρ ω : ℝ) • x) hx
    rw [norm_smul, Real.norm_of_nonneg (ρ ω).coe_nonneg] at h
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_one] using h)

/-- **Integrably bounded raw closedness.** The actual Aumann integral is norm closed under
an integrable norm envelope and almost-sure closed convex Hilbert-space fibers. -/
@[main_result, folklore]
theorem isClosed_aumannIntegral_of_integrable_bound {b : Ω → ℝ} (hbi : Integrable b μ)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsClosed (aumannIntegral μ M) :=
  (convex_aumannIntegral hconv).isClosed_toWeakSpace_image_iff.mp
    (isCompact_toWeakSpace_image_aumannIntegral_of_integrable_bound hbi hc hconv hb).isClosed

/-- **Integrably bounded finite-dimensional compactness.** Actual selection integrals are
norm compact for almost-sure closed convex fibers with an integrable scalar norm envelope. -/
@[main_result, folklore]
theorem isCompact_aumannIntegral_of_integrable_bound [FiniteDimensional ℝ E] {b : Ω → ℝ}
    (hbi : Integrable b μ) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsCompact (aumannIntegral μ M) :=
  isCompact_of_isClosed_isBounded
    (isClosed_aumannIntegral_of_integrable_bound hbi hc hconv hb)
    (isBounded_aumannIntegral (isIntegrablyBounded_of_bound hbi hb))

end Hilbert

end OptimizationDynamics.Correspondence
