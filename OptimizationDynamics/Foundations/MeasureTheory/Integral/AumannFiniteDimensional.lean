/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannCompactL1
import OptimizationDynamics.Meta.Provenance

/-!
# Raw Aumann integrals in finite-dimensional normed spaces

Continuous linear equivalences transport actual selection integrals. A finite-dimensional
normed target is transported to a Euclidean space to reuse the existing Hilbert-space
compactness proof. The resulting norm-compactness theorem applies to arbitrary measures
and almost-sure closed convex fibers with an integrable norm envelope; it requires no
correspondence measurability or inner product on the original target.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace OptimizationDynamics.Correspondence

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {M : Ω → Set E}

/-- Continuous linear equivalences transport the raw integral, with no completeness or
finite-measure assumption. Both sides consist of actual integrals of actual selections. -/
theorem aumannIntegral_image_continuousLinearEquiv (C : E ≃L[ℝ] F) :
    aumannIntegral μ (fun ω ↦ C '' M ω) = C '' aumannIntegral μ M := by
  apply Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    let f : Ω → E := fun ω ↦ C.symm (g ω)
    have hf : f ∈ integrableSelections μ M := by
      refine ⟨C.symm.toContinuousLinearMap.integrable_comp hg.1, ?_⟩
      filter_upwards [hg.2] with ω hgω
      obtain ⟨x, hx, heq⟩ := hgω
      simpa only [f, ← heq, C.symm_apply_apply] using hx
    refine ⟨∫ ω, f ω ∂μ, integral_mem_aumannIntegral hf, ?_⟩
    rw [← C.integral_comp_comm f]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ C.apply_symm_apply (g ω))
  · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨fun ω ↦ C (f ω),
      ⟨C.toContinuousLinearMap.integrable_comp hf.1,
        hf.2.mono fun ω hω ↦ ⟨f ω, hω, rfl⟩⟩, C.integral_comp_comm f⟩

/-- **Finite-dimensional normed Aumann compactness.** Almost-sure closed convex fibers with
an integrable norm envelope have a compact raw Aumann integral in any finite-dimensional
real normed target. The measure is arbitrary; no measurability of the fibers is assumed. -/
@[main_result, folklore]
theorem isCompact_aumannIntegral_of_integrable_bound_finiteDimensional
    [FiniteDimensional ℝ E] {b : Ω → ℝ} (hbi : Integrable b μ)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsCompact (aumannIntegral μ M) := by
  let C : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  have hCc : ∀ᵐ ω ∂μ, IsClosed (C '' M ω) :=
    hc.mono fun _ hω ↦ C.toHomeomorph.isClosedMap _ hω
  have hCconv : ∀ᵐ ω ∂μ, Convex ℝ (C '' M ω) :=
    hconv.mono fun _ hω ↦ hω.linear_image C.toLinearMap
  have hCb : ∀ᵐ ω ∂μ, ∀ y ∈ C '' M ω, ‖y‖ ≤ ‖C.toContinuousLinearMap‖ * b ω := by
    filter_upwards [hb] with ω hω y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact C.toContinuousLinearMap.le_opNorm_of_le (hω x hx)
  have hcompact := isCompact_aumannIntegral_of_integrable_bound
    (hbi.const_mul ‖C.toContinuousLinearMap‖) hCc hCconv hCb
  rw [aumannIntegral_image_continuousLinearEquiv C] at hcompact
  have heq : C.symm '' (C '' aumannIntegral μ M) = aumannIntegral μ M := by
    rw [← image_comp]
    simp only [Function.comp_def, C.symm_apply_apply, image_id']
  rw [← heq]
  exact hcompact.image C.symm.continuous

end OptimizationDynamics.Correspondence
