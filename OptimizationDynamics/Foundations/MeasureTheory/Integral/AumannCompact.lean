/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.LocallyConvex.WeakSpace
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# Weak compactness of the raw Aumann integral

For finite source measures, almost-sure closed convex fibers with a square-integrable norm
envelope in a real Hilbert target have a weakly compact raw Aumann integral. Uniform bounds
are a special case. The integral is consequently norm
closed, and norm compact in finite dimensions. No source topology, target separability,
correspondence measurability, nonempty fibers, or supplied selection is required for these
compactness statements. Nonemptiness can be supplied constructively by the existing KRN
integrable-selection theorem when its hypotheses hold.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Bornology Metric
open scoped ENNReal

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {M : Ω → Set E}

/-- Almost-sure closed fiber constraints form a closed subset of `L²`. -/
theorem isClosed_setOf_ae_mem_L2 (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) :
    IsClosed {f : Lp E 2 μ | ∀ᵐ ω ∂μ, f ω ∈ M ω} := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp huf).exists_seq_tendsto_ae
  filter_upwards [hc, hae, ae_all_iff.mpr (fun n ↦ hu (ns n))] with ω hcω hlim hmem
  exact hcω.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- Almost-sure convex fiber constraints form a convex subset of `L²`. -/
theorem convex_setOf_ae_mem_L2 [NormedSpace ℝ E] (hc : ∀ᵐ ω ∂μ, Convex ℝ (M ω)) :
    Convex ℝ {f : Lp E 2 μ | ∀ᵐ ω ∂μ, f ω ∈ M ω} := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ ω ∂μ, (a • f + b • g) ω ∈ M ω
  filter_upwards [hc, hf, hg, Lp.coeFn_add (a • f) (b • g),
    Lp.coeFn_smul a f, Lp.coeFn_smul b g] with ω hcω hfω hgω hadd hsmulf hsmulg
  rw [hadd, Pi.add_apply, hsmulf, hsmulg, Pi.smul_apply, Pi.smul_apply]
  exact hcω hfω hgω ha hb hab

/-- A square-integrable fiber norm envelope bounds the feasible subset of `L²`. -/
theorem isBounded_setOf_ae_mem_L2 {b : Ω → ℝ} (hbp : MemLp b 2 μ)
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    IsBounded {f : Lp E 2 μ | ∀ᵐ ω ∂μ, f ω ∈ M ω} := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖hbp.toLp b‖, ?_⟩
  intro f hf
  change ∀ᵐ ω ∂μ, f ω ∈ M ω at hf
  apply Lp.norm_le_norm_of_ae_le (f := f) (g := hbp.toLp b)
  filter_upwards [hf, hb, hbp.coeFn_toLp] with ω hfω hbω heq
  rw [heq, Real.norm_eq_abs]
  exact (hbω _ hfω).trans (le_abs_self _)

section IntegralMap

variable [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]

private def integralL2CLM (μ : Measure Ω) [IsFiniteMeasure μ] : Lp E 2 μ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing μ 2 2
    (Lp.const 2 μ (1 : ℝ))

private theorem integralL2CLM_apply (f : Lp E 2 μ) :
    integralL2CLM (E := E) μ f = ∫ ω, f ω ∂μ := by
  rw [integralL2CLM, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with ω hω
  change (Lp.const 2 μ (1 : ℝ) ω) • f ω = f ω
  rw [hω]
  exact one_smul ℝ _

private theorem aumannIntegral_eq_integralL2_image {b : Ω → ℝ} (hbp : MemLp b 2 μ)
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    aumannIntegral μ M = integralL2CLM (E := E) μ ''
      {f : Lp E 2 μ | ∀ᵐ ω ∂μ, f ω ∈ M ω} := by
  apply Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    have hfp : MemLp f 2 μ := MemLp.of_le hbp hf.1.aestronglyMeasurable
      ((hf.2.and hb).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]
        exact (hω.2 _ hω.1).trans (le_abs_self _))
    refine ⟨hfp.toLp f, ?_, ?_⟩
    · filter_upwards [hfp.coeFn_toLp, hf.2] with ω heq hmem
      rwa [heq]
    · rw [integralL2CLM_apply]
      exact integral_congr_ae hfp.coeFn_toLp
  · rintro _ ⟨f, hf, rfl⟩
    rw [integralL2CLM_apply]
    exact integral_mem_aumannIntegral
      ⟨memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num)), hf⟩

end IntegralMap

private theorem continuous_weak_CLM {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    Continuous (fun x : WeakSpace ℝ V ↦
      toWeakSpace ℝ W (L ((toWeakSpace ℝ V).symm x))) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro l
  exact WeakBilin.eval_continuous _ (l.comp L)

section Hilbert

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]

/-- **Weak compactness of actual selection integrals.** Almost-sure closed convex fibers
with a square-integrable norm envelope over a finite measure have a weakly compact raw
Aumann integral in any real Hilbert space. Measurability and nonemptiness are not required. -/
@[main_result, folklore]
theorem isCompact_toWeakSpace_image_aumannIntegral_of_L2_bound {b : Ω → ℝ} (hbp : MemLp b 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    IsCompact (toWeakSpace ℝ E '' aumannIntegral μ M) := by
  let S : Set (Lp E 2 μ) := {f | ∀ᵐ ω ∂μ, f ω ∈ M ω}
  have hS : IsCompact (toWeakSpace ℝ (Lp E 2 μ) '' S) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image
      (isBounded_setOf_ae_mem_L2 hbp hb) (isClosed_setOf_ae_mem_L2 hc)
      (convex_setOf_ae_mem_L2 hconv)
  have hI := hS.image (continuous_weak_CLM (integralL2CLM (E := E) μ))
  rw [aumannIntegral_eq_integralL2_image hbp hb]
  convert! hI using 1
  simp only [Set.image_image, LinearEquiv.symm_apply_apply, S]

/-- **Closedness of the raw Aumann integral.** A square-integrable norm envelope and
almost-sure closed convex fibers suffice in a Hilbert target over a finite measure. -/
@[main_result, folklore]
theorem isClosed_aumannIntegral_of_L2_bound {b : Ω → ℝ} (hbp : MemLp b 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsClosed (aumannIntegral μ M) :=
  (convex_aumannIntegral hconv).isClosed_toWeakSpace_image_iff.mp
    (isCompact_toWeakSpace_image_aumannIntegral_of_L2_bound hbp hc hconv hb).isClosed

/-- **Norm compactness in finite dimensions.** Square-integrably bounded almost-sure closed
convex fibers have a compact raw Aumann integral in a finite-dimensional real Hilbert target. -/
@[main_result, folklore]
theorem isCompact_aumannIntegral_of_L2_bound [FiniteDimensional ℝ E] {b : Ω → ℝ}
    (hbp : MemLp b 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsCompact (aumannIntegral μ M) :=
  isCompact_of_isClosed_isBounded (isClosed_aumannIntegral_of_L2_bound hbp hc hconv hb)
    (isBounded_aumannIntegral (isIntegrablyBounded_of_bound
      (memLp_one_iff_integrable.mp (hbp.mono_exponent (by norm_num))) hb))

/-- **Uniform-bound weak compactness.** Uniformly norm-bounded almost-sure closed convex
fibers have a weakly compact raw Aumann integral over a finite measure. -/
@[main_result, folklore]
theorem isCompact_toWeakSpace_image_aumannIntegral_of_uniform_bound {R : ℝ}
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ R) :
    IsCompact (toWeakSpace ℝ E '' aumannIntegral μ M) :=
  isCompact_toWeakSpace_image_aumannIntegral_of_L2_bound (memLp_const R) hc hconv hb

/-- **Uniform-bound raw closedness.** The uniformly bounded almost-sure closed convex-fiber
Aumann integral is norm closed over a finite measure. -/
@[main_result, folklore]
theorem isClosed_aumannIntegral_of_uniform_bound {R : ℝ}
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ R) : IsClosed (aumannIntegral μ M) :=
  isClosed_aumannIntegral_of_L2_bound (memLp_const R) hc hconv hb

/-- **Uniform-bound finite-dimensional compactness.** The uniformly bounded almost-sure
closed convex-fiber raw Aumann integral is norm compact in finite-dimensional Hilbert targets. -/
@[main_result, folklore]
theorem isCompact_aumannIntegral_of_uniform_bound [FiniteDimensional ℝ E] {R : ℝ}
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ R) : IsCompact (aumannIntegral μ M) :=
  isCompact_aumannIntegral_of_L2_bound (memLp_const R) hc hconv hb

end Hilbert

end OptimizationDynamics.Correspondence
