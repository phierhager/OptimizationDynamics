/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCeti/Probability/RandomClosedSet/SelectionExpectation.lean,
commit 414a5ac22febf8b4613e50bf57ea1d1e7caa7175 (see [tauceti2026b]).
Changes: raw Aumann integral of integrable almost-sure selections, with closure stated
explicitly; existing correspondence namespace; constructed nonemptiness via KRN;
exact singleton, Dirac, closed-convex constant, and interval integrals;
Lean/mathlib v4.34.1 norm names, imports, and provenance.
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntegrableSelections
import Mathlib.Analysis.Convex.Integral
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The raw Aumann integral

`aumannIntegral μ M` consists of actual Bochner integrals of integrable almost-sure
selections. Its definition does not take a closure. Nonemptiness, convexity, bounds,
and exact singleton, Dirac, constant closed-convex, and real interval formulas are proved.
Compactness of the closure in proper spaces is distinguished from raw closedness.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {M N : Ω → Set E} {f : Ω → E}

/-- Actual integrals of integrable almost-sure selections, without taking a closure. -/
def aumannIntegral (μ : Measure Ω) (M : Ω → Set E) : Set E :=
  (fun f : Ω → E ↦ ∫ ω, f ω ∂μ) '' integrableSelections μ M

@[simp] theorem mem_aumannIntegral_iff {y : E} :
    y ∈ aumannIntegral μ M ↔ ∃ f, f ∈ integrableSelections μ M ∧ ∫ ω, f ω ∂μ = y := Iff.rfl

/-- Integrating an integrable selection gives a member of the raw Aumann integral. -/
theorem integral_mem_aumannIntegral (hf : f ∈ integrableSelections μ M) :
    ∫ ω, f ω ∂μ ∈ aumannIntegral μ M := ⟨f, hf, rfl⟩

/-- Raw nonemptiness is equivalent to existence of an integrable selection. -/
theorem aumannIntegral_nonempty_iff :
    (aumannIntegral μ M).Nonempty ↔ (integrableSelections μ M).Nonempty := image_nonempty

/-- Almost-sure inclusion of fibers preserves their raw Aumann integrals. -/
theorem aumannIntegral_mono (h : ∀ᵐ ω ∂μ, M ω ⊆ N ω) :
    aumannIntegral μ M ⊆ aumannIntegral μ N := image_mono (integrableSelections_mono h)

/-- Changing fibers on a null set does not change the raw Aumann integral. -/
theorem aumannIntegral_congr (h : M =ᵐ[μ] N) : aumannIntegral μ M = aumannIntegral μ N := by
  rw [aumannIntegral, aumannIntegral, integrableSelections_congr h]

/-- **Raw Aumann nonemptiness.** Closed Effros-measurable fibers in a separable Banach space
that are almost surely nonempty and integrably bounded have an actual selection integral. -/
@[main_result, folklore]
theorem aumannIntegral_nonempty [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (hc : ∀ ω, IsClosed (M ω))
    (hne : ∀ᵐ ω ∂μ, (M ω).Nonempty) (hM : IsEffrosMeasurable M)
    (hb : IsIntegrablyBounded μ M) : (aumannIntegral μ M).Nonempty := by
  obtain ⟨f, _, hf⟩ := exists_measurable_mem_integrableSelections hc hne hM hb
  exact ⟨_, integral_mem_aumannIntegral hf⟩

/-- **Convexity of the raw Aumann integral.** Almost-sure convexity of the fibers suffices,
with no nonatomicity assumption. This differs from [tauceti2026b] by proving convexity
before taking any closure. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem convex_aumannIntegral (h : ∀ᵐ ω ∂μ, Convex ℝ (M ω)) :
    Convex ℝ (aumannIntegral μ M) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hab
  refine ⟨a • f + b • g, convex_integrableSelections h hf hg ha hb hab, ?_⟩
  simp only [integral_add' (hf.1.smul a) (hg.1.smul b), Pi.smul_apply, integral_smul]

/-- **Aumann norm bound.** Every actual selection integral lies in the ball given by the
integrated fiber norm envelope. This differs from [tauceti2026b] by bounding the raw integral. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem aumannIntegral_subset_closedBall (hb : IsIntegrablyBounded μ M) :
    aumannIntegral μ M ⊆ closedBall 0 (∫⁻ ω, ⨆ x ∈ M ω, ‖x‖ₑ ∂μ).toReal := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_closedBall_zero_iff, ← toReal_enorm]
  exact ENNReal.toReal_mono hb.ne
    ((enorm_integral_le_lintegral_enorm f).trans (lintegral_enorm_le_of_ae_mem hf.2))

/-- An integrable fiber bound gives boundedness of the raw Aumann integral. -/
theorem isBounded_aumannIntegral (hb : IsIntegrablyBounded μ M) :
    Bornology.IsBounded (aumannIntegral μ M) :=
  isBounded_closedBall.subset (aumannIntegral_subset_closedBall hb)

/-- **Compact closure in proper targets.** This differs from [tauceti2026b] by stating the
closure explicitly. No closedness of the raw Aumann integral is assumed or inferred. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem isCompact_closure_aumannIntegral [ProperSpace E] (hb : IsIntegrablyBounded μ M) :
    IsCompact (closure (aumannIntegral μ M)) :=
  isCompact_of_isClosed_isBounded isClosed_closure (isBounded_aumannIntegral hb).closure

/-- **Singleton formula.** The raw Aumann integral of an integrable singleton-valued map is
the singleton containing its Bochner integral. -/
@[main_result, folklore]
theorem aumannIntegral_singleton (hf : Integrable f μ) :
    aumannIntegral μ (fun ω ↦ {f ω}) = {∫ ω, f ω ∂μ} := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    apply mem_singleton_iff.mpr
    exact integral_congr_ae (hg.2.mono fun _ hω ↦ mem_singleton_iff.mp hω)
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    exact integral_mem_aumannIntegral ⟨hf, Eventually.of_forall fun _ ↦ mem_singleton _⟩

/-- **Dirac formula.** At an atom carrying all the mass, the raw Aumann integral is the
fiber at that atom. No convexity, closedness, or correspondence measurability is required. -/
@[main_result, folklore]
theorem aumannIntegral_dirac [CompleteSpace E] [MeasurableSingletonClass Ω]
    (M : Ω → Set E) (ω : Ω) : aumannIntegral (Measure.dirac ω) M = M ω := by
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    change (∫ z, f z ∂Measure.dirac ω) ∈ M ω
    rw [integral_dirac]
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hf.2
  · intro hy
    refine ⟨fun _ ↦ y, ⟨integrable_const y, ?_⟩, ?_⟩
    · simpa only [ae_dirac_eq, Filter.eventually_pure] using hy
    · simp

/-- Integrals of selections of fibers contained almost surely in `K` lie in its closed
convex hull under a probability measure. -/
theorem aumannIntegral_subset_closedConvexHull [CompleteSpace E] [IsProbabilityMeasure μ]
    {K : Set E} (h : ∀ᵐ ω ∂μ, M ω ⊆ K) : aumannIntegral μ M ⊆ closedConvexHull ℝ K := by
  rintro _ ⟨f, hf, rfl⟩
  exact convex_closedConvexHull.integral_mem isClosed_closedConvexHull
    ((hf.2.and h).mono fun _ hω ↦ subset_closedConvexHull (hω.2 hω.1)) hf.1

/-- For a probability measure, every point contained almost surely in the fibers belongs
to the raw Aumann integral through a constant selection. -/
theorem subset_aumannIntegral [CompleteSpace E] [IsProbabilityMeasure μ] {K : Set E}
    (h : ∀ᵐ ω ∂μ, K ⊆ M ω) : K ⊆ aumannIntegral μ M := by
  intro x hx
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mem_aumannIntegral (const_mem_integrableSelections (h.mono fun _ hω ↦ hω hx))

/-- **Constant closed-convex formula.** Under a probability measure, a closed convex set
equals its raw Aumann integral. This differs from [tauceti2026b] by using the raw integral
and explicitly assuming the set is closed. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem aumannIntegral_const [CompleteSpace E] [IsProbabilityMeasure μ] {K : Set E}
    (hK : Convex ℝ K) (hc : IsClosed K) : aumannIntegral μ (fun _ ↦ K) = K := by
  refine Subset.antisymm ?_ (subset_aumannIntegral (Eventually.of_forall fun _ ↦ subset_rfl))
  rintro _ ⟨f, hf, rfl⟩
  exact hK.integral_mem hc hf.2 hf.1

/-- **Closure of a constant convex integral.** The closure of a deterministic convex set's
raw Aumann integral equals its closure. This differs from [tauceti2026b] by keeping the
closure separate from the integral definition. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem closure_aumannIntegral_const [CompleteSpace E] [IsProbabilityMeasure μ] {K : Set E}
    (hK : Convex ℝ K) : closure (aumannIntegral μ (fun _ ↦ K)) = closure K := by
  apply Subset.antisymm
  · apply isClosed_closure.closure_subset_iff.mpr
    have h := aumannIntegral_subset_closedConvexHull (μ := μ)
      (M := fun _ ↦ K) (Eventually.of_forall fun _ ↦ subset_rfl)
    rwa [closedConvexHull_eq_closure_convexHull, hK.convexHull_eq] at h
  · exact closure_mono (subset_aumannIntegral (Eventually.of_forall fun _ ↦ subset_rfl))

/-- **Real interval formula.** With integrable endpoints ordered almost everywhere, the raw
Aumann integral is exactly the interval between their integrals. The source measure is
arbitrary; every point in the resulting interval is an actual selection integral. -/
@[main_result, folklore]
theorem aumannIntegral_Icc {l u : Ω → ℝ} (hl : Integrable l μ) (hu : Integrable u μ)
    (hle : ∀ᵐ ω ∂μ, l ω ≤ u ω) :
    aumannIntegral μ (fun ω ↦ Icc (l ω) (u ω)) = Icc (∫ ω, l ω ∂μ) (∫ ω, u ω ∂μ) := by
  apply Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨integral_mono_ae hl hf.1 (hf.2.mono fun _ hω ↦ hω.1),
      integral_mono_ae hf.1 hu (hf.2.mono fun _ hω ↦ hω.2)⟩
  · have hlmem : ∀ᵐ ω ∂μ, l ω ∈ Icc (l ω) (u ω) := hle.mono fun ω hω ↦ by
      change l ω ≤ l ω ∧ l ω ≤ u ω
      exact ⟨le_rfl, hω⟩
    have humem : ∀ᵐ ω ∂μ, u ω ∈ Icc (l ω) (u ω) := hle.mono fun ω hω ↦ by
      change l ω ≤ u ω ∧ u ω ≤ u ω
      exact ⟨hω, le_rfl⟩
    have hconv := convex_aumannIntegral
      (μ := μ) (M := fun ω ↦ Icc (l ω) (u ω)) (Eventually.of_forall fun _ ↦ convex_Icc _ _)
    exact fun y hy ↦ hconv.segment_subset (integral_mem_aumannIntegral ⟨hl, hlmem⟩)
      (integral_mem_aumannIntegral ⟨hu, humem⟩) (Icc_subset_segment hy)

end OptimizationDynamics.Correspondence
