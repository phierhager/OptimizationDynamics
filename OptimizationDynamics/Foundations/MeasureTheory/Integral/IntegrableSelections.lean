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
Changes: existing correspondence namespace; local integrable-selection and bound interfaces;
constructed measurable integrable selectors using the ported KRN theorem, including
almost-everywhere nonempty fibers; Lean/mathlib v4.34.1 imports, norm names, and provenance.
-/

module

import Mathlib.MeasureTheory.Integral.IntegrableOn
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.CompactCorrespondence

/-!
# Integrable selections of measurable correspondences

Integrable selections have almost-everywhere fiber membership. A finite lower integral of
the fiber norm supremum makes every strongly measurable selection integrable. For closed
Effros-measurable fibers in a complete separable normed group, an actual measurable
integrable selection is constructed, even if nonemptiness holds only almost everywhere.
The measure is arbitrary and is not completed.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {M N : Ω → Set E} {f g : Ω → E}

/-- Integrable functions that belong to their correspondence fiber almost everywhere. -/
def integrableSelections (μ : Measure Ω) (M : Ω → Set E) : Set (Ω → E) :=
  {f | Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ M ω}

@[simp] theorem mem_integrableSelections_iff :
    f ∈ integrableSelections μ M ↔ Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ M ω := Iff.rfl

/-- Almost-everywhere inclusion of fibers gives inclusion of their integrable selections. -/
theorem integrableSelections_mono (h : ∀ᵐ ω ∂μ, M ω ⊆ N ω) :
    integrableSelections μ M ⊆ integrableSelections μ N :=
  fun _ hf ↦ ⟨hf.1, (hf.2.and h).mono fun _ hω ↦ hω.2 hω.1⟩

/-- Integrable selections depend only on the almost-everywhere class of the fibers. -/
theorem integrableSelections_congr (h : M =ᵐ[μ] N) :
    integrableSelections μ M = integrableSelections μ N :=
  (integrableSelections_mono (h.mono fun _ hω ↦ hω.subset)).antisymm
    (integrableSelections_mono (h.mono fun _ hω ↦ hω.symm.subset))

/-- A constant almost-sure feasible point is an integrable selection for a finite measure. -/
theorem const_mem_integrableSelections [IsFiniteMeasure μ] {x : E}
    (h : ∀ᵐ ω ∂μ, x ∈ M ω) : (fun _ ↦ x) ∈ integrableSelections μ M :=
  ⟨integrable_const x, h⟩

/-- An integrable selection witnesses almost-everywhere nonemptiness. -/
theorem ae_nonempty_of_mem_integrableSelections (hf : f ∈ integrableSelections μ M) :
    ∀ᵐ ω ∂μ, (M ω).Nonempty := hf.2.mono fun _ hω ↦ ⟨_, hω⟩

/-- Integrable selections can be glued along a null measurable parameter event. -/
theorem piecewise_mem_integrableSelections {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : NullMeasurableSet s μ) (hf : f ∈ integrableSelections μ M)
    (hg : g ∈ integrableSelections μ M) : s.piecewise f g ∈ integrableSelections μ M := by
  classical
  have hr : Integrable ((toMeasurable μ s).piecewise f g) μ :=
    Integrable.piecewise (measurableSet_toMeasurable μ s) hf.1.integrableOn hg.1.integrableOn
  have heq : (toMeasurable μ s).piecewise f g =ᵐ[μ] s.piecewise f g := by
    filter_upwards [hs.toMeasurable_ae_eq] with ω hω
    simp only [Set.piecewise, hω]
  refine ⟨hr.congr heq, ?_⟩
  filter_upwards [hf.2, hg.2] with ω hfω hgω
  by_cases hω : ω ∈ s
  · rwa [s.piecewise_eq_of_mem _ _ hω]
  · rwa [s.piecewise_eq_of_notMem _ _ hω]

/-- Almost-everywhere convex fibers give a convex set of integrable selections. -/
theorem convex_integrableSelections [NormedSpace ℝ E] (h : ∀ᵐ ω ∂μ, Convex ℝ (M ω)) :
    Convex ℝ (integrableSelections μ M) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul a).add (hg.1.smul b), ?_⟩
  filter_upwards [h, hf.2, hg.2] with ω hω hfω hgω
  simpa only [Pi.add_apply, Pi.smul_apply] using hω hfω hgω ha hb hab

/-- Finite lower integral of the supremum of the norms in each fiber. -/
def IsIntegrablyBounded (μ : Measure Ω) (M : Ω → Set E) : Prop :=
  ∫⁻ ω, ⨆ x ∈ M ω, ‖x‖ₑ ∂μ < ∞

/-- **Measurable norm envelopes.** The extended norm supremum of an Effros-measurable
correspondence is measurable, even for empty, unbounded, or nonclosed fibers. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.measurable_iSup_enorm (hM : IsEffrosMeasurable M) :
    Measurable (fun ω ↦ ⨆ x ∈ M ω, ‖x‖ₑ) := by
  refine measurable_of_Ioi fun a ↦ ?_
  have heq : (fun ω ↦ ⨆ x ∈ M ω, ‖x‖ₑ) ⁻¹' Ioi a =
      {ω | (M ω ∩ {x | a < ‖x‖ₑ}).Nonempty} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff, exists_prop, mem_ofPred_eq,
      nonempty_def, mem_inter_iff]
  rw [heq]
  exact hM _ (isOpen_Ioi.preimage continuous_enorm)

/-- A selection's norm integral is bounded by the fiber norm envelope. -/
theorem lintegral_enorm_le_of_ae_mem (hf : ∀ᵐ ω ∂μ, f ω ∈ M ω) :
    ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, ⨆ x ∈ M ω, ‖x‖ₑ ∂μ :=
  lintegral_mono_ae (hf.mono fun _ hω ↦ le_biSup (fun x : E ↦ ‖x‖ₑ) hω)

/-- Almost-sure subsets of integrably bounded correspondences are integrably bounded. -/
theorem IsIntegrablyBounded.mono (hN : IsIntegrablyBounded μ N)
    (h : ∀ᵐ ω ∂μ, M ω ⊆ N ω) : IsIntegrablyBounded μ M :=
  (lintegral_mono_ae (h.mono fun _ hω ↦ biSup_mono hω)).trans_lt hN

/-- An integrable scalar envelope supplies an integrable bound on the correspondence. -/
theorem isIntegrablyBounded_of_bound {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) : IsIntegrablyBounded μ M := by
  apply lt_of_le_of_lt (b := ∫⁻ ω, ‖b ω‖ₑ ∂μ) ?_ hb.2
  refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
  refine iSup₂_le fun x hx ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hω x hx).trans (le_abs_self _))

/-- **Scalar envelope characterization.** For an Effros-measurable correspondence, the
finite extended norm integral is equivalent to an integrable real function dominating the
norms of all feasible points almost everywhere. No compactness or nonemptiness is required. -/
@[main_result, folklore]
theorem isIntegrablyBounded_iff_exists_integrable_bound (hM : IsEffrosMeasurable M) :
    IsIntegrablyBounded μ M ↔
      ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω := by
  constructor
  · intro hb
    have hm := hM.measurable_iSup_enorm
    refine ⟨fun ω ↦ (⨆ x ∈ M ω, ‖x‖ₑ).toReal,
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hb.ne, ?_⟩
    filter_upwards [ae_lt_top hm hb.ne] with ω hω
    intro x hx
    simpa only [toReal_enorm] using
      ENNReal.toReal_mono hω.ne (le_biSup (fun x : E ↦ ‖x‖ₑ) hx)
  · rintro ⟨b, hb, hbound⟩
    exact isIntegrablyBounded_of_bound hb hbound

/-- Almost-sure containment in a bounded set gives an integrable bound for finite measures. -/
theorem isIntegrablyBounded_of_ae_subset [IsFiniteMeasure μ] {K : Set E}
    (hK : Bornology.IsBounded K) (h : ∀ᵐ ω ∂μ, M ω ⊆ K) : IsIntegrablyBounded μ M := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  exact isIntegrablyBounded_of_bound (integrable_const R)
    (h.mono fun _ hω x hx ↦ mem_closedBall_zero_iff.mp (hR (hω hx)))

/-- **Integrability of measurable selections.** A strongly measurable almost-sure selection
of an integrably bounded correspondence is integrable. This differs from [tauceti2026b]
by using the existing correspondence namespace and the local selection interface. -/
@[main_result, cite tauceti2026b (relation := adapted)]
theorem IsIntegrablyBounded.integrable (hM : IsIntegrablyBounded μ M)
    (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ M ω) : Integrable f μ :=
  ⟨hfm, (lintegral_enorm_le_of_ae_mem hf).trans_lt hM⟩

/-- Under an integrable bound, integrable selections are exactly strongly measurable
almost-sure selections. -/
theorem IsIntegrablyBounded.mem_integrableSelections_iff (hM : IsIntegrablyBounded μ M) :
    f ∈ integrableSelections μ M ↔ AEStronglyMeasurable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ M ω :=
  ⟨fun hf ↦ ⟨hf.1.aestronglyMeasurable, hf.2⟩, fun hf ↦ ⟨hM.integrable hf.1 hf.2, hf.2⟩⟩

section ConstructedSelection

variable [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Constructed integrable selection.** Nonempty closed Effros-measurable fibers and an
integrable norm bound supply a measurable integrable function lying in every fiber.
The measure is arbitrary, and no selector is assumed. -/
@[main_result, folklore]
theorem exists_measurable_integrable_selection (hclosed : ∀ ω, IsClosed (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (hb : IsIntegrablyBounded μ M) :
    ∃ f : Ω → E, Measurable f ∧ Integrable f μ ∧ ∀ ω, f ω ∈ M ω := by
  obtain ⟨f, hfm, hf⟩ := exists_measurable_forall_mem hclosed hne hM
  exact ⟨f, hfm, hb.integrable hfm.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hf), hf⟩

/-- **Integrable selection with almost-sure nonemptiness.** Closed Effros-measurable fibers
that are almost surely nonempty and integrably bounded have a measurable integrable
almost-sure selector. The source sigma-algebra is not completed. -/
@[main_result, folklore]
theorem exists_measurable_mem_integrableSelections (hclosed : ∀ ω, IsClosed (M ω))
    (hne : ∀ᵐ ω ∂μ, (M ω).Nonempty) (hM : IsEffrosMeasurable M)
    (hb : IsIntegrablyBounded μ M) :
    ∃ f : Ω → E, Measurable f ∧ f ∈ integrableSelections μ M := by
  classical
  let s : Set Ω := {ω | (M ω).Nonempty}
  have hs : MeasurableSet s := by simpa only [inter_univ] using hM univ isOpen_univ
  let N : Ω → Set E := fun ω ↦ if ω ∈ s then M ω else {0}
  have hN : IsEffrosMeasurable N := hM.ite (isEffrosMeasurable_const {0}) hs
  have hNc (ω : Ω) : IsClosed (N ω) := by
    dsimp only [N]
    split_ifs
    · exact hclosed ω
    · exact isClosed_singleton
  have hNne (ω : Ω) : (N ω).Nonempty := by
    dsimp only [N]
    split_ifs with h
    · exact h
    · exact singleton_nonempty _
  obtain ⟨f, hfm, hf⟩ := exists_measurable_forall_mem hNc hNne hN
  have hmem : ∀ᵐ ω ∂μ, f ω ∈ M ω := hne.mono fun ω hω ↦ by
    have h := hf ω
    have hsω : ω ∈ s := hω
    simpa only [N, ite_eq_left hsω] using h
  exact ⟨f, hfm, hb.integrable hfm.stronglyMeasurable.aestronglyMeasurable hmem, hmem⟩

end ConstructedSelection

end OptimizationDynamics.Correspondence
