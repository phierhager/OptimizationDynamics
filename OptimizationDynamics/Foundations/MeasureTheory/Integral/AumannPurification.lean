/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The finite partition gluing argument is adapted from
PaperLib/MeasureTheory/Integral/AumannLyapunov.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026c]).
The upstream project is distributed under Apache 2.0.
Changes: existing raw Aumann integral and intrinsic atomlessness; measurable Berge supplies
the decomposition without a measurable-projection dependency; compact repair of almost-sure
closed bounded fibers; Lean/mathlib v4.34.1 imports and provenance.
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.ConvexCombination
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.CompactCorrespondence
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovPartition
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannFiniteDimensional
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegrableOn
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Products

/-!
# Purification of raw Aumann integrals

For a finite atomless source measure and a finite-dimensional real normed target, a
convexified integrable selection of an Effros-measurable, almost-sure closed-valued,
integrably bounded correspondence is replaced by an actual integrable selection with the
same vector integral. Empty or irregular fibers on null sets are allowed. The proof
constructs measurable finite decompositions and a measurable partition; the raw integral
is unchanged by convexification, without taking a closure.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} {M : Ω → Set E}

private theorem exists_compact_nonempty_ae_eq (hM : IsEffrosMeasurable M)
    (hc : ∀ᵐ ω ∂μ, IsClosed (M ω)) (hne : ∀ᵐ ω ∂μ, (M ω).Nonempty)
    {b : Ω → ℝ} (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    ∃ N : Ω → Set E, IsEffrosMeasurable N ∧ (∀ ω, IsCompact (N ω)) ∧
      (∀ ω, (N ω).Nonempty) ∧ N =ᵐ[μ] M := by
  classical
  let Mc : Ω → Set E := fun ω ↦ closure (M ω)
  have hMc : IsEffrosMeasurable Mc := hM.closure
  let r : Ω → ℝ≥0∞ := fun ω ↦ ⨆ x ∈ Mc ω, ‖x‖ₑ
  let good : Set Ω := {ω | (Mc ω).Nonempty} ∩ {ω | r ω < ∞}
  have hne_meas : MeasurableSet {ω | (Mc ω).Nonempty} := by
    simpa only [inter_univ] using hMc univ isOpen_univ
  have hgood : MeasurableSet good :=
    hne_meas.inter (measurableSet_lt hMc.measurable_iSup_enorm measurable_const)
  let N : Ω → Set E := fun ω ↦ if ω ∈ good then Mc ω else {0}
  refine ⟨N, hMc.ite (isEffrosMeasurable_const {0}) hgood, fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · dsimp only [N]
    split_ifs with hω
    · apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
      have hball : Bornology.IsBounded (closedBall (0 : E) (r ω).toReal) :=
        isBounded_closedBall
      apply hball.subset
      intro x hx
      rw [mem_closedBall_zero_iff]
      simpa only [toReal_enorm] using
        ENNReal.toReal_mono hω.2.ne (le_biSup (fun x : E ↦ ‖x‖ₑ) hx)
    · exact isCompact_singleton
  · dsimp only [N]
    split_ifs with hω
    · exact hω.1
    · exact singleton_nonempty _
  · filter_upwards [hc, hne, hb] with ω hcω hneω hbω
    have hMc_eq : Mc ω = M ω := hcω.closure_eq
    have hr : r ω ≤ ENNReal.ofReal (b ω) := by
      apply iSup₂_le
      intro x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbω x (hMc_eq ▸ hx))
    have hg : ω ∈ good := ⟨by change (Mc ω).Nonempty; rwa [hMc_eq],
      hr.trans_lt ENNReal.ofReal_lt_top⟩
    simp only [N, ite_eq_left hg, hMc_eq]

variable [IsFiniteMeasure μ]

/-- **Richter–Aumann purification.** Every integrable almost-sure selection of the convexified
fibers can be replaced by an integrable selection of the original fibers with exactly the
same vector integral. The fibers need only be closed almost everywhere, and may be empty.
This differs from [paperlib2026c] by constructing decompositions through measurable Berge
and reusing the existing raw Aumann integral and intrinsic atomlessness. -/
@[main_result, cite paperlib2026c (relation := adapted)]
theorem exists_integrableSelection_integral_eq_of_convexHull (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    {b : Ω → ℝ} (hbi : Integrable b μ) (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω)
    {f : Ω → E} (hf : f ∈ integrableSelections μ (fun ω ↦ convexHull ℝ (M ω))) :
    ∃ g ∈ integrableSelections μ M, (∫ ω, g ω ∂μ) = ∫ ω, f ω ∂μ := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hne : ∀ᵐ ω ∂μ, (M ω).Nonempty :=
    hf.2.mono fun _ hω ↦ convexHull_nonempty_iff.mp ⟨_, hω⟩
  obtain ⟨N, hN, hNc, hNn, hNeq⟩ := exists_compact_nonempty_ae_eq hM hc hne hb
  let fm : Ω → E := hf.1.aestronglyMeasurable.mk f
  have hfm : Measurable fm := hf.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_eq : f =ᵐ[μ] fm := hf.1.aestronglyMeasurable.ae_eq_mk
  have hfm_mem : ∀ᵐ ω ∂μ, fm ω ∈ convexHull ℝ (N ω) := by
    filter_upwards [hf.2, hNeq, hfm_eq] with ω hω hNω hfω
    simpa only [hNω, ← hfω] using hω
  obtain ⟨w, z, hwm, hzm, hw01, hwsum, hzN, hwz⟩ :=
    exists_measurable_convexCombination hNc hNn hN hfm hfm_mem
  have hzM (i) : ∀ᵐ ω ∂μ, z i ω ∈ M ω :=
    hNeq.mono fun ω hω ↦ hω ▸ hzN i ω
  have hzi (i) : Integrable (z i) μ := hbi.mono' (hzm i).aestronglyMeasurable (by
    filter_upwards [hb, hzM i] with ω hbω hzω
    exact hbω _ hzω)
  obtain ⟨A, hA, hdisj, huniv, _, hAsum⟩ := exists_partition_setIntegral_eq hμ hzi
    (fun i ↦ (hwm i).aestronglyMeasurable)
    (fun i ↦ Eventually.of_forall fun ω ↦ (hw01 i ω).1)
    (Eventually.of_forall hwsum)
  let g : Ω → E := fun ω ↦ ∑ i, (A i).indicator (z i) ω
  have hgi : Integrable g μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hzi i).indicator (hA i)
  refine ⟨g, ⟨hgi, ?_⟩, ?_⟩
  · filter_upwards [eventually_all.mpr hzM] with ω hzω
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (huniv.symm ▸ mem_univ ω)
    have hsingle : g ω = z i₀ ω := by
      dsimp only [g]
      rw [Finset.sum_eq_single i₀]
      · exact indicator_of_mem hi₀ _
      · intro i _ hne
        exact indicator_of_notMem (disjoint_left.mp (hdisj hne.symm) hi₀) _
      · intro habs
        exact absurd (Finset.mem_univ i₀) habs
    rw [hsingle]
    exact hzω i₀
  · change (∫ ω, (∑ i, (A i).indicator (z i) ω) ∂μ) = _
    rw [hAsum]
    have hwzi (i) : Integrable (fun ω ↦ w i ω • z i ω) μ := by
      apply (hzi i).norm.mono' ((hwm i).aestronglyMeasurable.smul
        (hzm i).aestronglyMeasurable)
      exact Eventually.of_forall fun ω ↦ by
        change ‖w i ω • z i ω‖ ≤ ‖z i ω‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw01 i ω).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw01 i ω).2
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hwzi i]
    apply integral_congr_ae
    filter_upwards [hwz, hfm_eq] with ω hwzω hfω
    exact hwzω.trans hfω.symm

/-- **Raw Aumann convexification invariance.** On a finite atomless measure space, an
Effros correspondence with almost-sure closed fibers and an integrable norm envelope has
the same actual selection integrals as its pointwise convex hull. No closure, supplied
selection, nonempty-fiber assumption, or completed source measure is used. -/
@[main_result, folklore]
theorem aumannIntegral_convexHull_eq_of_isAtomless (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    {b : Ω → ℝ} (hbi : Integrable b μ) (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    aumannIntegral μ (fun ω ↦ convexHull ℝ (M ω)) = aumannIntegral μ M := by
  apply Subset.antisymm
  · rintro y ⟨f, hf, rfl⟩
    obtain ⟨g, hg, heq⟩ :=
      exists_integrableSelection_integral_eq_of_convexHull hμ hM hc hbi hb hf
    exact ⟨g, hg, heq⟩
  · exact aumannIntegral_mono (Eventually.of_forall fun ω ↦ subset_convexHull ℝ (M ω))

/-- **Nonconvex raw Aumann compactness.** Over a finite atomless source, an Effros-measurable
correspondence in any finite-dimensional real normed target has a compact set of actual
selection integrals if its fibers are almost surely closed and have an integrable norm
envelope. Neither nonempty fibers nor a supplied selection is assumed. -/
@[main_result, folklore]
theorem isCompact_aumannIntegral_of_isAtomless (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    {b : Ω → ℝ} (hbi : Integrable b μ) (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    IsCompact (aumannIntegral μ M) := by
  have hsub : ∀ᵐ ω ∂μ, M ω ⊆ closedBall 0 (b ω) :=
    hb.mono fun _ hω x hx ↦ mem_closedBall_zero_iff.mpr (hω x hx)
  have hcompact : ∀ᵐ ω ∂μ, IsCompact (M ω) := by
    filter_upwards [hc, hsub] with ω hcω hsω
    exact Metric.isCompact_of_isClosed_isBounded hcω (isBounded_closedBall.subset hsω)
  have hhull : ∀ᵐ ω ∂μ, convexHull ℝ (M ω) ⊆ closedBall 0 (b ω) :=
    hsub.mono fun _ hω ↦ convexHull_min hω (convex_closedBall _ _)
  rw [← aumannIntegral_convexHull_eq_of_isAtomless hμ hM hc hbi hb]
  exact isCompact_aumannIntegral_of_integrable_bound_finiteDimensional hbi
    (hcompact.mono fun _ hω ↦ hω.convexHull_real.isClosed)
    (Eventually.of_forall fun ω ↦ convex_convexHull ℝ (M ω))
    (hhull.mono fun _ hω x hx ↦ mem_closedBall_zero_iff.mp (hω hx))

/-- Closedness here is a property of the raw selection integrals, rather than of a closure
built into their definition. -/
theorem isClosed_aumannIntegral_of_isAtomless (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    {b : Ω → ℝ} (hbi : Integrable b μ) (hb : ∀ᵐ ω ∂μ, ∀ x ∈ M ω, ‖x‖ ≤ b ω) :
    IsClosed (aumannIntegral μ M) :=
  (isCompact_aumannIntegral_of_isAtomless hμ hM hc hbi hb).isClosed

/-- The intrinsic integrable-bound interface also gives raw convexification invariance. -/
theorem aumannIntegral_convexHull_eq_of_isIntegrablyBounded (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    (hb : IsIntegrablyBounded μ M) :
    aumannIntegral μ (fun ω ↦ convexHull ℝ (M ω)) = aumannIntegral μ M := by
  obtain ⟨b, hbi, hbound⟩ := (isIntegrablyBounded_iff_exists_integrable_bound hM).mp hb
  exact aumannIntegral_convexHull_eq_of_isAtomless hμ hM hc hbi hbound

/-- The intrinsic integrable-bound interface gives compactness of the raw integral. -/
theorem isCompact_aumannIntegral_of_isIntegrablyBounded (hμ : IsAtomless μ)
    (hM : IsEffrosMeasurable M) (hc : ∀ᵐ ω ∂μ, IsClosed (M ω))
    (hb : IsIntegrablyBounded μ M) : IsCompact (aumannIntegral μ M) := by
  obtain ⟨b, hbi, hbound⟩ := (isIntegrablyBounded_iff_exists_integrable_bound hM).mp hb
  exact isCompact_aumannIntegral_of_isAtomless hμ hM hc hbi hbound

end OptimizationDynamics.Correspondence
