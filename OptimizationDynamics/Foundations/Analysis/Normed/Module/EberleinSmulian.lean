/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Foundations.Topology.Sequences
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Weak sequential compactness: Šmulian's theorem and reflexive spaces

The weak topology of an infinite-dimensional normed space is not first countable, so weak
compactness does not trivially imply weak *sequential* compactness. That it does is the easier
half of the Eberlein–Šmulian theorem (due to Šmulian): a weakly compact set `S` is weakly
sequentially compact. The proof restricts to the weakly compact set `S ∩ closure (conv (range x))`
for a given sequence `x`; it is norm-separable, and countably many norm-one functionals separate
its points, so the weak topology on it is metrizable.

Combined with the weak compactness of bounded closed convex sets of a reflexive space, this
gives the form used in convergence proofs: in a reflexive space (e.g. a Hilbert space), every
bounded sequence has a weakly convergent subsequence.

## Main results

* `TopologicalSpace.IsSeparable.exists_seq_strongDual_separating`: countably many functionals of
  norm at most one separate the points of a separable set.
* `WeakSpace.metrizableSpace_of_isCompact`: a weakly compact, norm-separable set is weakly
  metrizable.
* `WeakSpace.isSeqCompact_of_isCompact` (*Šmulian's theorem*): weakly compact sets are weakly
  sequentially compact.
* `NormedSpace.IsReflexive.isSeqCompact_toWeakSpace_image`: in a reflexive space, bounded closed
  convex sets are weakly sequentially compact.
* `NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence`: bounded sequences in
  reflexive spaces have weakly convergent subsequences.
* `NormedSpace.IsReflexive.tendsto_toWeakSpace_of_unique`: a bounded sequence in a reflexive space
  whose weakly convergent subsequences all have the limit `a` converges weakly to `a`.
* `Submodule.exists_finset_norming`: a finite-dimensional space of functionals is normed, up to
  the factor `2`, by finitely many vectors of the unit ball (the first step of Whitley's proof
  of the converse, Eberlein's theorem, which is not formalized here).

## References

* [whitley1967] (Eberlein–Šmulian theorem; paywalled, not checked against the text)
* [brezis2011] (weak compactness in reflexive spaces; paywalled, not checked against the text)
-/

public section

open Bornology Filter Function Set Topology TopologicalSpace

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Countably many continuous linear functionals of norm at most one separate the points of a
separable subset of a normed space. -/
theorem TopologicalSpace.IsSeparable.exists_seq_strongDual_separating {K : Set E}
    (hK : IsSeparable K) :
    ∃ g : ℕ → StrongDual 𝕜 E, (∀ n, ‖g n‖ ≤ 1) ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ n, g n x ≠ g n y := by
  obtain ⟨C, hCc, hKC⟩ := hK
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · refine ⟨0, by simp, fun x hx ↦ ?_⟩
    simpa using hKC hx
  obtain ⟨c, rfl⟩ := hCc.exists_eq_range hCne
  choose g hg hgd using fun n : ℕ ↦ exists_dual_vector'' 𝕜 (c n.unpair.1 - c n.unpair.2)
  refine ⟨g, hg, fun x hx y hy hxy ↦ ?_⟩
  have hδ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hKC hx) (‖x - y‖ / 8) (by positivity)
  obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hKC hy) (‖x - y‖ / 8) (by positivity)
  rw [dist_eq_norm] at hi hj
  refine ⟨Nat.pair i j, fun heq ↦ ?_⟩
  have hd := hgd (Nat.pair i j)
  rw [Nat.unpair_pair] at hd
  set n := Nat.pair i j
  set d := c i - c j
  have hde : ‖d - (x - y)‖ < ‖x - y‖ / 4 := by
    have : d - (x - y) = -(x - c i) + (y - c j) := by simp only [d]; abel
    rw [this]
    exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
  have hlow : ‖x - y‖ ≤ ‖d‖ + ‖d - (x - y)‖ :=
    calc ‖x - y‖ = ‖d - (d - (x - y))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖d‖ + ‖d - (x - y)‖ := norm_sub_le _ _
  have hgxy : g n (x - y) = 0 := by rw [map_sub, heq, sub_self]
  have hup : ‖d‖ ≤ ‖d - (x - y)‖ := by
    calc ‖d‖ = ‖g n d‖ := by rw [hd, RCLike.norm_ofReal, abs_norm]
      _ = ‖g n (d - (x - y))‖ := by rw [map_sub (g n) d (x - y), hgxy, sub_zero]
      _ ≤ ‖g n‖ * ‖d - (x - y)‖ := (g n).le_opNorm _
      _ ≤ 1 * ‖d - (x - y)‖ := by gcongr; exact hg n
      _ = ‖d - (x - y)‖ := one_mul _
  linarith

/-- A weakly compact subset of a normed space that is separable in the norm topology is
metrizable in the weak topology. -/
theorem WeakSpace.metrizableSpace_of_isCompact {S : Set (WeakSpace 𝕜 E)} (hS : IsCompact S)
    (hsep : IsSeparable (toWeakSpace 𝕜 E ⁻¹' S)) : MetrizableSpace S := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨g, -, hg⟩ := hsep.exists_seq_strongDual_separating (𝕜 := 𝕜)
  refine Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun n (z : S) ↦ g n ((toWeakSpace 𝕜 E).symm z))
    (fun n ↦ (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip (g n)).comp
      continuous_subtype_val) fun z w hzw ↦ ?_
  have hne : (toWeakSpace 𝕜 E).symm z ≠ (toWeakSpace 𝕜 E).symm w := fun h ↦
    hzw (Subtype.ext ((toWeakSpace 𝕜 E).symm.injective h))
  exact hg _ (by simp) _ (by simp) hne

/-- **Finite norming families.** For a finite-dimensional space `V` of continuous linear
functionals on `F`, finitely many vectors of the closed unit ball of `F` norm `V` up to the
factor `2`. Applied to `F = E'` and `V` a subspace of the bidual, this is the first step of
Whitley's proof of Eberlein's theorem ([whitley1967]; source not checked against this statement,
the description of the proof follows the predecessor project). -/
theorem Submodule.exists_finset_norming {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (V : Submodule 𝕜 (StrongDual 𝕜 F)) [FiniteDimensional 𝕜 V] :
    ∃ S : Finset F, (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ y ∈ V, ∃ f ∈ S, ‖y‖ ≤ 2 * ‖y f‖ := by
  have hpick : ∀ u : Metric.sphere (0 : V) 1, ∃ f : F, ‖f‖ ≤ 1 ∧
      1 / 2 < ‖((u : V) : StrongDual 𝕜 F) f‖ := by
    intro u
    by_contra! hnone
    have hop : ‖((u : V) : StrongDual 𝕜 F)‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun f hf ↦ hnone f hf.le
    have hu : ‖((u : V) : StrongDual 𝕜 F)‖ = 1 := by
      have h : dist (u : V) 0 = 1 := u.2
      rwa [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at h
    linarith
  choose pick hpick_norm hpick_val using hpick
  let U : Metric.sphere (0 : V) 1 → Set V := fun u ↦ {v | 1 / 2 < ‖(v : StrongDual 𝕜 F) (pick u)‖}
  have hU : ∀ u, IsOpen (U u) := fun u ↦
    isOpen_lt continuous_const
      ((ContinuousLinearMap.apply 𝕜 𝕜 (pick u)).continuous.comp continuous_subtype_val).norm
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U hU
    fun v hv ↦ mem_iUnion.mpr ⟨⟨v, hv⟩, hpick_val ⟨v, hv⟩⟩
  classical
  refine ⟨insert 0 (t.image pick), ?_, fun y hy ↦ ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · simp
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hf
      exact hpick_norm u
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let v : V := ((‖y‖⁻¹ : ℝ) : 𝕜) • ⟨y, hy⟩
  have hv : v ∈ Metric.sphere (0 : V) 1 := by
    change dist v (0 : V) = 1
    rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right, Submodule.coe_smul, norm_smul,
      RCLike.norm_ofReal, abs_inv, abs_norm, Submodule.coe_mk, inv_mul_cancel₀ hypos.ne']
  obtain ⟨u, hut, hvu⟩ := mem_iUnion₂.mp (ht hv)
  refine ⟨pick u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hut), ?_⟩
  have : 1 / 2 < ‖y‖⁻¹ * ‖y (pick u)‖ := by
    simpa [U, v, norm_smul, abs_inv] using hvu
  rw [inv_mul_eq_div, lt_div_iff₀ hypos] at this
  linarith

end RCLike

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed convex hull of a separable set is separable. -/
theorem TopologicalSpace.IsSeparable.closure_convexHull {s : Set E} (hs : IsSeparable s) :
    IsSeparable (closure (convexHull ℝ s)) :=
  hs.span.closure.mono (closure_mono (convexHull_min Submodule.subset_span (Submodule.convex _)))

/-- **Šmulian's theorem**: in a real normed space, weakly compact sets are weakly sequentially
compact. This is the easier half of the Eberlein–Šmulian theorem ([whitley1967]), which asserts
the equivalence of weak compactness and weak sequential compactness for subsets of a Banach
space; it differs from the source's statement by covering only this implication, and by not
assuming completeness. The source is paywalled and the statement has not been checked against
its text. -/
@[main_result, cite whitley1967 (relation := adapted)]
theorem WeakSpace.isSeqCompact_of_isCompact {S : Set (WeakSpace ℝ E)} (hS : IsCompact S) :
    IsSeqCompact S := by
  intro u hu
  set x : ℕ → E := fun n ↦ (toWeakSpace ℝ E).symm (u n) with hx
  set C : Set E := closure (convexHull ℝ (range x))
  set T : Set (WeakSpace ℝ E) := S ∩ toWeakSpace ℝ E '' C
  have hT : IsCompact T := hS.inter_right
    ((convex_convexHull ℝ (range x)).closure.isClosed_toWeakSpace_image isClosed_closure)
  have hsep : IsSeparable (toWeakSpace ℝ E ⁻¹' T) :=
    (countable_range x).isSeparable.closure_convexHull.mono fun y hy ↦ by
      obtain ⟨z, hz, hzy⟩ := hy.2
      rwa [← (toWeakSpace ℝ E).injective hzy]
  have := WeakSpace.metrizableSpace_of_isCompact hT hsep
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have huT : ∀ n, u n ∈ T := fun n ↦
    ⟨hu n, x n, subset_closure (subset_convexHull ℝ _ (mem_range_self n)), by simp [hx]⟩
  obtain ⟨z, -, φ, hφ, hlim⟩ :=
    isCompact_univ.isSeqCompact (x := fun n ↦ (⟨u n, huT n⟩ : T)) fun _ ↦ mem_univ _
  exact ⟨z, z.2.1, φ, hφ, (continuous_subtype_val.tendsto z).comp hlim⟩

namespace NormedSpace.IsReflexive

variable [IsReflexive ℝ E] {s : Set E}

/-- **Weak sequential compactness in reflexive spaces.** In a reflexive normed space, bounded
closed convex sets are weakly sequentially compact. This combines weak compactness
(`NormedSpace.IsReflexive.isCompact_toWeakSpace_image`, from the Banach–Alaoglu theorem) with
Šmulian's theorem. It is the closed convex form of the weak sequential compactness of bounded
sequences in reflexive Banach spaces ([brezis2011]); it differs from the source by stating
sequential compactness of bounded closed convex sets rather than of bounded sequences, and by
not assuming completeness (which reflexivity implies, `NormedSpace.IsReflexive.completeSpace`).
The source is paywalled and the statement has not been checked against its text, so no locator
is recorded. -/
@[main_result, cite brezis2011 (relation := adapted)]
theorem isSeqCompact_toWeakSpace_image (hb : IsBounded s) (hc : IsClosed s) (hs : Convex ℝ s) :
    IsSeqCompact (toWeakSpace ℝ E '' s) :=
  WeakSpace.isSeqCompact_of_isCompact (isCompact_toWeakSpace_image hb hc hs)

/-- **Bounded sequences in reflexive spaces have weakly convergent subsequences** ([brezis2011],
for reflexive Banach spaces; reflexivity implies completeness by
`NormedSpace.IsReflexive.completeSpace`, so the statements agree). The source is paywalled and
the statement has not been checked against its text, so no locator is recorded. -/
@[main_result, cite brezis2011]
theorem boundedSequence_weakly_convergent_subsequence {x : ℕ → E} (hx : IsBounded (range x)) :
    ∃ a : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E a)) := by
  obtain ⟨R, hR⟩ := hx.subset_closedBall 0
  obtain ⟨b, -, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_image Metric.isBounded_closedBall
    Metric.isClosed_closedBall (convex_closedBall (0 : E) R)
    (x := fun n ↦ toWeakSpace ℝ E (x n)) fun n ↦ mem_image_of_mem _ (hR (mem_range_self n))
  exact ⟨(toWeakSpace ℝ E).symm b, φ, hφ, by simpa [comp_def] using hlim⟩

/-- A bounded sequence in a reflexive space all of whose weakly convergent subsequences have the
weak limit `a` converges weakly to `a`. -/
theorem tendsto_toWeakSpace_of_unique {x : ℕ → E} {a : E} (hx : IsBounded (range x))
    (huniq : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : E,
      Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E b)) → b = a) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a)) := by
  refine tendsto_nhds_of_subseq_of_unique (fun φ hφ ↦ ?_) fun φ hφ b hb ↦ ?_
  · obtain ⟨b, ψ, hψ, hb⟩ := boundedSequence_weakly_convergent_subsequence
      (hx.subset (range_comp_subset_range φ x))
    exact ⟨ψ, hψ, toWeakSpace ℝ E b, hb⟩
  · have := huniq φ hφ ((toWeakSpace ℝ E).symm b) (by simpa [comp_def] using hb)
    rw [← this, LinearEquiv.apply_symm_apply]

end NormedSpace.IsReflexive

end Real

namespace OptimizationDynamics

alias _root_.WeakSpace.smulian_isSeqCompact_of_isCompact :=
  _root_.WeakSpace.isSeqCompact_of_isCompact

@[deprecated (since := "2026-12-13")]
alias _root_.NormedSpace.IsReflexive.exists_subseq_tendsto_toWeakSpace :=
  NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence

@[deprecated (since := "2026-12-13")]
alias _root_.NormedSpace.IsReflexive.boundedSequence_weaklyConvergentSubsequence :=
  NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence

end OptimizationDynamics
