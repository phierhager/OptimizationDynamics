/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/FilippovSolution.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ag]).
Changes: native correspondence and curve APIs; closed-graph regularity for arbitrary fields;
continuity evaluation without a separate sliding-geometry or integral-AC interface.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.OpenPos
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-! # Essential convexification of discontinuous vector fields

The Filippov set removes every null exceptional set before taking closed convex hulls
of arbitrarily small neighborhoods. Basic calculus does not require measurability of
the field or finite dimension. Native measure and topology predicates are used throughout.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The measure-theoretic essential convexification of a vector field. This differs from
[paperlib2026ag] by isolating the native set construction from the source's separate
integral-representation solution predicates and sliding-mode interfaces. -/
@[expose, cite paperlib2026ag "EssentialConvexification" (relation := adapted)]
def filippovSet (μ : Measure X) (f : X → E) (x : X) : Set E :=
  ⋂ δ > (0 : ℝ), ⋂ (N : Set X) (_ : μ N = 0),
    closure (convexHull ℝ (f '' (ball x δ \ N)))

/-- Membership tests every positive radius and every null exceptional set. -/
@[simp]
theorem mem_filippovSet_iff {μ : Measure X} {f : X → E} {x : X} {v : E} :
    v ∈ filippovSet μ f x ↔ ∀ δ > (0 : ℝ), ∀ N : Set X, μ N = 0 →
      v ∈ closure (convexHull ℝ (f '' (ball x δ \ N))) := by
  simp [filippovSet]

/-- Essential convexification has closed values. -/
theorem isClosed_filippovSet (μ : Measure X) (f : X → E) (x : X) :
    IsClosed (filippovSet μ f x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Essential convexification has convex values. -/
theorem convex_filippovSet (μ : Measure X) (f : X → E) (x : X) :
    Convex ℝ (filippovSet μ f x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_iInter fun _ ↦ convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure

/-- A closed convex bound on one punctured neighborhood bounds the entire Filippov set. -/
theorem filippovSet_subset_of_isClosed_convex {μ : Measure X} {f : X → E} {x : X} {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {δ : ℝ} (hδ : 0 < δ) {N : Set X}
    (hN : μ N = 0) (hsub : ∀ y ∈ ball x δ \ N, f y ∈ C) : filippovSet μ f x ⊆ C :=
  fun _ hv ↦ hclosed.closure_subset_iff.mpr
    (hconv.convexHull_subset_iff.mpr (image_subset_iff.mpr hsub))
      (mem_filippovSet_iff.mp hv δ hδ N hN)

private lemma filippovSet_subset_of_ae_eq {μ : Measure X} {f g : X → E}
    (h : f =ᵐ[μ] g) (x : X) : filippovSet μ f x ⊆ filippovSet μ g x := by
  intro v hv
  rw [mem_filippovSet_iff] at hv ⊢
  intro δ hδ N hN
  refine closure_mono (convexHull_mono ?_) (hv δ hδ _ (measure_union_null hN h))
  rintro _ ⟨y, ⟨hy, hyN⟩, rfl⟩
  have heq : f y = g y := not_not.mp fun hne ↦ hyN (Or.inr hne)
  exact heq ▸ ⟨y, ⟨hy, fun hmem ↦ hyN (Or.inl hmem)⟩, rfl⟩

/-- **Null modifications leave the essential convexification unchanged everywhere.**
This differs from [paperlib2026ag] by providing a standalone native-set equality that
can transport the constructed inclusion solutions without a separate AC predicate. -/
@[main_result, cite paperlib2026ag "filippovSet_congr_ae" (relation := adapted)]
theorem filippovSet_congr_ae {μ : Measure X} {f g : X → E} (h : f =ᵐ[μ] g) (x : X) :
    filippovSet μ f x = filippovSet μ g x :=
  Subset.antisymm (filippovSet_subset_of_ae_eq h x) (filippovSet_subset_of_ae_eq h.symm x)

private lemma filippovSet_subset_of_eventuallyEq {μ : Measure X} {f g : X → E} {x : X}
    (h : f =ᶠ[𝓝 x] g) : filippovSet μ f x ⊆ filippovSet μ g x := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp h
  intro v hv
  rw [mem_filippovSet_iff] at hv ⊢
  intro δ hδ N hN
  refine closure_mono (convexHull_mono ?_) (hv (min δ δ₀) (lt_min hδ hδ₀) N hN)
  rintro _ ⟨y, ⟨hy, hyN⟩, rfl⟩
  have hyδ : y ∈ ball x δ := mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_left _ _))
  have hyδ₀ : y ∈ ball x δ₀ := mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_right _ _))
  exact (hball hyδ₀ : f y = g y) ▸ ⟨y, ⟨hyδ, hyN⟩, rfl⟩

/-- Fields agreeing near a point have equal essential convexifications at that point. -/
theorem filippovSet_congr_nhds {μ : Measure X} {f g : X → E} {x : X}
    (h : f =ᶠ[𝓝 x] g) : filippovSet μ f x = filippovSet μ g x :=
  Subset.antisymm (filippovSet_subset_of_eventuallyEq h)
    (filippovSet_subset_of_eventuallyEq h.symm)

/-- Limits of a field along an open set meeting every neighborhood survive null deletion. -/
theorem mem_filippovSet_of_isOpen_closure_tendsto {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {S : Set X} {x : X} {v : E} (hS : IsOpen S) (hx : x ∈ closure S)
    (htend : Tendsto f (𝓝[S] x) (𝓝 v)) : v ∈ filippovSet μ f x := by
  rw [mem_filippovSet_iff]
  intro δ hδ N hN
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (htend (ball_mem_nhds v hε))
  let V : Set X := ball x (min δ η) ∩ S
  have hV : V.Nonempty := mem_closure_iff.mp hx _ isOpen_ball
    (mem_ball_self (lt_min hδ hη))
  have hVN : (V \ N).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    (isOpen_ball.inter hS).measure_ne_zero μ hV
      (measure_mono_null (sdiff_eq_empty.mp hemp) hN)
  obtain ⟨y, ⟨hy, hyS⟩, hyN⟩ := hVN
  exact ⟨f y, subset_convexHull ℝ _ ⟨y,
    ⟨mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_left _ _)), hyN⟩, rfl⟩,
    dist_comm v (f y) ▸ hsub
      ⟨mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_right _ _)), hyS⟩⟩

/-- A continuity value survives every null deletion when open sets have positive measure. -/
theorem mem_filippovSet_of_continuousAt {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {x : X} (hf : ContinuousAt f x) : f x ∈ filippovSet μ f x :=
  mem_filippovSet_of_isOpen_closure_tendsto isOpen_univ (by simp)
    (hf.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Essential convexification recovers a continuous field at each continuity point.**
This differs from [paperlib2026ag] by using arbitrary closed-ball upper bounds directly,
without requiring the separate two-branch sliding-geometry localization theorem. -/
@[main_result, cite paperlib2026ag "filippovSet_of_continuousAt" (relation := adapted)]
theorem filippovSet_of_continuousAt {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {x : X} (hf : ContinuousAt f x) : filippovSet μ f x = {f x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filippovSet_of_continuousAt hf))
  intro v hv
  apply mem_singleton_iff.mpr
  apply dist_eq_zero.mp
  apply le_antisymm ?_ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hvball := filippovSet_subset_of_isClosed_convex isClosed_closedBall
    (convex_closedBall (f x) ε) hδ (measure_empty (μ := μ)) (fun y hy ↦
      mem_closedBall.mpr (hball (mem_ball.mp hy.1)).le) hv
  simpa only [zero_add, mem_closedBall] using hvball

/-- **The graph of essential convexification is closed for every field.** The neighborhood
radius can be reduced uniformly around the base point; no field continuity or boundedness
is needed for this closed-graph conclusion. -/
@[main_result, folklore]
theorem isClosed_graph_filippovSet (μ : Measure X) (f : X → E) :
    IsClosed {p : X × E | p.2 ∈ filippovSet μ f p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hp' : ¬ ∀ δ > (0 : ℝ), ∀ N : Set X, μ N = 0 →
      p.2 ∈ closure (convexHull ℝ (f '' (ball p.1 δ \ N))) := by
    simpa only [mem_compl_iff, mem_ofPred_eq, mem_filippovSet_iff] using hp
  push Not at hp'
  obtain ⟨δ, hδ, N, hN, hpN⟩ := hp'
  let A := closure (convexHull ℝ (f '' (ball p.1 δ \ N)))
  have hU : IsOpen (ball p.1 (δ / 2) ×ˢ Aᶜ) := isOpen_ball.prod isClosed_closure.isOpen_compl
  apply mem_of_superset (hU.mem_nhds ⟨mem_ball_self (half_pos hδ), hpN⟩)
  rintro ⟨y, v⟩ ⟨hy, hv⟩ hmem
  have hsub : ball y (δ / 2) \ N ⊆ ball p.1 δ \ N := by
    rintro z ⟨hz, hzN⟩
    refine ⟨mem_ball.mpr ?_, hzN⟩
    calc dist z p.1 ≤ dist z y + dist y p.1 := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)
      _ = δ := add_halves δ
  exact hv (closure_mono (convexHull_mono (image_mono hsub))
    (mem_filippovSet_iff.mp hmem (δ / 2) (half_pos hδ) N hN))

end ODE
