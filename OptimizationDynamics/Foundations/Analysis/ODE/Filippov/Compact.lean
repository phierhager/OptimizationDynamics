/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Nonempty compact Filippov values from original local bounds

A positive-open measure and an a.e. local bound give a nonempty essential
convexification. The proof uses the native compact directed-intersection theorem;
no preexisting essential range, selector, or correspondence regularity is assumed.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Nonempty Filippov values from an original a.e. local field bound.** The field
need not be continuous or measurable, and the source space need not be finite dimensional.
Native positivity of open sets prevents deletion of an entire neighborhood by null sets. -/
@[main_result, folklore]
theorem nonempty_filippovSet_of_ae_local_bound [FiniteDimensional ℝ E]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {x : X} {r : ℝ} (hr : 0 < r) {M : NNReal}
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M) : (filippovSet μ f x).Nonempty := by
  classical
  let N₀ := {y : X | ¬ (y ∈ ball x r → ‖f y‖ ≤ M)}
  have hN₀ : μ N₀ = 0 := hbound
  let I := {δ : ℝ // 0 < δ ∧ δ ≤ r} × {N : Set X // μ N = 0}
  let A : I → Set E := fun i ↦ closedBall 0 (M : ℝ) ∩
    closure (convexHull ℝ (f '' (ball x (i.1 : ℝ) \ (i.2 : Set X))))
  have : Nonempty I := ⟨⟨⟨r, hr, le_rfl⟩, ⟨∅, measure_empty⟩⟩⟩
  have hclosed (i : I) : IsClosed (A i) := isClosed_closedBall.inter isClosed_closure
  have hcompact (i : I) : IsCompact (A i) :=
    (isCompact_closedBall (0 : E) (M : ℝ)).of_isClosed_subset (hclosed i) inter_subset_left
  have hnonempty (i : I) : (A i).Nonempty := by
    have hN : μ ((i.2 : Set X) ∪ N₀) = 0 := measure_union_null i.2.2 hN₀
    have hne : (ball x (i.1 : ℝ) \ ((i.2 : Set X) ∪ N₀)).Nonempty :=
      nonempty_iff_ne_empty.mpr fun hemp ↦
        isOpen_ball.measure_ne_zero μ ⟨x, mem_ball_self i.1.2.1⟩
          (measure_mono_null (sdiff_eq_empty.mp hemp) hN)
    obtain ⟨y, hy, hyN⟩ := hne
    have hyN₀ : y ∉ N₀ := fun hh ↦ hyN (Or.inr hh)
    have hybound : ‖f y‖ ≤ M :=
      (not_not.mp hyN₀) (ball_subset_ball i.1.2.2 hy)
    refine ⟨f y, ?_, subset_closure (subset_convexHull ℝ _ ?_)⟩
    · simpa only [mem_closedBall, dist_zero_right] using hybound
    · exact ⟨y, ⟨hy, fun hh ↦ hyN (Or.inl hh)⟩, rfl⟩
  have hmono {i j : I} (hδ : (j.1 : ℝ) ≤ i.1) (hN : (i.2 : Set X) ⊆ j.2) :
      A j ⊆ A i := by
    rintro v ⟨hv, hw⟩
    refine ⟨hv, closure_mono (convexHull_mono (image_mono ?_)) hw⟩
    rintro y ⟨hy, hyN⟩
    exact ⟨ball_subset_ball hδ hy, fun hmem ↦ hyN (hN hmem)⟩
  have hdirected : Directed (· ⊇ ·) A := by
    intro i j
    let k : I := ⟨⟨min (i.1 : ℝ) j.1,
      lt_min i.1.2.1 j.1.2.1, (min_le_left _ _).trans i.1.2.2⟩,
      ⟨(i.2 : Set X) ∪ j.2, measure_union_null i.2.2 j.2.2⟩⟩
    exact ⟨k, hmono (min_le_left _ _) subset_union_left,
      hmono (min_le_right _ _) subset_union_right⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdirected hnonempty hcompact hclosed
  refine ⟨v, mem_filippovSet_iff.mpr ?_⟩
  intro δ hδ N hN
  let i : I := ⟨⟨min δ r, lt_min hδ hr, min_le_right _ _⟩, ⟨N, hN⟩⟩
  have hvi := (mem_iInter.mp hv i).2
  apply closure_mono (convexHull_mono (image_mono ?_)) hvi
  exact sdiff_subset_sdiff_left (ball_subset_ball (min_le_left δ r))

/-- A local a.e. bound also bounds the entire essential convexification at the base point. -/
theorem filippovSet_subset_closedBall_of_ae_local_bound {μ : Measure X}
    {f : X → E} {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M) :
    filippovSet μ f x ⊆ closedBall 0 M := by
  let N := {y : X | ¬ (y ∈ ball x r → ‖f y‖ ≤ M)}
  have hN : μ N = 0 := hbound
  apply filippovSet_subset_of_isClosed_convex isClosed_closedBall (convex_closedBall 0 M) hr hN
  intro y hy
  have hybound := (not_not.mp hy.2) hy.1
  simpa only [mem_closedBall, dist_zero_right] using hybound

/-- Local a.e. boundedness gives compact Filippov values in finite-dimensional targets. -/
theorem isCompact_filippovSet_of_ae_local_bound [FiniteDimensional ℝ E] {μ : Measure X}
    {f : X → E} {x : X} {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hbound : ∀ᵐ y ∂μ, y ∈ ball x r → ‖f y‖ ≤ M) : IsCompact (filippovSet μ f x) :=
  (isCompact_closedBall (0 : E) M).of_isClosed_subset (isClosed_filippovSet μ f x)
    (filippovSet_subset_closedBall_of_ae_local_bound hr hbound)

end ODE
