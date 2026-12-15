/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The fixed-cardinality Caratheodory argument is adapted from
PaperLib/MeasureTheory/Integral/AumannLyapunov.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026c]).
The upstream project is distributed under Apache 2.0.
Changes: public algebraic decomposition theorem; compact-hull image characterization using
mathlib's existing abstract standard simplex; Lean/mathlib v4.34.1 imports and provenance.
-/

module

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Compact convex hulls in finite dimensions

Caratheodory decompositions are padded to exactly `finrank + 1` choices. The convex hull is
the continuous weighted-sum image of the existing abstract standard simplex and a finite
power of the original set. In particular the hull of a compact set is compact, including
the empty set and zero-dimensional targets.
-/

@[expose] public section

open Set

/-- **Fixed-cardinality Caratheodory decomposition.** Every point in the convex hull has a
convex representation with exactly `finrank + 1` terms, allowing zero coefficients.
This differs from [paperlib2026c] by exposing the algebraic helper independently of measures. -/
@[main_result, cite paperlib2026c (relation := adapted)]
theorem exists_convexCombination_finrank_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ s) ∧
        ∑ i, w i • z i = x := by
  classical
  let m := Module.finrank ℝ E + 1
  obtain ⟨ι, _, z₀, w₀, hzs, hz_ind, hw₀_pos, hw₀_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw₀_sum
  have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hz_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hw₀_le : ∀ i, w₀ i ≤ 1 := fun i ↦
    hw₀_sum ▸ Finset.single_le_sum (fun j _ ↦ (hw₀_pos j).le) (Finset.mem_univ i)
  refine ⟨Function.extend emb w₀ 0, Function.extend emb z₀ fun _ ↦ z₀ i₀,
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact ⟨(hw₀_pos i).le, hw₀_le i⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [← hw₀_sum]
    exact (Fintype.sum_of_injective emb emb.injective w₀ (Function.extend emb w₀ 0)
      (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply w₀ 0 i).symm).symm
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact hzs (mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact hzs (mem_range_self i₀)
  · exact (Fintype.sum_of_injective emb emb.injective (fun i ↦ w₀ i • z₀ i)
      (fun j ↦ Function.extend emb w₀ 0 j • Function.extend emb z₀ (fun _ ↦ z₀ i₀) j)
      (fun j hj ↦ by
        simp only [Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
      fun i ↦ by simp only [emb.injective.extend_apply]).symm

/-- A finite-dimensional convex hull is the weighted-sum image of the standard simplex and
a fixed finite power of its generating set. -/
theorem convexHull_eq_image_stdSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) :
    convexHull ℝ s =
      (fun p : Convexity.StdSimplex ℝ (Fin (Module.finrank ℝ E + 1)) ×
        (Fin (Module.finrank ℝ E + 1) → E) ↦ ∑ i, p.1.weights i • p.2 i) ''
        (univ ×ˢ pi univ (fun _ ↦ s)) := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w, z, hw, hsum, hz, heq⟩ := exists_convexCombination_finrank_succ hx
    have hw_range : w ∈ range (fun t : Convexity.StdSimplex ℝ
        (Fin (Module.finrank ℝ E + 1)) ↦ ⇑t.weights) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨mem_iInter.mpr fun i ↦ (hw i).1, hsum⟩
    obtain ⟨t, rfl⟩ := hw_range
    exact ⟨(t, z), ⟨mem_univ _, mem_pi.mpr fun i _ ↦ hz i⟩, heq⟩
  · rintro _ ⟨⟨t, z⟩, ⟨_, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ t.weights_nonneg i)
      t.total_of_fintype (fun i _ ↦ subset_convexHull ℝ s (mem_pi.mp hz i (mem_univ i)))

/-- **Compact convex hull theorem.** The convex hull of a compact set in any
finite-dimensional real normed space is compact. No nonemptiness is required. -/
@[main_result, folklore]
theorem Set.IsCompact.convexHull_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [convexHull_eq_image_stdSimplex]
  exact (isCompact_univ.prod (isCompact_univ_pi fun _ ↦ hs)).image (by fun_prop)
