/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

Adapted from PaperLib/MeasureTheory/Constructions/MeasurableSelection.lean,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026]).
Changes: existing correspondence namespace, local Effros predicate and ported KRN theorem;
no separate multifunction or measurable-selection predicates; Lean/mathlib v4.34.1 imports,
compatibility, and provenance annotations.
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Meta.Provenance

/-!
# Castaing representations of measurable closed-valued correspondences

Every nonempty closed-valued Effros-measurable correspondence into a Polish Borel space admits
a countable family of everywhere measurable selections whose values are dense in each fiber.
Conversely, such a representation implies Effros measurability. The construction is adapted
from [paperlib2026], using the local port of Kuratowski–Ryll-Nardzewski.
-/

@[expose] public section

open Set Filter Metric Topology

namespace OptimizationDynamics.Correspondence

open Metric Set TopologicalSpace

section CastaingAux

variable {X Y : Type*} [TopologicalSpace Y]

private noncomputable def castaingAuxMap (Φ : X → Set Y) (B : Set Y) (x : X) : Set Y := by
  classical
  exact if (Φ x ∩ B).Nonempty then closure (Φ x ∩ B) else Φ x

private lemma castaingAuxMap_of_nonempty {Φ : X → Set Y} {B : Set Y} {x : X}
    (h : (Φ x ∩ B).Nonempty) :
    castaingAuxMap Φ B x = closure (Φ x ∩ B) := by
  dsimp only [castaingAuxMap]
  split_ifs
  rfl

private lemma castaingAuxMap_of_not_nonempty {Φ : X → Set Y} {B : Set Y} {x : X}
    (h : ¬ (Φ x ∩ B).Nonempty) :
    castaingAuxMap Φ B x = Φ x := by
  dsimp only [castaingAuxMap]
  split_ifs
  rfl

private lemma castaingAuxMap_nonempty {Φ : X → Set Y} (h_ne : ∀ x, (Φ x).Nonempty)
    (B : Set Y) (x : X) : (castaingAuxMap Φ B x).Nonempty := by
  by_cases h : (Φ x ∩ B).Nonempty
  · rw [castaingAuxMap_of_nonempty h]
    exact h.closure
  · rw [castaingAuxMap_of_not_nonempty h]
    exact h_ne x

private lemma isClosed_castaingAuxMap {Φ : X → Set Y} (h_closed : ∀ x, IsClosed (Φ x))
    (B : Set Y) (x : X) : IsClosed (castaingAuxMap Φ B x) := by
  by_cases h : (Φ x ∩ B).Nonempty
  · rw [castaingAuxMap_of_nonempty h]
    exact isClosed_closure
  · rw [castaingAuxMap_of_not_nonempty h]
    exact h_closed x

private lemma castaingAuxMap_subset {Φ : X → Set Y} (h_closed : ∀ x, IsClosed (Φ x))
    (B : Set Y) (x : X) : castaingAuxMap Φ B x ⊆ Φ x := by
  by_cases h : (Φ x ∩ B).Nonempty
  · rw [castaingAuxMap_of_nonempty h]
    exact (h_closed x).closure_subset_iff.mpr inter_subset_left
  · rw [castaingAuxMap_of_not_nonempty h]

private lemma isEffrosMeasurable_castaingAuxMap [MeasurableSpace X] {Φ : X → Set Y}
    (h_meas : IsEffrosMeasurable Φ) {B : Set Y} (hB : IsOpen B) :
    IsEffrosMeasurable (castaingAuxMap Φ B) := by
  intro U hU
  have h_eq : {x | (castaingAuxMap Φ B x ∩ U).Nonempty} =
      ({x | (Φ x ∩ B).Nonempty} ∩ {x | (Φ x ∩ (B ∩ U)).Nonempty}) ∪
        (({x | (Φ x ∩ B).Nonempty})ᶜ ∩ {x | (Φ x ∩ U).Nonempty}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h : (Φ x ∩ B).Nonempty
    · rw [castaingAuxMap_of_nonempty h, closure_inter_open_nonempty_iff hU, inter_assoc]
      exact ⟨fun hBU ↦ Or.inl ⟨h, hBU⟩, fun h_or ↦ h_or.elim And.right fun hc ↦ absurd h hc.1⟩
    · rw [castaingAuxMap_of_not_nonempty h]
      exact ⟨fun hU' ↦ Or.inr ⟨h, hU'⟩, fun h_or ↦ h_or.elim (fun hc ↦ absurd hc.1 h) And.right⟩
  rw [h_eq]
  exact ((h_meas B hB).inter (h_meas (B ∩ U) (hB.inter hU))).union
    ((h_meas B hB).compl.inter (h_meas U hU))

end CastaingAux

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Let $X$ be a measurable space and let $Y$ be a Polish space equipped with its Borel
$\sigma$-field. Every Effros-measurable set-valued map $\Phi : X \to \mathcal{P}(Y)$ with nonempty
closed values admits a sequence of measurable selections $\sigma_k : X \to Y$ such that
$\Phi(x) = \overline{\{\sigma_k(x) \mid k \in \mathbb{N}\}}$ for every $x \in X$.
This differs from [paperlib2026] by using the existing correspondence namespace and the local
ported selection theorem, without introducing additional multifunction or selection predicates. -/
@[main_result, cite paperlib2026 (relation := adapted)]
theorem exists_castaing_seq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) :
    ∃ σ : ℕ → X → Y, (∀ k, Measurable (σ k)) ∧ (∀ k x, σ k x ∈ Φ x) ∧
      ∀ x, Φ x = closure (Set.range (fun k ↦ σ k x)) := by
  let := upgradeIsCompletelyMetrizable Y
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ isEmptyElim, fun _ ↦ measurable_of_empty _, fun _ x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x⟩
  · have : Nonempty Y := (h_ne x₀).nonempty
    obtain ⟨y, hy⟩ := exists_dense_seq Y
    let B : ℕ → Set Y := fun k ↦ ball (y k.unpair.1) ((1 / 2 : ℝ) ^ k.unpair.2)
    let σ : ℕ → X → Y := fun k ↦ measurableSelection (castaingAuxMap_nonempty h_ne (B k))
      (isClosed_castaingAuxMap h_closed (B k))
      (isEffrosMeasurable_castaingAuxMap h_meas isOpen_ball)
    refine ⟨σ, fun k ↦ measurable_measurableSelection _ _ _, fun k x ↦ ?_, fun x ↦ ?_⟩
    · exact castaingAuxMap_subset h_closed (B k) x (measurableSelection_mem _ _ _ x)
    · refine Subset.antisymm (fun z hz ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
        ((h_closed x).closure_subset_iff.mpr (range_subset_iff.mpr fun k ↦
          castaingAuxMap_subset h_closed (B k) x (measurableSelection_mem _ _ _ x)))
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
      have h_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hy z) ((1 / 2 : ℝ) ^ j) h_pos
      let k := Nat.pair m j
      have hBk : B k = ball (y m) ((1 / 2 : ℝ) ^ j) := by simp [B, k]
      have hne_k : (Φ x ∩ B k).Nonempty :=
        ⟨z, hz, by simpa [hBk, mem_ball, dist_comm] using hm⟩
      have hmem_k : σ k x ∈ closure (Φ x ∩ B k) := by
        have h := measurableSelection_mem (castaingAuxMap_nonempty h_ne (B k))
          (isClosed_castaingAuxMap h_closed (B k))
          (isEffrosMeasurable_castaingAuxMap h_meas isOpen_ball) x
        rwa [castaingAuxMap_of_nonempty hne_k] at h
      have h_ball : σ k x ∈ closedBall (y m) ((1 / 2 : ℝ) ^ j) := by
        rw [hBk] at hmem_k
        exact closure_ball_subset_closedBall (closure_mono inter_subset_right hmem_k)
      refine ⟨σ k x, mem_range_self k, ?_⟩
      have h_tri : dist z (σ k x) ≤ dist z (y m) + dist (y m) (σ k x) := dist_triangle _ _ _
      have h_ym : dist (y m) (σ k x) ≤ (1 / 2 : ℝ) ^ j := by
        simpa [mem_closedBall, dist_comm] using h_ball
      linarith

/-- Given an Effros-measurable set-valued map $\Phi : X \to \mathcal{P}(Y)$ into a Polish Borel
space $Y$ with nonempty closed values, `castaingSeq` extracts a Castaing representation
sequence $\sigma : \mathbb{N} \to X \to Y$ of measurable selections of $\Phi$. -/
noncomputable def castaingSeq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) : ℕ → X → Y :=
  (exists_castaing_seq h_ne h_closed h_meas).choose

/-- Definitional unfolding of `OptimizationDynamics.Correspondence.castaingSeq`. -/
lemma castaingSeq_def {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) :
    castaingSeq h_ne h_closed h_meas = (exists_castaing_seq h_ne h_closed h_meas).choose :=
  rfl

/-- Each map in `OptimizationDynamics.Correspondence.castaingSeq` is measurable. -/
lemma measurable_castaingSeq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) (k : ℕ) :
    Measurable (castaingSeq h_ne h_closed h_meas k) :=
  (exists_castaing_seq h_ne h_closed h_meas).choose_spec.1 k

/-- Every map in `castaingSeq` takes values in its fiber at every parameter. -/
lemma castaingSeq_mem {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) (k : ℕ) (x : X) :
    castaingSeq h_ne h_closed h_meas k x ∈ Φ x :=
  (exists_castaing_seq h_ne h_closed h_meas).choose_spec.2.1 k x

/-- Each map in `castaingSeq` is an everywhere measurable selection. -/
lemma isEverywhereMeasurableSelection_castaingSeq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) (k : ℕ) :
    Measurable (castaingSeq h_ne h_closed h_meas k) ∧
      ∀ x, castaingSeq h_ne h_closed h_meas k x ∈ Φ x :=
  ⟨measurable_castaingSeq h_ne h_closed h_meas k, castaingSeq_mem h_ne h_closed h_meas k⟩

/-- For every $x \in X$, the closure of the range of $k \mapsto \sigma_k(x)$ given by
`OptimizationDynamics.Correspondence.castaingSeq` equals $\Phi(x)$. -/
lemma closure_range_castaingSeq_eq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x))
    (h_meas : IsEffrosMeasurable Φ) (x : X) :
    closure (Set.range (fun k ↦ castaingSeq h_ne h_closed h_meas k x)) = Φ x :=
  ((exists_castaing_seq h_ne h_closed h_meas).choose_spec.2.2 x).symm

/-- **Castaing representation theorem**: let $X$ be a measurable space, let $Y$ be a Polish space
equipped with its Borel $\sigma$-field (including any complete separable metric space), and let
$\Phi : X \to \mathcal{P}(Y)$ be a set-valued map with nonempty closed values. Then $\Phi$ is Effros
measurable if and only if there exists a sequence of measurable selections $\sigma_k : X \to Y$ of
$\Phi$ with $\Phi(x) = \overline{\{\sigma_k(x) \mid k \in \mathbb{N}\}}$ for all $x \in X$.
This differs from [paperlib2026] by using the existing correspondence namespace and the local
Effros predicate and selection theorem. The full Polish-space scope is retained. -/
@[main_result, cite paperlib2026 (relation := adapted)]
theorem isEffrosMeasurable_iff_exists_castaing_seq {Φ : X → Set Y}
    (h_ne : ∀ x, (Φ x).Nonempty) (h_closed : ∀ x, IsClosed (Φ x)) :
    IsEffrosMeasurable Φ ↔
      ∃ σ : ℕ → X → Y, (∀ k, Measurable (σ k)) ∧ (∀ k x, σ k x ∈ Φ x) ∧
        ∀ x, Φ x = closure (Set.range (fun k ↦ σ k x)) := by
  refine ⟨exists_castaing_seq h_ne h_closed, ?_⟩
  rintro ⟨σ, hσ_meas, _, hσ_dense⟩ U hU
  have h_eq : {x | (Φ x ∩ U).Nonempty} = ⋃ k : ℕ, (σ k) ⁻¹' U := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [hσ_dense x, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, hkU⟩ ↦ ⟨k, hkU⟩, fun ⟨k, hkU⟩ ↦ ⟨σ k x, ⟨k, rfl⟩, hkU⟩⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun k ↦ hσ_meas k hU.measurableSet

end OptimizationDynamics.Correspondence
