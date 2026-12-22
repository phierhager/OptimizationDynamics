/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

Adapted from PaperLib/MeasureTheory/Constructions/CaratheodorySelection.lean,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026b]).
Changes: existing value and optimizer definitions; explicit section measurability and fiber
continuity instead of another Caratheodory predicate; compact-restriction value comparisons
in place of a separate root-selection library; Lean/mathlib v4.34.1 imports and provenance.
-/

module

public import OptimizationDynamics.Foundations.Topology.Order.Berge
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable maxima and minima of Caratheodory objectives

An arbitrary measurable parameter space and a fixed nonempty compact metric choice set admit
measurable optimal values and actual measurable optimizers. The cost is measurable in the
parameter at each feasible choice and continuous in the choice on the compact set. No source
topology, measure completion, unique optimizer, or preselected optimum is assumed.
The definitions of values and optimizer fibers are the existing Berge interfaces.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.ParametricOptimization

variable {Ω X : Type*} [MetricSpace X] {K : Set X} {F : Ω → X → ℝ}

/-- Fiber continuity alone identifies the existing maximum value with its real supremum.
Joint continuity on a parameter-choice product is not needed. -/
theorem maximumValue_const_eq_sSup (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ ω, ContinuousOn (F ω) K) (ω : Ω) :
    maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω = sSup (F ω '' K) := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (hcont ω)
  have hlo : IsLeast ((fun y ↦ -F ω y) '' K) (-F ω x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (hmax hy)
  have hhi : IsGreatest (F ω '' K) (F ω x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  change -sInf ((fun y ↦ -F ω y) '' K) = sSup (F ω '' K)
  rw [hlo.csInf_eq, neg_neg]
  exact hhi.csSup_eq.symm

/-- A compact choice set supplies actual value-attaining choices from fiber continuity. -/
theorem exists_maximumValue_const (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ ω, ContinuousOn (F ω) K) (ω : Ω) :
    ∃ x ∈ K, F ω x = maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (hcont ω)
  refine ⟨x, hx, ?_⟩
  rw [maximumValue_const_eq_sSup hK hne hcont ω]
  exact (show IsGreatest (F ω '' K) (F ω x) from
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩).csSup_eq.symm

/-- Every feasible cost bounds the existing maximum from below under fiber continuity. -/
theorem le_maximumValue_const (hK : IsCompact K) (hcont : ∀ ω, ContinuousOn (F ω) K)
    (ω : Ω) {x : X} (hx : x ∈ K) :
    F ω x ≤ maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω := by
  rw [maximumValue_const_eq_sSup hK ⟨x, hx⟩ hcont ω]
  exact le_csSup (hK.image_of_continuousOn (hcont ω)).bddAbove ⟨x, hx, rfl⟩

section CompactSpace

variable [CompactSpace X] [Nonempty X]

/-- Countable dense reduction of the existing maximum-value function. -/
theorem maximumValue_univ_eq_iSup_dense (hcont : ∀ ω, Continuous (F ω))
    {d : ℕ → X} (hd : DenseRange d) (ω : Ω) :
    maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F) ω = ⨆ n : ℕ, F ω (d n) := by
  rw [maximumValue_const_eq_sSup isCompact_univ univ_nonempty
    (fun ω ↦ (hcont ω).continuousOn) ω, image_univ]
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hcont ω).continuousOn
  have hmax : ∀ x : X, F ω x ≤ F ω x₀ := fun x ↦ hx₀ (mem_univ x)
  have hbdd_range : BddAbove (range (F ω)) :=
    ⟨F ω x₀, by rintro _ ⟨x, rfl⟩; exact hmax x⟩
  have hbdd_seq : BddAbove (range fun n : ℕ ↦ F ω (d n)) :=
    ⟨F ω x₀, by rintro _ ⟨n, rfl⟩; exact hmax (d n)⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦ le_csSup hbdd_range ⟨d n, rfl⟩)
  refine csSup_le (range_nonempty (F ω)) ?_
  rintro _ ⟨x, rfl⟩
  refine (hmax x).trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hU : IsOpen ((F ω) ⁻¹' Ioi (F ω x₀ - ε)) := isOpen_Ioi.preimage (hcont ω)
  obtain ⟨n, hn⟩ := hd.exists_mem_open hU ⟨x₀, sub_lt_self _ hε⟩
  exact sub_le_iff_le_add.mp (hn.le.trans (le_ciSup hbdd_seq n))

variable [MeasurableSpace Ω]

/-- Measurable sections give a measurable maximum on a compact metric choice space. -/
theorem measurable_maximumValue_univ (hmeas : ∀ x, Measurable (fun ω ↦ F ω x))
    (hcont : ∀ ω, Continuous (F ω)) :
    Measurable (maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  have heq : maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F) =
      fun ω ↦ ⨆ n : ℕ, F ω (d n) := funext (maximumValue_univ_eq_iSup_dense hcont hd)
  rw [heq]
  refine measurable_of_Ioi fun a ↦ ?_
  have hbdd (ω : Ω) : BddAbove (range fun n : ℕ ↦ F ω (d n)) := by
    have hr : BddAbove (range (F ω)) := by
      simpa only [image_univ] using (isCompact_univ.image (hcont ω)).bddAbove
    exact hr.mono (range_comp_subset_range d (F ω))
  have hset : (fun ω ↦ ⨆ n : ℕ, F ω (d n)) ⁻¹' Ioi a =
      ⋃ n : ℕ, (fun ω ↦ F ω (d n)) ⁻¹' Ioi a := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_Ioi, lt_ciSup_iff (hbdd ω)]
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ hmeas (d n) measurableSet_Ioi

end CompactSpace

section CompactSubset

variable [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Restriction to a compact subtype preserves the existing maximum value. -/
theorem maximumValue_const_eq_subtype (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ∀ ω, ContinuousOn (F ω) K) (ω : Ω) :
    maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω =
      maximumValue (fun _ : Ω ↦ (univ : Set K))
        (Function.uncurry (fun ω (x : K) ↦ F ω x)) ω := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  have hc : ∀ ω, ContinuousOn (fun x : K ↦ F ω x) univ := fun ω ↦
    (continuousOn_iff_continuous_domRestrict.mp (hcont ω)).continuousOn
  rw [maximumValue_const_eq_sSup hK hne hcont ω,
    maximumValue_const_eq_sSup (F := fun ω (x : K) ↦ F ω x)
      isCompact_univ univ_nonempty hc ω]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  · rintro ⟨x, _, rfl⟩
    exact ⟨x.1, x.2, rfl⟩

/-- **Measurable maximum value on a compact set.** This differs from [paperlib2026b] by using
the existing Berge maximum-value definition and explicit section hypotheses. The source
parameter space is arbitrary and needs no topology or measure completion. -/
@[main_result, cite paperlib2026b (relation := adapted)]
theorem measurable_maximumValue_const (hK : IsCompact K) (hne : K.Nonempty)
    (hmeas : ∀ x ∈ K, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, ContinuousOn (F ω) K) :
    Measurable (maximumValue (fun _ : Ω ↦ K) (Function.uncurry F)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  have h := measurable_maximumValue_univ (F := fun ω (x : K) ↦ F ω x)
    (fun x ↦ hmeas x.1 x.2) (fun ω ↦ continuousOn_iff_continuous_domRestrict.mp (hcont ω))
  convert! h using 1
  funext ω
  exact maximumValue_const_eq_subtype hK hne hcont ω

omit [MeasurableSpace Ω] in
/-- Equality of a restricted maximum with the global maximum detects a maximizer in that
compact restriction. -/
theorem exists_mem_eq_maximumValue_const_iff (hK : IsCompact K)
    (hcont : ∀ ω, ContinuousOn (F ω) K) {C : Set X} (hC : IsCompact C) (hCne : C.Nonempty)
    (hCK : C ⊆ K) (ω : Ω) :
    (∃ x ∈ C, F ω x = maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω) ↔
      maximumValue (fun _ : Ω ↦ C) (Function.uncurry F) ω =
        maximumValue (fun _ : Ω ↦ K) (Function.uncurry F) ω := by
  have hc : ∀ ω, ContinuousOn (F ω) C := fun ω ↦ (hcont ω).mono hCK
  obtain ⟨y, hy, hval⟩ := exists_maximumValue_const hC hCne hc ω
  constructor
  · rintro ⟨x, hx, hxval⟩
    apply le_antisymm
    · rw [← hval]
      exact le_maximumValue_const hK hcont ω (hCK hy)
    · rw [← hxval]
      exact le_maximumValue_const hC hc ω hx
  · intro heq
    exact ⟨y, hy, hval.trans heq⟩

/-- The existing optimizer fibers are Effros measurable for Caratheodory costs on a compact
metric choice space. No joint continuity in the parameter is needed. -/
@[main_result, folklore]
theorem isEffrosMeasurable_maximizers_univ [CompactSpace X] [Nonempty X]
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω)) :
    Correspondence.IsEffrosMeasurable
      (maximizers (fun _ : Ω ↦ univ) (Function.uncurry F)) := by
  intro U hU
  obtain ⟨C, hCclosed, _, hCU, _⟩ := hU.exists_iUnion_isClosed
  have hset : {ω | (maximizers (fun _ : Ω ↦ univ) (Function.uncurry F) ω ∩ U).Nonempty} =
      ⋃ n : ℕ, {ω | ∃ x ∈ C n,
        F ω x = maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hxmax, hxU⟩
      have hxval := (mem_maximizers _ _).mp hxmax
      rw [← hCU, mem_iUnion] at hxU
      obtain ⟨n, hn⟩ := hxU
      exact ⟨n, x, hn, hxval.2⟩
    · rintro ⟨n, x, hxC, hxval⟩
      exact ⟨x, (mem_maximizers _ _).mpr ⟨mem_univ _, hxval⟩,
        hCU ▸ mem_iUnion.mpr ⟨n, hxC⟩⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro n
  by_cases hneC : (C n).Nonempty
  · have hC := (hCclosed n).isCompact
    have hc : ∀ ω, ContinuousOn (F ω) (C n) := fun ω ↦ (hcont ω).continuousOn
    have heq : {ω | ∃ x ∈ C n,
        F ω x = maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F) ω} =
        {ω | maximumValue (fun _ : Ω ↦ C n) (Function.uncurry F) ω =
          maximumValue (fun _ : Ω ↦ univ) (Function.uncurry F) ω} := by
      ext ω
      exact exists_mem_eq_maximumValue_const_iff isCompact_univ
        (fun ω ↦ (hcont ω).continuousOn) hC hneC (subset_univ _) ω
    rw [heq]
    exact measurableSet_eq_fun (measurable_maximumValue_const hC hneC (fun x _ ↦ hmeas x) hc)
      (measurable_maximumValue_univ hmeas hcont)
  · simp [Set.not_nonempty_iff_eq_empty.mp hneC]

/-- **Measurable optimizer construction.** On a fixed nonempty compact metric choice set,
Caratheodory section assumptions construct an everywhere measurable optimizer.
This differs from [paperlib2026b] by using the existing Berge optimizer fibers,
with no supplied optimum. -/
@[main_result, cite paperlib2026b (relation := adapted)]
theorem exists_measurable_maximizer_const [MeasurableSpace X] [BorelSpace X]
    (hK : IsCompact K) (hne : K.Nonempty) (hmeas : ∀ x ∈ K, Measurable (fun ω ↦ F ω x))
    (hcont : ∀ ω, ContinuousOn (F ω) K) :
    ∃ σ : Ω → X, Measurable σ ∧
      ∀ ω, σ ω ∈ maximizers (fun _ : Ω ↦ K) (Function.uncurry F) ω := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let G : Ω → K → ℝ := fun ω x ↦ F ω x
  have hc : ∀ ω, Continuous (G ω) := fun ω ↦
    continuousOn_iff_continuous_domRestrict.mp (hcont ω)
  have hm : ∀ x : K, Measurable (fun ω ↦ G ω x) := fun x ↦ hmeas x.1 x.2
  have hΓ := isEffrosMeasurable_maximizers_univ hm hc
  have hclosed (ω : Ω) : IsClosed (maximizers (fun _ : Ω ↦ univ) (Function.uncurry G) ω) := by
    have heq : maximizers (fun _ : Ω ↦ univ) (Function.uncurry G) ω =
        {x | G ω x = maximumValue (fun _ : Ω ↦ univ) (Function.uncurry G) ω} := by
      ext x
      simp only [mem_maximizers, mem_univ, true_and, Function.uncurry_apply_pair, mem_ofPred_eq]
    rw [heq]
    exact isClosed_eq (hc ω) continuous_const
  have hnonempty (ω : Ω) :
      (maximizers (fun _ : Ω ↦ univ) (Function.uncurry G) ω).Nonempty := by
    obtain ⟨x, hx, hv⟩ := exists_maximumValue_const isCompact_univ univ_nonempty
      (fun ω ↦ (hc ω).continuousOn) ω
    exact ⟨x, (mem_maximizers _ _).mpr ⟨hx, hv⟩⟩
  obtain ⟨σ, hσ, hmem⟩ := Correspondence.exists_measurable_forall_mem hclosed hnonempty hΓ
  refine ⟨fun ω ↦ (σ ω).1, measurable_subtype_coe.comp hσ, fun ω ↦ ?_⟩
  apply (mem_maximizers _ _).mpr
  refine ⟨(σ ω).2, ?_⟩
  have hval := ((mem_maximizers _ _).mp (hmem ω)).2
  rw [maximumValue_const_eq_subtype hK hne hcont ω]
  exact hval

/-- **Measurable minimum value on a compact set.** Section measurability and continuity on
the feasible set suffice. This differs from [paperlib2026b] by using minimization and the
existing Berge value definition, with an arbitrary measurable parameter space. -/
@[main_result, cite paperlib2026b (relation := adapted)]
theorem measurable_minimumValue_const (hK : IsCompact K) (hne : K.Nonempty)
    (hmeas : ∀ x ∈ K, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, ContinuousOn (F ω) K) :
    Measurable (minimumValue (fun _ : Ω ↦ K) (Function.uncurry F)) := by
  have hm := (measurable_maximumValue_const (F := fun ω x ↦ -F ω x) hK hne
    (fun x hx ↦ (hmeas x hx).neg) (fun ω ↦ (hcont ω).neg)).neg
  convert! hm using 1
  funext ω
  change sInf ((fun x ↦ F ω x) '' K) = -(-sInf ((fun x ↦ -(-F ω x)) '' K))
  simp only [neg_neg]

/-- **Measurable minimum selection on a compact set.** A minimizing selection is constructed
from compactness, without a supplied optimum or uniqueness assumption. This differs from
[paperlib2026b] by minimizing with the existing Berge optimizer definition. -/
@[main_result, cite paperlib2026b (relation := adapted)]
theorem exists_measurable_minimizer_const [MeasurableSpace X] [BorelSpace X]
    (hK : IsCompact K) (hne : K.Nonempty) (hmeas : ∀ x ∈ K, Measurable (fun ω ↦ F ω x))
    (hcont : ∀ ω, ContinuousOn (F ω) K) :
    ∃ σ : Ω → X, Measurable σ ∧
      ∀ ω, σ ω ∈ minimizers (fun _ : Ω ↦ K) (Function.uncurry F) ω := by
  obtain ⟨σ, hm, hσ⟩ := exists_measurable_maximizer_const (F := fun ω x ↦ -F ω x)
    hK hne (fun x hx ↦ (hmeas x hx).neg) (fun ω ↦ (hcont ω).neg)
  refine ⟨σ, hm, fun ω ↦ ?_⟩
  have h := hσ ω
  change σ ω ∈ minimizers (fun _ : Ω ↦ K) (fun p ↦ -(-F p.1 p.2)) ω at h
  have heq : (fun p : Ω × X ↦ -(-F p.1 p.2)) = Function.uncurry F := by
    funext p
    exact neg_neg _
  rw [heq] at h
  exact h

end CompactSubset

end OptimizationDynamics.ParametricOptimization
