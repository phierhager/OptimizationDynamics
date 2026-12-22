/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
public import OptimizationDynamics.Foundations.Topology.Order.Berge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.CompactCorrespondence
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum

/-!
# Measurable optimization with parameter-dependent compact constraints

On an arbitrary measurable parameter space, a nonempty compact-valued Effros-measurable
constraint correspondence and a Caratheodory objective have measurable values, measurable
optimizer correspondences, and actual measurable optimum selections. No common compact
bound, continuity of the constraint map, source topology, or supplied optimizer is assumed.
The values and optimizer fibers are the existing Berge definitions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace OptimizationDynamics.ParametricOptimization

variable {Ω X : Type*} [MetricSpace X] {M N : Ω → Set X} {F : Ω → X → ℝ}

omit [MetricSpace X] in
/-- The value at a parameter depends only on that feasible fiber. -/
theorem maximumValue_congr_fiber {ω : Ω} (h : M ω = N ω) :
    maximumValue M (Function.uncurry F) ω = maximumValue N (Function.uncurry F) ω := by
  simp only [maximumValue, minimumValue, h]

/-- A countable dense family of feasible choices determines the compact maximum. -/
theorem maximumValue_eq_iSup_of_dense_selections (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hcont : ∀ ω, Continuous (F ω)) {σ : ℕ → Ω → X}
    (hσ : ∀ n ω, σ n ω ∈ M ω) (hdense : ∀ ω, M ω = closure (range fun n ↦ σ n ω)) (ω : Ω) :
    maximumValue M (Function.uncurry F) ω = ⨆ n : ℕ, F ω (σ n ω) := by
  obtain ⟨x, hx, hxval⟩ := exists_maximumValue_const (hc ω) (hne ω)
    (fun z ↦ (hcont z).continuousOn) ω
  have hbound {y : X} (hy : y ∈ M ω) : F ω y ≤ maximumValue M (Function.uncurry F) ω :=
    le_maximumValue_const (hc ω) (fun z ↦ (hcont z).continuousOn) ω hy
  have hbdd : BddAbove (range fun n ↦ F ω (σ n ω)) :=
    ⟨maximumValue M (Function.uncurry F) ω, by rintro _ ⟨n, rfl⟩; exact hbound (hσ n ω)⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦ hbound (hσ n ω))
  apply le_of_forall_pos_le_add
  intro ε hε
  let U := (F ω) ⁻¹' Ioi (maximumValue M (Function.uncurry F) ω - ε)
  have hU : IsOpen U := isOpen_Ioi.preimage (hcont ω)
  have hhit : (closure (range fun n ↦ σ n ω) ∩ U).Nonempty := by
    refine ⟨x, hdense ω ▸ hx, ?_⟩
    change maximumValue M (Function.uncurry F) ω - ε < F ω x
    rw [hxval]
    exact sub_lt_self _ hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (closure_inter_open_nonempty_iff hU).mp hhit
  exact sub_le_iff_le_add.mp (hn.le.trans (le_ciSup hbdd n))

variable [MeasurableSpace Ω] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

/-- **Measurable maximum value with varying compact constraints.** The feasible sets are
nonempty compact fibers of an Effros-measurable correspondence in a Polish Borel space.
The objective is measurable in the parameter and continuous in the choice. -/
@[main_result, folklore]
theorem measurable_maximumValue (hc : ∀ ω, IsCompact (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : Correspondence.IsEffrosMeasurable M) (hmeas : ∀ x, Measurable (fun ω ↦ F ω x))
    (hcont : ∀ ω, Continuous (F ω)) : Measurable (maximumValue M (Function.uncurry F)) := by
  obtain ⟨σ, hm, hσ, hdense⟩ := Correspondence.exists_castaing_seq hne
    (fun ω ↦ (hc ω).isClosed) hM
  have hjoint : Measurable (Function.uncurry F) := by
    exact (measurable_uncurry_of_continuous_of_measurable hcont hmeas).comp measurable_swap
  have hcost (n : ℕ) : Measurable (fun ω ↦ F ω (σ n ω)) :=
    hjoint.comp (measurable_id.prodMk (hm n))
  have heq : maximumValue M (Function.uncurry F) = fun ω ↦ ⨆ n : ℕ, F ω (σ n ω) :=
    funext (maximumValue_eq_iSup_of_dense_selections hc hne hcont hσ hdense)
  rw [heq]
  refine measurable_of_Ioi fun a ↦ ?_
  have hbdd (ω : Ω) : BddAbove (range fun n : ℕ ↦ F ω (σ n ω)) :=
    ⟨maximumValue M (Function.uncurry F) ω, by
      rintro _ ⟨n, rfl⟩
      exact le_maximumValue_const (hc ω) (fun z ↦ (hcont z).continuousOn) ω (hσ n ω)⟩
  have hset : (fun ω ↦ ⨆ n : ℕ, F ω (σ n ω)) ⁻¹' Ioi a =
      ⋃ n : ℕ, (fun ω ↦ F ω (σ n ω)) ⁻¹' Ioi a := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_Ioi, lt_ciSup_iff (hbdd ω)]
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ hcost n measurableSet_Ioi

/-- Compact restrictions detect optimizer hits through measurable equal-value events. -/
theorem measurableSet_hit_maximizers_isClosed (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : Correspondence.IsEffrosMeasurable M)
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω))
    {C : Set X} (hC : IsClosed C) :
    MeasurableSet {ω | (maximizers M (Function.uncurry F) ω ∩ C).Nonempty} := by
  classical
  let s : Set Ω := {ω | (M ω ∩ C).Nonempty}
  have hs : MeasurableSet s := hM.measurableSet_hit_isClosed hc hC
  let Ψ : Ω → Set X := fun ω ↦ if ω ∈ s then M ω ∩ C else M ω
  have hΨm : Correspondence.IsEffrosMeasurable Ψ :=
    (hM.inter_isClosed hc hC).ite hM hs
  have hΨc (ω : Ω) : IsCompact (Ψ ω) := by
    dsimp only [Ψ]
    split_ifs
    · exact (hc ω).inter_right hC
    · exact hc ω
  have hΨne (ω : Ω) : (Ψ ω).Nonempty := by
    dsimp only [Ψ]
    split_ifs with h
    · exact h
    · exact hne ω
  have hΨval (ω : Ω) (h : ω ∈ s) :
      maximumValue Ψ (Function.uncurry F) ω =
        maximumValue (fun _ : Ω ↦ M ω ∩ C) (Function.uncurry F) ω :=
    maximumValue_congr_fiber (by simp only [Ψ, ite_eq_left h])
  have heq : {ω | (maximizers M (Function.uncurry F) ω ∩ C).Nonempty} =
      s ∩ {ω | maximumValue Ψ (Function.uncurry F) ω =
        maximumValue M (Function.uncurry F) ω} := by
    ext ω
    change (maximizers M (Function.uncurry F) ω ∩ C).Nonempty ↔
      ω ∈ s ∧ maximumValue Ψ (Function.uncurry F) ω =
        maximumValue M (Function.uncurry F) ω
    constructor
    · rintro ⟨x, hxmax, hxC⟩
      obtain ⟨hxM, hxval⟩ := (mem_maximizers _ _).mp hxmax
      have hR : ω ∈ s := ⟨x, hxM, hxC⟩
      refine ⟨hR, ?_⟩
      rw [hΨval ω hR]
      exact (exists_mem_eq_maximumValue_const_iff (hc ω)
        (fun z ↦ (hcont z).continuousOn) ((hc ω).inter_right hC) hR
        inter_subset_left ω).mp ⟨x, ⟨hxM, hxC⟩, hxval⟩
    · rintro ⟨hR, hval⟩
      obtain ⟨x, hx, hxval⟩ := exists_maximumValue_const ((hc ω).inter_right hC) hR
        (fun z ↦ (hcont z).continuousOn) ω
      refine ⟨x, (mem_maximizers _ _).mpr ⟨hx.1, ?_⟩, hx.2⟩
      exact hxval.trans ((hΨval ω hR).symm.trans hval)
  rw [heq]
  exact hs.inter (measurableSet_eq_fun (measurable_maximumValue hΨc hΨne hΨm hmeas hcont)
    (measurable_maximumValue hc hne hM hmeas hcont))

/-- **Measurable optimizer correspondence.** Compact-valued Effros constraints and a
Caratheodory objective give Effros-measurable maximizing fibers. -/
@[main_result, folklore]
theorem isEffrosMeasurable_maximizers (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : Correspondence.IsEffrosMeasurable M)
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω)) :
    Correspondence.IsEffrosMeasurable (maximizers M (Function.uncurry F)) := by
  intro U hU
  obtain ⟨C, hCclosed, _, hCU, _⟩ := hU.exists_iUnion_isClosed
  have heq : {ω | (maximizers M (Function.uncurry F) ω ∩ U).Nonempty} =
      ⋃ n : ℕ, {ω | (maximizers M (Function.uncurry F) ω ∩ C n).Nonempty} := by
    ext ω
    rw [← hCU]
    simp only [inter_iUnion, nonempty_iUnion, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    measurableSet_hit_maximizers_isClosed hc hne hM hmeas hcont (hCclosed n)

/-- **Measurable maximum selection with varying constraints.** A compact-valued measurable
constraint correspondence supplies an everywhere measurable optimizer, without a common
compact container, a source topology, or a supplied optimum. -/
@[main_result, folklore]
theorem exists_measurable_maximizer (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : Correspondence.IsEffrosMeasurable M)
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω)) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω, σ ω ∈ maximizers M (Function.uncurry F) ω := by
  have hclosed (ω : Ω) : IsClosed (maximizers M (Function.uncurry F) ω) := by
    have heq : maximizers M (Function.uncurry F) ω =
        M ω ∩ {x | F ω x = maximumValue M (Function.uncurry F) ω} := by
      ext x
      exact mem_maximizers _ _
    rw [heq]
    exact (hc ω).isClosed.inter (isClosed_eq (hcont ω) continuous_const)
  have hnonempty (ω : Ω) : (maximizers M (Function.uncurry F) ω).Nonempty := by
    obtain ⟨x, hx, hv⟩ := exists_maximumValue_const (hc ω) (hne ω)
      (fun z ↦ (hcont z).continuousOn) ω
    exact ⟨x, (mem_maximizers _ _).mpr ⟨hx, hv⟩⟩
  exact Correspondence.exists_measurable_forall_mem hclosed hnonempty
    (isEffrosMeasurable_maximizers hc hne hM hmeas hcont)

/-- **Measurable minimum value with varying compact constraints.** No source topology,
common compact bound, or minimizer is assumed. -/
@[main_result, folklore]
theorem measurable_minimumValue (hc : ∀ ω, IsCompact (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : Correspondence.IsEffrosMeasurable M) (hmeas : ∀ x, Measurable (fun ω ↦ F ω x))
    (hcont : ∀ ω, Continuous (F ω)) : Measurable (minimumValue M (Function.uncurry F)) := by
  have hm := (measurable_maximumValue (F := fun ω x ↦ -F ω x) hc hne hM
    (fun x ↦ (hmeas x).neg) (fun ω ↦ (hcont ω).neg)).neg
  convert! hm using 1
  funext ω
  change sInf ((fun x ↦ F ω x) '' M ω) = -(-sInf ((fun x ↦ -(-F ω x)) '' M ω))
  simp only [neg_neg]

/-- **Measurable minimizer correspondence.** The compact Caratheodory minimum fibers are
Effros measurable even when the feasible correspondence has discontinuous parameter dependence. -/
@[main_result, folklore]
theorem isEffrosMeasurable_minimizers (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : Correspondence.IsEffrosMeasurable M)
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω)) :
    Correspondence.IsEffrosMeasurable (minimizers M (Function.uncurry F)) := by
  have hm := isEffrosMeasurable_maximizers (F := fun ω x ↦ -F ω x) hc hne hM
    (fun x ↦ (hmeas x).neg) (fun ω ↦ (hcont ω).neg)
  have heq : (fun p : Ω × X ↦ -(-F p.1 p.2)) = Function.uncurry F := by
    funext p
    exact neg_neg _
  change Correspondence.IsEffrosMeasurable (minimizers M (fun p ↦ -(-F p.1 p.2))) at hm
  rw [heq] at hm
  exact hm

/-- **Measurable minimum selection with varying constraints.** Nonempty compact fibers and
the Caratheodory section assumptions construct an everywhere measurable minimizing choice. -/
@[main_result, folklore]
theorem exists_measurable_minimizer (hc : ∀ ω, IsCompact (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : Correspondence.IsEffrosMeasurable M)
    (hmeas : ∀ x, Measurable (fun ω ↦ F ω x)) (hcont : ∀ ω, Continuous (F ω)) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω, σ ω ∈ minimizers M (Function.uncurry F) ω := by
  obtain ⟨σ, hm, hσ⟩ := exists_measurable_maximizer (F := fun ω x ↦ -F ω x) hc hne hM
    (fun x ↦ (hmeas x).neg) (fun ω ↦ (hcont ω).neg)
  have heq : (fun p : Ω × X ↦ -(-F p.1 p.2)) = Function.uncurry F := by
    funext p
    exact neg_neg _
  refine ⟨σ, hm, fun ω ↦ ?_⟩
  have h := hσ ω
  change σ ω ∈ minimizers M (fun p ↦ -(-F p.1 p.2)) ω at h
  rw [heq] at h
  exact h

end OptimizationDynamics.ParametricOptimization
