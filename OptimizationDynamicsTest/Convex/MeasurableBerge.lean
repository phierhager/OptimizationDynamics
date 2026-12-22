/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurable optimization with moving nonconvex and discontinuous constraints

The choice space has no compact container for the feasible sets. Costs can be continuous
while only the constraints cause a discontinuous value. The source of the moving finite
sets is an arbitrary measurable space, with no supplied topology.
-/

open Set Filter Topology OptimizationDynamics.Correspondence
  OptimizationDynamics.ParametricOptimization

namespace OptimizationDynamicsTest.MeasurableBerge

private def pairConstraint {Ω : Type*} (a : Ω → ℝ) (ω : Ω) : Set ℝ := {a ω, a ω + 1}

private theorem pair_compact {Ω : Type*} (a : Ω → ℝ) (ω : Ω) :
    IsCompact (pairConstraint a ω) := isCompact_singleton.insert _

private theorem pair_nonempty {Ω : Type*} (a : Ω → ℝ) (ω : Ω) :
    (pairConstraint a ω).Nonempty := ⟨a ω, by simp [pairConstraint]⟩

private theorem pair_measurable {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ}
    (ha : Measurable a) : IsEffrosMeasurable (pairConstraint a) := by
  have hb : Measurable (fun ω ↦ a ω + 1) := ha.add_const 1
  convert! (isEffrosMeasurable_singleton ha).union (isEffrosMeasurable_singleton hb) using 1

private theorem pair_maximizer_eq {Ω : Type*} (a : Ω → ℝ) {ω : Ω} {x : ℝ}
    (hx : x ∈ maximizers (pairConstraint a)
      (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω) : x = a ω + 1 := by
  obtain ⟨hxM, hxval⟩ := (mem_maximizers _ _).mp hx
  have hb := le_maximumValue_const (F := fun (_ : Ω) (x : ℝ) ↦ x)
    (pair_compact a ω) (fun _ ↦ continuous_id.continuousOn) ω
    (show a ω + 1 ∈ pairConstraint a ω by simp [pairConstraint])
  change a ω + 1 ≤ maximumValue (pairConstraint a)
    (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω at hb
  rw [← hxval] at hb
  change a ω + 1 ≤ x at hb
  have hcases : x = a ω ∨ x = a ω + 1 := by
    simpa only [pairConstraint, mem_insert_iff, mem_singleton_iff] using hxM
  rcases hcases with h | h
  · linarith
  · exact h

-- Nonconvex moving fibers over an arbitrary measurable source give actual optimizers.
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) :
    ∃ σ : Ω → ℝ, Measurable σ ∧ ∀ ω, σ ω = a ω + 1 ∧
      σ ω ∈ maximizers (pairConstraint a)
        (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω := by
  obtain ⟨σ, hm, hσ⟩ := exists_measurable_maximizer (F := fun (_ : Ω) (x : ℝ) ↦ x)
    (pair_compact a) (pair_nonempty a)
    (pair_measurable ha) (fun _ ↦ measurable_const) (fun _ ↦ continuous_id)
  exact ⟨σ, hm, fun ω ↦ ⟨pair_maximizer_eq a (hσ ω), hσ ω⟩⟩

private theorem pair_minimumValue {Ω : Type*} (a : Ω → ℝ) (ω : Ω) :
    minimumValue (pairConstraint a) (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω = a ω := by
  change sInf ((fun x : ℝ ↦ x) '' pairConstraint a ω) = a ω
  apply IsLeast.csInf_eq
  refine ⟨⟨a ω, by simp [pairConstraint], rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : x = a ω ∨ x = a ω + 1 := by
    simpa only [pairConstraint, mem_insert_iff, mem_singleton_iff] using hx
  rcases h with rfl | rfl <;> linarith

-- The existing minimum-value definition has the expected value, without a source topology.
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) :
    Measurable (minimumValue (pairConstraint a)
      (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x))) ∧
      ∀ ω, minimumValue (pairConstraint a)
        (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω = a ω := by
  exact ⟨measurable_minimumValue (pair_compact a) (pair_nonempty a) (pair_measurable ha)
    (fun _ ↦ measurable_const) (fun _ ↦ continuous_id), pair_minimumValue a⟩

-- The minimum-selection construction returns the left point, checking the objective sign.
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) :
    ∃ σ : Ω → ℝ, Measurable σ ∧ ∀ ω, σ ω = a ω := by
  obtain ⟨σ, hm, hσ⟩ := exists_measurable_minimizer (F := fun (_ : Ω) (x : ℝ) ↦ x)
    (pair_compact a) (pair_nonempty a) (pair_measurable ha)
    (fun _ ↦ measurable_const) (fun _ ↦ continuous_id)
  refine ⟨σ, hm, fun ω ↦ ?_⟩
  have h := hσ ω
  change σ ω ∈ pairConstraint a ω ∧ σ ω =
    minimumValue (pairConstraint a) (Function.uncurry (fun (_ : Ω) (x : ℝ) ↦ x)) ω at h
  exact h.2.trans (pair_minimumValue a ω)

-- These compact finite fibers cannot all fit in any fixed compact choice set.
example : ¬ ∃ K : Set ℝ, IsCompact K ∧ ∀ r : ℝ, pairConstraint id r ⊆ K := by
  rintro ⟨K, hK, hsub⟩
  have heq : K = univ := eq_univ_of_forall fun r ↦ hsub r (by simp [pairConstraint])
  exact not_bddAbove_univ (heq ▸ hK.bddAbove)

private noncomputable def jumpConstraint (r : ℝ) : Set ℝ :=
  if r = 0 then {0, 2} else {1, 3}

private theorem jump_measurable : IsEffrosMeasurable jumpConstraint := by
  convert! (isEffrosMeasurable_const ({0, 2} : Set ℝ)).ite
    (isEffrosMeasurable_const ({1, 3} : Set ℝ)) (measurableSet_singleton (0 : ℝ)) using 1

private theorem jump_compact (r : ℝ) : IsCompact (jumpConstraint r) := by
  dsimp only [jumpConstraint]
  split_ifs <;> exact isCompact_singleton.insert _

private theorem jump_nonempty (r : ℝ) : (jumpConstraint r).Nonempty := by
  dsimp only [jumpConstraint]
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private theorem jump_value (r : ℝ) :
    maximumValue jumpConstraint (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x)) r =
      if r = 0 then 2 else 3 := by
  obtain ⟨x, hx, hv⟩ := exists_maximumValue_const (F := fun (_ : ℝ) (x : ℝ) ↦ x)
    (jump_compact r) (jump_nonempty r) (fun _ ↦ continuous_id.continuousOn) r
  have hb (y : ℝ) (hy : y ∈ jumpConstraint r) :
      y ≤ maximumValue jumpConstraint (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x)) r :=
    le_maximumValue_const (F := fun (_ : ℝ) (x : ℝ) ↦ x) (jump_compact r)
      (fun _ ↦ continuous_id.continuousOn) r hy
  change x = maximumValue jumpConstraint (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x)) r at hv
  rw [← hv]
  by_cases h : r = 0
  · have hb2 := hb 2 (by simp [jumpConstraint, h])
    rw [← hv] at hb2
    have hcases : x = 0 ∨ x = 2 := by simpa [jumpConstraint, h] using hx
    simp only [ite_eq_left h]
    rcases hcases with h0 | h2
    · linarith
    · exact h2
  · have hb3 := hb 3 (by simp [jumpConstraint, h])
    rw [← hv] at hb3
    have hcases : x = 1 ∨ x = 3 := by simpa [jumpConstraint, h] using hx
    simp only [ite_eq_right h]
    rcases hcases with h1 | h3
    · linarith
    · exact h3

-- The cost is jointly continuous; discontinuous measurable constraints alone make its value jump.
example : Measurable (maximumValue jumpConstraint
      (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x))) ∧
    ¬ Continuous (maximumValue jumpConstraint
      (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x))) := by
  refine ⟨measurable_maximumValue jump_compact jump_nonempty jump_measurable
    (fun _ ↦ measurable_const) (fun _ ↦ continuous_id), ?_⟩
  intro hc
  have hs : IsOpen ((maximumValue jumpConstraint
      (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x))) ⁻¹' Iio (5 / 2 : ℝ)) :=
    isOpen_Iio.preimage hc
  have heq : (maximumValue jumpConstraint (Function.uncurry (fun (_ : ℝ) (x : ℝ) ↦ x))) ⁻¹'
      Iio (5 / 2 : ℝ) = {0} := by
    ext r
    rw [mem_preimage, jump_value]
    by_cases h : r = 0 <;> norm_num [h]
  exact not_isOpen_singleton (0 : ℝ) (heq ▸ hs)

-- The discontinuous feasible graph is measurable but is not closed in the product topology.
example : MeasurableSet {p : ℝ × ℝ | p.2 ∈ jumpConstraint p.1} ∧
    ¬ IsClosed {p : ℝ × ℝ | p.2 ∈ jumpConstraint p.1} := by
  refine ⟨jump_measurable.measurableSet_graph jump_nonempty
    (fun r ↦ (jump_compact r).isClosed), ?_⟩
  intro hclosed
  have hseq (n : ℕ) : (1 / ((n : ℝ) + 1), (3 : ℝ)) ∈
      {p : ℝ × ℝ | p.2 ∈ jumpConstraint p.1} := by
    have hne : 1 / ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
    change (3 : ℝ) ∈ jumpConstraint (1 / ((n : ℝ) + 1))
    simp only [jumpConstraint, ite_eq_right hne, mem_insert_iff, mem_singleton_iff, or_true]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), (3 : ℝ))) atTop (𝓝 (0, 3)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have hmem := hclosed.mem_of_tendsto hlim (Eventually.of_forall hseq)
  norm_num [jumpConstraint] at hmem

-- Closed fibers matter for reconstructing a graph from zero distance: open rays add an endpoint.
example : Metric.infDist (0 : ℝ) (Ioi 0) = 0 ∧ (0 : ℝ) ∉ Ioi 0 := by
  refine ⟨?_, by simp⟩
  rw [← Metric.infDist_closure, closure_Ioi]
  exact Metric.infDist_zero_of_mem (by simp)

-- A closed feasible set without compactness need not attain even a continuous linear maximum.
example : ¬ ∃ x ∈ Ici (0 : ℝ), IsMaxOn (id : ℝ → ℝ) (Ici 0) x := by
  rintro ⟨x, hx, hmax⟩
  change 0 ≤ x at hx
  have hb := hmax (show x + 1 ∈ Ici (0 : ℝ) by change 0 ≤ x + 1; linarith [hx])
  change x + 1 ≤ x at hb
  linarith

end OptimizationDynamicsTest.MeasurableBerge
