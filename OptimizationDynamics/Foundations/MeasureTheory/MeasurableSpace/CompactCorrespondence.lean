/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Meta.Provenance

/-!
# Measurable restrictions of compact-valued correspondences

For compact-valued Effros-measurable correspondences, hitting a closed target set is
measurable. Intersecting with a closed set therefore preserves Effros measurability,
including empty intersections. The source is an arbitrary measurable space.
-/

@[expose] public section

open Set Filter Metric Topology

namespace OptimizationDynamics.Correspondence

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] {M N : Ω → Set X}

/-- Compactness upgrades measurable open hit sets to measurable closed hit sets. Fibers may
be empty; no source topology or ambient properness is required. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.measurableSet_hit_isClosed (hM : IsEffrosMeasurable M)
    (hc : ∀ ω, IsCompact (M ω)) {C : Set X} (hC : IsClosed C) :
    MeasurableSet {ω | (M ω ∩ C).Nonempty} := by
  by_cases hneC : C.Nonempty
  · have heq : {ω | (M ω ∩ C).Nonempty} =
        ⋂ n : ℕ, {ω | (M ω ∩ {x | infDist x C < 1 / ((n : ℝ) + 1)}).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨x, hx, hxC⟩ n
        refine ⟨x, hx, ?_⟩
        change infDist x C < 1 / ((n : ℝ) + 1)
        rw [hC.mem_iff_infDist_zero hneC |>.mp hxC]
        positivity
      · intro hω
        obtain ⟨y, hy, _⟩ := hω 0
        obtain ⟨x, hx, hmin⟩ := (hc ω).exists_isMinOn ⟨y, hy⟩
          (continuous_infDist_pt C).continuousOn
        have hb (n : ℕ) : infDist x C ≤ 1 / ((n : ℝ) + 1) := by
          obtain ⟨z, hz, hdist⟩ := hω n
          exact (hmin hz).trans hdist.le
        have hz : infDist x C = 0 := le_antisymm
          (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hb) infDist_nonneg
        exact ⟨x, hx, (hC.mem_iff_infDist_zero hneC).mpr hz⟩
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ hM _
      (isOpen_Iio.preimage (continuous_infDist_pt C))
  · simp [Set.not_nonempty_iff_eq_empty.mp hneC]

/-- A fixed closed restriction of a compact-valued measurable correspondence is measurable,
even when the restricted fibers are empty. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.inter_isClosed (hM : IsEffrosMeasurable M)
    (hc : ∀ ω, IsCompact (M ω)) {C : Set X} (hC : IsClosed C) :
    IsEffrosMeasurable (fun ω ↦ M ω ∩ C) := by
  intro U hU
  obtain ⟨D, hDclosed, _, hDU, _⟩ := hU.exists_iUnion_isClosed
  have heq : {ω | ((M ω ∩ C) ∩ U).Nonempty} =
      ⋃ n : ℕ, {ω | (M ω ∩ (C ∩ D n)).Nonempty} := by
    ext ω
    rw [← hDU]
    simp only [inter_iUnion, nonempty_iUnion, mem_ofPred_eq, mem_iUnion, inter_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    hM.measurableSet_hit_isClosed hc (hC.inter (hDclosed n))

/-- Switching between two correspondences on a measurable parameter event preserves Effros
measurability. -/
theorem IsEffrosMeasurable.ite (hM : IsEffrosMeasurable M) (hN : IsEffrosMeasurable N)
    {s : Set Ω} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    IsEffrosMeasurable (fun ω ↦ if ω ∈ s then M ω else N ω) := by
  intro U hU
  have heq : {ω | ((if ω ∈ s then M ω else N ω) ∩ U).Nonempty} =
      (s ∩ {ω | (M ω ∩ U).Nonempty}) ∪ (sᶜ ∩ {ω | (N ω ∩ U).Nonempty}) := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h]
  rw [heq]
  exact (hs.inter (hM U hU)).union (hs.compl.inter (hN U hU))

end OptimizationDynamics.Correspondence
