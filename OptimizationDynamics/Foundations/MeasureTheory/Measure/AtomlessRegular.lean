/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Intrinsic atomlessness of regular measures

For outer regular measures on Lindelöf spaces with measurable opens, null singletons
imply intrinsic atomlessness. Small open neighborhoods have a countable subcover; a
positive measurable set meets at least one of them in positive measure. In particular,
Lebesgue measure is intrinsically atomless, without a finite total-mass assumption.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- **Regular-measure atomlessness.** Null singletons imply intrinsic atomlessness for
outer regular measures on Lindelöf spaces whose open sets are measurable. -/
@[main_result, folklore]
theorem isAtomless_of_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [LindelofSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    [Measure.OuterRegular μ] [NullSingletonClass μ] : IsAtomless μ := by
  classical
  constructor
  intro S hS hp
  have hε : 0 < min (μ S) 1 := lt_min hp zero_lt_one
  have hU : ∀ x : Ω, ∃ U : Set Ω, x ∈ U ∧ IsOpen U ∧ μ U < min (μ S) 1 := by
    intro x
    obtain ⟨U, hx, ho, hm⟩ := ({x} : Set Ω).exists_isOpen_lt_of_lt (μ := μ) (min (μ S) 1)
      (by simpa only [measure_singleton] using hε)
    exact ⟨U, hx (mem_singleton x), ho, hm⟩
  choose U hx ho hm using hU
  obtain ⟨c, hc, hcov⟩ := isLindelof_univ.elim_countable_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  have hpos : ∃ x ∈ c, 0 < μ (S ∩ U x) := by
    by_contra hn
    push Not at hn
    have hnull : μ (⋃ x ∈ c, S ∩ U x) = 0 :=
      (measure_biUnion_null_iff hc).mpr (fun x hxc ↦ nonpos_iff_eq_zero.mp (hn x hxc))
    apply hp.ne'
    apply measure_mono_null _ hnull
    intro y hy
    obtain ⟨x, hxc, hyx⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hxc, hy, hyx⟩
  obtain ⟨x, _, hpx⟩ := hpos
  exact ⟨S ∩ U x, hS.inter (ho x).measurableSet, inter_subset_left, hpx,
    (measure_mono inter_subset_right).trans_lt ((hm x).trans_le (min_le_left _ _))⟩

instance : IsAtomless (volume : Measure ℝ) := isAtomless_of_nullSingletonClass

end MeasureTheory
