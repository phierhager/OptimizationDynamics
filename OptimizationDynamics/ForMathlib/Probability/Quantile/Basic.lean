/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The quantile function of a measure on the real line

The *quantile function* (generalized inverse of the cumulative distribution function) of a
measure `μ` on `ℝ` is

`quantile μ u = sInf {x | u ≤ cdf μ x}`.

On the open unit interval it is the left-continuous generalized inverse of `cdf μ`, characterized
by the Galois connection `quantile μ u ≤ x ↔ u ≤ cdf μ x` (`quantile_le_iff`). Atoms and
unbounded supports are allowed. Pushing the uniform distribution on `(0, 1)` forward by
`quantile μ` gives back `μ` (*inverse transform sampling*, `map_quantile_volume`); this is the
monotone (comonotone) coupling used in one-dimensional optimal transport.

## Main definitions

* `ProbabilityTheory.quantile μ`: the quantile function of `μ`.

## Main results

* `ProbabilityTheory.quantile_le_iff`: the Galois connection with `cdf μ` on `(0, 1)`.
* `ProbabilityTheory.monotoneOn_quantile`, `ProbabilityTheory.measurable_quantile`.
* `ProbabilityTheory.map_quantile_volume`: inverse transform sampling.

## Implementation notes

Outside `(0, 1)` the value of `quantile μ` is a junk value: `0` for `u ≤ 0` and `u > 1`, and
`sInf {x | 1 ≤ cdf μ x}` at `u = 1`. Only its values on `(0, 1)` are meaningful, and all results
that use them are stated on `Ioo 0 1` or for the uniform distribution `volume.restrict (Ioo 0 1)`.
The Galois connection holds for every measure `μ`, since `cdf μ` is defined for every measure as a
Stieltjes function with limits `0` and `1` at `∓∞`; it is the cdf of `μ` when `μ` is a
probability measure.

## References

* [V. M. Panaretos and Y. Zemel, *Statistical aspects of Wasserstein distances*][panaretos2019],
  Section 1.2 (the quantile function as the optimal map from the uniform distribution).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} {u x : ℝ}

/-- The *quantile function* of a measure `μ` on `ℝ`: `quantile μ u = sInf {x | u ≤ cdf μ x}`. Its
values are meaningful for `u ∈ (0, 1)`, where it is the generalized inverse of `cdf μ`. -/
noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {x | u ≤ cdf μ x}

theorem bddBelow_setOfPred_le_cdf (hu : 0 < u) : BddBelow {x | u ≤ cdf μ x} := by
  obtain ⟨x₀, hx₀⟩ :=
    ((tendsto_order.1 (tendsto_cdf_atBot (μ := μ))).2 u hu).exists_forall_of_atBot
  refine ⟨x₀, fun x hx ↦ ?_⟩
  by_contra! h
  exact (hx₀ x h.le).not_ge hx

theorem nonempty_setOfPred_le_cdf (hu : u < 1) : {x | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_order.1 (tendsto_cdf_atTop (μ := μ))).1 u hu).exists
  exact ⟨x, hx.le⟩

/-- At a level `u ∈ (0, 1)`, the cdf at the quantile is at least `u`: the infimum defining the
quantile is attained, by right-continuity of `cdf μ`. -/
theorem le_cdf_quantile (hu : u ∈ Ioo 0 1) : u ≤ cdf μ (quantile μ u) := by
  have hbdd := bddBelow_setOfPred_le_cdf (μ := μ) hu.1
  have hne := nonempty_setOfPred_le_cdf (μ := μ) hu.2
  have hc : ContinuousWithinAt (cdf μ) (Ioi (quantile μ u)) (quantile μ u) :=
    continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous _)
  refine ge_of_tendsto hc.tendsto (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  obtain ⟨b, hb, hby⟩ := (csInf_lt_iff hbdd hne).1 (mem_Ioi.mp hy)
  exact hb.trans (monotone_cdf μ hby.le)

/-- **The Galois connection.** For `u ∈ (0, 1)`, `quantile μ u ≤ x ↔ u ≤ cdf μ x`. -/
theorem quantile_le_iff (hu : u ∈ Ioo 0 1) : quantile μ u ≤ x ↔ u ≤ cdf μ x :=
  ⟨fun h ↦ (le_cdf_quantile hu).trans (monotone_cdf μ h),
    fun h ↦ csInf_le (bddBelow_setOfPred_le_cdf hu.1) h⟩

theorem lt_quantile_iff (hu : u ∈ Ioo 0 1) : x < quantile μ u ↔ cdf μ x < u := by
  rw [← not_le, quantile_le_iff hu, not_le]

/-- The quantile function is monotone on `(0, 1)`. -/
theorem monotoneOn_quantile (μ : Measure ℝ) : MonotoneOn (quantile μ) (Ioo 0 1) :=
  fun _ hu _ hv huv ↦ (quantile_le_iff hu).2 (huv.trans (le_cdf_quantile hv))

theorem quantile_of_nonpos (hu : u ≤ 0) : quantile μ u = 0 := by
  refine Real.sInf_of_not_bddBelow fun ⟨b, hb⟩ ↦ ?_
  have : b - 1 ∈ {x | u ≤ cdf μ x} := hu.trans (cdf_nonneg μ _)
  linarith [hb this]

theorem quantile_of_one_lt (hu : 1 < u) : quantile μ u = 0 := by
  have : {x | u ≤ cdf μ x} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ (hu.trans_le hx).not_ge (cdf_le_one μ x)
  rw [quantile, this, Real.sInf_empty]

/-- The quantile function is measurable. -/
@[fun_prop]
theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  refine measurable_of_Iic fun x ↦ ?_
  have : quantile μ ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ ((Iic 0 ∪ Ioi 1) ∩ {_u | 0 ≤ x}) ∪
      ({1} ∩ {_u | quantile μ 1 ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ioo, mem_ofPred_eq,
      mem_Ioi, mem_singleton_iff]
    rcases lt_or_ge 0 u with h0 | h0
    · rcases lt_trichotomy u 1 with h1 | rfl | h1
      · simp [quantile_le_iff ⟨h0, h1⟩, h0, h1, h1.ne, h1.not_gt]
      · simp
      · simp [quantile_of_one_lt h1, h1, h1.ne', h1.not_gt, h0.not_ge]
    · simp [quantile_of_nonpos h0, h0, h0.not_gt, (h0.trans_lt one_pos).ne]
  rw [this]
  exact ((measurableSet_Ioo.inter measurableSet_Iic).union
    ((measurableSet_Iic.union measurableSet_Ioi).inter (MeasurableSet.const _))).union
    ((measurableSet_singleton _).inter (MeasurableSet.const _))

/-- The uniform distribution on `(0, 1)` is a probability measure. -/
instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The uniform distribution on `(0, 1)` gives the interval `(0, 1) ∩ (-∞, c]` mass `c` for
`c ≤ 1`. -/
theorem volume_Ioo_inter_Iic {c : ℝ} (hc1 : c ≤ 1) :
    volume (Ioo (0 : ℝ) 1 ∩ Iic c) = ENNReal.ofReal c := by
  apply le_antisymm
  · calc volume (Ioo (0 : ℝ) 1 ∩ Iic c) ≤ volume (Ioc 0 c) :=
          measure_mono fun u hu ↦ ⟨hu.1.1, hu.2⟩
      _ = ENNReal.ofReal c := by simp
  · calc ENNReal.ofReal c = volume (Ioo 0 c) := by simp
      _ ≤ volume (Ioo (0 : ℝ) 1 ∩ Iic c) :=
          measure_mono fun u hu ↦ ⟨⟨hu.1, hu.2.trans_le hc1⟩, hu.2.le⟩

/-- **Inverse transform sampling.** If `U` is uniformly distributed on `(0, 1)`, then
`quantile μ U` has law `μ`. [panaretos2019], Section 1.2 ("Explicit solutions"), describes the
quantile function as the optimal map from a uniform random variable to a given law. The statement
differs from the source: it says only that the quantile function pushes the uniform law forward to
`μ` (not that this map is optimal), for every probability measure on `ℝ`. -/
@[main_result, cite panaretos2019 "Section 1.2 (arXiv v3)" (relation := adapted)]
theorem map_quantile_volume (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ) = μ := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    Measure.restrict_apply (measurable_quantile μ measurableSet_Iic), ← ofReal_cdf]
  have : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (cdf μ x) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun h ↦ ⟨h.2, (quantile_le_iff h.2).1 h.1⟩, fun h ↦ ⟨(quantile_le_iff h.1).2 h.2, h.1⟩⟩
  rw [this, volume_Ioo_inter_Iic (cdf_le_one μ x)]

end ProbabilityTheory

namespace OptimizationDynamics

alias _root_.ProbabilityTheory.inverseTransformSampling :=
  _root_.ProbabilityTheory.map_quantile_volume

end OptimizationDynamics
