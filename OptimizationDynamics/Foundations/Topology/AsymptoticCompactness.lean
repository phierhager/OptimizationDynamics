/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import OptimizationDynamics.Meta.Provenance

/-!
# Cauchy sequences approaching a compact set

Compactness supplies nearest points and a convergent subsequence. This yields an actual
limit in the compact set without completeness of the ambient metric space.
-/

public section

open Filter Set Topology

/-- **Compact attraction of a Cauchy sequence.** A Cauchy sequence whose distance to a
nonempty compact set tends to zero converges to a point of that set. Ambient completeness
and membership of the iterates in the compact set are unnecessary. -/
@[main_result, folklore]
theorem IsCompact.exists_tendsto_of_cauchySeq_of_tendsto_infDist_zero
    {X : Type*} [MetricSpace X] {C : Set X} (hC : IsCompact C) (hne : C.Nonempty)
    {x : ℕ → X} (hc : CauchySeq x)
    (hd : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0)) :
    ∃ z ∈ C, Tendsto x atTop (𝓝 z) := by
  choose y hy heq using fun n ↦ hC.exists_infDist_eq_dist hne (x n)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hC.tendsto_subseq hy
  have hdist : Tendsto (fun n ↦ dist ((y ∘ φ) n) ((x ∘ φ) n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_comm, ← heq] using hd.comp hφ.tendsto_atTop
  exact ⟨z, hz, tendsto_nhds_of_cauchySeq_of_subseq hc hφ.tendsto_atTop
    (hlim.congr_dist hdist)⟩
