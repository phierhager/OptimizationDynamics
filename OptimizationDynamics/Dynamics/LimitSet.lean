/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import OptimizationDynamics.Meta.Provenance

/-!
# Limit sets of trajectories

This interface specializes Mathlib's omega limit to paths indexed by a filter.
Compact containment guarantees a nonempty limit set and attraction to every
open neighborhood of it.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {T X : Type*} [TopologicalSpace X] {l : Filter T} {x : T → X} {K : Set X}

/-- The limit set of a trajectory along a filter, including the omega-limit set
when the filter is `atTop`. -/
def trajectoryLimitSet (l : Filter T) (x : T → X) : Set X :=
  omegaLimit l (fun t (_ : Unit) ↦ x t) {()}

@[simp]
theorem mem_trajectoryLimitSet {p : X} :
    p ∈ trajectoryLimitSet l x ↔ MapClusterPt p l x :=
  mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _

theorem isClosed_trajectoryLimitSet (l : Filter T) (x : T → X) :
    IsClosed (trajectoryLimitSet l x) :=
  isClosed_omegaLimit _ _ _

theorem trajectoryLimitSet_nonempty [l.NeBot] (hK : IsCompact K)
    (hx : ∀ᶠ t in l, x t ∈ K) : (trajectoryLimitSet l x).Nonempty := by
  obtain ⟨p, _, hp⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr hx)
  exact ⟨p, mem_trajectoryLimitSet.mpr hp⟩

theorem trajectoryLimitSet_subset (hK : IsClosed K)
    (hx : ∀ᶠ t in l, x t ∈ K) : trajectoryLimitSet l x ⊆ K :=
  fun _ hp ↦ hK.mem_of_mapClusterPt (mem_trajectoryLimitSet.mp hp) hx

theorem isCompact_trajectoryLimitSet [T2Space X] (hK : IsCompact K)
    (hx : ∀ᶠ t in l, x t ∈ K) : IsCompact (trajectoryLimitSet l x) :=
  hK.of_isClosed_subset (isClosed_trajectoryLimitSet l x) (trajectoryLimitSet_subset hK.isClosed hx)

/-- A trajectory eventually contained in a compact set approaches its limit
set in the open-neighborhood sense. -/
theorem eventually_mem_of_trajectoryLimitSet_subset [T2Space X]
    (hK : IsCompact K) (hx : ∀ᶠ t in l, x t ∈ K) {U : Set X}
    (hU : IsOpen U) (hsub : trajectoryLimitSet l x ⊆ U) : ∀ᶠ t in l, x t ∈ U := by
  have hm := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    l (fun t (_ : Unit) ↦ x t) {()} hK (hx.mono fun _ ht _ _ ↦ ht) hU hsub
  exact hm.mono fun _ ht ↦ ht (mem_singleton ())

/-- **Metric attraction to the actual trajectory limit set.** Eventual compact containment
implies that distance to the existing limit set tends to zero, along any filter.
This differs from [paperlib2026q] by reusing `trajectoryLimitSet` and its open-neighborhood
attraction theorem, without a new cluster-set definition, properness, or sequence extraction. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem trajectoryLimitSet_inf_dist_tendsto {Y : Type*} [MetricSpace Y]
    {x : T → Y} {K : Set Y} (hK : IsCompact K) (hx : ∀ᶠ t in l, x t ∈ K) :
    Tendsto (fun t ↦ Metric.infDist (x t) (trajectoryLimitSet l x)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
    ha.trans_le Metric.infDist_nonneg, fun b hb ↦ ?_⟩
  exact eventually_mem_of_trajectoryLimitSet_subset hK hx
    (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
    (fun z hz ↦ by
      change Metric.infDist z (trajectoryLimitSet l x) < b
      rw [Metric.infDist_zero_of_mem hz]
      exact hb)

theorem trajectoryLimitSet_flow_eq {T : Type*} [TopologicalSpace T] [AddZero T]
    (l : Filter T) (ϕ : Flow T X) (p : X) :
    trajectoryLimitSet l (fun t ↦ ϕ t p) = omegaLimit l ϕ {p} := by
  ext q
  rw [mem_trajectoryLimitSet, mem_omegaLimit_singleton_iff_mapClusterPt]

/-- Compact containment and a vanishing one-step perturbation give an
invariant omega-limit set of the limiting continuous map. Both the forward
and the backward inclusion hold even if the limiting map is noninjective. -/
theorem image_trajectoryLimitSet_eq_of_dist_tendsto_zero {Y : Type*} [MetricSpace Y]
    {x : ℕ → Y} {K : Set Y} {F : Y → Y} (hK : IsCompact K)
    (hx : ∀ᶠ n in atTop, x n ∈ K) (hF : Continuous F)
    (herr : Tendsto (fun n ↦ dist (F (x n)) (x (n + 1))) atTop (𝓝 0)) :
    F '' trajectoryLimitSet atTop x = trajectoryLimitSet atTop x := by
  have hshift : trajectoryLimitSet atTop (fun n ↦ x (n + 1)) = trajectoryLimitSet atTop x := by
    ext p
    simp only [mem_trajectoryLimitSet, MapClusterPt]
    change ClusterPt p (map (x ∘ fun n : ℕ ↦ n + 1) atTop) ↔ _
    rw [← Filter.map_map, map_add_atTop_eq_nat]
  have hforward {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {p : Y}
      (hp : Tendsto x U (𝓝 p)) : Tendsto (fun n ↦ x (n + 1)) U (𝓝 (F p)) :=
    (hF.continuousAt.tendsto.comp hp).congr_dist (herr.mono_left hU)
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp (mem_trajectoryLimitSet.mp hq)
    rw [← hshift]
    exact mem_trajectoryLimitSet.mpr (mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, hforward hU hlim⟩)
  · intro p hp
    rw [← hshift] at hp
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp (mem_trajectoryLimitSet.mp hp)
    obtain ⟨q, -, hq⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (hU hx))
    obtain ⟨W, hWU, hW⟩ := mapClusterPt_iff_ultrafilter.mp hq
    have hWtop := hWU.trans hU
    exact ⟨q, mem_trajectoryLimitSet.mpr (mapClusterPt_iff_ultrafilter.mpr ⟨W, hWtop, hW⟩),
      tendsto_nhds_unique (hforward hWtop hW) (hlim.mono_left hWU)⟩

end OptimizationDynamics
