/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Pseudomonotone
import Mathlib.Analysis.Convex.Extrema
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.VI.WeakExistence

/-!
# Coercive VI existence on unbounded convex domains

An outward displacement pairing on the boundary of a ball excludes truncated VI solutions
from that boundary. A local VI on a convex domain is global, so a compact-truncation solution
extends to the whole, possibly unbounded domain. Norm-compact truncations cover continuous
fields in proper normed spaces. Weak compactness covers pairwise pseudomonotone
hemicontinuous fields in reflexive normed spaces of any dimension.
-/

@[expose] public section

open Set Filter Topology Metric

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized radial pairing tends to `+∞` along feasible points at growing distance
from `a`: for every real target, all sufficiently distant feasible points exceed it. -/
def IsPairingCoerciveOn (F : E → StrongDual ℝ E) (s : Set E) (a : E) : Prop :=
  ∀ c : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ dist x a → c ≤ F x (x - a) / dist x a

/-- Asymptotic pairing coercivity supplies a positive-radius sphere with strictly outward
pairing. The radius is constructed from the unit target and need not be provided separately. -/
theorem IsPairingCoerciveOn.exists_radius {F : E → StrongDual ℝ E} {s : Set E} {a : E}
    (h : IsPairingCoerciveOn F s a) :
    ∃ R > 0, ∀ x ∈ s, dist x a = R → 0 < F x (x - a) := by
  obtain ⟨R, hR⟩ := h 1
  have hpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨max R 1, hpos, fun x hx heq ↦ ?_⟩
  have hbound := hR x hx (by rw [heq]; exact le_max_left R 1)
  rw [heq, le_div_iff₀ hpos, one_mul] at hbound
  exact hpos.trans_le hbound

/-- A VI on the intersection with a neighborhood is already a VI on the entire convex domain.
The fixed continuous linear functional has a local, hence global, minimum. -/
theorem IsVISolution.of_inter_nhds {F : E → StrongDual ℝ E} {s t : Set E} {x : E}
    (h : IsVISolution F (s ∩ t) x) (hv : Convex ℝ s) (ht : t ∈ 𝓝 x) :
    IsVISolution F s x := by
  have hl : IsLocalMinOn (F x) s x := by
    change ∀ᶠ y in 𝓝[s] x, F x x ≤ F x y
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with y hys hyt
    exact sub_nonneg.mp (by simpa only [map_sub] using h.2 ⟨hys, hyt⟩)
  have hmin := IsMinOn.of_isLocalMinOn_of_convexOn h.1.1 hl ((F x).toLinearMap.convexOn hv)
  exact ⟨h.1.1, fun y hy ↦ by rw [map_sub]; exact sub_nonneg.mpr (hmin hy)⟩

/-- Strict outward pairing on a truncating sphere forces every truncated VI solution into
the open ball. The feasible anchor is an admissible comparison point. -/
theorem IsVISolution.mem_ball_of_boundary_outward {F : E → StrongDual ℝ E}
    {s : Set E} {a x : E} {R : ℝ} (h : IsVISolution F (s ∩ closedBall a R) x)
    (ha : a ∈ s) (hR : 0 < R)
    (hout : ∀ z ∈ s, dist z a = R → 0 < F z (z - a)) : x ∈ ball a R := by
  change dist x a < R
  apply lt_of_le_of_ne h.1.2
  intro heq
  have hpos := hout x h.1.1 heq
  have hneg := h.2 ⟨ha, mem_closedBall_self hR.le⟩
  simp only [map_sub] at hpos hneg
  linarith

/-- Compact norm truncation and strict outward pairing give a VI solution on the whole convex
domain. Continuity of the field is needed only on the compact truncated domain. -/
@[main_result, folklore]
theorem exists_isVISolution_of_compact_truncation {s : Set E} (hv : Convex ℝ s)
    {a : E} (ha : a ∈ s) {R : ℝ} (hR : 0 < R)
    (hc : IsCompact (s ∩ closedBall a R)) {F : E → StrongDual ℝ E}
    (hf : ContinuousOn F (s ∩ closedBall a R))
    (hout : ∀ z ∈ s, dist z a = R → 0 < F z (z - a)) : ∃ x, IsVISolution F s x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_continuousOn (hv.inter (convex_closedBall a R))
    hc ⟨a, ha, mem_closedBall_self hR.le⟩ hf
  have hball := hx.mem_ball_of_boundary_outward ha hR hout
  exact ⟨x, hx.of_inter_nhds hv
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)⟩

/-- A continuous coercive field on a nonempty closed convex domain in a proper real normed
space has a VI solution, even when the domain is unbounded. No monotonicity is required. -/
@[main_result, folklore]
theorem exists_isVISolution_of_coercive_proper [ProperSpace E] {s : Set E}
    (hv : Convex ℝ s) (hs : IsClosed s) {a : E} (ha : a ∈ s) {R : ℝ} (hR : 0 < R)
    {F : E → StrongDual ℝ E} (hf : ContinuousOn F s)
    (hout : ∀ z ∈ s, dist z a = R → 0 < F z (z - a)) : ∃ x, IsVISolution F s x :=
  exists_isVISolution_of_compact_truncation hv ha hR
    ((isCompact_closedBall a R).of_isClosed_subset (hs.inter isClosed_closedBall)
      inter_subset_right) (hf.mono inter_subset_left) hout

/-- A pairwise pseudomonotone hemicontinuous field on a closed convex domain in a reflexive
real normed space has a VI solution under strict outward pairing on one positive-radius sphere. -/
@[main_result, folklore]
theorem exists_isVISolution_of_coercive_reflexive_of_pseudomonotone [NormedSpace.IsReflexive ℝ E]
    {s : Set E} (hv : Convex ℝ s) (hs : IsClosed s) {a : E} (ha : a ∈ s)
    {R : ℝ} (hR : 0 < R) {F : E → StrongDual ℝ E}
    (hp : IsPseudomonotoneOn F s) (hh : IsHemicontinuousOn F s)
    (hout : ∀ z ∈ s, dist z a = R → 0 < F z (z - a)) : ∃ x, IsVISolution F s x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_reflexive_of_pseudomonotone
    (hv.inter (convex_closedBall a R))
    ⟨a, ha, mem_closedBall_self hR.le⟩ (hs.inter isClosed_closedBall)
    (isBounded_closedBall.subset inter_subset_right) (fun z hz y hy ↦ hp hz.1 hy.1)
    (fun z hz y hy ↦ hh hz.1 hy.1)
  have hball := hx.mem_ball_of_boundary_outward ha hR hout
  exact ⟨x, hx.of_inter_nhds hv
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)⟩

/-- A monotone hemicontinuous coercive field on a closed convex domain in a reflexive real
normed space has a VI solution. Only a strict outward pairing on one sphere is required. -/
@[main_result, folklore]
theorem exists_isVISolution_of_coercive_reflexive [NormedSpace.IsReflexive ℝ E]
    {s : Set E} (hv : Convex ℝ s) (hs : IsClosed s) {a : E} (ha : a ∈ s)
    {R : ℝ} (hR : 0 < R) {F : E → StrongDual ℝ E}
    (hm : IsMonotoneOn F s) (hh : IsHemicontinuousOn F s)
    (hout : ∀ z ∈ s, dist z a = R → 0 < F z (z - a)) : ∃ x, IsVISolution F s x :=
  exists_isVISolution_of_coercive_reflexive_of_pseudomonotone hv hs ha hR
    hm.isPseudomonotoneOn hh hout

/-- A continuous asymptotically pairing-coercive field has a VI solution on every closed
convex domain of a proper real normed space containing its anchor. -/
@[main_result, folklore]
theorem exists_isVISolution_of_pairingCoercive_proper [ProperSpace E] {s : Set E}
    (hv : Convex ℝ s) (hs : IsClosed s) {a : E} (ha : a ∈ s) {F : E → StrongDual ℝ E}
    (hf : ContinuousOn F s) (hco : IsPairingCoerciveOn F s a) :
    ∃ x, IsVISolution F s x := by
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  exact exists_isVISolution_of_coercive_proper hv hs ha hR hf hout

/-- A monotone hemicontinuous asymptotically pairing-coercive field has a VI solution on a
closed convex domain of any reflexive real normed space containing its anchor. -/
@[main_result, folklore]
theorem exists_isVISolution_of_pairingCoercive_reflexive [NormedSpace.IsReflexive ℝ E]
    {s : Set E} (hv : Convex ℝ s) (hs : IsClosed s) {a : E} (ha : a ∈ s)
    {F : E → StrongDual ℝ E} (hm : IsMonotoneOn F s) (hh : IsHemicontinuousOn F s)
    (hco : IsPairingCoerciveOn F s a) : ∃ x, IsVISolution F s x := by
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  exact exists_isVISolution_of_coercive_reflexive hv hs ha hR hm hh hout

/-- Asymptotic pairing coercivity gives a VI solution for pairwise pseudomonotone
hemicontinuous fields on closed convex domains of arbitrary reflexive real normed spaces. -/
@[main_result, folklore]
theorem exists_isVISolution_of_pairingCoercive_reflexive_of_pseudomonotone
    [NormedSpace.IsReflexive ℝ E] {s : Set E} (hv : Convex ℝ s) (hs : IsClosed s)
    {a : E} (ha : a ∈ s) {F : E → StrongDual ℝ E} (hp : IsPseudomonotoneOn F s)
    (hh : IsHemicontinuousOn F s) (hco : IsPairingCoerciveOn F s a) :
    ∃ x, IsVISolution F s x := by
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  exact exists_isVISolution_of_coercive_reflexive_of_pseudomonotone hv hs ha hR hp hh hout

end OptimizationDynamics.VI
