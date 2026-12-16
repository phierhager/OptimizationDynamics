/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.ContinuousMap.Compact

/-! # Arzelà–Ascoli for continuous maps with a common compact range

This corollary transfers the pinned bounded-continuous-map theorem through mathlib's
standard isometry equivalence. It supplies compactness in the usual continuous-map space.
-/

public section

open Set

/-- An equicontinuous family of continuous maps from a compact space, with values in a
common compact subset of a metric space, has compact closure in the standard map space. -/
@[main_result, folklore]
theorem ContinuousMap.isCompact_closure_range_of_equicontinuous
    {X E ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace E] {f : ι → C(X, E)} {s : Set E} (hs : IsCompact s)
    (hf : Equicontinuous (fun i ↦ ⇑(f i))) (hr : ∀ i x, f i x ∈ s) :
    IsCompact (closure (range f)) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X E
  have hb := BoundedContinuousFunction.arzela_ascoli s hs (range (fun i ↦ e (f i)))
    (fun g x hg ↦ by obtain ⟨i, rfl⟩ := hg; exact hr i x) ?_
  · have heq : range f = e.symm '' range (fun i ↦ e (f i)) := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e (f i), ⟨i, rfl⟩, e.symm_apply_apply _⟩
      · rintro ⟨g, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (e.symm_apply_apply _).symm⟩
    rw [heq]
    change IsCompact (closure (e.symm.toHomeomorph '' range (fun i ↦ e (f i))))
    rw [← e.symm.toHomeomorph.image_closure]
    exact hb.image e.symm.continuous
  · classical
    let pick (g : range (fun i ↦ e (f i))) : ι := g.2.choose
    have hpick (g : range (fun i ↦ e (f i))) : e (f (pick g)) = g := g.2.choose_spec
    have hi : Equicontinuous (fun i ↦ ⇑(e (f i))) := hf
    convert hi.comp pick using 1
    funext g x
    exact congrArg (fun h : BoundedContinuousFunction X E ↦ h x) (hpick g).symm
