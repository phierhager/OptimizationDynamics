/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Parameter-dependent image correspondences

A continuous parameter-dependent map sends a fixed choice set to a lower hemicontinuous
correspondence. Compactness of that choice set also gives compact values and upper
hemicontinuity, without requiring the union of the images to be bounded or compact.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.Correspondence

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (C : Set Z) (g : X × Z → Y)

/-- The images of a fixed choice set under a parameter-dependent map. -/
def parametricImage (x : X) : Set Y := (fun z ↦ g (x, z)) '' C

/-- Continuous parameter-dependent images of a fixed set are lower hemicontinuous. -/
@[main_result, folklore]
theorem lowerHemicontinuous_parametricImage (hg : Continuous g) :
    LowerHemicontinuous (parametricImage C g) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, ⟨z, hz, rfl⟩, hy⟩
  have hev := ((hg.comp (continuous_id.prodMk continuous_const)).tendsto x).eventually
    (hU.mem_nhds hy)
  filter_upwards [hev] with p hp
  exact ⟨g (p, z), ⟨z, hz, rfl⟩, hp⟩

/-- Continuous parameter-dependent images of a fixed compact set are upper hemicontinuous. -/
@[main_result, folklore]
theorem upperHemicontinuous_parametricImage (hC : IsCompact C) (hg : Continuous g) :
    UpperHemicontinuous (parametricImage C g) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x U hU hsub
  have htube : {x} ×ˢ C ⊆ g ⁻¹' U := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    change p = x at hp
    subst p
    exact hsub ⟨z, hz, rfl⟩
  obtain ⟨V, W, hV, _, hxV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hU.preimage hg) htube
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with p hp
  rintro y ⟨z, hz, rfl⟩
  exact hVW ⟨hp, hCW hz⟩

/-- Each continuous image of a fixed compact choice set is compact. -/
theorem isCompact_parametricImage (hC : IsCompact C) (hg : Continuous g) (x : X) :
    IsCompact (parametricImage C g x) :=
  hC.image (hg.comp (continuous_const.prodMk continuous_id))

/-- **Closed-graph compact-bound criterion.** A correspondence with a closed graph is upper
hemicontinuous at any point where its nearby values lie in a fixed compact set. The proof
uses a compact tube and does not replace compactness by sequential compactness. -/
@[main_result, folklore]
theorem upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact
    {F : X → Set Y} {x : X} {K : Set Y}
    (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) (hK : IsCompact K)
    (hbound : ∀ᶠ y in 𝓝 x, F y ⊆ K) : UpperHemicontinuousAt F x := by
  apply UpperHemicontinuousAt.of_forall_isOpen
  intro V hV hsub
  have hbad : IsCompact (K \ V) := hK.inter_right hV.isClosed_compl
  have hprod : {x} ×ˢ (K \ V) ⊆ {p : X × Y | p.2 ∈ F p.1}ᶜ := by
    rintro ⟨y, η⟩ ⟨hy, _, hη⟩ hmem
    have hyx : y = x := mem_singleton_iff.mp hy
    exact hη (hsub (hyx ▸ hmem))
  obtain ⟨U, W, hU, _, hxU, hbadW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hbad hgraph.isOpen_compl hprod
  filter_upwards [hbound, hU.mem_nhds (hxU (mem_singleton x))] with y hy hyU
  intro η hη
  by_contra hnot
  have hnotgraph : (y, η) ∉ {p : X × Y | p.2 ∈ F p.1} :=
    hUW ⟨hyU, hbadW ⟨hy hη, hnot⟩⟩
  exact hnotgraph hη

end OptimizationDynamics.Correspondence
