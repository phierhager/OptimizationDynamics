/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import FixedPointTheorems.kakutani
import OptimizationDynamics.Meta.Provenance

/-!
# Finite-dimensional fixed-point interfaces

Ambient-space statements of Brouwer and Kakutani, using `ContinuousOn`, `MapsTo`, and the
closed graph of a correspondence on its actual domain. The proofs use the pinned, audited
MIT-licensed library [harfe2026], without assuming an approximate or exact fixed point.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Brouwer's fixed-point theorem** for a nonempty compact convex domain. This differs from
[harfe2026] by taking an ambient map continuous only on its domain, rather than a continuous
subtype self-map. -/
@[main_result, cite harfe2026 "brouwer.lean, brouwer_fixed_point" (relation := adapted)]
theorem brouwer_fixedPoint {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s)
    (hne : s.Nonempty) {f : E → E} (hmaps : MapsTo f s s) (hf : ContinuousOn f s) :
    ∃ x ∈ s, f x = x := by
  let g : C(s, s) := ⟨fun x ↦ ⟨f x, hmaps x.property⟩, hf.domRestrict.subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point s hconv hcomp hne g
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

/-- **Kakutani's fixed-point theorem** for nonempty convex values in a nonempty compact convex
finite-dimensional domain. Closedness is required only for the graph over that domain.
This differs from [harfe2026] by presenting the correspondence and its fixed point in the
ambient space. Compact values follow from the closed graph and the compact domain. -/
@[main_result, cite harfe2026 "kakutani.lean, kakutani_fixed_point" (relation := adapted)]
theorem kakutani_fixedPoint {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s)
    (hne : s.Nonempty) {F : E → Set E}
    (hgraph : IsClosed {z : s × E | z.2 ∈ F z.1})
    (hmaps : ∀ x ∈ s, F x ⊆ s) (hvalues : ∀ x ∈ s, Convex ℝ (F x))
    (hnonempty : ∀ x ∈ s, (F x).Nonempty) : ∃ x ∈ s, x ∈ F x := by
  obtain ⟨x, hx⟩ := kakutani_fixed_point s hconv hcomp hne (fun x ↦ F x) hgraph
    (fun x ↦ ⟨hmaps x x.property, hvalues x x.property, hnonempty x x.property⟩)
  exact ⟨x, x.property, hx⟩

end OptimizationDynamics
