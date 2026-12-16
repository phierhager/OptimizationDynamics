/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Sion

/-!
# General minimax interfaces

These interfaces reuse mathlib's proof of Sion's theorem. The equality needs compactness of
only the minimizing domain; the maximizing domain may be unbounded. Real costs are embedded
in the extended reals so that unbounded intermediate suprema are represented correctly.
Compactness of both domains additionally gives an attained real saddle point.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.Minimax

variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F] [AddCommGroup F]
  [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Sion's minimax theorem** [sion1958], via mathlib, for a densely ordered complete linear
order. This differs from the original real-valued statement by allowing an arbitrary such
codomain. Only the minimizing domain must be compact; the maximizing domain may be empty. -/
@[main_result, cite sion1958 "Theorem 3.4" (relation := adapted)]
theorem sion_minimax_order {β : Type*} [CompleteLinearOrder β] [DenselyOrdered β]
    {s : Set E} {t : Set F} {f : E → F → β}
    (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s) (ht : Convex ℝ t)
    (hl : ∀ y ∈ t, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hlq : ∀ y ∈ t, QuasiconvexOn ℝ s (fun x ↦ f x y))
    (hu : ∀ x ∈ s, UpperSemicontinuousOn (f x) t)
    (huq : ∀ x ∈ s, QuasiconcaveOn ℝ t (f x)) :
    (⨅ x ∈ s, ⨆ y ∈ t, f x y) = ⨆ y ∈ t, ⨅ x ∈ s, f x y :=
  Sion.minimax' hne hv hc hl hlq ht hu huq

/-- **Sion's minimax theorem** [sion1958] for real costs, with unbounded extrema interpreted in
the extended reals. This differs from the real-value presentation by retaining `±∞` when the
noncompact maximizing domain makes an intermediate extremum unbounded. -/
@[main_result, cite sion1958 "Theorem 3.4" (relation := adapted)]
theorem sion_minimax {s : Set E} {t : Set F} {f : E → F → ℝ}
    (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s) (ht : Convex ℝ t)
    (hl : ∀ y ∈ t, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hlq : ∀ y ∈ t, QuasiconvexOn ℝ s (fun x ↦ f x y))
    (hu : ∀ x ∈ s, UpperSemicontinuousOn (f x) t)
    (huq : ∀ x ∈ s, QuasiconcaveOn ℝ t (f x)) :
    (⨅ x ∈ s, ⨆ y ∈ t, (f x y : EReal)) = ⨆ y ∈ t, ⨅ x ∈ s, (f x y : EReal) := by
  refine sion_minimax_order hne hc hv ht (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuousOn (hl y hy)
      EReal.orderEmbedding.monotone
  · convert! (hlq y hy).monotone_comp EReal.orderEmbedding.monotone
  · exact continuous_coe_real_ereal.comp_upperSemicontinuousOn (hu x hx)
      EReal.orderEmbedding.monotone
  · convert! (huq x hx).monotone_comp EReal.orderEmbedding.monotone

/-- **Attained Sion minimax** [sion1958] for two nonempty compact convex domains.
This differs from the value-equality statement by returning the attaining real saddle point, using
semicontinuity and compactness as in mathlib's proof. -/
@[main_result, cite sion1958 "Theorem 3.4" (relation := adapted)]
theorem sion_exists_saddlePoint {s : Set E} {t : Set F} {f : E → F → ℝ}
    (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s)
    (htne : t.Nonempty) (htc : IsCompact t) (htv : Convex ℝ t)
    (hl : ∀ y ∈ t, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hlq : ∀ y ∈ t, QuasiconvexOn ℝ s (fun x ↦ f x y))
    (hu : ∀ x ∈ s, UpperSemicontinuousOn (f x) t)
    (huq : ∀ x ∈ s, QuasiconcaveOn ℝ t (f x)) :
    ∃ x ∈ s, ∃ y ∈ t, IsSaddlePointOn s t f x y :=
  Sion.exists_isSaddlePointOn hne hv hc hl hlq htv htne htc hu huq

end OptimizationDynamics.Minimax
