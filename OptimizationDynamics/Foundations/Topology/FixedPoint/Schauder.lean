/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le

Adapted from FixedPoint/Schauder/Projection.lean in lean4-fixed-point,
commit 5f650f00b1db63837a452696331a98ca886b94a8 (see [vule2026]).
Changes: project imports and namespaces; finite-dimensional fixed points use the pinned
harfe proof through `OptimizationDynamics.brouwer_fixedPoint`.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Foundations.Topology.FixedPoint.Approximate
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteHull
import OptimizationDynamics.Foundations.Topology.FixedPoint.Projection
import OptimizationDynamics.Meta.Provenance

/-!
# Schauder's fixed-point theorem

Finite ε-nets and the continuous projection onto their convex hull give approximate fixed
points by Brouwer in finite-dimensional spans. Compactness gives an exact fixed point.
No finite-dimensionality or completeness of the ambient normed space is assumed.

This ports the projection proof of [vule2026], using the audited [harfe2026] Brouwer proof.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

open SchauderProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every `ε > 0`, a map that is continuous on a nonempty compact convex set `s` of a real
normed space and maps `s` into itself moves some point of `s` by less than `ε`. -/
theorem schauder_exists_dist_lt {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s)
    (hne : s.Nonempty)
    {f : E → E} (hmaps : MapsTo f s s) (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ s, dist (f x) x < ε := by
  obtain ⟨t, hts, hcov⟩ := exists_finset_cover hcomp hε
  have htne : (t : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨c, hc, -⟩ := hcov x hx
    exact ⟨c, hc⟩
  have hK : convexHull ℝ (t : Set E) ⊆ s := convexHull_min hts hconv
  -- Schauder's projection onto the convex hull of `t`
  let P := blend t ε id
  obtain ⟨x, hx, hPx⟩ := brouwer_fixedPoint_convexHull t.finite_toSet htne
    (f := P ∘ f) (fun x hx ↦ blend_id_mem_convexHull (hcov _ (hmaps (hK hx))))
    ((continuousOn_blend _ ε id).comp (hf.mono hK) fun x hx ↦ hcov _ (hmaps (hK hx)))
  refine ⟨x, hK hx, ?_⟩
  have hlt := dist_blend_id_lt (hcov _ (hmaps (hK hx)))
  rw [show blend t ε id (f x) = x from hPx, dist_comm] at hlt
  exact hlt

/-- **Schauder's fixed-point theorem**, proved through Schauder's projection as in [vule2026]:
in a real normed space, a map that is continuous on a nonempty compact convex set `s` and maps
`s` into itself has a fixed point in `s`. -/
@[main_result, cite vule2026 "Schauder/Projection.lean, exists_fixedPoint"]
theorem schauder_fixedPoint {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s)
    (hne : s.Nonempty) {f : E → E} (hmaps : MapsTo f s s) (hf : ContinuousOn f s) :
    ∃ x ∈ s, f x = x :=
  exists_fixedPoint_of_forall_dist_lt hcomp hf fun _ hε ↦
    schauder_exists_dist_lt hconv hcomp hne hmaps hf hε

end OptimizationDynamics
