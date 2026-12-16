/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le

Adapted from FixedPoint/Schauder/Limit.lean in lean4-fixed-point,
commit 5f650f00b1db63837a452696331a98ca886b94a8 (see [vule2026]).
Changes: project imports and namespaces; finite-dimensional fixed points use the pinned
harfe proof through `OptimizationDynamics.brouwer_fixedPoint`.
-/

module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Compactness turns approximate fixed points into an exact fixed point

The criterion uses only continuity on a compact metric domain. The map need not preserve
the domain. This is the final compactness step of the Schauder proof in [vule2026].
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {X : Type*} [MetricSpace X]

/-- If `f` is continuous on a compact set `s` and moves some point of `s` by less than `ε` for
every `ε > 0`, then `f` has a fixed point in `s`. -/
theorem exists_fixedPoint_of_forall_dist_lt {s : Set X} (hcomp : IsCompact s) {f : X → X}
    (hf : ContinuousOn f s) (happrox : ∀ ε > 0, ∃ x ∈ s, dist (f x) x < ε) :
    ∃ x ∈ s, f x = x := by
  choose x hxs hx using fun n : ℕ ↦ happrox _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  obtain ⟨a, has, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hxs
  have hfa : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (f a)) :=
    (hf a has).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ hxs _⟩)
  have hdist : Tendsto (fun k ↦ dist (f (x (φ k))) (x (φ k))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hx (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact ⟨a, has, dist_le_zero.1 (le_of_eq (tendsto_nhds_unique (hfa.dist hlim) hdist))⟩

end OptimizationDynamics
