/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.ForMathlib.Analysis.Convex.KKM

/-!
# Ky Fan's minimax inequality

On a nonempty compact convex set of an arbitrary real topological vector space, a bifunction
that is lower semicontinuous in its first argument and quasiconcave in its second has a point
whose entire row is bounded above by any common upper bound on the diagonal. Continuity or
quasiconvexity in the first argument is not required. The proof uses the KKM intersection theorem
and closedness relative to the compact domain, so no Hausdorff assumption is needed.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.Minimax

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Ky Fan's inequality** with convex strict upper sections at the chosen threshold. This
differs from [fan1972] by using only convexity of the strict upper section at `r`, rather than
quasiconcavity at every level, and by writing the diagonal bound as an arbitrary real `r`. -/
@[main_result, cite fan1972 "pp. 103–113" (relation := adapted)]
theorem kyFan_inequality_of_convex_gt {s : Set E} (hne : s.Nonempty) (hc : IsCompact s)
    (hv : Convex ℝ s) {f : E → E → ℝ} {r : ℝ}
    (hl : ∀ y ∈ s, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hpos : ∀ x ∈ s, Convex ℝ {y ∈ s | r < f x y})
    (hd : ∀ x ∈ s, f x x ≤ r) : ∃ x ∈ s, ∀ y ∈ s, f x y ≤ r := by
  have hKKM : KKM.IsKKMMap ((↑) : s → E) (fun y ↦ {x | f x y ≤ r}) := by
    intro J x hx
    have hxs : x ∈ s :=
      convexHull_min (by rintro _ ⟨y, -, rfl⟩; exact y.property) hv hx
    by_contra hn
    have hsub : ((↑) : s → E) '' (J : Set s) ⊆ {y ∈ s | r < f x y} := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y.property, lt_of_not_ge fun hle ↦ ?_⟩
      exact hn (mem_iUnion₂.mpr ⟨y, hy, hle⟩)
    exact (not_lt_of_ge (hd x hxs)) (convexHull_min hsub (hpos x hxs) hx).2
  obtain ⟨x, hxs, hx⟩ := hKKM.exists_mem_forall_mem (fun y ↦ y.property) hne hc hv fun y ↦ by
    exact (lowerSemicontinuous_restrict_iff.mpr (hl y y.property)).isClosed_preimage r
  exact ⟨x, hxs, fun y hy ↦ hx ⟨y, hy⟩⟩

/-- **Ky Fan's minimax inequality** [fan1972]: a lower-semicontinuous/quasiconcave bifunction
on a compact convex set has a row bounded above by a common diagonal bound. This differs from
the supremum form of the inequality by taking any real diagonal upper bound `r` as input. -/
@[main_result, cite fan1972 "pp. 103–113" (relation := adapted)]
theorem kyFan_inequality {s : Set E} (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s)
    {f : E → E → ℝ} {r : ℝ}
    (hl : ∀ y ∈ s, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hq : ∀ x ∈ s, QuasiconcaveOn ℝ s (f x)) (hd : ∀ x ∈ s, f x x ≤ r) :
    ∃ x ∈ s, ∀ y ∈ s, f x y ≤ r :=
  kyFan_inequality_of_convex_gt hne hc hv hl (fun x hx ↦ (hq x hx).convex_gt r) hd

/-- Concavity of the second argument is sufficient for Ky Fan's minimax inequality. -/
theorem kyFan_inequality_of_concaveOn {s : Set E} (hne : s.Nonempty) (hc : IsCompact s)
    (hv : Convex ℝ s) {f : E → E → ℝ} {r : ℝ}
    (hl : ∀ y ∈ s, LowerSemicontinuousOn (fun x ↦ f x y) s)
    (hq : ∀ x ∈ s, ConcaveOn ℝ s (f x)) (hd : ∀ x ∈ s, f x x ≤ r) :
    ∃ x ∈ s, ∀ y ∈ s, f x y ≤ r :=
  kyFan_inequality hne hc hv hl (fun x hx ↦ (hq x hx).quasiconcaveOn) hd

end OptimizationDynamics.Minimax
