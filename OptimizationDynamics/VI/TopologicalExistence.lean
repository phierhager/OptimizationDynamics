/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Topology.Semicontinuity.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan

/-!
# Compact-convex variational inequalities in topological vector spaces

Ky Fan's inequality gives a VI for linear pairings in any real topological vector space.
The topology may be a weak topology: only compactness of the domain and lower semicontinuity
of each displacement pairing are needed. Neither a norm, a topology on the dual, nor
finite-dimensionality is assumed. The normed continuous-dual interface is in `VI.Existence`.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Compact-convex VI existence** for an algebraic-dual field in any real topological vector
space. Lower semicontinuity of the displacement pairing is sufficient; a norm or a dual-space
topology is not required. This is the linear-pairing consequence of Ky Fan's inequality. -/
@[main_result, folklore]
theorem exists_linearPairing_vi {s : Set E} (hv : Convex ℝ s) (hc : IsCompact s)
    (hne : s.Nonempty) {F : E → Module.Dual ℝ E}
    (hl : ∀ y ∈ s, LowerSemicontinuousOn (fun x ↦ F x (x - y)) s) :
    ∃ x ∈ s, ∀ y ∈ s, 0 ≤ F x (y - x) := by
  obtain ⟨x, hx, h⟩ := Minimax.kyFan_inequality_of_concaveOn hne hc hv (r := 0) hl
    (fun x _ ↦ by
      refine ⟨hv, fun y _ z _ a b _ _ hab ↦ ?_⟩
      simp only [map_sub, map_add, map_smul, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ ↦ t * F x x) hab])
    (fun x _ ↦ by simp)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hxy := h y hy
  rw [map_sub] at hxy ⊢
  linarith

/-- Continuous displacement pairings give a variational-inequality solution on every nonempty
compact convex domain in an arbitrary real topological vector space. -/
theorem exists_linearPairing_vi_of_continuousOn {s : Set E} (hv : Convex ℝ s)
    (hc : IsCompact s) (hne : s.Nonempty) {F : E → Module.Dual ℝ E}
    (hf : ∀ y ∈ s, ContinuousOn (fun x ↦ F x (x - y)) s) :
    ∃ x ∈ s, ∀ y ∈ s, 0 ≤ F x (y - x) :=
  exists_linearPairing_vi hv hc hne fun y hy ↦ (hf y hy).lowerSemicontinuousOn

end OptimizationDynamics.VI
