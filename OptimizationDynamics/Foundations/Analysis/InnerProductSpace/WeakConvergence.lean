/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# Weak convergence in a Hilbert space

In a real Hilbert space, weak convergence (convergence in `WeakSpace ℝ E`) is convergence of all
inner products `⟪x_i, v⟫ → ⟪a, v⟫`: every continuous linear functional is `⟪v, ·⟫` for some `v`
(Riesz representation, `InnerProductSpace.toDual`).

## Main results

* `tendsto_toWeakSpace_iff_forall_tendsto_inner`.

Intended for upstreaming (next to `Mathlib.Analysis.InnerProductSpace.Dual`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {l : Filter α} {f : α → E} {a : E}

/-- In a real Hilbert space, weak convergence is convergence of all inner products. -/
theorem tendsto_toWeakSpace_iff_forall_tendsto_inner :
    Tendsto (fun i ↦ toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a)) ↔
      ∀ v, Tendsto (fun i ↦ ⟪f i, v⟫_ℝ) l (𝓝 ⟪a, v⟫_ℝ) := by
  rw [tendsto_toWeakSpace_iff]
  refine ⟨fun h v ↦ ?_, fun h g ↦ ?_⟩
  · simpa only [innerSL_apply_apply, real_inner_comm v] using h (innerSL ℝ v)
  · set v := (InnerProductSpace.toDual ℝ E).symm g
    have hg : ∀ x, g x = ⟪x, v⟫_ℝ := fun x ↦ by
      rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply.symm
    simp only [hg]
    exact h v
