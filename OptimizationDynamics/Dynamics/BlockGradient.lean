/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/BlockDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026v]).
Changes: existing PiLp coordinates and single, without an additional block-family object.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
import OptimizationDynamics.Meta.Provenance

/-! # Actual finite-block gradient updates and sampled trajectories -/

@[expose] public section

namespace OptimizationDynamics

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Update precisely the sampled block, using its own step size. This differs from
[paperlib2026v] by using mathlib's existing `PiLp` and `single` directly instead of an
additional orthogonal-block predicate, block embeddings, or adjoint projections. -/
@[cite paperlib2026v (relation := adapted)]
noncomputable def blockGradientStep (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (i : ι) (x : PiLp 2 E) : PiLp 2 E :=
  x - PiLp.single 2 i ((L i)⁻¹ • g x i)

/-- The actual path driven by the sampled block indices. This differs from [paperlib2026v]
by using the ordinary finite product and no supplied trajectory or update oracle. -/
@[cite paperlib2026v (relation := adapted)]
noncomputable def blockGradient (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E)
    (ω : ℕ → ι) : ℕ → PiLp 2 E
  | 0 => x₀
  | n + 1 => blockGradientStep L g (ω n) (blockGradient L g x₀ ω n)

/-- The sampled path starts at the supplied initial point. -/
@[simp]
theorem blockGradient_zero (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E)
    (ω : ℕ → ι) : blockGradient L g x₀ ω 0 = x₀ := rfl

/-- Successive sampled iterates perform the actual selected block-gradient step. -/
theorem blockGradient_succ (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E)
    (ω : ℕ → ι) (n : ℕ) :
    blockGradient L g x₀ ω (n + 1) =
      blockGradientStep L g (ω n) (blockGradient L g x₀ ω n) := rfl

/-- The selected coordinate uses the actual partial gradient. -/
@[simp]
theorem blockGradientStep_apply_same (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (i : ι) (x : PiLp 2 E) :
    blockGradientStep L g i x i = x i - (L i)⁻¹ • g x i := by
  change x i - (Pi.single i ((L i)⁻¹ • g x i)) i = _
  rw [Pi.single_eq_same]

/-- Other coordinates are preserved by the actual selected-block update. -/
theorem blockGradientStep_apply_of_ne (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    {i j : ι} (hji : j ≠ i) (x : PiLp 2 E) : blockGradientStep L g i x j = x j := by
  change x j - (Pi.single i ((L i)⁻¹ • g x i)) j = x j
  rw [Pi.single_eq_of_ne hji, sub_zero]

end OptimizationDynamics
