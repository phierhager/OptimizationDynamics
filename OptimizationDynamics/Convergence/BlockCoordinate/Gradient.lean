/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/BlockDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026v]).
Changes: actual PiLp slices and the shared derivative descent lemma; no parallel
block smoothness or orthogonal-family predicate.
-/

module

public import OptimizationDynamics.Dynamics.BlockGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OptimizationDynamics.Operator.BlockSmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Actual coordinate-gradient decrease from blockwise derivative regularity -/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- The actual selected-block gradient step decreases the objective by the squared
partial gradient divided by twice its block Lipschitz constant. This differs from
[paperlib2026v] by deriving the model from the shared descent lemma on the actual slice
of mathlib's finite product with its ℓ² norm, without an additional block-family object. -/
@[main_result, cite paperlib2026v (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Actual selected-block objective decrease by partial gradient squared over 2Lᵢ")]
theorem blockGradientStep_objective_le {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (i : ι) (x : PiLp 2 E) :
    f (blockGradientStep L g i x) ≤ f x - (2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by
  have hmodel := blockGradient_slice_objective_le hF (fun j ↦ (hL j).le) hLip i x
    (-((L i)⁻¹ • g x i))
  rw [PiLp.single_neg, ← sub_eq_add_neg] at hmodel
  change f (blockGradientStep L g i x) ≤ _ at hmodel
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hL i).le), mul_pow] at hmodel
  have halg : -(L i)⁻¹ * ‖g x i‖ ^ 2 + L i * ((L i)⁻¹ ^ 2 * ‖g x i‖ ^ 2) / 2 =
      -(2 * L i)⁻¹ * ‖g x i‖ ^ 2 := by field_simp; ring
  linarith only [hmodel, halg]

end OptimizationDynamics
