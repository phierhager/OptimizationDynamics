/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Operator.Resolvent

/-!
# Yosida regularization through the existing resolvent API

The Yosida field has a reciprocal-parameter Lipschitz bound and is cocoercive, hence monotone.
At a graph-domain point its norm is bounded by the norm of every operator value there.
These estimates use the existing resolvent relation and do not assume a single-valued graph.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H} {J : H → H} {γ : ℝ}

/-- Subtracting the scaled Yosida field gives back the resolvent point. -/
theorem sub_smul_yosida (hγ : γ ≠ 0) (z : H) : z - γ • yosida γ J z = J z := by
  rw [yosida, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  abel

/-- Yosida values belong to the original graph at the shifted point. -/
theorem IsResolvent.yosida_mem_sub (hJ : A.IsResolvent γ J) (hγ : γ ≠ 0) (z : H) :
    yosida γ J z ∈ A (z - γ • yosida γ J z) := by
  rw [sub_smul_yosida hγ]
  exact hJ.yosida_mem hγ z

/-- **Yosida cocoercivity.** The regularized field is cocoercive with modulus `γ > 0`.
The original operator may have empty or multivalued fibers. -/
@[main_result, folklore]
theorem IsResolvent.cocoercive_yosida (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) (z w : H) :
    γ * ‖yosida γ J z - yosida γ J w‖ ^ 2 ≤
      ⟪yosida γ J z - yosida γ J w, z - w⟫_ℝ := by
  have h := hA (hJ.yosida_mem hγ.ne' z) (hJ.yosida_mem hγ.ne' w)
  have he : J z - J w = (z - w) - γ • (yosida γ J z - yosida γ J w) := by
    rw [← sub_smul_yosida (J := J) hγ.ne' z, ← sub_smul_yosida (J := J) hγ.ne' w]
    module
  rw [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- The everywhere-defined Yosida field is monotone. -/
theorem IsResolvent.isMonotone_yosida (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) : (ofFunction (yosida γ J)).IsMonotone := by
  rintro z w u v rfl rfl
  exact (mul_nonneg hγ.le (sq_nonneg _)).trans (hJ.cocoercive_yosida hA hγ z w)

/-- The Yosida field has the exact reciprocal-parameter global Lipschitz bound. -/
theorem IsResolvent.lipschitzWith_yosida (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) : LipschitzWith (Real.toNNReal γ⁻¹) (yosida γ J) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.coe_toNNReal _ (inv_pos.mpr hγ).le, dist_eq_norm, dist_eq_norm]
  exact hJ.norm_yosida_sub_le hA hγ z w

/-- At any domain point, every graph value uniformly bounds the regularized field. -/
theorem IsResolvent.norm_yosida_le (hJ : A.IsResolvent γ J) (hA : A.IsMonotone)
    (hγ : 0 < γ) {x u : H} (hu : u ∈ A x) : ‖yosida γ J x‖ ≤ ‖u‖ := by
  have h := hA (hJ.yosida_mem hγ.ne' x) hu
  have he : J x - x = -(γ • yosida γ J x) := by
    rw [← sub_smul_yosida (J := J) hγ.ne' x]
    abel
  rw [he, inner_neg_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq] at h
  have hsq : ‖yosida γ J x‖ ^ 2 ≤ ⟪u, yosida γ J x⟫_ℝ := by nlinarith
  by_cases hz : ‖yosida γ J x‖ = 0
  · rw [hz]
    exact norm_nonneg _
  have hpos : 0 < ‖yosida γ J x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  nlinarith [real_inner_le_norm u (yosida γ J x)]

end OptimizationDynamics.SetValuedOperator
