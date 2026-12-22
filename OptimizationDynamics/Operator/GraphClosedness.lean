/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance

/-!
# Strong–weak sequential closedness of maximal monotone graphs

The proof combines weak boundedness with the defining maximality test. It uses the existing
weak-space calculus and requires no finite-dimensionality or global boundedness of the graph.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H}

/-- **Strong–weak graph closedness.** If the inputs converge in norm and the operator values
converge weakly, their limits still belong to a maximal monotone graph. -/
@[main_result, folklore]
theorem IsMaximallyMonotone.mem_of_tendsto_of_tendsto_toWeakSpace
    (hA : A.IsMaximallyMonotone) {x u : ℕ → H} {a b : H}
    (hx : Tendsto x atTop (𝓝 a))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H b)))
    (hmem : ∀ n, u n ∈ A (x n)) : b ∈ A a := by
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto_toWeakSpace hu).exists_norm_le
  apply hA.mem_of_related
  intro y v hv
  have hsmall : Tendsto (fun n ↦ ⟪u n - v, x n - a⟫_ℝ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ (C + ‖v‖) * ‖x n - a‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self, norm_zero, mul_zero] using (hx.sub_const a).norm.const_mul (C + ‖v‖)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards with n
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (hC _ (mem_range_self n)) le_rfl)) (norm_nonneg _))
  have hweak : Tendsto (fun n ↦ ⟪u n, a - y⟫_ℝ) atTop (𝓝 ⟪b, a - y⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm (a - y)] using
      tendsto_toWeakSpace_iff.mp hu (innerSL ℝ (a - y))
  have he (n : ℕ) : ⟪u n - v, x n - y⟫_ℝ =
      ⟪u n - v, x n - a⟫_ℝ + (⟪u n, a - y⟫_ℝ - ⟪v, a - y⟫_ℝ) := by
    rw [← inner_sub_left, ← inner_add_right, sub_add_sub_cancel]
  have hlim : Tendsto (fun n ↦ ⟪u n - v, x n - y⟫_ℝ) atTop (𝓝 ⟪b - v, a - y⟫_ℝ) := by
    simp_rw [he]
    simpa only [zero_add, inner_sub_left] using hsmall.add (hweak.sub_const ⟪v, a - y⟫_ℝ)
  exact ge_of_tendsto' hlim fun n ↦ hA.isMonotone (hmem n) hv

end OptimizationDynamics.SetValuedOperator
