/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic

/-!
# Uniqueness for strictly monotone variational inequalities
-/

@[expose] public section

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict monotonicity of a dual-valued field on the feasible set. -/
def IsStrictlyMonotoneOn (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → 0 < (F x - F y) (x - y)

/-- A strictly monotone field has at most one Stampacchia solution. -/
theorem IsVISolution.eq_of_strictlyMonotone {F : E → StrongDual ℝ E} {s : Set E} {x y : E}
    (hx : IsVISolution F s x) (hy : IsVISolution F s y) (hF : IsStrictlyMonotoneOn F s) :
    x = y := by
  by_contra hne
  have h := hF hx.1 hy.1 hne
  have hxy := hx.2 hy.1
  have hyx := hy.2 hx.1
  rw [← neg_sub x y, map_neg] at hxy
  rw [sub_apply] at h
  linarith

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (IsStrictlyMonotoneOn)

namespace IsVISolution
export VI.IsVISolution (eq_of_strictlyMonotone)
end IsVISolution

end OptimizationDynamics
