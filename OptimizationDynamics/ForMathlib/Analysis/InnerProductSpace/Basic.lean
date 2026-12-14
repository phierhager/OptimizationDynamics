/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The squared norm along a segment

In a real inner product space, the squared norm of an affine combination satisfies
`‖a • x + b • y‖² = a ‖x‖² + b ‖y‖² - a b ‖x - y‖²` whenever `a + b = 1`: the squared norm is
convex along segments with the exact defect `a b ‖x - y‖²`. Mathlib uses this identity privately
in `Mathlib.Analysis.Convex.Strong`; this file states it for reuse. Intended for upstreaming.
-/

public section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared norm of an affine combination: for `a + b = 1`,
`‖a • x + b • y‖² = a ‖x‖² + b ‖y‖² - a b ‖x - y‖²`. -/
theorem norm_smul_add_smul_sq_of_add_eq_one {a b : ℝ} (hab : a + b = 1) (x y : F) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- The squared norm along a segment: `‖(1 - t) • x + t • y‖² = (1 - t) ‖x‖² + t ‖y‖² -
t (1 - t) ‖x - y‖²`. -/
theorem norm_sub_smul_add_smul_sq (t : ℝ) (x y : F) :
    ‖(1 - t) • x + t • y‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_smul_add_smul_sq_of_add_eq_one (sub_add_cancel 1 t), mul_comm (1 - t) t]
