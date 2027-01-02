/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinWassersteinUncond

/-! # Tests for Unconditional Stein Solution Derivative & Regularity Bounds

Instantiates `steinSol_deriv_abs_le_four`, `steinL_diff_le`, `steinR_diff_le`, and the
exact kernel weight bounds directly on the genuinely **non-smooth** `1`-Lipschitz functions
`h(x) = |x|` and `h(x) = max 0 x`.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open OptimizationDynamics.Probability.SteinCLT
open OptimizationDynamics.Probability.SteinSolRegularity
open OptimizationDynamics.Probability.SteinWassersteinUncond

namespace OptimizationDynamicsTest.Probability.SteinWassersteinUncond

/-- Unconditional `|f_h'(w)| ≤ 4` for the **non-smooth** `1`-Lipschitz test `h(x) = |x|`. -/
theorem steinSol_abs_deriv_le_four (w : ℝ) :
    |w * steinSol (fun x ↦ |x|) w +
      (|w| - ∫ z : ℝ, |z| ∂(gaussianReal 0 1))| ≤ 4 :=
  steinSol_deriv_abs_le_four (fun u v ↦ abs_abs_sub_abs_le_abs_sub u v) w

/-- Unconditional `|f_h'(w)| ≤ 4` for the **non-smooth** hinge test `h(x) = max 0 x`. -/
theorem steinSol_hinge_deriv_le_four (w : ℝ) :
    |w * steinSol (fun x ↦ max 0 x) w +
      (max 0 w - ∫ z : ℝ, max 0 z ∂(gaussianReal 0 1))| ≤ 4 :=
  steinSol_deriv_abs_le_four (fun u v ↦ by
    rw [max_comm 0 u, max_comm 0 v]; exact abs_max_sub_max_le_abs u v 0) w

/-- Exact `1`-Lipschitz difference bounds for `steinL` and `steinR` on `h(x) = |x|`. -/
theorem steinLR_abs_diff_check :
    |steinL (fun x ↦ |x|) 2 - steinL (fun x ↦ |x|) 1| ≤ stdPhi 2 ∧
    |steinR (fun x ↦ |x|) 2 - steinR (fun x ↦ |x|) 1| ≤ stdPhiBar 1 :=
  ⟨by have h := steinL_diff_le (h := fun x ↦ |x|)
        (fun u v ↦ abs_abs_sub_abs_le_abs_sub u v) (by norm_num : (1 : ℝ) ≤ 2)
      norm_num at h; exact h,
   by have h := steinR_diff_le (h := fun x ↦ |x|)
        (fun u v ↦ abs_abs_sub_abs_le_abs_sub u v) (by norm_num : (1 : ℝ) ≤ 2)
      norm_num at h; exact h⟩

/-- Uniform smooth kernel bounds at `w = 1/2` and `w = 3`. -/
theorem kernel_weight_bounds_check :
    (0 < steinA (1 / 2) ∧ steinA (1 / 2) ≤ 1) ∧
    steinB 3 * stdPhiBar 3 ≤ 3 :=
  ⟨steinA_mem_Ioc (by norm_num), steinB_mul_stdPhiBar_le (by norm_num)⟩

end OptimizationDynamicsTest.Probability.SteinWassersteinUncond
