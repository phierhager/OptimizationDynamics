/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinSolRegularity

/-! # Tests for Stein Solution Regularity (Non-Smooth `1`-Lipschitz Tests)

Instantiates `steinSol_abs_le_one` directly on the genuinely **non-smooth** `1`-Lipschitz
functions `h(x) = |x|` and `h(x) = max 0 x`, plus `stein_deriv_kernel_le_four` and
`mul_stdPhiBar_lt_stdPdf`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.Probability.SteinCLT
open OptimizationDynamics.Probability.SteinSolRegularity

namespace OptimizationDynamicsTest.Probability.SteinSolRegularity

/-- Unconditional `|f_h(w)| ≤ 1` for the **non-smooth** `1`-Lipschitz test `h(x) = |x|`. -/
theorem steinSol_abs_test_le_one (w : ℝ) :
    |steinSol (fun x ↦ |x|) w| ≤ 1 :=
  steinSol_abs_le_one (fun x y ↦ abs_abs_sub_abs_le_abs_sub x y) w

/-- Unconditional `|f_h(w)| ≤ 1` for the **non-smooth** hinge test `h(x) = max 0 x`. -/
theorem steinSol_hinge_test_le_one (w : ℝ) :
    |steinSol (fun x ↦ max 0 x) w| ≤ 1 :=
  steinSol_abs_le_one (fun x y ↦ by
    rw [max_comm 0 x, max_comm 0 y]; exact abs_max_sub_max_le_abs x y 0) w

/-- Exact Mills-ratio and derivative-kernel bounds at `w = 1` and `w = -2`. -/
theorem mills_and_kernel_checks :
    1 * stdPhiBar 1 < stdPdf 1 ∧
    0 < stdPdf (-2) + (-2) * stdPhi (-2) ∧
    2 * (stdPdf 1 - 1 * stdPhiBar 1) * (stdPdf 1 + 1 * stdPhi 1) / stdPdf 1 ≤ 4 :=
  ⟨mul_stdPhiBar_lt_stdPdf 1, stdPdf_add_mul_stdPhi_pos (-2), stein_deriv_kernel_le_four 1⟩

end OptimizationDynamicsTest.Probability.SteinSolRegularity
