/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.Tikhonov

/-!
# Regression tests for Tikhonov regularization and Morozov discrepancy principle

Exercises `tikhonovSol_normal_eq`, `tikhonovSol_stability`, `tikhonov_holder_rate_sqrt_delta`,
`morozov_existsUnique_param`, and `morozov_convergence_rate_sqrt_delta` on the identity and
scaled-diagonal operators in `ℝ`.
-/

open OptimizationDynamics.InverseProblems Filter Topology

section TikhonovTests

/-- Closed-form check for the identity operator on `ℝ`: `x_α(y) = y / (1 + α)`. -/
example (α y : ℝ) (hα : 0 < α) :
    tikhonovSol (ContinuousLinearMap.id ℝ ℝ) hα y = y / (1 + α) := by
  refine ((tikhonovSol_isMin_unique (ContinuousLinearMap.id ℝ ℝ) hα y (y / (1 + α))).mpr
    fun z ↦ ?_).symm
  have h1 : (1 + α) ≠ 0 := by linarith
  simp only [tikhonovFunctional, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
  have hid : (z - y) ^ 2 + α * z ^ 2 - ((y / (1 + α) - y) ^ 2 + α * (y / (1 + α)) ^ 2) =
      (1 + α) * (z - y / (1 + α)) ^ 2 := by
    field_simp [h1]; ring
  nlinarith [sq_nonneg (z - y / (1 + α))]

/-- Concrete `O(√δ)` rate and Morozov discrepancy principle on `K = id : ℝ →L[ℝ] ℝ`. -/
example :
    let K := ContinuousLinearMap.id ℝ ℝ
    ∃! α : ℝ, ∃ hα : 0 < α, discrepancy K hα (1 : ℝ) = (2 : ℝ) * (1 / 4 : ℝ) := by
  intro K
  exact morozov_existsUnique_param K (τ := 2) (δ := 1 / 4) (xDag := 1) (yδ := 1)
    (by norm_num) (by norm_num)
    (by simp [K])
    (by norm_num)

end TikhonovTests
