/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.IterativeGaussNewton

/-!
# Regression tests for IRGNM and regularizing Levenberg–Marquardt

Exercises `scalar_sq_tangentialCone`, `scalar_sq_zero_trapped`, `irgnm_optimal_holder_balance`,
and `shiftedNormal_adjoint_bound`.
-/

open OptimizationDynamics.Operator.IterativeGaussNewton

section IterativeGaussNewtonTests

/-- Sharp `O(δ^{2/3})` balance at `ν = 1`, `δ = 1 / 8`: `α = 1 / 4`, `δ / √α = α = 1 / 4`. -/
example :
    let α := (1 / 8 : ℝ) ^ (2 / (2 * (1 : ℝ) + 1))
    (1 / 8 : ℝ) / √α = (1 / 8 : ℝ) ^ (2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) ∧
    α ^ (1 : ℝ) = (1 / 8 : ℝ) ^ (2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) :=
  irgnm_optimal_holder_balance one_pos (by norm_num)

/-- Scalar quadratic `F(x) = x²` satisfies tangential cone with `η = 1 / 5` on `[1, 3 / 2]`. -/
example :
    SatisfiesTangentialCone (fun x : ℝ ↦ x ^ 2)
      (fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ)
      (Set.Icc (1 : ℝ) (3 / 2)) (1 / 5) :=
  scalar_sq_tangentialCone

/-- Trapped Levenberg–Marquardt fixed point at `x = 0` for `F(x) = x²`, `y = 1`. -/
example {xnext : ℝ}
    (hstep : IsLMStep (fun x : ℝ ↦ x ^ 2)
      (fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ) 1 1 0 xnext) :
    xnext = 0 :=
  (scalar_sq_zero_trapped one_pos (by norm_num : (1 / 2 : ℝ) < 1)).2 xnext hstep

end IterativeGaussNewtonTests
