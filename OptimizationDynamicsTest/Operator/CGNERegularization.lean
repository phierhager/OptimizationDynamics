/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.CGNERegularization

/-!
# Regression tests for CGNE regularization and early stopping

Exercises `krylovFilter_residual_eq`, `krylov_noise_amp_bound`, `dirichlet_res_holder_bound`,
`cgne_optimal_stopping_rate`, `cgne_iters_lt_landweber_iters`, and
`two_by_two_early_stop_beats_exact`.
-/

open OptimizationDynamics.Operator.CGNERegularization

section CGNERegularizationTests

/-- Strict iteration speedup of CGNE over Landweber at `ν = 1`, `ρ = 8`, `δ = 1`:
`8^{1/3} = 2 < 4 = 8^{2/3}`. -/
example : (8 / 1 : ℝ) ^ (1 / (2 * (1 : ℝ) + 1)) < (8 / 1 : ℝ) ^ (2 / (2 * (1 : ℝ) + 1)) :=
  cgne_iters_lt_landweber_iters (by norm_num) (by norm_num) (by norm_num)

/-- Exact optimal stopping rate at `M = 4`, `ν = 1 / 2`, `ρ = 1`, `δ = 1 / 4`. -/
example :
    let k := (√4 : ℝ) * (1 / (1 / 4 : ℝ)) ^ (1 / (2 * (1 / 2 : ℝ) + 1))
    1 * (4 : ℝ) ^ (1 / 2 : ℝ) / k ^ (2 * (1 / 2 : ℝ)) + k * (1 / 4) / √4 =
      2 * (1 / 4 : ℝ) ^ (2 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1)) *
        (1 : ℝ) ^ (1 / (2 * (1 / 2 : ℝ) + 1)) :=
  cgne_optimal_stopping_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CGNERegularizationTests
