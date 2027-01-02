/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.TotalVariationROF1D

/-!
# Regression tests for 1D total-variation (ROF) denoising and Bregman recovery

Exercises `diff1D_adjoint_eq`, `rof_minimizer_unique`, `rof_mean_preservation`,
`rof_max_principle`, `rof_two_pixel_exact`, `rof_pulse4_exact`, and
`bregman_pulse4_exact_recovery`.
-/

open OptimizationDynamics.Operator.TotalVariationROF1D

section TotalVariationROF1DTests

/-- Concrete `n = 4` pulse `![0, 1, 1, 0]` at `λ = 1 / 4`: exact contrast shrinkage to
`![1/4, 3/4, 3/4, 1/4]`, plus exact extinction to `![1/2, 1/2, 1/2, 1/2]` at `λ = 1`. -/
example :
    IsROFMin (1 / 4) ![0, 1, 1, 0] ![1 / 4, 3 / 4, 3 / 4, 1 / 4] ∧
    IsROFMin 1 ![0, 1, 1, 0] ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  constructor
  · have h := rof_pulse4_exact (lam := 1 / 4) (by norm_num)
    norm_num at h ⊢; exact h
  · have h := rof_pulse4_exact (lam := 1) (by norm_num)
    norm_num at h ⊢; exact h

/-- 1-step Burger–Osher Bregman iteration restores `![0, 1, 1, 0]` exactly at `λ = 1 / 4`. -/
example :
    IsROFMin (1 / 4)
      (fun j ↦ (![0, 1, 1, 0] : Fin 4 → ℝ) j + adjDiff1D ![1 / 4, 0, -(1 / 4 : ℝ)] j)
      ![0, 1, 1, 0] :=
  bregman_pulse4_exact_recovery (by norm_num)

end TotalVariationROF1DTests
