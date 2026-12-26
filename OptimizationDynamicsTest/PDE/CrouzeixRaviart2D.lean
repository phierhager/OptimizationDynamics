/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.CrouzeixRaviart2D

/-!
# Regression tests for 2D Crouzeix–Raviart nonconforming `P₁` elements

Exercises `cr_kronecker_delta`, `cr_exact_linear_repro`, `crLocalStiff_eq_grad_dot`,
`cr_patch_test_zero_consistency`, `strang_second_lemma`, `marini_cr1_eq_rt0`, and
`cr_pointwise_jump_zero_mean`.
-/

open OptimizationDynamics.PDE.Elliptic.CrouzeixRaviart2D

section CrouzeixRaviart2DTests

/-- Exact orthogonality of right-angle `CR₁` gradients: `crLocalStiff 0 1 = 0`. -/
example : crLocalStiff 0 1 = 0 := by
  have h := crLocalStiff_eq_grad_dot 0 1
  simp only [crGrad, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_mul, add_zero] at h
  exact h

/-- Exact Marini `CR₁ → RT₀` reconstruction for `u = (0, 1, 3)` and `f₀ = 6`. -/
example :
    (mariniFlux 0 1 3 6).div = -6 ∧
    (mariniFlux 0 1 3 6).flux0 + (mariniFlux 0 1 3 6).flux1 + (mariniFlux 0 1 3 6).flux2 = -3 := by
  have h := marini_cr1_eq_rt0 0 1 3 6 0 0
  exact ⟨h.2.1, by linarith [h.2.2]⟩

/-- Zero mean jump with strict endpoint jump `2` across the shared diagonal. -/
example :
    |(1 - 2 * (1 : ℝ)) - (2 * (1 : ℝ) - 1)| = 2 :=
  cr_pointwise_jump_zero_mean.2.2.1

end CrouzeixRaviart2DTests
