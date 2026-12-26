/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.SteihaugTrustRegion

/-!
# Regression tests for Steihaug–Toint truncated-CG trust-region method

Exercises `trBoundaryStep_pos_and_norm_eq`, `trust_region_auto_accept`,
`trust_region_successful_steps_le`, and `pure_newton_uphill_and_steihaug_descent`.
-/

open OptimizationDynamics.Dynamics.SteihaugTrustRegion

section SteihaugTrustRegionTests

/-- On `B = diag(2, -1)`, `g = (1, 2)`, pure Newton goes strictly uphill (`7 / 2 > 0`) while
Steihaug–Toint escapes negative curvature with decrease `√5 + 1 / 5 > 2`. -/
example :
    dotProduct (![1, 2] : Fin 2 → ℝ) ![-(1 / 2 : ℝ), 2] = 7 / 2 ∧
    (√5 : ℝ) + 1 / 5 > 2 := by
  refine ⟨pure_newton_uphill_and_steihaug_descent.2.1, ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- Automatic step acceptance when `Δ ≤ (1 - η) g / (L + M)` at `L = 2, M = 2, g = 4, η = 1/2`. -/
example : (1 / 2 : ℝ) ≤ (3 / 2) / 2 :=
  trust_region_auto_accept (g_n := 4) (L := 2) (M := 2) (Δ := 1 / 2) (η := 1 / 2)
    (ared := 3 / 2) (pred := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end SteihaugTrustRegionTests
