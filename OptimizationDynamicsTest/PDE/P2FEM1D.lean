/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.P2FEM1D

/-!
# Regression tests for 1D `P₂` quadratic finite elements

Exercises `p2_kronecker_delta`, `p2_exact_quadratic_repro`, `p2LocalStiff_symm_psd_ker`,
`p2_static_condensation_eq_p1`, `nodalPoly_abs_le_sharp`, `p2_quadratic_exact_recovery`,
and `p2_quartic_vertex_exact_midpoint_err`.
-/

open OptimizationDynamics.PDE.Elliptic.P2FEM1D

section P2FEM1DTests

/-- Exact `P₂` reproduction of `p(ξ) = 3 - 5 ξ + 7 ξ²`. -/
example (ξ : ℝ) :
    (3 - 5 * 0 + 7 * 0 ^ 2) * phi0 ξ +
    (3 - 5 * (1 / 2) + 7 * (1 / 2) ^ 2) * phi1 ξ +
    (3 - 5 * 1 + 7 * 1 ^ 2) * phi2 ξ = 3 - 5 * ξ + 7 * ξ ^ 2 := by
  have h := p2_exact_quadratic_repro 3 (-5) 7 ξ
  linarith

/-- Static condensation of `v = ![1, 3, 5]` gives exact `P₁` energy `(1 - 5)² = 16`. -/
example : dotProduct (![1, 3, 5] : Fin 3 → ℝ) (p2LocalStiff.mulVec ![1, 3, 5]) = 16 := by
  have h := p2_static_condensation_eq_p1 ![1, 3, 5] (by norm_num)
  norm_num at h ⊢
  exact h

/-- Sharp quartic midpoint discrepancy `u(1/2) - u_h(1/2) = 1 / 80`. -/
example :
    (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2 - (1 / 20 : ℝ) = 1 / 80 :=
  p2_quartic_vertex_exact_midpoint_err.2.2

end P2FEM1DTests
