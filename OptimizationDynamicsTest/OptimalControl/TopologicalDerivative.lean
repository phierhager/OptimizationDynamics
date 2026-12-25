/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.TopologicalDerivative

/-!
# Regression tests for the topological derivative and polarization tensor

Exercises `polarizationCoeff_two`, `polarizationCoeff_three`, `reuss_voigt`,
`adjointTopDeriv_compliance_1D`, and `bar1D_midpoint_and_contrast`.
-/

open OptimizationDynamics.OptimalControl.TopologicalDerivative

section TopologicalDerivativeTests

/-- Concrete 2D and 3D polarization coefficients for contrast `a₀ = 1`, `a₁ = 4`. -/
example : polarizationCoeff 1 4 2 = 6 / 5 ∧ polarizationCoeff 1 4 3 = 3 / 2 := by
  constructor
  · rw [polarizationCoeff_two]; norm_num
  · rw [polarizationCoeff_three]; norm_num

/-- Reuss–Voigt compatibility in 3D for `a₀ = 1`, `a₁ = 4`: `3 / 4 ≤ 3 / 2 ≤ 3`. -/
example :
    (1 : ℝ) * (4 - 1) / 4 ≤ polarizationCoeff 1 4 3 ∧ polarizationCoeff 1 4 3 ≤ 4 - 1 :=
  polarizationCoeff_reuss_voigt_bounds one_pos (by norm_num) (by norm_num)

/-- Exact strict energy descent near `ε = 0⁺` for the 1D bar with stiff inclusion `a₁ = 2` at
`x₀ = 1 / 4`. -/
example :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      complianceEnergy1D 1 2 (1 / 4) (fun x ↦ 1 / 2 - x) ε <
      complianceEnergy1D 1 2 (1 / 4) (fun x ↦ 1 / 2 - x) 0 :=
  strict_descent_of_topDeriv_neg bar1D_midpoint_and_contrast.2.2
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ by linarith [Set.mem_Ioi.mp hε])
    (by norm_num)

end TopologicalDerivativeTests
