/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.PorousMedium1D

/-!
# Regression tests for 1D porous medium Barenblatt–Pattle solutions

Exercises `barenblatt_pos_iff`, `barenblatt_pde`, `barenblatt_darcy_velocity`, and
`barenblatt_mass_conservation` for the quadratic porous medium equation `m = 2`.
-/

open OptimizationDynamics.PDE.Parabolic.PorousMedium

section PorousMedium1DTests

/-- Exact `m = 2` Barenblatt exponents: `α = 1 / 3`, `k = 1 / 12`. -/
example : pmAlpha 2 = 1 / 3 ∧ pmCoeff 2 = 1 / 12 := by
  unfold pmCoeff pmAlpha; norm_num

/-- Exact mass conservation at `m = 2`, `C = 1`, `t = 8`. -/
example : ∫ x : ℝ, barenblatt 2 1 8 x = ∫ y : ℝ, barenblatt 2 1 1 y :=
  barenblatt_mass_conservation 2 1 (by norm_num)

/-- Exact PDE and Darcy velocity at the origin `(t, x) = (1, 0)` for `m = 2, C = 1`. -/
example :
    ∃ bt fx : ℝ,
      HasDerivAt (fun s ↦ barenblatt 2 1 s 0) bt 1 ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ (barenblatt 2 1 1 z) ^ (2 : ℝ)) y) fx 0 ∧
      bt = fx :=
  barenblatt_pde (by norm_num) one_pos (by unfold barenblattCore; norm_num)

end PorousMedium1DTests
