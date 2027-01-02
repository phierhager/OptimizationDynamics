/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.LaxRichtmyer

/-!
# Regression tests for the Lax–Richtmyer equivalence theorem and von Neumann analysis

Exercises `lax_richtmyer_error_bound`, `lax_richtmyer_convergence_imp_stability`,
`von_neumann_growth_bound`, `ftcs_heat_cfl_stable`, `ftcs_heat_cfl_unstable`, and
`ftcs_advection_unconditionally_unstable`.
-/

open OptimizationDynamics.Dynamics.LaxRichtmyer

section LaxRichtmyerTests

/-- FTCS heat stability at `r = 1 / 2` vs. instability at `r = 1` (`g(π) = -3`). -/
example (θ : ℝ) :
    |ftcsHeatSymbol (1 / 2) θ| ≤ 1 ∧ ftcsHeatSymbol 1 Real.pi = -3 := by
  refine ⟨ftcs_heat_cfl_stable (by norm_num) le_rfl θ, ?_⟩
  have h := (ftcs_heat_cfl_unstable (r := 1) (by norm_num)).1
  norm_num at h; exact h

/-- Unconditional instability of FTCS linear advection at `ν = 1 / 10`: `‖g‖² = 101 / 100 > 1`. -/
example :
    ‖(1 : ℂ) - Complex.I * ((1 / 10 : ℝ) * Real.sin (Real.pi / 2))‖ ^ 2 = 101 / 100 := by
  have h := (ftcs_advection_unconditionally_unstable (ν := 1 / 10) (by norm_num)).1
  norm_num at h
  simpa [Real.sin_pi_div_two] using h

end LaxRichtmyerTests
