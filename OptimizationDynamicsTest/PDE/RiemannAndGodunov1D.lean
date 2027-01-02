/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.RiemannAndGodunov1D

/-!
# Regression tests for exact scalar Riemann solver and Godunov flux

Exercises `godunovBurgers_eq_riemann_flux`, `burgersRiemann_bounds`,
`burgers_expansion_shock_violates_entropy`, and `godunov_cfl_violation_neg`.
-/

open OptimizationDynamics.PDE.ConservationLaws.RiemannGodunov
open OptimizationDynamics.PDE.ConservationLaws.CrandallMajda

section RiemannAndGodunovTests

/-- Exact Godunov flux equals `f(u_RP(0; uL, uR))` across transonic rarefaction `(-1, 2)`. -/
example : godunovBurgers (-1) 2 = 0 := by
  rw [godunovBurgers_eq_riemann_flux]
  simp [burgersRiemann]; norm_num

/-- Exact Godunov flux equals `f(u_RP(0; uL, uR))` across right-moving shock `(3, -1)`. -/
example : godunovBurgers 3 (-1) = 9 / 2 := by
  rw [godunovBurgers_eq_riemann_flux]
  simp [burgersRiemann, travelingWave]; norm_num

/-- Non-entropic stationary expansion shock has exact Kružkov jump `+1 > 0`. -/
example :
    kruzkovJump (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 0 0 = 1 :=
  burgers_expansion_shock_violates_entropy.2.2.2

/-- Violating CFL (`lam = 2` on `[0, 2]`) yields negative value `-2 < 0` in one Godunov step. -/
example : schemeStep 2 godunovBurgers (![0, 2, 0] : Fin 3 → ℝ) 1 = -2 :=
  godunov_cfl_violation_neg.2

end RiemannAndGodunovTests
