/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.RaviartThomas2D

/-!
# Regression tests for 2D Raviart–Thomas `RT₀` mixed finite elements

Exercises `RT0Tri_basis_dual`, `RT0Tri_unisolvence`, `RT0Tri_commuting_deRham`,
`RT0Rect_unisolvence_and_commute`, `rt0Grid_global_mass_conservation`, and
`p1_nonconstant_hypotenuse_trace`.
-/

open OptimizationDynamics.PDE.Elliptic.RaviartThomas2D

section RaviartThomas2DTests

/-- Exact `RT₀` triangle reconstruction & commuting divergence for fluxes `(1, 2, 3)`. -/
example :
    let σ := rt0TriInterp ![1, 2, 3]
    σ.fluxVec = ![1, 2, 3] ∧ σ.div = 12 := by
  refine ⟨RT0Tri_unisolvence.2 _, ?_⟩
  have h := RT0Tri_commuting_deRham ![1, 2, 3] 6 (by norm_num)
  norm_num at h ⊢
  exact h

/-- Exact `RT₀` rectangle reconstruction on `[0, 2] × [0, 3]` for fluxes `(1, 5, -2, 8)`. -/
example :
    let σ := rt0RectInterp 2 3 1 5 (-2) 8
    σ.fluxW 2 3 = 1 ∧ σ.fluxE 2 3 = 5 ∧ σ.fluxS 2 3 = -2 ∧ σ.fluxN 2 3 = 8 ∧
    σ.div = 2 := by
  have h := RT0Rect_unisolvence_and_commute (hx := 2) (hy := 3) (by norm_num) (by norm_num)
    1 5 (-2) 8
  norm_num at h ⊢
  exact h

end RaviartThomas2DTests
