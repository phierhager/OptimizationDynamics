/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.Mixed1DP1P0

/-!
# Regression tests for 1D `P1–P0` mixed finite elements

Exercises `mixed1D_p1p0_discrete_infSup` and `mixed1D_p1p0_infSup_one` on concrete grids.
-/

open OptimizationDynamics.PDE.Elliptic

section Mixed1DP1P0Tests

/-- Concrete 3-cell 1D `P1–P0` antiderivative lifting for `q = (1, -2, 1)` on `[0, 1]`. -/
example :
    let h := p1MeshSize 0 1 2
    let q : Fin 3 → ℝ := ![1, -2, 1]
    ∀ k : Fin 3, p1Deriv h (liftP0 h q) k = q k := by
  intro h q k
  have hq : ∑ j : Fin 3, q j = 0 := by
    simp [Fin.sum_univ_three, q]; norm_num
  exact p1Deriv_liftP0 (p1MeshSize_pos (by norm_num) 2).ne' hq k

/-- Mesh-independent inf-sup constant `β_h = 1` for `N = 10`. -/
example :
    SatisfiesInfSup (innerSL ℝ : P0ZeroSub 10 →L[ℝ] P0ZeroSub 10 →L[ℝ] ℝ).flip 1 :=
  mixed1D_p1p0_infSup_one 10

end Mixed1DP1P0Tests
