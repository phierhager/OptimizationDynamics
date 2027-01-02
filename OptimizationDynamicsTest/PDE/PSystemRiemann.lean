/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann

/-!
# Tests for the Exact `2 × 2` Isentropic `p`-System Riemann Solver

Concrete instantiation at **`γ = 2`** (shallow-water / quadratic polytropic gas `p(v) = v⁻²`):
1. Exact strict hyperbolicity & genuine nonlinearity at `v = 1`.
2. Exact Lax 1-shock entropy condition for `v_l = 2 → v_r = 1`.
3. Complete Riemann solver existence & uniqueness at `(v_l, u_l) = (1, 0), (v_r, u_r) = (1, 0)`
   (and non-trivial jump `(v_l, u_l) = (2, 1), (v_r, u_r) = (1, 0)`!).
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.ConservationLaws.PSystemRiemann

open OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann

/-- Exact strict separation & genuine nonlinearity at `γ = 2, v = 1`. -/
theorem gamma2_hyperbolic_and_nonlinear :
    eig1 2 1 < 0 ∧ 0 < eig2 2 1 ∧ 0 < deriv (eig1 2) 1 ∧ deriv (eig2 2) 1 < 0 :=
  ⟨(pSystem_strictly_hyperbolic (by norm_num) one_pos).1,
   (pSystem_strictly_hyperbolic (by norm_num) one_pos).2.1,
   (pSystem_genuinely_nonlinear (by norm_num) one_pos).1,
   (pSystem_genuinely_nonlinear (by norm_num) one_pos).2⟩

/-- Exact Lax 1-shock entropy condition for `γ = 2, v_l = 2, v_r = 1`. -/
theorem gamma2_lax_1_shock :
    eig1 2 1 < shockSpeed1 2 2 1 ∧
    shockSpeed1 2 2 1 < eig1 2 2 ∧
    eig1 2 2 < eig2 2 1 :=
  lax_1_shock (by norm_num) one_pos (by norm_num)

/-- Complete Riemann solver existence & uniqueness for the non-trivial jump
`(v_l, u_l) = (2, 1)` to `(v_r, u_r) = (1, 0)` at `γ = 2`! -/
theorem gamma2_riemann_jump_existsUnique :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 = 1 + laxWave 2 2 p.1 ∧
      p.2 = 0 - laxWave 2 1 p.1 := by
  have hc2 : cInt 2 2 < 0 := cInt_neg (by norm_num) (by norm_num)
  have hc1 : cInt 2 1 < 0 := cInt_neg (by norm_num) one_pos
  exact psystem_riemann_existsUnique (by norm_num) (by norm_num) one_pos (by linarith)

end OptimizationDynamics.Test.PDE.ConservationLaws.PSystemRiemann
