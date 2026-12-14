/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.HopfLax

/-! The quadratic Lagrangian advances the affine initial condition by an exact shift. -/

open OptimizationDynamics Set

example (x : ℝ) : hopfLax (fun z : ℝ ↦ z ^ 2 / 2) 1 id x = x - 1 / 2 := by
  rw [hopfLax_eq_iInf zero_lt_one]
  simp only [inv_one, one_smul, one_mul, id_eq]
  have hcost (y : ℝ) : (x - y) ^ 2 / 2 + y = (x - 1 / 2) + (x - y - 1) ^ 2 / 2 := by ring
  have hlower (y : ℝ) : x - 1 / 2 ≤ (x - y) ^ 2 / 2 + y := by
    rw [hcost]
    exact le_add_of_nonneg_right (by positivity)
  refine le_antisymm (ciInf_le_of_le ⟨x - 1 / 2, ?_⟩ (x - 1) ?_) (le_ciInf hlower)
  · rintro _ ⟨y, rfl⟩
    exact hlower y
  · rw [hcost, sub_sub_cancel, sub_self]
    simp
