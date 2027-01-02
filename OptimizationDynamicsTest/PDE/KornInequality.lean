/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.KornInequality
import OptimizationDynamics.Meta.Provenance

/-! # Tests for `d`-D Korn's first inequality and Navier–Lamé elasticity coercivity -/

open OptimizationDynamics.PDE.Elliptic.KornInequality

example :
    let du : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    (∀ i j : Fin 2, symStrain du i j = 0) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, du i j ^ 2) = 2 :=
  rigid_rotation_zero_strain

-- Auxetic negative-Poisson-ratio material in 3D: `μ = 1`, `λ = -1/2` (`2μ + 3λ = 1/2 > 0`).
example (ε : Fin 3 → Fin 3 → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, ε i j ^ 2) ≤
      2 * (∑ i : Fin 3, ∑ j : Fin 3, ε i j ^ 2) + (-1 / 2 : ℝ) * (∑ i : Fin 3, ε i i) ^ 2 := by
  have h := navier_lame_coercive_thermodynamic (d := 3) (by norm_num) (lam := -1 / 2) (mu := 1)
    zero_lt_one (by norm_num) ε
  have hmin : min (2 : ℝ) (2 + ((3 : ℕ) : ℝ) * (-1 / 2)) = 1 / 2 := by norm_num
  simpa only [mul_one, hmin] using h

-- Pure gradient / symmetric Jacobian achieves exact ratio `‖ε‖_F² = ‖∇u‖_F²`.
example (du : Fin 3 → Fin 3 → ℝ) (hsym : ∀ i j, du i j = du j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, symStrain du i j ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, du i j ^ 2 := by
  congr 1; ext i; congr 1; ext j
  unfold symStrain; rw [hsym j i]; ring
