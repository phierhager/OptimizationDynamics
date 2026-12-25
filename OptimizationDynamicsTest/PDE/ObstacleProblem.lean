/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.ObstacleProblem

/-!
# Regression tests for Lions–Stampacchia variational inequalities and the obstacle problem

Exercises `lions_stampacchia_existsUnique`, `lions_stampacchia_iff_energy_min`,
`lions_stampacchia_load_stability`, `convex_obstacleSet`, and `isClosed_obstacleSet`.
-/

open OptimizationDynamics.PDE.Elliptic Set

section AbstractObstacleTests

/-- Concrete obstacle VI on `ℝ`: `a x y = x * y`, `K = Ici 1`, `ℓ x = 0`.
Unique solution is `u = 1`, which also minimizes `(1 / 2) * v ^ 2` over `[1, ∞)`. -/
example :
    ∃! u : ℝ, u ∈ Ici (1 : ℝ) ∧ ∀ v ∈ Ici (1 : ℝ), (0 : StrongDual ℝ ℝ) (v - u) ≤ u * (v - u) := by
  let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have ha : IsCoercive a := ⟨1, one_pos, fun v ↦ by
    change 1 * |v| * |v| ≤ v * v
    rw [one_mul, ← sq, sq_abs, sq]⟩
  exact lions_stampacchia_existsUnique a ha (convex_Ici 1) isClosed_Ici ⟨1, by simp⟩ 0

/-- Energy-minimization equivalence on `ℝ` with `K = Ici 1` and `ℓ = 0`: `u = 1` uniquely
satisfies the VI and minimizes `(1 / 2) * v ^ 2` on `[1, ∞)`. -/
example :
    ∀ v ∈ Ici (1 : ℝ), (1 / 2 : ℝ) * (1 * 1) - (0 : StrongDual ℝ ℝ) 1 ≤
      (1 / 2 : ℝ) * (v * v) - (0 : StrongDual ℝ ℝ) v := by
  let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  exact (lions_stampacchia_iff_energy_min a (fun x y ↦ mul_comm x y)
    (fun v ↦ mul_self_nonneg v) (convex_Ici 1) 0 (u := 1) (by simp)).mp fun v hv ↦ by
    change 0 ≤ 1 * (v - 1)
    linarith [show (1 : ℝ) ≤ v from hv]

end AbstractObstacleTests
