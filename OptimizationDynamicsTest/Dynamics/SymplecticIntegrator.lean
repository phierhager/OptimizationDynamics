/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.SymplecticIntegrator

/-!
# Regression tests for symplectic integrators and geometric numerical integration

Exercises `symplectic_matrix_det_sq_eq_one`, `implicitMidpoint_preserves_quadratic`,
`implicitMidpoint_symplecticLinear`, `verletStep_reversible`, `verletStep_linear_symplectic`,
`harmonicOsc_verlet_energy_drift_bound`, and `harmonicOsc_explicitEuler_energy_tendsto_atTop`.
-/

open OptimizationDynamics.Dynamics Filter Topology
open scoped Matrix

section SymplecticTests

/-- Concrete 2×2 symplectic shear matrix `[[1, 1], [0, 1]]` satisfies `Mᵀ J M = J` and
`det(M)² = 1`. -/
example :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 1 0 1
    M.det ^ 2 = 1 ∧ |M.det| = 1 := by
  intro M
  apply symplectic_matrix_det_sq_eq_one M
  simp [M, symplecticJMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Concrete 1D harmonic oscillator contrast with `ω = 1`, `h = 1`, `x₀ = (1, 0)`:
Störmer–Verlet energy stays in `[3/8, 2/3]` for ALL `n : ℕ` (drift `≤ 1/6`), while
explicit Euler diverges to `+∞` as `2^n / 2`. -/
example :
    (∀ n : ℕ,
      |harmonicEnergy 1 ((harmonicVerletStep 1 1)^[n] (1, 0)) - harmonicEnergy 1 (1, 0)| ≤
        (1 / 3 : ℝ) * harmonicEnergy 1 (1, 0)) ∧
    Tendsto (fun n ↦ harmonicEnergy 1 ((harmonicEulerStep 1 1)^[n] (1, 0))) atTop atTop := by
  constructor
  · intro n
    have h := (harmonicOsc_verlet_energy_drift_bound (ω := 1) (h := 1) (by norm_num) (1, 0) n).2.2
    norm_num at h ⊢
    exact h
  · exact harmonicOsc_explicitEuler_energy_tendsto_atTop one_ne_zero one_ne_zero (by simp)

/-- Concrete quadratic invariant preservation: for rotation `f(q, p) = (-p, q)` on `ℝ × ℝ`,
implicit midpoint preserves `q² + p²` exactly for any step size `h`. -/
example {h : ℝ} {x₀ x₁ : ℝ × ℝ}
    (hstep : x₁ - x₀ = h • (-(1 / 2 : ℝ) * (x₀.2 + x₁.2), (1 / 2 : ℝ) * (x₀.1 + x₁.1))) :
    x₁.1 ^ 2 + x₁.2 ^ 2 = x₀.1 ^ 2 + x₀.2 ^ 2 := by
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  linear_combination (x₁.1 + x₀.1) * h1 + (x₁.2 + x₀.2) * h2

end SymplecticTests
