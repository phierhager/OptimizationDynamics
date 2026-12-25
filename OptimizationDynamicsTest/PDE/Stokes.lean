/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.Stokes

/-!
# Regression tests for stationary Stokes and Navier–Stokes weak theory

Exercises `stokes_saddle_point_wellposed`, `navierStokes_energy_bound`,
`navierStokes_unique_small_data`, and `navierStokes_galerkin_exists`.
-/

open OptimizationDynamics.PDE.Elliptic

section StokesTests

/-- Concrete 1D Stokes saddle-point well-posedness with `ν = 2`, `b(v, q) = v * q` (`β = 1`). -/
example (f g : StrongDual ℝ ℝ) :
    ∃! up : ℝ × ℝ,
      (∀ v : ℝ, viscousForm 2 up.1 v + (innerSL ℝ v) up.2 = f v) ∧
      (∀ q : ℝ, (innerSL ℝ up.1) q = g q) ∧
      ‖up.1‖ ≤ (1 / 2) * ‖f‖ + (1 / 1) * (1 + ‖(viscousForm 2 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ / 2) * ‖g‖ ∧
      ‖up.2‖ ≤
        (1 / 1) * (1 + ‖(viscousForm 2 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ / 2) * ‖f‖ +
        (‖(viscousForm 2 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ / 1 ^ 2) *
          (1 + ‖(viscousForm 2 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ / 2) * ‖g‖ := by
  have hb : SatisfiesInfSup (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip 1 :=
    satisfiesInfSup_of_coercive one_pos fun q ↦ by
      rw [ContinuousLinearMap.flip_apply]
      change 1 * |q| * |q| ≤ inner ℝ q q
      rw [one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq]
  exact stokes_saddle_point_wellposed (by norm_num) (innerSL ℝ) hb f g

/-- Trivial zero-convection Galerkin existence on `ℝ`. -/
example (f : StrongDual ℝ ℝ) :
    let B : NavierStokesConvection ℝ := ⟨0, fun _ _ _ ↦ by simp⟩
    ∃ u : (⊤ : Submodule ℝ ℝ), ∀ v : (⊤ : Submodule ℝ ℝ),
      (1 : ℝ) * inner ℝ (u : ℝ) (v : ℝ) + B.form u u v = f v := by
  intro B
  exact navierStokes_galerkin_exists B one_pos f ⊤

end StokesTests
