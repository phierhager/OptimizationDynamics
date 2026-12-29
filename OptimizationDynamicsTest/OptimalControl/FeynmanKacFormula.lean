/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula

/-! # Tests for Multidimensional Feynman–Kac, OU Mehler & Harmonic Oscillator

Instantiates `ou_mehler_quad_solves_pde`, `ou_mehler_exp_solves_pde`, and
`harmonic_oscillator_solves_fk_pde` on `d = 3`, plus `ouVar_nonneg`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula

namespace OptimizationDynamicsTest.OptimalControl.FeynmanKacFormula

/-- Exact 3D Ornstein–Uhlenbeck Mehler quadratic solution (`θ = 2, σ = 3, T = 5`). -/
theorem ou_3d_quad_pde (t : ℝ) (x : Fin 3 → ℝ) :
    let u : ℝ → (Fin 3 → ℝ) → ℝ := fun s y ↦
      Real.exp (-4 * (5 - s)) * (∑ i : Fin 3, (y i) ^ 2) + (3 : ℝ) * ouVar 2 3 (5 - s)
    u 5 x = ∑ i : Fin 3, (x i) ^ 2 ∧
    (4 * Real.exp (-4 * (5 - t)) * (∑ i : Fin 3, (x i) ^ 2) -
        3 * (9 - 4 * ouVar 2 3 (5 - t))) -
      2 * (∑ i : Fin 3, x i * (2 * Real.exp (-4 * (5 - t)) * x i)) +
      (9 / 2) * (∑ _i : Fin 3, 2 * Real.exp (-4 * (5 - t))) = 0 := by
  have h := ou_mehler_quad_solves_pde 3 (by norm_num : (2 : ℝ) ≠ 0) 3 5 t x
  refine ⟨by simpa [show (-2 : ℝ) * 2 = -4 by norm_num] using h.1, ?_⟩
  have h2 := h.2.2.2
  norm_num at h2 ⊢
  linarith

/-- Exact 3D harmonic oscillator / killed heat equation PDE verification (`k(x) = ½ ‖x‖²`). -/
theorem harmonic_oscillator_3d_pde (T t : ℝ) (x : Fin 3 → ℝ) :
    let u : ℝ → (Fin 3 → ℝ) → ℝ := fun s y ↦
      Real.exp (hoAlpha 3 (T - s) - hoBeta (T - s) * ∑ i : Fin 3, (y i) ^ 2)
    u T x = 1 ∧
    (((3 : ℝ) * hoBeta (T - t) +
        (1 / 2 - 2 * hoBeta (T - t) ^ 2) * ∑ i : Fin 3, (x i) ^ 2) * u t x) +
      (1 / 2) * (∑ i : Fin 3, (-2 * hoBeta (T - t) + 4 * hoBeta (T - t) ^ 2 * (x i) ^ 2) * u t x) -
      (1 / 2) * (∑ i : Fin 3, (x i) ^ 2) * u t x = 0 := by
  have h := harmonic_oscillator_solves_fk_pde 3 T t x
  exact ⟨h.1, h.2.2⟩

/-- Nonnegativity of 3D OU transition variance for `θ = 2, σ = 3, t ≥ 0`. -/
theorem ouVar_check {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ouVar 2 3 t :=
  ouVar_nonneg (by norm_num) 3 ht

end OptimizationDynamicsTest.OptimalControl.FeynmanKacFormula
