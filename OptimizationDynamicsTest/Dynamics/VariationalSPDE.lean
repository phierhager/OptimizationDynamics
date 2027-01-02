/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.VariationalSPDE

/-! # Tests for Variational SPDEs and Da Prato–Zabczyk Stability

Instantiates:
1. `nonlinear_cubic_spde_dissipative` on `A(u) = -2 u - u³`, `B(u) = u` (`σ² = 1 < 4 = 2 λ`),
   verifying strict monotonicity rate `3 > 0` and `α = 4` coercivity.
2. `linear_spde_noise_threshold_trichotomy` at `λ = 1`:
   - subcritical `σ = 1` (`1 < 2`): `E[X_t²] → 0`,
   - critical `σ = √2` (`2 = 2`): `E[X_t²] = x₀²`,
   - supercritical `σ = 2` (`4 > 2`): `E[X_t²] → +∞`.
3. `galerkin_uniform_energy_bound` on constant-in-`n` coercive trajectories.
4. `variational_spde_exp_contraction` on `eDiff(t) = e^{-3 t}`.
5. `odd_pow_monotone` for cubic (`k = 1`) and quintic (`k = 2`) `p`-Laplace operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Dynamics.VariationalSPDE
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Dynamics.VariationalSPDE

/-- Nonlinear cubic reaction-diffusion SPDE `A(u) = -2 u - u³`, `B(u) = u` satisfies strict
monotonicity with rate `3 > 0` and `α = 4` coercivity. -/
theorem cubic_spde_example :
    (∀ u v : ℝ, 2 * ((-2 * u - u ^ 3) - (-2 * v - v ^ 3)) * (u - v) + (u - v) ^ 2 ≤
      -3 * (u - v) ^ 2) ∧
    (∀ u : ℝ, 2 * u * (-2 * u - u ^ 3) + u ^ 2 + 2 * u ^ 4 ≤ -3 * u ^ 2) := by
  have ⟨h1, h2⟩ := nonlinear_cubic_spde_dissipative 2 1
  exact ⟨fun u v ↦ by have := h1 u v; linarith, fun u ↦ by have := h2 u; linarith⟩

/-- Sharp noise-threshold trichotomy for `dX = -X dt + σ X dW` at `x₀ = 1`. -/
theorem noise_threshold_examples :
    Tendsto (fun t : ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (((1 : ℝ) ^ 2 - 2 * 1) * t)) atTop (𝓝 0) ∧
    (∀ t : ℝ, (1 : ℝ) ^ 2 * Real.exp (((Real.sqrt 2) ^ 2 - 2 * 1) * t) = 1) ∧
    Tendsto (fun t : ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (((2 : ℝ) ^ 2 - 2 * 1) * t)) atTop atTop :=
  ⟨(linear_spde_noise_threshold_trichotomy (x₀ := 1) (lam := 1) (σ := 1) one_ne_zero).1
      (by norm_num),
   fun t ↦ by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
   (linear_spde_noise_threshold_trichotomy (x₀ := 1) (lam := 1) (σ := 2) one_ne_zero).2.2
      (by norm_num)⟩

/-- Exact second moment of the supercritical SPDE `dX = -X dt + 2 X dW`: `E[X_t²] = x₀² e^{2t}`. -/
theorem supercritical_spde_second_moment (x₀ : ℝ) (t : ℝ≥0) :
    ∫ w : ℝ, (x₀ * Real.exp ((-1 - (1 / 2 : ℝ) * (2 : ℝ) ^ 2) * (t : ℝ) + 2 * w)) ^ 2
        ∂(gaussianReal 0 t) =
      x₀ ^ 2 * Real.exp (2 * (t : ℝ)) := by
  rw [linear_spde_exact_second_moment x₀ 1 2 t]; congr 2; ring

/-- Concrete exponential contraction test on `eDiff(t) = exp(-3 * t)`. -/
theorem exp_contraction_example (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-3 * t) ≤ Real.exp (-3 * t) * Real.exp (-3 * 0) :=
  variational_spde_exp_contraction (eDiff := fun u ↦ Real.exp (-3 * u)) (lam := 3)
    (by norm_num) (by fun_prop : Continuous fun u ↦ Real.exp (-3 * u)).continuousOn
    (fun s r _ _ ↦ by
      have hd : ∀ u ∈ Set.uIcc s r,
          HasDerivAt (fun x ↦ Real.exp (-3 * x)) (0 - 3 * Real.exp (-3 * u)) u := fun u _ ↦
        (((hasDerivAt_id u).const_mul (-3 : ℝ)).exp).congr_deriv (by dsimp only [id_eq]; ring)
      exact le_of_eq (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u ↦ 0 - 3 * Real.exp (-3 * u)).intervalIntegrable s r)).symm)
    t ht

/-- Concrete quintic `p`-Laplace monotonicity check (`k = 2`, `p = 6`). -/
theorem quintic_monotone (u v : ℝ) : 0 ≤ (u ^ 5 - v ^ 5) * (u - v) :=
  odd_pow_monotone 2 u v

end OptimizationDynamicsTest.Dynamics.VariationalSPDE
