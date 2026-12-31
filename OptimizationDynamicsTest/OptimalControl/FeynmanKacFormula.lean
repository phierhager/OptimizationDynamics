/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula
public import OptimizationDynamics.Probability.WienerItoProcess

/-! # Tests for Multidimensional Feynman–Kac, OU Mehler & Harmonic Oscillator

Instantiates `ou_mehler_quad_solves_pde`, `ou_mehler_exp_solves_pde`, and
`harmonic_oscillator_solves_fk_pde` on `d = 3`, plus `ouVar_nonneg`.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.FeynmanKacFormula
open scoped NNReal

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

/-- Probabilistic Feynman–Kac smoke test: `u(s, x) = exp(-c (T - s))` solves `u_t - c u = 0`
with `u(T, x) = 1`, yielding `exp(-c T) = exp(-c T) * E[1]` for ANY `L²` Itô diffusion! -/
theorem feynmanKac_const_killing_exp_check (T : ℝ≥0) (x₀ c : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    Real.exp (-c * (T : ℝ)) = Real.exp (-c * (T : ℝ)) *
      MeasureTheory.integral wienerMeasure (fun _ ↦ (1 : ℝ)) := by
  let u : ℝ → ℝ → ℝ := fun s _ ↦ Real.exp (-c * ((T : ℝ) - s))
  let ut : ℝ → ℝ → ℝ := fun s _ ↦ c * Real.exp (-c * ((T : ℝ) - s))
  have h := feynmanKac_const_killing_repr T x₀ c β γ
    (u := u) (u_t := ut) (u_x := fun _ _ ↦ 0) (u_xx := fun _ _ ↦ 0) (g := fun _ ↦ 1)
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -c * ((T : ℝ) - r)) c s :=
        (((hasDerivAt_const s (T : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by dsimp [ut]; ring))
    (fun s x ↦ hasDerivAt_const x _)
    (fun s x ↦ hasDerivAt_const x _)
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst))))
    continuous_const continuous_const
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_fst)))
    (C_u := Real.exp (|c| * (T : ℝ))) (C₀ := |c| * Real.exp (|c| * (T : ℝ))) (C₁ := 0) (C₂ := 0)
    (fun s hs _ ↦ by
      dsimp [u]; rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -c ≤ |c| := neg_le_abs c
      have h2 : 0 ≤ (T : ℝ) - s := sub_nonneg.mpr hs.2
      have h3 : (T : ℝ) - s ≤ (T : ℝ) := sub_le_self _ hs.1
      nlinarith [abs_nonneg c])
    (fun s hs _ ↦ by
      dsimp [ut]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg c)
      have h1 : -c ≤ |c| := neg_le_abs c
      have h2 : 0 ≤ (T : ℝ) - s := sub_nonneg.mpr hs.2
      have h3 : (T : ℝ) - s ≤ (T : ℝ) := sub_le_self _ hs.1
      nlinarith [abs_nonneg c])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ ↦ by simp [u])
    (Filter.Eventually.of_forall fun z ↦ by
      simp [wienerTimeSpaceDriftIntegrand, OptimizationDynamics.wienerItoDriftIntegrand, u, ut])
  simp only [u, sub_zero] at h; exact h

end OptimizationDynamicsTest.OptimalControl.FeynmanKacFormula
