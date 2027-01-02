/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump

/-! # Tests for Khasminskii Stochastic Lyapunov Stability and Jump-Diffusion Calculus

Instantiates:
1. Classic **Geometric Brownian Motion dichotomy** at `μ = -1/4, σ = 1`:
   - pathwise Lyapunov exponent `μ - σ²/2 = -3/4 < 0` (a.s. exponential decay),
   - mean-square growth rate `2 μ + σ² = 1/2 > 0` (`E[X_t²] = x₀² e^{t/2} → +∞`).
2. `khasminskii_exp_stability_of_dynkin` on `v(t) = e^{-c t}` (`c = 2`).
3. `khasminskii_pth_generator_le` on linear scalar SDE `b x = -a x, σ x = s x` at `p = 4`.
4. `poisson_exp_martingale_eq_one`, `poisson_compensated_mean_zero`, and
   `poisson_compensated_variance` at `r = 2`.
5. `merton_risk_neutral_iff` at `S₀ = 100, r = 0.05, λ = 1, m_J = 1.1, t = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.KhasminskiiAndJump

/-- Classic GBM counterexample (`μ = -1/4`, `σ = 1`): a.s. stable (`-3/4 < 0`) yet
mean-square unstable (`1/2 > 0`). -/
theorem gbm_classic_counterexample :
    (-(1 / 4 : ℝ)) - (1 / 2 : ℝ) * (1 : ℝ) ^ 2 < 0 ∧
    0 < 2 * (-(1 / 4 : ℝ)) + (1 : ℝ) ^ 2 :=
  gbm_stability_dichotomy (by norm_num) (by norm_num)

/-- Exact second moment of the GBM counterexample: `E[X_t²] = x₀² * exp(t / 2)`. -/
theorem gbm_counterexample_second_moment (x₀ : ℝ) (t : ℝ≥0) :
    ∫ w : ℝ, (x₀ * Real.exp ((-(1 / 4 : ℝ) - (1 / 2 : ℝ) * (1 : ℝ) ^ 2) * (t : ℝ) + 1 * w)) ^ 2
        ∂(gaussianReal 0 t) =
      x₀ ^ 2 * Real.exp ((1 / 2 : ℝ) * (t : ℝ)) := by
  rw [gbm_exact_mean_square x₀ (-(1 / 4 : ℝ)) 1 t]
  congr 2; ring

/-- Exact `khasminskii_exp_stability_of_dynkin` test on `v(t) = exp(-2 * t)`. -/
theorem khasminskii_exp_decay_check (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-2 * t) ≤ Real.exp (-2 * t) * Real.exp (-2 * 0) :=
  khasminskii_exp_stability_of_dynkin (v := fun u ↦ Real.exp (-2 * u)) (c := 2)
    (by fun_prop : Continuous fun u ↦ Real.exp (-2 * u)).continuousOn
    (fun s r _ _ ↦ by
      have hderiv : ∀ u ∈ Set.uIcc s r,
          HasDerivAt (fun x ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * u)) u := fun u _ ↦
        (((hasDerivAt_id u).const_mul (-2 : ℝ)).exp).congr_deriv (by dsimp only [id_eq]; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u ↦ -2 * Real.exp (-2 * u)).intervalIntegrable s r)
      rw [← intervalIntegral.integral_const_mul (-2 : ℝ)]
      exact le_of_eq hftc.symm)
    t ht

/-- Sharp `p = 4` Khasminskii generator bound for scalar linear SDE `dx = -a x dt + s x dW`. -/
theorem khasminskii_p4_linear_scalar {a s : ℝ} (h : 3 * s ^ 2 ≤ 2 * a - 1) (x : ℝ) :
    (4 : ℝ) * ‖x‖ ^ ((4 : ℝ) - 2) * inner ℝ x (-a * x) +
      (1 / 2 : ℝ) * 4 * ‖x‖ ^ ((4 : ℝ) - 2) * ‖s * x‖ ^ 2 +
      (1 / 2 : ℝ) * 4 * ((4 : ℝ) - 2) * ‖x‖ ^ ((4 : ℝ) - 4) * (inner ℝ x (s * x)) ^ 2 ≤
      -((4 : ℝ) / 2) * 1 * ‖x‖ ^ (4 : ℝ) :=
  khasminskii_pth_generator_le (E := ℝ) (b := fun y ↦ -a * y) (σ := fun y ↦ s * y)
    (p := 4) (c := 1) (by norm_num)
    (fun y ↦ by
      change 2 * (-a * y * y) + (4 - 1) * |s * y| ^ 2 ≤ -1 * |y| ^ 2
      rw [sq_abs, sq_abs]
      nlinarith [sq_nonneg y])
    x

/-- Concrete Poisson exponential martingale, mean, and variance at rate `r = 2`. -/
theorem poisson_rate_two_identities :
    (∫ k : ℕ, Real.exp ((1 / 2 : ℝ) * (k : ℝ) - 2 * (Real.exp (1 / 2) - 1))
        ∂(poissonMeasure 2) = 1) ∧
    (∫ k : ℕ, ((k : ℝ) - 2) ∂(poissonMeasure 2) = 0) ∧
    (∫ k : ℕ, ((k : ℝ) - 2) ^ 2 ∂(poissonMeasure 2) = 2) :=
  ⟨poisson_exp_martingale_eq_one 2 (1 / 2),
   by simpa using poisson_compensated_mean_zero 2,
   by simpa using poisson_compensated_variance 2⟩

/-- Concrete Merton (1976) risk-neutral drift check: `μ = 0.05 - 1 * (1.1 - 1) = -0.05`. -/
theorem merton_concrete_risk_neutral :
    Real.exp (-(5 / 100 : ℝ) * 1) *
      (100 * Real.exp (-(5 / 100 : ℝ) * 1) * Real.exp (1 * 1 * (11 / 10 - 1))) = 100 :=
  (merton_risk_neutral_iff (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 1)).mpr
    (by norm_num)

end OptimizationDynamicsTest.OptimalControl.KhasminskiiAndJump
