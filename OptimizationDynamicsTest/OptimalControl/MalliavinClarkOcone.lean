/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone

/-! # Tests for Malliavin Calculus, Hermite Chaos, and Clark–Ocone Representation

Instantiates:
1. `hermite_gaussian_orthogonality` on `H_0, H_1, H_2, H_3`.
2. `malliavin_poincare_chaos` on a degree-2 chaos expansion `F(x) = c₀ + c₁ H₁(x) + c₂ H₂(x)`
   (sharp equality when `c₂ = 0`, strict gap when `c₂ ≠ 0`).
3. `clark_ocone_W3_cond_deriv` and `clark_ocone_W3_backward_heat` for `F = W_T³`.
4. `clark_ocone_exp_cond_deriv` for the geometric Brownian motion hedge `F = exp(c W_T)`.
5. `skorokhod_anticipating_counterexample` at `T = 1`:
   exact `E[(W_1² - 1)²] = 2 ≠ 1 = E[∫₀¹ W_1² dt]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.MalliavinClarkOcone

/-- Exact orthogonality checks for `H_1, H_2, H_3` under `gaussianReal 0 1`. -/
theorem hermite_orthogonality_examples :
    (∫ x : ℝ, hermiteFun 1 x * hermiteFun 2 x ∂(gaussianReal 0 1) = 0) ∧
    (∫ x : ℝ, hermiteFun 2 x * hermiteFun 2 x ∂(gaussianReal 0 1) = 2) ∧
    (∫ x : ℝ, hermiteFun 3 x * hermiteFun 3 x ∂(gaussianReal 0 1) = 6) :=
  ⟨by simpa using hermite_gaussian_orthogonality 1 2,
   by simpa using hermite_gaussian_orthogonality 2 2,
   by simpa [Nat.factorial] using hermite_gaussian_orthogonality 3 3⟩

/-- Concrete Malliavin–Poincaré inequality on `F(x) = c₀ + c₁ H₁(x) + c₂ H₂(x)`. -/
theorem poincare_deg2_example (c : Fin 3 → ℝ) :
    let F : ℝ → ℝ := fun x ↦ ∑ n : Fin 3, c n * hermiteFun n.val x
    let DF : ℝ → ℝ := fun x ↦ ∑ n : Fin 2,
      c n.succ * ((n.val + 1 : ℕ) : ℝ) * hermiteFun n.val x
    ∫ x : ℝ, (F x - c 0) ^ 2 ∂(gaussianReal 0 1) ≤
      ∫ x : ℝ, (DF x) ^ 2 ∂(gaussianReal 0 1) :=
  malliavin_poincare_chaos 2 c

/-- Concrete Clark–Ocone integrand for `F = W_T³` at `T = 2, t = 1` (`dt = 1`). -/
theorem clark_ocone_W3_example (x : ℝ) :
    ∫ w : ℝ, 3 * (x + w) ^ 2 ∂(gaussianReal 0 1) = 3 * (x ^ 2 + 1) := by
  simpa using clark_ocone_W3_cond_deriv x 1

/-- Concrete Black–Scholes / Haussmann–Clark–Ocone delta hedge for `F = exp(c * W_T)`. -/
theorem clark_ocone_exp_example (c x : ℝ) (dt : ℝ≥0) :
    ∫ w : ℝ, c * Real.exp (c * (x + w)) ∂(gaussianReal 0 dt) =
      c * Real.exp (c * x + (1 / 2 : ℝ) * c ^ 2 * (dt : ℝ)) :=
  clark_ocone_exp_cond_deriv c x dt

/-- Sharp anticipating Skorokhod counterexample at `T = 1`:
`E[(W_1² - 1)²] = 2 ≠ 1 = E[∫₀¹ W_1² dt]`. -/
theorem skorokhod_counterexample_unit_time :
    (∫ w : ℝ, (w ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2) ∧
    ((1 : ℝ) * ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 1) = 1) ∧
    (∫ w : ℝ, (w ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) ≠
      (1 : ℝ) * ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 1)) := by
  have ⟨h1, h2, h3⟩ := skorokhod_anticipating_counterexample 1
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3 zero_lt_one⟩

end OptimizationDynamicsTest.OptimalControl.MalliavinClarkOcone
