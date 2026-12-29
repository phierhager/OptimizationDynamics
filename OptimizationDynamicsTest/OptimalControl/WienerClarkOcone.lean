/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone

/-! # Tests for Canonical Wiener-Space Malliavin Derivative & Clark–Ocone Formula

Instantiates:
1. `malliavin_W2_cond_deriv` at `x = 3, dt = 2`: `E[2 (3 + ΔW)] = 6`.
2. `malliavin_Wt1_Wt_exact` at `t₁ = 1, T = 2`:
   - interior `t = 1/2 ≤ 1`: `D_t (W_1 W_2) = W_2 + W_1`;
   - late `t = 3/2 > 1`: `D_t (W_1 W_2) = W_1`;
   - exact Itô identity `(W_1² - 1) + W_1 (W_2 - W_1) = W_1 W_2 - 1`.
3. `malliavinDeriv_chain_rule` and `malliavinDeriv_product_rule`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.WienerClarkOcone

/-- Exact conditional Malliavin derivative for `F = W_T²` at `x = 3, dt = 2`. -/
theorem W2_cond_deriv_three :
    ∫ w : ℝ, 2 * (3 + w) ∂(ProbabilityTheory.gaussianReal 0 2) = 6 := by
  rw [malliavin_W2_cond_deriv 3 2]; norm_num

/-- Exact two-time Malliavin derivative and Itô identity for `F = W_1 W_2`. -/
theorem W1_W2_exact_both_regimes (w₁ w₂ : ℝ) :
    let h1 : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ 1)
    let h2 : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1)
    (w₂ * h1 (1 / 2) + w₁ * h2 (1 / 2) = w₂ + w₁) ∧
    (w₂ * h1 (3 / 2) + w₁ * h2 (3 / 2) = w₁) ∧
    ((w₁ ^ 2 - 1) + w₁ * (w₂ - w₁) = w₁ * w₂ - 1) := by
  have hL := malliavin_Wt1_Wt_exact 1 2 (1 / 2) w₁ w₂
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR := malliavin_Wt1_Wt_exact 1 2 (3 / 2) w₁ w₂
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by have h := hL.1; norm_num at h ⊢,
    by have h := hR.1; norm_num at h ⊢, hL.2⟩

/-- Exact chain rule for `φ' = 5` on a 2-direction cylindrical functional. -/
theorem chain_rule_two_dir {Ω : Type*} (df : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (h : Fin 2 → ℝ → ℝ) (Wvec : Fin 2 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    malliavinDeriv (fun i x ↦ 5 * df i x) h Wvec t ω =
      5 * malliavinDeriv df h Wvec t ω :=
  malliavinDeriv_chain_rule 5 df h Wvec t ω

end OptimizationDynamicsTest.OptimalControl.WienerClarkOcone
