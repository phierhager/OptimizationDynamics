/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Extragradient with two step sizes

Given an operator `T`, the iteration first evaluates it at `x` and uses an extrapolation step
to form `xb = x - γ₁ • T x`. It then takes the update `x⁺ = x - γ₂ • T xb`.
Equal step sizes recover Korpelevich's method [korpelevich1976]. Distinct step sizes give the
EG+ iteration of [diakonikolas2021].

## Main results

* `extragradientPlus` and its recursion equations.
* `extragradientPlus_stepDescent`: the one-step estimate from [gorbunov2023], Lemma 4.1.
* `extragradientPlus_descent`: the estimate along the iterates of a Lipschitz operator.

## References

* [korpelevich1976] and [diakonikolas2021] for the methods.
* [gorbunov2023], arXiv 2210.13831v3, Lemma 4.1, for the one-step inequality.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The iterates of the *extragradient method* with extrapolation step `γ₁` and update step
`γ₂`: `z_{t+1} = z_t - γ₂ T (z_t - γ₁ T z_t)` from `z_0 = z₀`. -/
def extragradientPlus (γ₁ γ₂ : ℝ) (T : E → E) (z₀ : E) : ℕ → E
  | 0 => z₀
  | t + 1 => extragradientPlus γ₁ γ₂ T z₀ t -
      γ₂ • T (extragradientPlus γ₁ γ₂ T z₀ t - γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))

variable {T : E → E} {γ₁ γ₂ : ℝ} {z₀ : E}

@[simp]
theorem extragradientPlus_zero : extragradientPlus γ₁ γ₂ T z₀ 0 = z₀ :=
  rfl

theorem extragradientPlus_succ (t : ℕ) :
    extragradientPlus γ₁ γ₂ T z₀ (t + 1) = extragradientPlus γ₁ γ₂ T z₀ t -
      γ₂ • T (extragradientPlus γ₁ γ₂ T z₀ t - γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t)) :=
  rfl

end Definitions

section OneStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {x z : H}
  {γ₁ γ₂ ρ L : ℝ}

/-- **One-step inequality of the extragradient method with two step sizes** ([gorbunov2023],
Lemma 4.1). Let `xb = x - γ₁ T x` and `x⁺ = x - γ₂ T xb` with `γ₁, γ₂ ≥ 0`. If
`‖T xb - T x‖ ≤ L ‖xb - x‖` and `z` satisfies the weak Minty inequality
`-(ρ / 2) ‖T xb‖² ≤ ⟪T xb, xb - z⟫` at `xb`, then
`‖x⁺ - z‖² ≤ ‖x - z‖² - γ₂ (γ₁ - γ₂ - ρ) ‖T xb‖² - γ₁ γ₂ (1 - L² γ₁²) ‖T x‖²`.
The source states it for `L`-Lipschitz, `ρ'`-star-negatively comonotone operators on `ℝ^d`
(`ρ = 2ρ'`); here only the two pointwise inequalities are assumed, in any real inner product
space. -/
@[main_result, cite gorbunov2023 "Lemma 4.1 (arXiv v3)" (relation := generalizes)]
theorem extragradientPlus_stepDescent (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hL : ‖T (x - γ₁ • T x) - T x‖ ≤ L * ‖(x - γ₁ • T x) - x‖)
    (hwm : -(ρ / 2) * ‖T (x - γ₁ • T x)‖ ^ 2 ≤ ⟪T (x - γ₁ • T x), (x - γ₁ • T x) - z⟫_ℝ) :
    ‖x - γ₂ • T (x - γ₁ • T x) - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 -
      γ₂ * (γ₁ - γ₂ - ρ) * ‖T (x - γ₁ • T x)‖ ^ 2 -
      γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) * ‖T x‖ ^ 2 := by
  set xb := x - γ₁ • T x with hxb
  set a := T xb
  set b := T x
  have hdist : ‖xb - x‖ = γ₁ * ‖b‖ := by
    rw [hxb, show x - γ₁ • T x - x = -(γ₁ • T x) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ₁]
  rw [hdist] at hL
  have hL2 : ‖a - b‖ ^ 2 ≤ L ^ 2 * γ₁ ^ 2 * ‖b‖ ^ 2 := by
    have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
    calc ‖a - b‖ ^ 2 ≤ (L * (γ₁ * ‖b‖)) ^ 2 := pow_le_pow_left₀ h0 hL 2
      _ = L ^ 2 * γ₁ ^ 2 * ‖b‖ ^ 2 := by ring
  have hpol : 2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  have hin : ⟪x - z, a⟫_ℝ = ⟪a, xb - z⟫_ℝ + γ₁ * ⟪a, b⟫_ℝ := by
    rw [show x - z = (xb - z) + γ₁ • b by rw [hxb]; abel, inner_add_left, real_inner_smul_left,
      real_inner_comm, real_inner_comm b a]
  rw [show x - γ₂ • a - z = (x - z) - γ₂ • a by abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg hγ₂, hin]
  have h1 := mul_le_mul_of_nonneg_left hwm hγ₂
  have h3 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hγ₁ hγ₂)
  linear_combination 2 * h1 + h3 - (γ₁ * γ₂) * hpol

end OneStep

section Descent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {z : H}
  {γ₁ γ₂ ρ : ℝ} {L : ℝ≥0}

/-- **Descent of the extragradient method.** For `L`-Lipschitz `T`, `γ₁, γ₂ ≥ 0` and a weak
Minty solution `z` with parameter `ρ`, the iterates `z_t` and extrapolated points
`z̄_t = z_t - γ₁ T z_t` satisfy
`‖z_{t+1} - z‖² ≤ ‖z_t - z‖² - γ₂ (γ₁ - γ₂ - ρ) ‖T z̄_t‖² - γ₁ γ₂ (1 - L² γ₁²) ‖T z_t‖²`. -/
theorem extragradientPlus_descent (hT : LipschitzWith L T) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hwm : IsWeakMintySolution ρ (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (t : ℕ) :
    ‖extragradientPlus γ₁ γ₂ T z₀ (t + 1) - z‖ ^ 2 ≤ ‖extragradientPlus γ₁ γ₂ T z₀ t - z‖ ^ 2 -
      γ₂ * (γ₁ - γ₂ - ρ) *
        ‖T (extragradientPlus γ₁ γ₂ T z₀ t - γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 -
      γ₁ * γ₂ * (1 - L ^ 2 * γ₁ ^ 2) * ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 :=
  extragradientPlus_stepDescent hγ₁ hγ₂ (hT.norm_sub_le _ _)
    ((isWeakMintySolution_innerSL_iff.mp hwm).2 (mem_univ _))

end Descent

@[deprecated (since := "2026-12-13")]
alias norm_extragradientStep_sub_sq_le := OptimizationDynamics.extragradientPlus_stepDescent

end OptimizationDynamics
