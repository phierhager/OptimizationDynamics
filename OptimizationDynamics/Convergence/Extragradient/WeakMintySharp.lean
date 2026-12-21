/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Convergence.ExtragradientPlus.Lipschitz
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.Hilbert.Extragradient.TwoStep
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Convergence.Extragradient.Nonmonotone

/-!
# Sharp weak-Minty convergence rates and tightness for EG+

In the standard weak-Minty convention `-ρ ‖T x‖² ≤ ⟪T x, x - z⟫_ℝ` (encoded in
`OptimizationDynamics` as `IsWeakMintySolution (2 * ρ) (fun x ↦ innerSL ℝ (T x)) Set.univ z`),
the threshold for two-step extragradient (`extragradientPlus`) is `ρ < 1 / (2 * L)`.

This module proves:

* **Sharp upper bounds (`O(1/N)`):**
  * Optimal extrapolated step sizes `γ₁ = 1 / L`, `γ₂ = 1 / (2 * L) - ρ` yield
    `∑_{t < N} ‖T z̄_t‖² ≤ 4 L² ‖z₀ - z‖² / (1 - 2 L ρ)²` and best-iterate rate
    `4 L² ‖z₀ - z‖² / (N (1 - 2 L ρ)²)`.
  * For `0 ≤ ρ < 1 / (2 * L)`, midpoint step sizes give an `O(1/N)` best-iterate rate on the
    actual iterate residual `‖T z_t‖²` with explicit denominator `(1 - 2 L ρ)²`.
* **Sharpness / tightness at `ρ = 1 / (2 * L)`:**
  * The explicit 2D `L`-Lipschitz, `(1 / (2 * L))`-cohypomonotone operator
    `weakMintyCriticalOp L z = L * (-1/2 + i √3 / 2) * z` on `ℂ` has unique zero `0` satisfying
    `IsWeakMintySolution (2 * (1 / (2 * L)))`, yet `extragradientPlus` diverges exponentially to
    `∞` from every `z₀ ≠ 0` for:
    - every `0 ≤ γ₁ ≤ 1 / L` and every `γ₂ > 0`;
    - every classic EG+ step size `γ₁ > 0`, `γ₂ = γ₁ / 2`;
    - every classic Korpelevich equal step size `γ₁ = γ₂ = γ > 0`.
  * The near-threshold family `weakMintyLinearOp L ρ` (`0 ≤ ρ < 1 / (2 * L)`) proves the matching
    quadratic slowdown `1 - |m|² ≤ (3/2) (1 - 2 L ρ)²` for the optimal EG+ contraction factor.

## References

* [diakonikolas2021], Theorem 3.2, for EG+ with `ρ < 1 / (2 * L)`.
* [gorbunov2023], Theorem 4.2, for the two-step weak Minty descent framework.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal ComplexConjugate

namespace OptimizationDynamics

/-! ### Sharp `ρ < 1 / (2 * L)` upper bounds in real inner product spaces -/

section SharpUpperBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} {L : ℝ≥0}
  {ρ : ℝ} {z : H}

/-- **Sharp weak-Minty squared extrapolated residual budget for EG+.** For `L > 0`, `L`-Lipschitz
`T` on any real inner product space, `ρ < 1 / (2 * L)`, and `z` satisfying
`-ρ ‖T x‖² ≤ ⟪T x, x - z⟫_ℝ` (`IsWeakMintySolution (2 * ρ)`), the optimal step sizes
`γ₁ = 1 / L` and `γ₂ = 1 / (2 * L) - ρ` yield
`∑_{t < N} ‖T z̄_t‖² ≤ 4 L² ‖z₀ - z‖² / (1 - 2 L ρ)²`.

Adapted from [diakonikolas2021], Theorem 3.2, and [gorbunov2023], Theorem 4.2: differs from the
sources by stating the exact optimal constant in any real inner product space and allowing all
`ρ < 1 / (2 * L)` including negative `ρ`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N) with sharp constant 4 L² / (1 - 2 L ρ)²")]
theorem extragradient_plus_sharp_weak_minty_sum_sq_le (hT : LipschitzWith L T)
    (hL : 0 < (L : ℝ)) (hρ : ρ < 1 / (2 * (L : ℝ)))
    (hwm : IsWeakMintySolution (2 * ρ) (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H) (N : ℕ) :
    let γ₁ := 1 / (L : ℝ)
    let γ₂ := 1 / (2 * (L : ℝ)) - ρ
    ∑ t ∈ range N,
        ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
          γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (1 - 2 * (L : ℝ) * ρ) ^ 2 := by
  intro γ₁ γ₂
  have hγ₁ : 0 ≤ γ₁ := by positivity
  have hγ₁L : γ₁ * (L : ℝ) ≤ 1 := by simp [γ₁, hL.ne']
  have hγ₂ : 0 < γ₂ := by linarith
  have hgap : γ₂ < γ₁ - 2 * ρ := by
    change 1 / (2 * (L : ℝ)) - ρ < 1 / (L : ℝ) - 2 * ρ
    have : 1 / (L : ℝ) - 2 * ρ = 2 * (1 / (2 * (L : ℝ)) - ρ) := by field_simp [hL.ne']
    linarith
  have h := extragradient_plus_extrapolated_residual_sum_sq_le hT hγ₁ hγ₁L hγ₂ hgap hwm z₀ N
  have hden : ‖z₀ - z‖ ^ 2 / (γ₂ * (γ₁ - γ₂ - 2 * ρ)) =
      4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (1 - 2 * (L : ℝ) * ρ) ^ 2 := by
    have hne : 1 - 2 * (L : ℝ) * ρ ≠ 0 := by
      have : 2 * (L : ℝ) * ρ < 1 := by
        have := mul_lt_mul_of_pos_left hρ (show 0 < 2 * (L : ℝ) by positivity)
        field_simp [hL.ne'] at this
        linarith
      linarith
    simp only [γ₁, γ₂]
    field_simp [hL.ne', hne]
    rw [show (2 : ℝ) - (1 - 2 * L * ρ) - 2 ^ 2 * L * ρ = 1 - 2 * L * ρ by ring]
    field_simp [hne]
    ring
  rwa [hden] at h

/-- **Sharp best-iterate `O(1/N)` extrapolated residual rate for EG+.** Under the hypotheses of
`extragradient_plus_sharp_weak_minty_sum_sq_le`, for every `N > 0` some `t < N` achieves
`‖T z̄_t‖² ≤ 4 L² ‖z₀ - z‖² / (N (1 - 2 L ρ)²)`.

Adapted from [diakonikolas2021], Theorem 3.2: differs from the source by working in any real inner
product space with the exact optimal constant `4 L² / (1 - 2 L ρ)²`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N) with sharp factor (1 - 2 L ρ)⁻²")]
theorem extragradient_plus_sharp_weak_minty_best_iterate_rate (hT : LipschitzWith L T)
    (hL : 0 < (L : ℝ)) (hρ : ρ < 1 / (2 * (L : ℝ)))
    (hwm : IsWeakMintySolution (2 * ρ) (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H)
    {N : ℕ} (hN : 0 < N) :
    let γ₁ := 1 / (L : ℝ)
    let γ₂ := 1 / (2 * (L : ℝ)) - ρ
    ∃ t < N,
      ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
        γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / ((N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2) := by
  intro γ₁ γ₂
  have hsum := extragradient_plus_sharp_weak_minty_sum_sq_le hT hL hρ hwm z₀ N
  have hne : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hne
    (f := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t -
      γ₁ • T (extragradientPlus γ₁ γ₂ T z₀ t))‖ ^ 2)
    (g := fun _ ↦ 4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / ((N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2))
    (by
      rw [sum_const, card_range, nsmul_eq_mul,
        show (N : ℝ) * (4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 /
          ((N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2)) =
          4 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (1 - 2 * (L : ℝ) * ρ) ^ 2 by
          field_simp [hNR.ne']]
      exact hsum)
  exact ⟨t, mem_range.mp ht, hle⟩

/-- **Sharp `O(1/N)` actual-iterate residual rate for EG+ on weak Minty operators.** For `L > 0`,
`L`-Lipschitz `T` on any real inner product space, `0 ≤ ρ < 1 / (2 * L)`, and
`IsWeakMintySolution (2 * ρ)`, choosing `γ₁ = (2 ρ + 1 / L) / 2` and `γ₂ = (1 / L - 2 ρ) / 4`
gives `∃ t < N, ‖T z_t‖² ≤ 32 L² ‖z₀ - z‖² / (3 N (1 - 2 L ρ)²)`.

Adapted from [gorbunov2023], Theorem 4.2: differs from the source by explicitly optimizing the
step-size pair across the full interval `0 ≤ ρ < 1 / (2 * L)` in any real inner product space. -/
@[main_result, cite gorbunov2023 "Theorem 4.2 (arXiv v3)" (relation := adapted),
  convergence (problem := weakMinty) (algorithm := extragradientPlus) (mode := bestIterate)
    (rate := "O(1/N) for the actual iterate residual")]
theorem extragradient_plus_sharp_weak_minty_iterate_rate (hT : LipschitzWith L T)
    (hL : 0 < (L : ℝ)) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / (2 * (L : ℝ)))
    (hwm : IsWeakMintySolution (2 * ρ) (fun x ↦ innerSL ℝ (T x)) univ z) (z₀ : H)
    {N : ℕ} (hN : 0 < N) :
    let γ₁ := (2 * ρ + 1 / (L : ℝ)) / 2
    let γ₂ := (1 / (L : ℝ) - 2 * ρ) / 4
    ∃ t < N,
      ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 ≤
        32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (3 * (N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2) := by
  intro γ₁ γ₂
  have h2Lρ : 2 * (L : ℝ) * ρ < 1 := by
    have := mul_lt_mul_of_pos_left hρ (show 0 < 2 * (L : ℝ) by positivity)
    field_simp [hL.ne'] at this
    exact this
  have h1sub : 0 < 1 - 2 * (L : ℝ) * ρ := by linarith
  have hγ₁ : 0 < γ₁ := by positivity
  have hγ₁L_eq : γ₁ * (L : ℝ) = (1 + 2 * (L : ℝ) * ρ) / 2 := by
    simp only [γ₁]; field_simp [hL.ne']; ring
  have hγ₁L : γ₁ * (L : ℝ) < 1 := by linarith
  have hγ₂_eq : γ₂ = (1 - 2 * (L : ℝ) * ρ) / (4 * (L : ℝ)) := by
    simp only [γ₂]; field_simp [hL.ne']
  have hγ₂ : 0 < γ₂ := by rw [hγ₂_eq]; positivity
  have hgap : γ₂ ≤ γ₁ - 2 * ρ := by
    simp only [γ₁, γ₂]
    have h2ρ_lt : 2 * ρ < 1 / (L : ℝ) := by
      have : 2 * ρ * (L : ℝ) < 1 := by linarith
      exact (lt_div_iff₀ hL).mpr this
    linarith
  have hsum := extragradientPlus_residual_sum_sq_le hT hγ₁ hγ₁L hγ₂ hgap hwm z₀ N
  have hden_lb : 3 * (1 - 2 * (L : ℝ) * ρ) ^ 2 / (32 * (L : ℝ) ^ 2) ≤
      γ₁ * γ₂ * (1 - (L : ℝ) ^ 2 * γ₁ ^ 2) := by
    have hγ₁_lb : 1 / (2 * (L : ℝ)) ≤ γ₁ := by
      have : 1 / (2 * (L : ℝ)) = (1 / (L : ℝ)) / 2 := by ring
      change 1 / (2 * (L : ℝ)) ≤ (2 * ρ + 1 / (L : ℝ)) / 2
      linarith
    have hfac_lb : 3 * (1 - 2 * (L : ℝ) * ρ) / 4 ≤ 1 - (L : ℝ) ^ 2 * γ₁ ^ 2 := by
      have : (L : ℝ) ^ 2 * γ₁ ^ 2 = (γ₁ * (L : ℝ)) ^ 2 := by ring
      rw [this, hγ₁L_eq]
      nlinarith [mul_nonneg hL.le hρ0]
    have hprod1 : (1 / (2 * (L : ℝ))) * γ₂ ≤ γ₁ * γ₂ :=
      mul_le_mul_of_nonneg_right hγ₁_lb hγ₂.le
    have hprod2 : (1 / (2 * (L : ℝ))) * γ₂ * (3 * (1 - 2 * (L : ℝ) * ρ) / 4) ≤
        γ₁ * γ₂ * (1 - (L : ℝ) ^ 2 * γ₁ ^ 2) :=
      mul_le_mul hprod1 hfac_lb (by positivity) (mul_nonneg hγ₁.le hγ₂.le)
    rw [hγ₂_eq] at hprod2
    convert hprod2 using 1
    · field_simp [hL.ne']; ring
    · rw [hγ₂_eq]
  have hbound : ∑ t ∈ range N, ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2 ≤
      32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (3 * (1 - 2 * (L : ℝ) * ρ) ^ 2) := by
    calc ∑ t ∈ range N, ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2
        ≤ ‖z₀ - z‖ ^ 2 / (γ₁ * γ₂ * (1 - (L : ℝ) ^ 2 * γ₁ ^ 2)) := hsum
      _ ≤ ‖z₀ - z‖ ^ 2 / (3 * (1 - 2 * (L : ℝ) * ρ) ^ 2 / (32 * (L : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_lb
      _ = 32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (3 * (1 - 2 * (L : ℝ) * ρ) ^ 2) := by
          field_simp [hL.ne', h1sub.ne']
  have hne : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hne
    (f := fun t ↦ ‖T (extragradientPlus γ₁ γ₂ T z₀ t)‖ ^ 2)
    (g := fun _ ↦ 32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 /
      (3 * (N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2))
    (by
      rw [sum_const, card_range, nsmul_eq_mul,
        show (N : ℝ) * (32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 /
          (3 * (N : ℝ) * (1 - 2 * (L : ℝ) * ρ) ^ 2)) =
          32 * (L : ℝ) ^ 2 * ‖z₀ - z‖ ^ 2 / (3 * (1 - 2 * (L : ℝ) * ρ) ^ 2) by
          field_simp [hNR.ne']]
      exact hbound)
  exact ⟨t, mem_range.mp ht, hle⟩

end SharpUpperBounds

/-! ### Exact 2D tightness at the threshold `ρ = 1 / (2 * L)` and near-threshold slowdown -/

section Tightness

/-- The unit primitive cube root of unity `u = -1/2 + i √3 / 2`. -/
noncomputable def weakMintyCriticalUnit : ℂ :=
  (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The critical 2D linear operator `T_crit(z) = L * (-1/2 + i √3 / 2) * z` on `ℂ`, which is
`L`-Lipschitz and `(1 / (2 * L))`-cohypomonotone. -/
noncomputable def weakMintyCriticalOp (L : ℝ) (z : ℂ) : ℂ :=
  (L : ℂ) * weakMintyCriticalUnit * z

/-- The near-threshold 2D linear family `T_ρ(z) = L * (-L ρ + i √(1 - L² ρ²)) * z` on `ℂ`. -/
noncomputable def weakMintyLinearOp (L ρ : ℝ) (z : ℂ) : ℂ :=
  (L : ℂ) * ((-(L * ρ) : ℂ) + ((Real.sqrt (1 - (L * ρ) ^ 2) : ℝ) : ℂ) * Complex.I) * z

private theorem norm_weakMintyLinearUnit {c : ℝ} (hc : c ^ 2 ≤ 1) :
    ‖((-c : ℝ) : ℂ) + ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) * Complex.I‖ = 1 := by
  have hsq : ‖((-c : ℝ) : ℂ) + ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have hsqrt : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
      Real.mul_self_sqrt (by linarith)
    linarith
  nlinarith [norm_nonneg (((-c : ℝ) : ℂ) + ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) * Complex.I)]

private theorem norm_weakMintyCriticalUnit : ‖weakMintyCriticalUnit‖ = 1 := by
  have h : weakMintyCriticalUnit =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [weakMintyCriticalUnit]
    have hs : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hs]
    push_cast
    ring
  rw [h]
  exact norm_weakMintyLinearUnit (by norm_num)

private theorem real_inner_mul_complex (u z : ℂ) : ⟪u * z, z⟫_ℝ = u.re * ‖z‖ ^ 2 := by
  rw [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im]
  ring

/-- `weakMintyCriticalOp L` is `L`-Lipschitz for `L ≥ 0`. -/
@[folklore, nolint taxonomy]
theorem weakMintyCriticalOp_lipschitzWith {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith ⟨L, hL⟩ (weakMintyCriticalOp L) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, weakMintyCriticalOp, weakMintyCriticalOp, ← mul_sub,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL, norm_weakMintyCriticalUnit,
      mul_one]
    rfl

/-- `weakMintyCriticalOp L` is `(1 / (2 * L))`-cohypomonotone and satisfies
`IsWeakMintySolution (2 * (1 / (2 * L)))` at `0`. -/
@[folklore, nolint taxonomy]
theorem weakMintyCriticalOp_isWeakMinty {L : ℝ} (hL : 0 < L) :
    IsWeakMintySolution (2 * (1 / (2 * L))) (fun x ↦ innerSL ℝ (weakMintyCriticalOp L x)) univ
      (0 : ℂ) := by
  rw [isWeakMintySolution_innerSL_iff]
  refine ⟨mem_univ _, fun x _ ↦ ?_⟩
  rw [sub_zero, weakMintyCriticalOp, real_inner_mul_complex, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hL.le, norm_weakMintyCriticalUnit, mul_one, mul_pow]
  have hre : ((L : ℂ) * weakMintyCriticalUnit).re = -(L / 2) := by
    simp [weakMintyCriticalUnit, Complex.mul_re]
    ring
  rw [hre]
  field_simp [hL.ne']
  linarith [sq_nonneg ‖x‖]

private theorem extragradientPlus_linear_complex (μ : ℂ) (γ₁ γ₂ : ℝ) (z₀ : ℂ) (t : ℕ) :
    extragradientPlus γ₁ γ₂ (fun z : ℂ ↦ μ * z) z₀ t =
      (1 - (γ₂ : ℂ) * μ * (1 - (γ₁ : ℂ) * μ)) ^ t * z₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [extragradientPlus_succ, ih, pow_succ']
    simp only [Complex.real_smul]
    ring

private theorem norm_sq_critical_multiplier (a b : ℝ) :
    ‖(1 : ℂ) - (b : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit) *
        (1 - (a : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit))‖ ^ 2 =
      1 + b * (1 - a) + b ^ 2 * (1 + a + a ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, weakMintyCriticalUnit]
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring_nf
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith [hsq]
  rw [hsq, h4]
  ring

private theorem tendsto_pow_mul_atTop_of_one_lt_norm_sq {m z₀ : ℂ} (hm : 1 < ‖m‖ ^ 2)
    (hz₀ : z₀ ≠ 0) : Tendsto (fun t : ℕ ↦ ‖m ^ t * z₀‖) atTop atTop := by
  have hm1 : 1 < ‖m‖ := by nlinarith [norm_nonneg m]
  have hz_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hpow : Tendsto (fun t : ℕ ↦ ‖m‖ ^ t * ‖z₀‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hm1).atTop_mul_const hz_pos
  simpa only [norm_mul, norm_pow] using hpow

/-- **Tightness of the weak-Minty threshold `ρ < 1 / (2 * L)` for EG+ with `γ₁ ≤ 1 / L`.** At
`ρ = 1 / (2 * L)`, the `L`-Lipschitz operator `weakMintyCriticalOp L` on `ℂ` satisfies
`IsWeakMintySolution (2 * (1 / (2 * L)))`, yet for every `0 ≤ γ₁ ≤ 1 / L`, every `γ₂ > 0`, and
every `z₀ ≠ 0`, `‖extragradientPlus γ₁ γ₂ (weakMintyCriticalOp L) z₀ t‖ → +∞`.

Adapted from [diakonikolas2021], Theorem 3.2: differs from the source by providing an explicit
complex linear counterexample proving divergence across the entire region `0 ≤ γ₁ ≤ 1 / L`,
`γ₂ > 0`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted), nolint taxonomy]
theorem extragradient_plus_critical_diverges_of_le_inv {L γ₁ γ₂ : ℝ} (hL : 0 < L)
    (hγ₁0 : 0 ≤ γ₁) (hγ₁ : γ₁ ≤ 1 / L) (hγ₂ : 0 < γ₂) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Tendsto (fun t : ℕ ↦ ‖extragradientPlus γ₁ γ₂ (weakMintyCriticalOp L) z₀ t‖) atTop atTop := by
  have hiter : ∀ t, extragradientPlus γ₁ γ₂ (weakMintyCriticalOp L) z₀ t =
      (1 - ((γ₂ * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit) *
        (1 - ((γ₁ * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit))) ^ t * z₀ := fun t ↦ by
    have h := extragradientPlus_linear_complex ((L : ℂ) * weakMintyCriticalUnit) γ₁ γ₂ z₀ t
    rw [show (fun z : ℂ ↦ (L : ℂ) * weakMintyCriticalUnit * z) = weakMintyCriticalOp L from rfl]
      at h
    rw [h]
    congr 2
    push_cast
    ring
  simp_rw [hiter]
  refine tendsto_pow_mul_atTop_of_one_lt_norm_sq ?_ hz₀
  rw [norm_sq_critical_multiplier]
  set a := γ₁ * L
  set b := γ₂ * L
  have ha0 : 0 ≤ a := mul_nonneg hγ₁0 hL.le
  have ha1 : a ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hγ₁ hL.le
    field_simp [hL.ne'] at this
    exact this
  have hb0 : 0 < b := mul_pos hγ₂ hL
  nlinarith [sq_nonneg a]

/-- **Tightness for classic half-step EG+ (`γ₂ = γ₁ / 2`) at `ρ = 1 / (2 * L)`.** For every
`L > 0`, every `γ₁ > 0`, and every `z₀ ≠ 0`, classic EG+ with `γ₂ = γ₁ / 2` diverges exponentially
to `∞` on `weakMintyCriticalOp L`.

Adapted from [diakonikolas2021], Theorem 3.2: differs from the source by ruling out convergence for
every positive step size `γ₁ > 0` at the exact threshold `ρ = 1 / (2 * L)`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted), nolint taxonomy]
theorem extragradient_plus_half_step_critical_diverges {L γ₁ : ℝ} (hL : 0 < L)
    (hγ₁ : 0 < γ₁) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Tendsto (fun t : ℕ ↦ ‖extragradientPlus γ₁ (γ₁ / 2) (weakMintyCriticalOp L) z₀ t‖)
      atTop atTop := by
  have hiter : ∀ t, extragradientPlus γ₁ (γ₁ / 2) (weakMintyCriticalOp L) z₀ t =
      (1 - (((γ₁ / 2) * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit) *
        (1 - ((γ₁ * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit))) ^ t * z₀ := fun t ↦ by
    have h := extragradientPlus_linear_complex ((L : ℂ) * weakMintyCriticalUnit) γ₁ (γ₁ / 2) z₀ t
    rw [show (fun z : ℂ ↦ (L : ℂ) * weakMintyCriticalUnit * z) = weakMintyCriticalOp L from rfl]
      at h
    rw [h]
    congr 2
    push_cast
    ring
  simp_rw [hiter]
  refine tendsto_pow_mul_atTop_of_one_lt_norm_sq ?_ hz₀
  rw [norm_sq_critical_multiplier]
  set a := γ₁ * L
  have ha : 0 < a := mul_pos hγ₁ hL
  have hpos : 0 < (a / 2) * (1 - a) + (a / 2) ^ 2 * (1 + a + a ^ 2) := by
    have hfac : (a / 2) * (1 - a) + (a / 2) ^ 2 * (1 + a + a ^ 2) =
        a / 4 * (a ^ 3 + a ^ 2 - a + 2) := by ring
    rw [hfac]
    have hpoly : 0 < a ^ 3 + a ^ 2 - a + 2 := by
      nlinarith [sq_nonneg (a - 1 / 2), mul_nonneg ha.le (sq_nonneg (a - 1))]
    positivity
  have heq : (γ₁ / 2) * L = a / 2 := by simp [a]; ring
  rw [heq]
  linarith

/-- **Tightness for classic equal-step extragradient (`γ₁ = γ₂ = γ`) at `ρ = 1 / (2 * L)`.** For
every `L > 0`, every `γ > 0`, and every `z₀ ≠ 0`, Korpelevich's extragradient diverges
exponentially to `∞` on `weakMintyCriticalOp L`.

Adapted from [gorbunov2023], Theorem 4.2: differs from the source by explicitly exhibiting
divergence for every `γ > 0` at `ρ = 1 / (2 * L)`. -/
@[folklore, nolint taxonomy]
theorem extragradient_equal_step_critical_diverges {L γ : ℝ} (hL : 0 < L)
    (hγ : 0 < γ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Tendsto (fun t : ℕ ↦ ‖extragradientPlus γ γ (weakMintyCriticalOp L) z₀ t‖) atTop atTop := by
  have hiter : ∀ t, extragradientPlus γ γ (weakMintyCriticalOp L) z₀ t =
      (1 - ((γ * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit) *
        (1 - ((γ * L : ℝ) : ℂ) * ((1 : ℂ) * weakMintyCriticalUnit))) ^ t * z₀ := fun t ↦ by
    have h := extragradientPlus_linear_complex ((L : ℂ) * weakMintyCriticalUnit) γ γ z₀ t
    rw [show (fun z : ℂ ↦ (L : ℂ) * weakMintyCriticalUnit * z) = weakMintyCriticalOp L from rfl]
      at h
    rw [h]
    congr 2
    push_cast
    ring
  simp_rw [hiter]
  refine tendsto_pow_mul_atTop_of_one_lt_norm_sq ?_ hz₀
  rw [norm_sq_critical_multiplier]
  set a := γ * L
  have ha : 0 < a := mul_pos hγ hL
  have : a * (1 - a) + a ^ 2 * (1 + a + a ^ 2) = a + a ^ 3 + a ^ 4 := by ring
  linarith [pow_pos ha 3, pow_pos ha 4]

/-- `weakMintyLinearOp L ρ` is `L`-Lipschitz and satisfies `IsWeakMintySolution (2 * ρ)` at `0`
whenever `L > 0` and `0 ≤ L * ρ ≤ 1`. -/
@[folklore, nolint taxonomy]
theorem weakMintyLinearOp_lipschitz_and_weak_minty {L ρ : ℝ} (hL : 0 < L)
    (hρ0 : 0 ≤ ρ) (hρ1 : L * ρ ≤ 1) :
    LipschitzWith ⟨L, hL.le⟩ (weakMintyLinearOp L ρ) ∧
      IsWeakMintySolution (2 * ρ) (fun x ↦ innerSL ℝ (weakMintyLinearOp L ρ x)) univ (0 : ℂ) := by
  have hunit := norm_weakMintyLinearUnit (c := L * ρ) (by nlinarith [mul_nonneg hL.le hρ0])
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, weakMintyLinearOp, weakMintyLinearOp, ← mul_sub, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have h1 : ‖(-(L * ρ) : ℂ) + ((Real.sqrt (1 - (L * ρ) ^ 2) : ℝ) : ℂ) * Complex.I‖ = 1 := by
      rw [show (-(L * ρ) : ℂ) = ((-(L * ρ) : ℝ) : ℂ) by push_cast; ring]
      exact hunit
    rw [h1, mul_one]
    rfl
  · rw [isWeakMintySolution_innerSL_iff]
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    rw [sub_zero, weakMintyLinearOp, real_inner_mul_complex, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hL.le]
    have h1 : ‖(-(L * ρ) : ℂ) + ((Real.sqrt (1 - (L * ρ) ^ 2) : ℝ) : ℂ) * Complex.I‖ = 1 := by
      rw [show (-(L * ρ) : ℂ) = ((-(L * ρ) : ℝ) : ℂ) by push_cast; ring]
      exact hunit
    rw [h1, mul_one, mul_pow]
    have hre : ((L : ℂ) * ((-(L * ρ) : ℂ) +
        ((Real.sqrt (1 - (L * ρ) ^ 2) : ℝ) : ℂ) * Complex.I)).re = -(L ^ 2 * ρ) := by
      simp [Complex.mul_re]
      ring
    rw [hre]
    ring_nf
    linarith

/-- **Near-threshold quadratic slowdown factor for optimal EG+.** For `L > 0` and
`0 ≤ ρ < 1 / (2 * L)`, running EG+ with the optimal step sizes `γ₁ = 1 / L` and
`γ₂ = 1 / (2 * L) - ρ` on the `L`-Lipschitz, `ρ`-weak-Minty operator `weakMintyLinearOp L ρ` gives
`extragradientPlus γ₁ γ₂ (weakMintyLinearOp L ρ) z₀ t = m ^ t * z₀` with
`1 - (3 / 2) * (1 - 2 * L * ρ) ^ 2 ≤ ‖m‖ ^ 2`, matching the `(1 - 2 * L * ρ) ^ 2` denominator in
`extragradient_plus_sharp_weak_minty_best_iterate_rate`.

Adapted from [diakonikolas2021], Theorem 3.2: differs from the source by explicitly bounding the
per-step squared contraction factor on the 2D linear family `weakMintyLinearOp`. -/
@[main_result, cite diakonikolas2021 "Theorem 3.2" (relation := adapted), nolint taxonomy]
theorem extragradient_plus_weak_minty_near_threshold_lower_bound {L ρ : ℝ} (hL : 0 < L)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / (2 * L)) (z₀ : ℂ) :
    let γ₁ := 1 / L
    let γ₂ := 1 / (2 * L) - ρ
    let u : ℂ := (-(L * ρ) : ℂ) + ((Real.sqrt (1 - (L * ρ) ^ 2) : ℝ) : ℂ) * Complex.I
    let m : ℂ := 1 - (γ₂ : ℂ) * ((L : ℂ) * u) * (1 - (γ₁ : ℂ) * ((L : ℂ) * u))
    (∀ t : ℕ, extragradientPlus γ₁ γ₂ (weakMintyLinearOp L ρ) z₀ t = m ^ t * z₀) ∧
      1 - (3 / 2 : ℝ) * (1 - 2 * L * ρ) ^ 2 ≤ ‖m‖ ^ 2 := by
  intro γ₁ γ₂ u m
  refine ⟨fun t ↦ extragradientPlus_linear_complex ((L : ℂ) * u) γ₁ γ₂ z₀ t, ?_⟩
  set c := L * ρ
  set b := (1 - 2 * c) / 2
  have hc0 : 0 ≤ c := mul_nonneg hL.le hρ0
  have hc_lt : c < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hρ (show 0 < 2 * L by positivity)
    field_simp [hL.ne'] at this
    exact by linarith
  have hm_eq : m = 1 - (b : ℂ) * u * (1 - u) := by
    have hγ₁L : (γ₁ : ℂ) * (L : ℂ) = 1 := by
      exact_mod_cast (show γ₁ * L = 1 by simp [γ₁, hL.ne'])
    have hγ₂L : (γ₂ : ℂ) * (L : ℂ) = (b : ℂ) := by
      exact_mod_cast (show γ₂ * L = b by simp [γ₂, b, c]; field_simp [hL.ne'])
    dsimp only [m]
    rw [← mul_assoc (γ₁ : ℂ), hγ₁L, one_mul, ← mul_assoc (γ₂ : ℂ), hγ₂L]
  rw [hm_eq, Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 - (b : ℂ) * u * (1 - u)).re = 1 - b * ((1 - 2 * c) * (1 + c)) := by
    have hsqrt : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
      Real.mul_self_sqrt (by nlinarith)
    simp only [u, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, neg_zero,
      Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im]
    ring_nf
    have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [show (L : ℝ) ^ 2 * ρ ^ 2 = c ^ 2 by simp [c]; ring,
      show b * L * ρ = b * c by simp [c]; ring, hsq]
    ring
  rw [hre]
  have hnonneg : 0 ≤ (1 - (b : ℂ) * u * (1 - u)).im * (1 - (b : ℂ) * u * (1 - u)).im :=
    mul_self_nonneg _
  have hsub : 1 - b * ((1 - 2 * c) * (1 + c)) = 1 - (1 - 2 * c) ^ 2 * (1 + c) / 2 := by
    simp [b]; ring
  rw [hsub]
  have ht_pos : 0 ≤ (1 - 2 * c) ^ 2 * (1 + c) / 2 := by positivity
  have ht_le : (1 - 2 * c) ^ 2 * (1 + c) / 2 ≤ (3 / 4 : ℝ) * (1 - 2 * c) ^ 2 := by
    nlinarith [sq_nonneg (1 - 2 * c)]
  nlinarith [hnonneg, ht_pos, ht_le, sq_nonneg ((1 - 2 * c) ^ 2 * (1 + c) / 2)]

end Tightness

end OptimizationDynamics
