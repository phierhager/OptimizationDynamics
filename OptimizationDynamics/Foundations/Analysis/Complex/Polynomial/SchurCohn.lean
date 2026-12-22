/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.ComputeDegree

/-!
# The Schur–Cohn criterion for complex quadratics

Both roots of the monic complex quadratic `μ² + p μ + q` lie in the open unit disc if and only if

  `|q| < 1` and `|p - q p̄| < 1 - |q|²`.

This is the Schur–Cohn stability test for degree two: the first condition compares the constant
term with the leading coefficient, the second asks the root of the (linear) Schur transform
`(f(μ) - q f*(μ)) / μ = (1 - |q|²) μ + (p - q p̄)`, where `f*(μ) = q̄ μ² + p̄ μ + 1`, to lie in the
open unit disc.

## Main results

* `Complex.schurCohn_identity`: for `p = -(μ + ν)`, `q = ν μ`,
  `p - q p̄ = μ (|ν|² - 1) - ν (1 - |μ|²)`.
* `Complex.norm_lt_one_of_schurCohn`: sufficiency.
* `Complex.forall_norm_lt_one_iff_schurCohn`: the criterion as an equivalence.
* `Polynomial.forall_mem_roots_norm_lt_one_iff_schurCohn`: the same for the roots of the
  polynomial `X² + C p X + C q`.

## Implementation notes

Proof: let `μ, ν` be the roots, so `p = -(μ + ν)` and `q = μ ν`. Write `a = |μ|`, `b = |ν|`. By the
identity, `|p - q p̄| ≤ a (1 - b²) + b (1 - a²) = 1 - a²b² - (1 - a)(1 - b)(1 - ab)` gives
necessity. For sufficiency, if `a ≥ 1` then `b < 1` (as `ab = |q| < 1`) and the reverse triangle
inequality gives `|p - q p̄| ≥ a (1 - b²) - b (a² - 1) ≥ 1 - a²b²`, because
`(a - 1)(1 - b)(1 - ab) ≥ 0`.
-/

public section

open ComplexConjugate

namespace Complex

/-- The Schur–Cohn identity: for the coefficients `p = -(μ + ν)`, `q = ν μ` of the quadratic with
roots `μ, ν`, `p - q p̄ = μ (|ν|² - 1) - ν (1 - |μ|²)`. -/
theorem schurCohn_identity (μ ν : ℂ) :
    -(μ + ν) - ν * μ * conj (-(μ + ν)) =
      μ * ((‖ν‖ ^ 2 - 1 : ℝ) : ℂ) - ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : μ * conj μ = (‖μ‖ : ℂ) ^ 2 := mul_conj' μ
  have h2 : ν * conj ν = (‖ν‖ : ℂ) ^ 2 := mul_conj' ν
  simp only [map_neg, map_add, ofReal_sub, ofReal_one, ofReal_pow]
  linear_combination ν * h1 + μ * h2

/-- Every monic complex quadratic splits: there are `μ₁, μ₂` with `μ₁ + μ₂ = -p`, `μ₁ μ₂ = q`,
and the roots of `μ² + p μ + q` are exactly `μ₁` and `μ₂`. This packages mathlib's
`quadratic_eq_zero_iff` (with a square root of the discriminant) together with Vieta's formulas. -/
theorem exists_quadratic_roots (p q : ℂ) :
    ∃ μ₁ μ₂ : ℂ, μ₁ + μ₂ = -p ∧ μ₁ * μ₂ = q ∧
      ∀ μ : ℂ, μ ^ 2 + p * μ + q = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = p ^ 2 - 4 * q :=
    ⟨(p ^ 2 - 4 * q) ^ ((2 : ℕ)⁻¹ : ℂ), cpow_nat_inv_pow _ two_ne_zero⟩
  refine ⟨(-p + d) / 2, (-p - d) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hd, ?_⟩
  intro μ
  have key : μ ^ 2 + p * μ + q = (μ - (-p + d) / 2) * (μ - (-p - d) / 2) := by
    linear_combination (1 / 4 : ℂ) * hd
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Schur–Cohn criterion for complex quadratics, sufficiency.** If `|q| < 1` and
`|p - q p̄| < 1 - |q|²`, every root `μ` of `μ² + p μ + q` satisfies `|μ| < 1`.
See [marden1966] for the Schur–Cohn root-counting criterion. -/
@[main_result, cite marden1966 "Schur–Cohn criterion, degree two" (relation := specializes)]
theorem norm_lt_one_of_schurCohn {p q : ℂ} (hq : ‖q‖ < 1) (hp : ‖p - q * conj p‖ < 1 - ‖q‖ ^ 2)
    {μ : ℂ} (hμ : μ ^ 2 + p * μ + q = 0) : ‖μ‖ < 1 := by
  by_contra hx
  rw [not_lt] at hx
  set ν : ℂ := -p - μ with hν
  have hpν : p = -(μ + ν) := by rw [hν]; ring
  have hqν : q = ν * μ := by rw [hν]; linear_combination hμ
  have hqn : ‖q‖ = ‖ν‖ * ‖μ‖ := by rw [hqν, norm_mul]
  have hy : ‖ν‖ < 1 := by nlinarith [norm_nonneg ν]
  have hid : p - q * conj p = μ * ((‖ν‖ ^ 2 - 1 : ℝ) : ℂ) - ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hpν, hqν]; exact schurCohn_identity μ ν
  have hlow : ‖μ‖ * (1 - ‖ν‖ ^ 2) - ‖ν‖ * (‖μ‖ ^ 2 - 1) ≤ ‖p - q * conj p‖ := by
    rw [hid]
    have hA : ‖μ * ((‖ν‖ ^ 2 - 1 : ℝ) : ℂ)‖ = ‖μ‖ * (1 - ‖ν‖ ^ 2) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith [norm_nonneg ν])]
      ring
    have hB : ‖ν * ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ)‖ = ‖ν‖ * (‖μ‖ ^ 2 - 1) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
      ring
    rw [← hA, ← hB]
    exact norm_sub_norm_le _ _
  rw [hqn] at hp
  have hprod : 0 ≤ (‖μ‖ - 1) * (1 - ‖ν‖) * (1 - ‖ν‖ * ‖μ‖) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by rw [← hqn]; linarith)
  nlinarith

/-- **Schur–Cohn criterion for complex quadratics.** Both roots of `μ² + p μ + q` lie in the open
unit disc if and only if `|q| < 1` and `|p - q p̄| < 1 - |q|²`. This is the degree-two case
of the Schur–Cohn root-counting criterion in [marden1966]. -/
@[main_result, cite marden1966 "Schur–Cohn criterion, degree two" (relation := specializes)]
theorem forall_norm_lt_one_iff_schurCohn (p q : ℂ) :
    (∀ μ : ℂ, μ ^ 2 + p * μ + q = 0 → ‖μ‖ < 1) ↔
      ‖q‖ < 1 ∧ ‖p - q * conj p‖ < 1 - ‖q‖ ^ 2 := by
  refine ⟨fun h => ?_, fun ⟨hq, hp⟩ μ hμ => norm_lt_one_of_schurCohn hq hp hμ⟩
  obtain ⟨μ₁, μ₂, hsum, hprod, hroot⟩ := exists_quadratic_roots p q
  have h1 : ‖μ₁‖ < 1 := h μ₁ ((hroot μ₁).mpr (Or.inl rfl))
  have h2 : ‖μ₂‖ < 1 := h μ₂ ((hroot μ₂).mpr (Or.inr rfl))
  have hn1 : (0 : ℝ) ≤ ‖μ₁‖ := norm_nonneg _
  have hn2 : (0 : ℝ) ≤ ‖μ₂‖ := norm_nonneg _
  have hq : ‖q‖ = ‖μ₁‖ * ‖μ₂‖ := by rw [← hprod, norm_mul]
  have hid : p - q * conj p
      = μ₁ * ((‖μ₂‖ ^ 2 - 1 : ℝ) : ℂ) - μ₂ * ((1 - ‖μ₁‖ ^ 2 : ℝ) : ℂ) := by
    have hp' : p = -(μ₁ + μ₂) := by linear_combination hsum
    have hq' : q = μ₂ * μ₁ := by rw [← hprod]; ring
    rw [hp', hq']
    exact schurCohn_identity μ₁ μ₂
  have hA : ‖μ₁ * ((‖μ₂‖ ^ 2 - 1 : ℝ) : ℂ)‖ = ‖μ₁‖ * (1 - ‖μ₂‖ ^ 2) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
    ring
  have hB : ‖μ₂ * ((1 - ‖μ₁‖ ^ 2 : ℝ) : ℂ)‖ = ‖μ₂‖ * (1 - ‖μ₁‖ ^ 2) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  have hup : ‖p - q * conj p‖ ≤ ‖μ₁‖ * (1 - ‖μ₂‖ ^ 2) + ‖μ₂‖ * (1 - ‖μ₁‖ ^ 2) := by
    rw [hid]
    refine le_trans (norm_sub_le _ _) ?_
    rw [hA, hB]
  refine ⟨by rw [hq]; nlinarith, ?_⟩
  rw [hq]
  have hpos : 0 < (1 - ‖μ₁‖) * (1 - ‖μ₂‖) * (1 - ‖μ₁‖ * ‖μ₂‖) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
  nlinarith [hup, hpos]

end Complex

namespace Polynomial

open Complex

/-- **Schur–Cohn criterion for complex quadratics**, polynomial form: all roots of
`X² + C p X + C q` lie in the open unit disc if and only if `|q| < 1` and
`|p - q p̄| < 1 - |q|²`. -/
theorem forall_mem_roots_norm_lt_one_iff_schurCohn (p q : ℂ) :
    (∀ μ ∈ (X ^ 2 + C p * X + C q).roots, ‖μ‖ < 1) ↔
      ‖q‖ < 1 ∧ ‖p - q * conj p‖ < 1 - ‖q‖ ^ 2 := by
  have hne : (X ^ 2 + C p * X + C q : ℂ[X]) ≠ 0 := by
    have : (X ^ 2 + C p * X + C q : ℂ[X]).Monic := by
      rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
    exact this.ne_zero
  have h := forall_norm_lt_one_iff_schurCohn p q
  rw [← h]
  refine forall_congr' fun μ => ?_
  rw [mem_roots hne, IsRoot.def]
  simp

end Polynomial
