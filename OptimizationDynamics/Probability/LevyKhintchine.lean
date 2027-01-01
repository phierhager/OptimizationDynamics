/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Lévy–Khintchine Formula, Infinite Divisibility & Stable Scaling

Formalizes the analytic core of the Lévy–Khintchine representation, infinite-divisibility
convolution semigroups, canonical Lévy exponents (Brownian motion, Poisson, Cauchy, symmetric
`α`-stable), and vanishing-characteristic-function counterexamples ([kallenberg2021],
Chapter 15; [karatzasshreve1991] — *note: `sato1999`, `applebaum2009`, and `bertoin1996` are
not yet in `docs/references.bib`*):

1. **Compensated jump integrand bounds & integrability:**
   - `norm_exp_I_sub_one_le`: `‖exp(i θ) - 1‖ ≤ min 2 |θ|` for all `θ : ℝ`.
   - `norm_exp_I_sub_one_sub_I_le`: `‖exp(i θ) - 1 - i θ‖ ≤ ½ θ²` for all `θ : ℝ`.
   - `lkIntegrand u x := exp(i u x) - 1 - (if |x| ≤ 1 then i u x else 0)`.
   - `norm_lkIntegrand_le`: `‖lkIntegrand u x‖ ≤ max 2 (u² / 2) * min 1 x²`.
   - `lkIntegrand_integrable`: `Integrable (min 1 x²) ν ⇒ Integrable (lkIntegrand u) ν`.
2. **Lévy–Khintchine exponent, dissipativity & infinite divisibility:**
   - `lkExponent b σ ν u := i b u - ½ σ² u² + ∫ lkIntegrand u x ∂ν`.
   - `lkIntegrand_re_nonpos`, `lkExponent_re_nonpos`, `lkCharFun_norm_le_one`.
   - `lkCharFun_semigroup` (`φ_0 = 1`, `φ_{s+t} = φ_s φ_t`, `φ_t = (φ_{t/n})^n`).
   - `lkCharFun_ne_zero`: no infinitely divisible characteristic function ever vanishes.
3. **Canonical exponents & stable self-similarity:**
   - `bmExponent_eq_lk`, `bmExponent_two_stable`.
   - `poissonExponent_eq_lk`, `poissonExponent_re_nonpos`.
   - `stableExponent_self_similar`: `t * ψ_α(u) = ψ_α(t^{1/α} u)` for all `α > 0, t > 0`.
4. **Sharp non-infinitely-divisible counterexamples:**
   - `bernoulli_half_not_id`: `φ_{Bern(1/2)}(π) = 0 ≠ exp(ψ(π))`.
   - `uniform_symm_not_id`: `φ_{U[-1,1]}(π) = sin(π) / π = 0 ≠ exp(ψ(π))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.LevyKhintchine

/-! ### 1. Compensated jump integrand bounds & integrability -/

/-- Exact chord bound on the unit circle: `‖exp(i θ) - 1‖ ≤ min 2 |θ|` for all `θ : ℝ`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 15 (Unit-circle chord bound for Lévy–Khintchine integrands)" (relation := adapted)]
theorem norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  · have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul Complex.I).cexp
      exact h2.congr_deriv (by ring)
    have hbd : ∀ s : ℝ, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := fun s ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) (fun s _ ↦ hbd s)
      convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
    simpa [Real.norm_eq_abs] using hmv

/-- Exact quadratic bound on the compensated exponential:
`‖exp(i θ) - 1 - i θ‖ ≤ ½ θ²` for all `θ : ℝ`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 15 (Quadratic bound ‖e^{iθ} - 1 - iθ‖ ≤ θ²/2)" (relation := adapted)]
theorem norm_exp_I_sub_one_sub_I_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)
  let f' : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)
  have hf_d : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have he := (h1.const_mul Complex.I).cexp
    have hl := h1.const_mul Complex.I
    exact ((he.sub (hasDerivAt_const s (1 : ℂ))).sub hl).congr_deriv
      (by dsimp only [f']; ring)
  have hf'_cont : Continuous f' := by dsimp only [f']; fun_prop
  have hftc : f θ = ∫ s in (0 : ℝ)..θ, f' s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hf_d s) (hf'_cont.intervalIntegrable 0 θ)
    simpa [f] using h.symm
  have hbd_s : ∀ s : ℝ, ‖f' s‖ ≤ |s| := fun s ↦ by
    dsimp only [f']
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_exp_I_sub_one_le s).trans (min_le_right _ _)
  change ‖f θ‖ ≤ _
  rw [hftc]
  rcases le_total 0 θ with hθ | hθ
  · calc ‖∫ s in (0 : ℝ)..θ, f' s‖
        ≤ ∫ s in (0 : ℝ)..θ, ‖f' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hθ
      _ ≤ ∫ s in (0 : ℝ)..θ, s :=
          intervalIntegral.integral_mono_on hθ
            (hf'_cont.norm.intervalIntegrable 0 θ)
            (continuous_id.intervalIntegrable 0 θ)
            fun s hs ↦ (hbd_s s).trans_eq (abs_of_nonneg hs.1)
      _ = θ ^ 2 / 2 := by rw [integral_id]; ring
  · have hflip : ∫ s in (0 : ℝ)..θ, f' s = -∫ s in θ..(0 : ℝ), f' s :=
      intervalIntegral.integral_symm θ 0
    rw [hflip, norm_neg]
    calc ‖∫ s in θ..(0 : ℝ), f' s‖
        ≤ ∫ s in θ..(0 : ℝ), ‖f' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hθ
      _ ≤ ∫ s in θ..(0 : ℝ), (-s) :=
          intervalIntegral.integral_mono_on hθ
            (hf'_cont.norm.intervalIntegrable θ 0)
            (continuous_neg.intervalIntegrable θ 0)
            fun s hs ↦ (hbd_s s).trans_eq (abs_of_nonpos hs.2)
      _ = θ ^ 2 / 2 := by rw [intervalIntegral.integral_neg, integral_id]; ring

/-- Truncated Lévy–Khintchine jump integrand:
`exp(i u x) - 1 - i u x · 1_{|x| ≤ 1}`. -/
def lkIntegrand (u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) - 1 -
    if |x| ≤ 1 then Complex.I * (u : ℂ) * (x : ℂ) else 0

/-- Exact domination bound: `‖lkIntegrand u x‖ ≤ max 2 (u² / 2) * min 1 x²` for all `u, x`. -/
theorem norm_lkIntegrand_le (u x : ℝ) :
    ‖lkIntegrand u x‖ ≤ max 2 (u ^ 2 / 2) * min 1 (x ^ 2) := by
  unfold lkIntegrand
  by_cases hx : |x| ≤ 1
  · rw [ite_eq_left hx]
    have hx2 : x ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2; rwa [sq_abs, one_pow] at this
    rw [min_eq_right hx2]
    have h1 := norm_exp_I_sub_one_sub_I_le (u * x)
    rw [show (u * x) ^ 2 / 2 = (u ^ 2 / 2) * x ^ 2 by ring] at h1
    rw [show Complex.I * (u : ℂ) * (x : ℂ) = Complex.I * ((u * x : ℝ) : ℂ) by
      push_cast; ring]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x))
  · rw [ite_eq_right hx, sub_zero]
    push Not at hx
    have hx2 : 1 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hx.le 2; rwa [sq_abs, one_pow] at this
    rw [min_eq_left hx2, mul_one]
    rw [show Complex.I * (u : ℂ) * (x : ℂ) = Complex.I * ((u * x : ℝ) : ℂ) by
      push_cast; ring]
    exact (norm_exp_I_sub_one_le (u * x)).trans
      ((min_le_left _ _).trans (le_max_left _ _))

/-- **Integrability of the Lévy–Khintchine jump integral** for any Lévy measure `ν`
satisfying `∫ min(1, x²) ν(dx) < ∞`. -/
theorem lkIntegrand_integrable {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) (u : ℝ) :
    Integrable (lkIntegrand u) ν := by
  have hm : Measurable (lkIntegrand u) := by
    unfold lkIntegrand
    refine Measurable.sub (by fun_prop) ?_
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const)
      (by fun_prop) measurable_const
  exact (hν.const_mul (max 2 (u ^ 2 / 2))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ norm_lkIntegrand_le u x)

/-! ### 2. Lévy–Khintchine exponent, dissipativity & infinite divisibility -/

/-- The Lévy–Khintchine characteristic exponent of triplet `(b, σ², ν)`. -/
def lkExponent (b σ : ℝ) (ν : Measure ℝ) (u : ℝ) : ℂ :=
  Complex.I * (b : ℂ) * (u : ℂ) - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) + ∫ x : ℝ, lkIntegrand u x ∂ν

/-- Real part of the jump integrand is `cos(u x) - 1 ≤ 0`. -/
theorem lkIntegrand_re_nonpos (u x : ℝ) : (lkIntegrand u x).re ≤ 0 := by
  unfold lkIntegrand
  have hre_exp : (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))).re = Real.cos (u * x) := by
    rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hre_lin : (if |x| ≤ 1 then Complex.I * (u : ℂ) * (x : ℂ) else (0 : ℂ)).re = 0 := by
    split_ifs <;> simp [Complex.mul_re]
  rw [Complex.sub_re, Complex.sub_re, hre_exp, hre_lin, sub_zero, Complex.one_re]
  linarith [Real.cos_le_one (u * x)]

/-- **Exact dissipativity:** `Re(lkExponent b σ ν u) ≤ 0` for all `(b, σ, ν, u)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Dissipativity Re ψ(u) ≤ 0 of Lévy–Khintchine exponents)" (relation := adapted)]
theorem lkExponent_re_nonpos (b σ : ℝ) {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) (u : ℝ) :
    (lkExponent b σ ν u).re ≤ 0 := by
  unfold lkExponent
  have h1 : (Complex.I * (b : ℂ) * (u : ℂ)).re = 0 := by simp [Complex.mul_re]
  have h2 : (((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)).re = σ ^ 2 * u ^ 2 / 2 := rfl
  have h3 : (∫ x : ℝ, lkIntegrand u x ∂ν).re = ∫ x : ℝ, (lkIntegrand u x).re ∂ν :=
    (Complex.reCLM.integral_comp_comm (lkIntegrand_integrable hν u)).symm
  have h4 : ∫ x : ℝ, (lkIntegrand u x).re ∂ν ≤ 0 :=
    integral_nonpos fun x ↦ lkIntegrand_re_nonpos u x
  rw [Complex.add_re, Complex.sub_re, h1, h2, h3]
  have : 0 ≤ σ ^ 2 * u ^ 2 / 2 := by positivity
  linarith

/-- **Characteristic function contractivity & non-vanishing** for `φ_t(u) = exp(t ψ(u))`. -/
theorem lkCharFun_norm_le_one_and_ne_zero (b σ : ℝ) {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ‖Complex.exp ((t : ℂ) * lkExponent b σ ν u)‖ ≤ 1 ∧
    Complex.exp ((t : ℂ) * lkExponent b σ ν u) ≠ 0 := by
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [Complex.norm_exp, show ((t : ℂ) * lkExponent b σ ν u).re = t * (lkExponent b σ ν u).re by
    simp [Complex.mul_re]]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (lkExponent_re_nonpos b σ hν u))

/-- **Exact infinite-divisibility convolution semigroup** `φ_t(u) = exp(t ψ(u))`:
`φ_0 = 1`, `φ_{s+t} = φ_s φ_t`, and `φ_t = (φ_{t / n})^n` for every `n ≥ 1`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Infinite-divisibility convolution semigroup of Lévy–Khintchine)"
  (relation := adapted)]
theorem lkCharFun_semigroup (ψ : ℝ → ℂ) (u : ℝ) :
    Complex.exp (((0 : ℝ) : ℂ) * ψ u) = 1 ∧
    (∀ s t : ℝ, Complex.exp (((s + t : ℝ) : ℂ) * ψ u) =
      Complex.exp ((s : ℂ) * ψ u) * Complex.exp ((t : ℂ) * ψ u)) ∧
    (∀ (t : ℝ) (n : ℕ), 0 < n →
      Complex.exp ((t : ℂ) * ψ u) = (Complex.exp (((t / (n : ℝ) : ℝ) : ℂ) * ψ u)) ^ n) := by
  refine ⟨by simp, fun s t ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring,
    fun t n hn ↦ ?_⟩
  rw [← Complex.exp_nat_mul]; congr 1
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast; field_simp [hne]

/-! ### 3. Canonical exponents & symmetric `α`-stable self-similarity -/

/-- Brownian motion with drift matches `lkExponent b σ 0` identically. -/
theorem bmExponent_eq_lk (b σ u : ℝ) :
    lkExponent b σ 0 u = Complex.I * (b : ℂ) * (u : ℂ) - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) := by
  simp [lkExponent]

/-- Exact `2`-stability of centered Brownian motion: `ψ_BM(c u) = c² * ψ_BM(u)`. -/
theorem bmExponent_two_stable (σ c u : ℝ) :
    lkExponent 0 σ 0 (c * u) = ((c ^ 2 : ℝ) : ℂ) * lkExponent 0 σ 0 u := by
  simp [lkExponent]; ring

/-- Poisson characteristic exponent `λ * (exp(i u) - 1)` matches `lkExponent λ 0 (λ δ_1)`. -/
theorem poissonExponent_eq_lk (lam : ℝ≥0) (u : ℝ) :
    lkExponent (lam : ℝ) 0 ((lam : ℝ≥0∞) • Measure.dirac (1 : ℝ)) u =
      (lam : ℂ) * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
  unfold lkExponent
  rw [integral_smul_measure, integral_dirac]
  simp only [lkIntegrand, abs_one, le_refl, ite_true, Complex.ofReal_one, mul_one,
    ENNReal.coe_toReal, Complex.real_smul]
  push_cast; ring

/-- General symmetric `α`-stable exponent: `ψ_α(u) = -γ |u|^α`. -/
def stableExponent (α γ u : ℝ) : ℂ := -((γ * |u| ^ α : ℝ) : ℂ)

/-- **Exact `α`-stable self-similarity scaling:**
for every `α > 0`, `γ : ℝ`, `t > 0`, and `u ∈ ℝ`:
`t * stableExponent α γ u = stableExponent α γ (t^{1/α} * u)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 15 (Self-similarity scaling t ψ_α(u) = ψ_α(t^{1/α} u) of symmetric α-stable laws)"
  (relation := adapted)]
theorem stableExponent_self_similar {α : ℝ} (hα : 0 < α) (γ : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (t : ℂ) * stableExponent α γ u = stableExponent α γ (t ^ (1 / α) * u) := by
  unfold stableExponent
  have hr : t * (γ * |u| ^ α) = γ * |t ^ (1 / α) * u| ^ α := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
      Real.mul_rpow (Real.rpow_nonneg ht.le _) (abs_nonneg u),
      ← Real.rpow_mul ht.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    ring
  rw [show (t : ℂ) * -((γ * |u| ^ α : ℝ) : ℂ) = -((t * (γ * |u| ^ α) : ℝ) : ℂ) by
    push_cast; ring, hr]

/-- Exact `1`-stability of the Cauchy exponent `ψ_C(u) = -γ |u|`. -/
theorem cauchy_exponent_scaling (γ c u : ℝ) :
    stableExponent 1 γ (c * u) = ((|c| : ℝ) : ℂ) * stableExponent 1 γ u := by
  unfold stableExponent; simp [abs_mul]; ring

/-! ### 4. Sharp non-infinitely-divisible counterexamples -/

/-- **Counterexample 1 — `Bern(1/2)` is NOT infinitely divisible:**
its characteristic function vanishes at `u = π` (`(1 + e^{i π}) / 2 = 0`), whereas no
exponential `exp(ψ(u))` can ever vanish.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 15 (Bernoulli(1/2) is not infinitely divisible)" (relation := adapted)]
theorem bernoulli_half_not_id :
    ¬ ∃ ψ : ℝ → ℂ, ∀ u : ℝ,
      ((1 : ℂ) + Complex.exp (Complex.I * (u : ℂ))) / 2 = Complex.exp (ψ u) := by
  rintro ⟨ψ, hψ⟩
  have h := hψ Real.pi
  rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I] at h
  simp only [add_neg_cancel, zero_div] at h
  exact Complex.exp_ne_zero (ψ Real.pi) h.symm

/-- **Counterexample 2 — `Uniform[-1, 1]` is NOT infinitely divisible:**
its characteristic function `sin(u) / u` vanishes at `u = π`, whereas `exp(ψ(π)) ≠ 0`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 15 (Uniform[-1, 1] is not infinitely divisible)" (relation := adapted)]
theorem uniform_symm_not_id :
    ¬ ∃ ψ : ℝ → ℂ, ∀ u : ℝ, u ≠ 0 →
      ((Real.sin u / u : ℝ) : ℂ) = Complex.exp (ψ u) := by
  rintro ⟨ψ, hψ⟩
  have h := hψ Real.pi Real.pi_ne_zero
  simp only [Real.sin_pi, zero_div, Complex.ofReal_zero] at h
  exact Complex.exp_ne_zero (ψ Real.pi) h.symm

end OptimizationDynamics.Probability.LevyKhintchine
