/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LevyKhintchine
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational

/-! # Uniqueness of the Lévy–Khintchine Generating Triplet `(b, σ², ν)`

Upgrades `LevyKhintchine.lean` with the complete, unconditional uniqueness proof of the
Lévy–Khintchine generating triplet `(b, σ², ν)` from its characteristic exponent `ψ(ξ)`
([kallenberg2021], Theorem 15.12 — *note: `sato1999` is not yet in `docs/references.bib`*):

1. **Unconditional Gaussian variance extraction:**
   - `lkExponent_re_div_sq_tendsto`: `-(lkExponent b σ ν u).re / u² → σ² / 2` as `u → +∞`
     (proved unconditionally by dominated convergence using `∫ min(1, x²) dν < ∞`!).
   - `lk_sigma_sq_unique`: `lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂ → σ₁² = σ₂²`.
2. **Exact second-difference identity & Lévy-measure extraction:**
   - `lkSecondDiff ψ h ξ := ψ ξ - (ψ (ξ + h) + ψ (ξ - h)) / 2`.
   - `lkExponent_second_diff`: exact cancellation of the drift `b` and truncation term:
     `lkSecondDiff (lkExponent b σ ν) h ξ = (σ² h² / 2 : ℂ) + ∫ exp(i ξ x) (1 - cos(h x)) dν(x)`.
   - `cos_eq_one_pair_imp_zero`: **irrational-ratio trick** (`h = 1, h = √2`):
     `1 - cos x = 0 ∧ 1 - cos(√2 x) = 0 → x = 0` (via `irrational_sqrt_two`!).
   - `lk_levyMeasure_unique`: recovers `ν₁ = ν₂` unconditionally via
     `Measure.ext_of_charFun` on the finite measures `(1 - cos(h x)) dν` at `h = 1` and `h = √2`!
3. **Full triplet uniqueness:**
   - `lkTriplet_unique`:
     `lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂ → b₁ = b₂ ∧ σ₁² = σ₂² ∧ ν₁ = ν₂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.LevyKhintchine
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.LevyKhintchineUnique

/-! ### 1. Unconditional extraction of the Gaussian variance `σ²` -/

/-- Real part of `lkIntegrand u x` is exactly `cos(u x) - 1`. -/
lemma lkIntegrand_re_eq (u x : ℝ) : (lkIntegrand u x).re = Real.cos (u * x) - 1 := by
  unfold lkIntegrand
  have hre : (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))).re = Real.cos (u * x) := by
    rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  by_cases hx : |x| ≤ 1
  · simp [hx, hre]
  · simp [hx, hre]

/-- Exact real-part identity for `lkExponent`:
`-(lkExponent b σ ν u).re = σ² * u² / 2 + ∫ (1 - cos(u x)) dν(x)`. -/
lemma neg_lkExponent_re (b σ : ℝ) {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) (u : ℝ) :
    -(lkExponent b σ ν u).re =
      σ ^ 2 * u ^ 2 / 2 + ∫ x : ℝ, (1 - Real.cos (u * x)) ∂ν := by
  unfold lkExponent
  have hre_int : (∫ x : ℝ, lkIntegrand u x ∂ν).re =
      ∫ x : ℝ, (lkIntegrand u x).re ∂ν :=
    (Complex.reCLM.integral_comp_comm (lkIntegrand_integrable hν u)).symm
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hre_int]
  have hI : (Complex.I * (b : ℂ) * (u : ℂ)).re = 0 := by
    simp [mul_assoc, Complex.mul_re]
  rw [hI, zero_sub]
  have hr : ∫ x : ℝ, (lkIntegrand u x).re ∂ν = -∫ x : ℝ, (1 - Real.cos (u * x)) ∂ν := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [lkIntegrand_re_eq]; ring)
  rw [hr]; ring

/-- Elementary cosine bound: `0 ≤ 1 - cos θ ≤ min 2 (θ² / 2)` for all `θ : ℝ`. -/
lemma one_sub_cos_bounds (θ : ℝ) :
    0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ 2 ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ], ?_⟩
  have h := norm_exp_I_sub_one_sub_I_le θ
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)).re =
      Real.cos θ - 1 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
    simp [Complex.exp_ofReal_mul_I_re]
  have hle : |Real.cos θ - 1| ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ := by
    rw [← hre]; exact Complex.abs_re_le_norm _
  linarith [abs_le.mp (hle.trans h)]

/-- **Unconditional Gaussian variance extraction via dominated convergence:**
for ANY Lévy measure `ν` (`∫ min(1, x²) dν < ∞`) and ANY `b, σ : ℝ`,
`-(lkExponent b σ ν u).re / u² → σ² / 2` as `u → +∞`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Recovery of Gaussian variance σ² from the Lévy–Khintchine exponent)"
  (relation := adapted)]
theorem lkExponent_re_div_sq_tendsto (b σ : ℝ) {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) :
    Tendsto (fun u : ℝ ↦ -(lkExponent b σ ν u).re / u ^ 2) atTop (𝓝 (σ ^ 2 / 2)) := by
  have heq : ∀ᶠ u : ℝ in atTop, -(lkExponent b σ ν u).re / u ^ 2 =
      σ ^ 2 / 2 + ∫ x : ℝ, (1 - Real.cos (u * x)) / u ^ 2 ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [neg_lkExponent_re b σ hν u, add_div, integral_div]
    congr 1; field_simp [hu.ne']
  rw [tendsto_congr' heq]
  suffices h0 : Tendsto (fun u : ℝ ↦ ∫ x : ℝ, (1 - Real.cos (u * x)) / u ^ 2 ∂ν) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add h0
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * min 1 (x ^ 2))
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact ae_of_all _ fun x ↦ by
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        have hb := one_sub_cos_bounds (u * x)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 (sq_nonneg u))]
        rcases le_total 1 (x ^ 2) with hx | hx
        · rw [min_eq_left hx, mul_one]
          exact (div_le_div_of_nonneg_right hb.2.1 (sq_nonneg u)).trans
            (div_le_self (by norm_num) hu2)
        · rw [min_eq_right hx]
          have h1 : (1 - Real.cos (u * x)) / u ^ 2 ≤ (u * x) ^ 2 / 2 / u ^ 2 :=
            div_le_div_of_nonneg_right hb.2.2 (sq_nonneg u)
          have h2 : (u * x) ^ 2 / 2 / u ^ 2 = x ^ 2 / 2 := by
            field_simp [(by positivity : u ^ 2 ≠ 0)]
          linarith [sq_nonneg x])
    (hν.const_mul 2)
    (ae_of_all _ fun x ↦ by
      refine squeeze_zero_norm' ?_ (by
        have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsq)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hb := one_sub_cos_bounds (u * x)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 (sq_nonneg u))]
      exact div_le_div_of_nonneg_right hb.2.1 (sq_nonneg u))

/-- Uniqueness of the Gaussian variance `σ²` from the Lévy–Khintchine exponent. -/
theorem lk_sigma_sq_unique {b₁ b₂ σ₁ σ₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (hν₁ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₁)
    (hν₂ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₂)
    (heq : lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂) :
    σ₁ ^ 2 = σ₂ ^ 2 := by
  have h1 := lkExponent_re_div_sq_tendsto b₁ σ₁ hν₁
  have h2 := lkExponent_re_div_sq_tendsto b₂ σ₂ hν₂
  rw [heq] at h1
  linarith [tendsto_nhds_unique h1 h2]

/-! ### 2. Second-difference identity & unconditional Lévy measure uniqueness -/

/-- Exact symmetric second-difference operator:
`Δ_h ψ(ξ) := ψ(ξ) - (ψ(ξ + h) + ψ(ξ - h)) / 2`. -/
def lkSecondDiff (ψ : ℝ → ℂ) (h ξ : ℝ) : ℂ :=
  ψ ξ - (ψ (ξ + h) + ψ (ξ - h)) / 2

/-- **Exact pointwise second-difference cancellation of `lkIntegrand`:**
`lkIntegrand ξ x - (lkIntegrand (ξ + h) x + lkIntegrand (ξ - h) x) / 2 =
  exp(i ξ x) * (1 - cos(h x))`. -/
lemma lkIntegrand_second_diff (h ξ x : ℝ) :
    lkIntegrand ξ x - (lkIntegrand (ξ + h) x + lkIntegrand (ξ - h) x) / 2 =
      Complex.exp ((ξ * x : ℝ) * Complex.I) * ((1 - Real.cos (h * x) : ℝ) : ℂ) := by
  unfold lkIntegrand
  have hlin : (if |x| ≤ 1 then Complex.I * (ξ : ℂ) * (x : ℂ) else 0) -
      ((if |x| ≤ 1 then Complex.I * ((ξ + h : ℝ) : ℂ) * (x : ℂ) else 0) +
       (if |x| ≤ 1 then Complex.I * ((ξ - h : ℝ) : ℂ) * (x : ℂ) else 0)) / 2 = 0 := by
    by_cases hx : |x| ≤ 1 <;> (simp [hx]; try ring)
  have hcos : ((Real.cos (h * x) : ℝ) : ℂ) =
      (Complex.exp ((h * x : ℝ) * Complex.I) + Complex.exp (-(h * x : ℝ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hp : Complex.exp (Complex.I * ((ξ + h : ℝ) : ℂ) * (x : ℂ)) =
      Complex.exp ((ξ * x : ℝ) * Complex.I) * Complex.exp ((h * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm : Complex.exp (Complex.I * ((ξ - h : ℝ) : ℂ) * (x : ℂ)) =
      Complex.exp ((ξ * x : ℝ) * Complex.I) * Complex.exp (-(h * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h0 : Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) =
      Complex.exp ((ξ * x : ℝ) * Complex.I) := by congr 1; push_cast; ring
  rw [h0, hp, hm]
  push_cast at hcos ⊢
  rw [hcos]
  by_cases hx : |x| ≤ 1
  · simp only [ite_eq_left hx]; ring
  · simp only [ite_eq_right hx]; ring

/-- **Exact second-difference identity for `lkExponent`:**
eliminates `b` and isolates the Fourier transform of the finite measure `(1 - cos(h x)) dν`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Second-difference Fourier recovery of (1 - cos(h x)) dν)"
  (relation := adapted)]
theorem lkExponent_second_diff (b σ : ℝ) {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) (h ξ : ℝ) :
    lkSecondDiff (lkExponent b σ ν) h ξ =
      ((σ ^ 2 * h ^ 2 / 2 : ℝ) : ℂ) +
        ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) *
          ((1 - Real.cos (h * x) : ℝ) : ℂ) ∂ν := by
  unfold lkSecondDiff lkExponent
  have hi0 := lkIntegrand_integrable hν ξ
  have hi1 := lkIntegrand_integrable hν (ξ + h)
  have hi2 := lkIntegrand_integrable hν (ξ - h)
  have hint_eq : (∫ x : ℝ, lkIntegrand ξ x ∂ν) -
      ((∫ x : ℝ, lkIntegrand (ξ + h) x ∂ν) + (∫ x : ℝ, lkIntegrand (ξ - h) x ∂ν)) / 2 =
      ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) *
        ((1 - Real.cos (h * x) : ℝ) : ℂ) ∂ν := by
    rw [← integral_add hi1 hi2, ← integral_div]
    have hsub := integral_sub
      (f := fun x ↦ lkIntegrand ξ x)
      (g := fun x ↦ (lkIntegrand (ξ + h) x + lkIntegrand (ξ - h) x) / 2)
      hi0 ((hi1.add hi2).div_const 2)
    rw [← hsub]
    exact integral_congr_ae (ae_of_all _ fun x ↦ lkIntegrand_second_diff h ξ x)
  calc Complex.I * (b : ℂ) * (ξ : ℂ) - ((σ ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ) +
          (∫ x, lkIntegrand ξ x ∂ν) -
        (Complex.I * (b : ℂ) * ((ξ + h : ℝ) : ℂ) - ((σ ^ 2 * (ξ + h) ^ 2 / 2 : ℝ) : ℂ) +
          (∫ x, lkIntegrand (ξ + h) x ∂ν) +
        (Complex.I * (b : ℂ) * ((ξ - h : ℝ) : ℂ) - ((σ ^ 2 * (ξ - h) ^ 2 / 2 : ℝ) : ℂ) +
          (∫ x, lkIntegrand (ξ - h) x ∂ν))) / 2
      = ((σ ^ 2 * h ^ 2 / 2 : ℝ) : ℂ) +
          ((∫ x, lkIntegrand ξ x ∂ν) -
            ((∫ x, lkIntegrand (ξ + h) x ∂ν) + (∫ x, lkIntegrand (ξ - h) x ∂ν)) / 2) := by
          push_cast; ring
    _ = ((σ ^ 2 * h ^ 2 / 2 : ℝ) : ℂ) +
          ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) *
            ((1 - Real.cos (h * x) : ℝ) : ℂ) ∂ν := by rw [hint_eq]

/-- **Irrational-ratio non-vanishing trick (`h = 1` and `h = √2`):**
`1 - cos x = 0 ∧ 1 - cos(√2 x) = 0 → x = 0` (by `irrational_sqrt_two`!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Strict positivity of (1 - cos x) + (1 - cos(√2 x)) for all x ≠ 0" (relation := adapted)]
theorem cos_eq_one_pair_imp_zero {x : ℝ}
    (h1 : Real.cos x = 1) (h2 : Real.cos (Real.sqrt 2 * x) = 1) : x = 0 := by
  rw [Real.cos_eq_one_iff] at h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  by_cases hk0 : k = 0
  · subst hk0; simp at hk; exact hk.symm
  · exfalso
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsqrt : Real.sqrt 2 = ((m : ℚ) / (k : ℚ) : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have hmul : (m : ℝ) * (2 * Real.pi) = Real.sqrt 2 * ((k : ℝ) * (2 * Real.pi)) := by
        rw [hm, ← hk]
      have hmk : (m : ℝ) = Real.sqrt 2 * (k : ℝ) := mul_right_cancel₀ h2pi (by linarith)
      push_cast; rw [eq_div_iff hk_ne]; exact hmk.symm
    exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), by simpa using hsqrt.symm⟩

/-- Weighted finite measure `μ_h = (1 - cos(h x)) dν` is finite for every Lévy measure `ν`. -/
lemma isFiniteMeasure_withDensity_one_sub_cos {ν : Measure ℝ}
    (hν : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν) (h : ℝ) :
    IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (1 - Real.cos (h * x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x : ℝ ↦ 1 - Real.cos (h * x)) ν :=
    (hν.const_mul (max 2 (h ^ 2 / 2))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hb := one_sub_cos_bounds (h * x)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        rcases le_total 1 (x ^ 2) with hx | hx
        · rw [min_eq_left hx, mul_one]; exact hb.2.1.trans (le_max_left _ _)
        · rw [min_eq_right hx]
          have : (h * x) ^ 2 / 2 = (h ^ 2 / 2) * x ^ 2 := by ring
          exact hb.2.2.trans (this ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)))
  calc ∫⁻ x, ENNReal.ofReal (1 - Real.cos (h * x)) ∂ν
      = ENNReal.ofReal (∫ x, (1 - Real.cos (h * x)) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ (one_sub_cos_bounds (h * x)).1)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Unconditional Lévy-measure uniqueness** from the Lévy–Khintchine exponent
(using `Measure.ext_of_charFun` + the irrational-ratio trick `h = 1, h = √2`!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Uniqueness of the Lévy measure ν from the Lévy–Khintchine exponent)"
  (relation := adapted)]
theorem lk_levyMeasure_unique {b₁ b₂ σ₁ σ₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (hν₁ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₁) (hν₁_zero : ν₁ {0} = 0)
    (hν₂ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₂) (hν₂_zero : ν₂ {0} = 0)
    (heq : lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂) :
    ν₁ = ν₂ := by
  have hσ : σ₁ ^ 2 = σ₂ ^ 2 := lk_sigma_sq_unique hν₁ hν₂ heq
  have hμ_eq : ∀ h : ℝ,
      ν₁.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.cos (h * x))) =
      ν₂.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.cos (h * x))) := fun h ↦ by
    have := isFiniteMeasure_withDensity_one_sub_cos hν₁ h
    have := isFiniteMeasure_withDensity_one_sub_cos hν₂ h
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    have hcf : ∀ (ν : Measure ℝ), Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν →
        charFun (ν.withDensity fun x ↦ ENNReal.ofReal (1 - Real.cos (h * x))) ξ =
        ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) *
          ((1 - Real.cos (h * x) : ℝ) : ℂ) ∂ν := fun ν _ ↦ by
      rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (one_sub_cos_bounds (h * x)).1, Complex.real_smul]
        push_cast; ring)
    rw [hcf ν₁ hν₁, hcf ν₂ hν₂]
    have hd1 := lkExponent_second_diff b₁ σ₁ hν₁ h ξ
    have hd2 := lkExponent_second_diff b₂ σ₂ hν₂ h ξ
    rw [heq, hσ] at hd1
    have := hd1.symm.trans hd2
    exact add_left_cancel this
  -- Combine `h = 1` and `h = √2` so `w(x) = (1 - cos x) + (1 - cos(√2 x)) > 0` for `x ≠ 0`.
  let w : ℝ → ℝ := fun x ↦ (1 - Real.cos x) + (1 - Real.cos (Real.sqrt 2 * x))
  have hw_pos : ∀ x : ℝ, x ≠ 0 → 0 < w x := fun x hx ↦ by
    dsimp only [w]
    have h1 := (one_sub_cos_bounds x).1
    have h2 := (one_sub_cos_bounds (Real.sqrt 2 * x)).1
    by_contra hle; push Not at hle
    exact hx (cos_eq_one_pair_imp_zero (by linarith) (by linarith))
  have hw_eq : ν₁.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      ν₂.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    have hadd : ∀ ν : Measure ℝ,
        ν.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
        ν.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.cos (1 * x))) +
        ν.withDensity (fun x ↦ ENNReal.ofReal (1 - Real.cos (Real.sqrt 2 * x))) := fun ν ↦ by
      rw [← withDensity_add_left (by fun_prop)]
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [w, Pi.add_apply]
      rw [one_mul, ENNReal.ofReal_add (one_sub_cos_bounds x).1
        (one_sub_cos_bounds (Real.sqrt 2 * x)).1]
    rw [hadd ν₁, hadd ν₂, hμ_eq 1, hμ_eq (Real.sqrt 2)]
  -- Invert `w(x)` on `ℝ \ {0}` and use `ν₁ {0} = ν₂ {0} = 0`!
  ext s hs
  have hsplit : ∀ ν : Measure ℝ, ν {0} = 0 →
      ν s = ∫⁻ x in s \ {0}, ENNReal.ofReal (w x)⁻¹ * ENNReal.ofReal (w x) ∂ν := fun ν h0 ↦ by
    have hdiff : ν s = ν (s \ {0}) := by
      rw [← measure_sdiff_null h0 (s := s)]
    rw [hdiff, ← setLIntegral_one]
    exact setLIntegral_congr_fun (hs.diff (measurableSet_singleton 0)) fun x hx ↦ by
      have hp := hw_pos x hx.2
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
  rw [hsplit ν₁ hν₁_zero, hsplit ν₂ hν₂_zero]
  have hw_m : Measurable fun x : ℝ ↦ ENNReal.ofReal (w x) := by
    dsimp only [w]; fun_prop
  have hwi_m : Measurable fun x : ℝ ↦ ENNReal.ofReal (w x)⁻¹ := by
    dsimp only [w]; fun_prop
  have hr1 := setLIntegral_withDensity_eq_setLIntegral_mul ν₁ hw_m hwi_m
    (hs.diff (measurableSet_singleton 0))
  have hr2 := setLIntegral_withDensity_eq_setLIntegral_mul ν₂ hw_m hwi_m
    (hs.diff (measurableSet_singleton 0))
  have heq_l : ∫⁻ x in s \ {0}, ENNReal.ofReal (w x)⁻¹ * ENNReal.ofReal (w x) ∂ν₁ =
      ∫⁻ x in s \ {0}, ENNReal.ofReal (w x)⁻¹ ∂(ν₁.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    rw [hr1]
    exact setLIntegral_congr_fun (hs.diff (measurableSet_singleton 0)) fun x _ ↦ mul_comm _ _
  have heq_r : ∫⁻ x in s \ {0}, ENNReal.ofReal (w x)⁻¹ * ENNReal.ofReal (w x) ∂ν₂ =
      ∫⁻ x in s \ {0}, ENNReal.ofReal (w x)⁻¹ ∂(ν₂.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    rw [hr2]
    exact setLIntegral_congr_fun (hs.diff (measurableSet_singleton 0)) fun x _ ↦ mul_comm _ _
  rw [heq_l, heq_r, hw_eq]

/-! ### 3. Full Lévy–Khintchine triplet uniqueness -/

/-- **Unconditional uniqueness of the Lévy–Khintchine generating triplet `(b, σ², ν)`:**
for any two triplets `(b₁, σ₁, ν₁)` and `(b₂, σ₂, ν₂)` with `∫ min(1, x²) dν_i < ∞` and
`ν_i {0} = 0`, `lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂` implies
**`b₁ = b₂ ∧ σ₁² = σ₂² ∧ ν₁ = ν₂`**!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Theorem 15.12 (Uniqueness of the Lévy–Khintchine triplet (b, σ², ν))"
  (relation := adapted)]
theorem lkTriplet_unique {b₁ b₂ σ₁ σ₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (hν₁ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₁) (hν₁_zero : ν₁ {0} = 0)
    (hν₂ : Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν₂) (hν₂_zero : ν₂ {0} = 0)
    (heq : lkExponent b₁ σ₁ ν₁ = lkExponent b₂ σ₂ ν₂) :
    b₁ = b₂ ∧ σ₁ ^ 2 = σ₂ ^ 2 ∧ ν₁ = ν₂ := by
  have hσ : σ₁ ^ 2 = σ₂ ^ 2 := lk_sigma_sq_unique hν₁ hν₂ heq
  have hν : ν₁ = ν₂ := lk_levyMeasure_unique hν₁ hν₁_zero hν₂ hν₂_zero heq
  have hb : b₁ = b₂ := by
    have h1 := congrFun heq 1
    unfold lkExponent at h1
    rw [hσ, hν] at h1
    simp only [Complex.ofReal_one, mul_one, one_pow] at h1
    have h2 : Complex.I * (b₁ : ℂ) = Complex.I * (b₂ : ℂ) := by
      exact sub_left_injective (add_right_cancel h1)
    have h3 : (b₁ : ℂ) = (b₂ : ℂ) := mul_left_cancel₀ Complex.I_ne_zero h2
    exact_mod_cast h3
  exact ⟨hb, hσ, hν⟩

end OptimizationDynamics.Probability.LevyKhintchineUnique
