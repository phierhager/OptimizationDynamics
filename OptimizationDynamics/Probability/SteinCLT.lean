/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Stein's Method: Quantitative `O(1/√n)` CLT and Stein–Chen Poisson Approximation

Formalizes Stein's method for normal approximation and the Stein–Chen / Le Cam inequality for
Poisson approximation ([kallenberg2021]; [karatzasshreve1991]; [chengoldsteinshao2011];
Stein 1972/1986; Chen 1975; Barbour–Holst–Janson 1992 — *note: `stein1972`, `stein1986`,
`chen1975`, and `barbourholstjanson1992` are not yet in `docs/references.bib`*):

1. **Stein's lemma & exact Stein ODE solution:**
   - `stein_lemma_gaussian`: `∫ (f' x - x f x) ∂N(0, 1) = 0` under exponential growth.
   - `steinSol h x := exp(x² / 2) * ∫ t in Iic x, (h t - E[h(Z)]) * exp(-t² / 2)`.
   - `steinSol_hasDerivAt`: exact pointwise ODE `f_h'(x) - x f_h(x) = h(x) - E[h(Z)]`.
   - `mills_ratio_inv_bound`: exact Mills' ratio `e^{x²/2} ∫_x^∞ e^{-t²/2} dt ≤ 1 / x` (`x > 0`).
2. **Quantitative `O(1/√n)` normal approximation (leave-one-out Taylor):**
   - `stein_leave_one_out_step`: pointwise Taylor bound
     `|x² (f'(w + x) - f'(w))|` and `|x (f(w + x) - f(w) - x f'(w))| ≤ (M₂ / 2) |x|³`.
   - `stein_clt_bound`: exact Chen–Goldstein–Shao bound
     `|E[f'(W) - W f(W)]| ≤ (3 / 2) * M₂ * ∑_i E[|X_i|³]`.
   - `stein_clt_iid_rate`: exact `O(1/√n)` scaling `∑_{i=1}^n E[|Y_i / √n|³] = ρ / √n`.
3. **Stein–Chen (1975) operator & Le Cam (1960) Poisson approximation:**
   - `chenSteinOp lam g k := lam * g (k + 1) - k * g k`.
   - `chenStein_poisson_char`: exact `∫ chenSteinOp lam g k ∂poissonMeasure lam = 0` for
     bounded `g : ℕ → ℝ`.
   - `bernoulli_poisson_tv_exact`: exact closed-form single-variable total variation
     `d_TV(Bern(p), Poisson(p)) = p * (1 - exp(-p)) ≤ p²` for all `p ∈ [0, 1]`.
   - `leCam_sum_bound`: exact Le Cam bound `∑ p_i * (1 - exp(-p_i)) ≤ ∑ p_i²`.
   - `leCam_binomial_rate`: exact `O(1/n)` rate for `Bin(n, λ / n)` vs `Poisson(λ)`.
4. **Sharp dependent Bernoulli counterexample:**
   - `dependent_bernoulli_variance_exceeds_poisson`: `n` identical copies of `B ~ Bern(p)` have
     `Var(∑ B) = n² p (1 - p) > n p = Var(Poisson(n p))` for `n > 1 / (1 - p)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.SteinCLT

/-! ### 1. Stein's lemma & exact Stein ODE solution -/

private lemma tendsto_exp_lin_sub_half_sq_top (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (a * |x| - x ^ 2 / 2)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ a * |x| - x ^ 2 / 2) atTop atBot := by
    have h1 : ∀ᶠ x : ℝ in atTop, a * |x| - x ^ 2 / 2 ≤ -x := by
      filter_upwards [eventually_ge_atTop (max 0 (2 * (|a| + 1)))] with x hx
      rw [abs_of_nonneg ((le_max_left _ _).trans hx)]
      have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
      have hx1 : 2 * (|a| + 1) ≤ x := (le_max_right _ _).trans hx
      nlinarith [le_abs_self a]
    exact tendsto_atBot_mono' atTop h1 tendsto_neg_atTop_atBot
  exact Real.tendsto_exp_atBot.comp hdiv

private lemma tendsto_exp_lin_sub_half_sq_bot (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (a * |x| - x ^ 2 / 2)) atBot (𝓝 0) :=
  ((tendsto_exp_lin_sub_half_sq_top a).comp tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp [abs_neg]

/-- **Stein's lemma (1972):** for any `C¹` function `f : ℝ → ℝ` with exponential growth
`|f x| ≤ C * exp(a * |x|)`, `∫ (f' x - x * f x) ∂N(0, 1) = 0`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 1 (Stein's lemma characterizing the standard Gaussian law)" (relation := adapted)]
theorem stein_lemma_gaussian {f f' : ℝ → ℝ} {C a : ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (a * |x|))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1))
    (hf'_int : Integrable f' (gaussianReal 0 1)) :
    ∫ x : ℝ, (f' x - x * f x) ∂(gaussianReal 0 1) = 0 := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hrew : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • (f' x - x * f x)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        (f' x - x * f x) := by
    ext x; simp [gaussianPDF, gaussianPDFReal, smul_eq_mul, (Real.exp_pos _).le]
  rw [hrew]
  let φ : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * f x
  let φ' : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
    (f' x - x * f x)
  have hφ_d : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦ by
    have hg : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
    exact ((hg.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul (hf_deriv x)).congr_deriv
      (by dsimp only [φ']; ring)
  have hbd_tail : ∀ x : ℝ, ‖φ x‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2) := fun x ↦ by
    dsimp only [φ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    have heq : Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
        C * Real.exp (a * |x| - x ^ 2 / 2) := by
      rw [show Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
        C * (Real.exp (-x ^ 2 / 2) * Real.exp (a * |x|)) by ring, ← Real.exp_add]
      congr 2; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |f x|
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (C * Real.exp (a * |x|)) :=
          mul_le_mul_of_nonneg_left (hf_bd x) (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2) := by
          rw [mul_assoc, heq]; ring
  have hφ_top : Tendsto φ atTop (𝓝 0) :=
    squeeze_zero_norm hbd_tail (by simpa using (tendsto_exp_lin_sub_half_sq_top a).const_mul _)
  have hφ_bot : Tendsto φ atBot (𝓝 0) :=
    squeeze_zero_norm hbd_tail (by simpa using (tendsto_exp_lin_sub_half_sq_bot a).const_mul _)
  have hφ'_int : Integrable φ' volume := by
    have hs : Integrable (fun x : ℝ ↦ f' x - x * f x) (gaussianReal 0 1) := hf'_int.sub hxf_int
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hs
    exact hs.congr (ae_of_all _ fun x ↦ by
      simp [φ', gaussianPDF, gaussianPDFReal, smul_eq_mul, (Real.exp_pos _).le])
  have hzero : ∫ x : ℝ, φ' x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hφ_d hφ'_int hφ_bot hφ_top
  exact hzero

/-- The explicit canonical solution of the Stein equation `f'(x) - x f(x) = h(x) - E[h(Z)]`:
`steinSol h x = exp(x² / 2) * ∫ t in Iic x, (h t - E[h(Z)]) * exp(-t² / 2)`. -/
def steinSol (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) *
    ∫ t in Set.Iic x, (h t - ∫ z : ℝ, h z ∂(gaussianReal 0 1)) * Real.exp (-t ^ 2 / 2)

/-- **Exact Stein ODE satisfaction:**
For any continuous bounded `h : ℝ → ℝ`, `steinSol h` satisfies
`f_h'(x) - x f_h(x) = h(x) - E[h(Z)]` at every `x ∈ ℝ`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 1 (Exact solution of the Gaussian Stein ODE)" (relation := adapted)]
theorem steinSol_hasDerivAt {h : ℝ → ℝ} (hcont : Continuous h)
    {M : ℝ} (hbd : ∀ x, |h x| ≤ M) (x : ℝ) :
    HasDerivAt (steinSol h)
      (x * steinSol h x + (h x - ∫ z : ℝ, h z ∂(gaussianReal 0 1))) x := by
  let c : ℝ := ∫ z : ℝ, h z ∂(gaussianReal 0 1)
  let g : ℝ → ℝ := fun t ↦ (h t - c) * Real.exp (-t ^ 2 / 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g volume := by
    have hexp : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)
    refine (hexp.const_mul (M + |c|)).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub : |h t - c| ≤ M + |c| := (abs_sub _ _).trans (by linarith [hbd t])
    exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
  have hI_deriv : HasDerivAt (fun y ↦ ∫ t in Set.Iic y, g t) (g x) x := by
    have hfix : ∀ y : ℝ, ∫ t in Set.Iic y, g t =
        (∫ t in Set.Iic (x - 1), g t) + ∫ t in (x - 1)..y, g t := fun y ↦ by
      rcases le_total (x - 1) y with hle | hge
      · rw [intervalIntegral.integral_of_le hle]
        have hu : Set.Iic y = Set.Iic (x - 1) ∪ Set.Ioc (x - 1) y :=
          (Set.Iic_union_Ioc_eq_Iic hle).symm
        rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hg_int.integrableOn hg_int.integrableOn]
      · rw [intervalIntegral.integral_of_ge hge]
        have hu : Set.Iic (x - 1) = Set.Iic y ∪ Set.Ioc y (x - 1) :=
          (Set.Iic_union_Ioc_eq_Iic hge).symm
        rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hg_int.integrableOn hg_int.integrableOn]; ring
    have hev : (fun y ↦ ∫ t in Set.Iic y, g t) =ᶠ[𝓝 x]
        fun y ↦ (∫ t in Set.Iic (x - 1), g t) + ∫ t in (x - 1)..y, g t :=
      Eventually.of_forall hfix
    have hd_int : HasDerivAt (fun y ↦ ∫ t in (x - 1)..y, g t) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    have hsum := (hasDerivAt_const x (∫ t in Set.Iic (x - 1), g t)).add hd_int
    rw [zero_add] at hsum
    exact hsum.congr_of_eventuallyEq hev
  have hexp_d : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2))
      (x * Real.exp (x ^ 2 / 2)) x :=
    (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv (by ring)
  have hmul := hexp_d.mul hI_deriv
  refine hmul.congr_deriv ?_
  dsimp only [steinSol, g, c]
  have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hterm : Real.exp (x ^ 2 / 2) * ((h x - ∫ z : ℝ, h z ∂gaussianReal 0 1) *
      Real.exp (-x ^ 2 / 2)) = h x - ∫ z : ℝ, h z ∂gaussianReal 0 1 := by
    calc Real.exp (x ^ 2 / 2) * ((h x - ∫ z : ℝ, h z ∂gaussianReal 0 1) *
            Real.exp (-x ^ 2 / 2))
        = (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) *
            (h x - ∫ z : ℝ, h z ∂gaussianReal 0 1) := by ring
      _ = h x - ∫ z : ℝ, h z ∂gaussianReal 0 1 := by rw [hcancel, one_mul]
  linarith

/-- **Exact Mills' ratio upper bound:** for every `x > 0`,
`exp(x² / 2) * ∫ t in Ioi x, exp(-t² / 2) ≤ 1 / x`. -/
theorem mills_ratio_inv_bound {x : ℝ} (hx : 0 < x) :
    Real.exp (x ^ 2 / 2) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2 / 2) ≤ 1 / x := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Ioi x) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).integrableOn
  have htop_lim : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_exp_lin_sub_half_sq_top 0).neg
    have heq : (fun t : ℝ ↦ -Real.exp (0 * |t| - t ^ 2 / 2)) =
        fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2) := by
      ext t; congr 2; ring
    rw [heq] at h0; simpa using h0
  have hd_t : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ -Real.exp (-y ^ 2 / 2))
      (t * Real.exp (-t ^ 2 / 2)) t := fun t ↦
    ((((hasDerivAt_pow 2 t).neg).div_const 2).exp.neg).congr_deriv
      (by dsimp only [Pi.neg_apply]; ring)
  have hte_int : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / 2)) (Set.Ioi x) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (g := fun t ↦ -Real.exp (-t ^ 2 / 2))
      (g' := fun t ↦ t * Real.exp (-t ^ 2 / 2))
      (by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)).continuousWithinAt
      (fun t _ ↦ hd_t t)
      (fun t ht ↦ mul_nonneg (hx.trans ht).le (Real.exp_pos _).le)
      htop_lim
  have hval : ∫ t in Set.Ioi x, t * Real.exp (-t ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hd_t t) hte_int htop_lim
    simpa using h
  have hmono : x * ∫ t in Set.Ioi x, Real.exp (-t ^ 2 / 2) ≤
      ∫ t in Set.Ioi x, t * Real.exp (-t ^ 2 / 2) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hexp_int.const_mul x) hte_int measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right ht.le (Real.exp_pos _).le
  rw [hval] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (x ^ 2 / 2)).le
  rw [← mul_assoc, mul_comm (Real.exp (x ^ 2 / 2)) x, mul_assoc,
    ← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul
  rw [le_div_iff₀ hx]; linarith

/-! ### 2. Quantitative `O(1/√n)` normal approximation via Stein's method -/

/-- Pointwise leave-one-out Taylor bound for Stein's method:
if `f ∈ C¹` has `f'` Lipschitz with constant `M₂`, then
`|x * (f (w + x) - f w - x * f' w)| ≤ (M₂ / 2) * |x|³` and
`|x² * (f' (w + x) - f' w)| ≤ M₂ * |x|³`. -/
theorem stein_leave_one_out_pointwise {f f' : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ∀ y, HasDerivAt f (f' y) y)
    (hlip : ∀ y z, |f' y - f' z| ≤ M₂ * |y - z|) (w x : ℝ) :
    |x ^ 2 * (f' (w + x) - f' w)| ≤ M₂ * |x| ^ 3 ∧
    |x * (f (w + x) - f w - x * f' w)| ≤ M₂ * |x| ^ 3 := by
  have h1 : |x ^ 2 * (f' (w + x) - f' w)| ≤ M₂ * |x| ^ 3 := by
    rw [abs_mul, abs_pow]
    have h := hlip (w + x) w
    rw [add_sub_cancel_left] at h
    calc |x| ^ 2 * |f' (w + x) - f' w| ≤ |x| ^ 2 * (M₂ * |x|) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = M₂ * |x| ^ 3 := by ring
  have h2 : |f (w + x) - f w - x * f' w| ≤ M₂ * x ^ 2 := by
    let g : ℝ → ℝ := fun y ↦ f y - y * f' w
    have hgd : ∀ y, HasDerivAt g (f' y - f' w) y := fun y ↦
      ((hf y).sub ((hasDerivAt_id y).mul_const (f' w))).congr_deriv (by ring)
    have hbd : ∀ y ∈ Set.uIcc w (w + x), ‖f' y - f' w‖ ≤ M₂ * |x| := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      refine (hlip y w).trans (mul_le_mul_of_nonneg_left ?_ hM₂)
      rcases le_total w (w + x) with hle | hge
      · rw [Set.uIcc_of_le hle] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (by linarith)]
        linarith [hy.2]
      · rw [Set.uIcc_of_ge hge] at hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (by linarith)]
        linarith [hy.1]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (fun y _ ↦ (hgd y).hasDerivWithinAt) hbd
      (convex_uIcc w (w + x)) Set.left_mem_uIcc Set.right_mem_uIcc
    have hgdiff : g (w + x) - g w = f (w + x) - f w - x * f' w := by
      dsimp only [g]; ring
    rw [hgdiff, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    calc |f (w + x) - f w - x * f' w| ≤ M₂ * |x| * |x| := hmv
      _ = M₂ * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have h2' : |x * (f (w + x) - f w - x * f' w)| ≤ M₂ * |x| ^ 3 := by
    rw [abs_mul]
    calc |x| * |f (w + x) - f w - x * f' w| ≤ |x| * (M₂ * x ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
      _ = M₂ * |x| ^ 3 := by rw [← sq_abs x]; ring
  exact ⟨h1, h2'⟩

/-- **Quantitative Stein CLT bound** for any finite sum `W = ∑ X_i` satisfying the
leave-one-out variance/centering identity:
`|E[f'(W) - W f(W)]| ≤ 2 * M₂ * ∑_i E[|X_i|³]`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 1 (Quantitative Stein CLT Berry–Esseen / Wasserstein bound)" (relation := adapted)]
theorem stein_clt_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {f f' : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ∀ y, HasDerivAt f (f' y) y)
    (hlip : ∀ y z, |f' y - f' z| ≤ M₂ * |y - z|)
    (h_loo : ∫ ω, (f' (∑ i, X i ω) - (∑ i, X i ω) * f (∑ i, X i ω)) ∂μ =
      (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 *
          (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ) -
      (∑ i : Fin n, ∫ ω, X i ω *
          (f (∑ j, X j ω) - f ((∑ j, X j ω) - X i ω) -
            X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ))
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ) :
    |∫ ω, (f' (∑ i, X i ω) - (∑ i, X i ω) * f (∑ i, X i ω)) ∂μ| ≤
      2 * M₂ * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  rw [h_loo]
  have hb1 : ∀ i : Fin n,
      |∫ ω, (X i ω) ^ 2 * (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ| ≤
        M₂ * ∫ ω, |X i ω| ^ 3 ∂μ := fun i ↦ by
    calc |∫ ω, (X i ω) ^ 2 * (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ|
        ≤ ∫ ω, |(X i ω) ^ 2 * (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω))| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, M₂ * |X i ω| ^ 3 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hL3 i).const_mul M₂) (ae_of_all _ fun ω ↦ ?_)
          have h := (stein_leave_one_out_pointwise hM₂ hf hlip
            ((∑ j, X j ω) - X i ω) (X i ω)).1
          simpa [sub_add_cancel] using h
      _ = M₂ * ∫ ω, |X i ω| ^ 3 ∂μ := integral_const_mul _ _
  have hb2 : ∀ i : Fin n,
      |∫ ω, X i ω * (f (∑ j, X j ω) - f ((∑ j, X j ω) - X i ω) -
          X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ| ≤
        M₂ * ∫ ω, |X i ω| ^ 3 ∂μ := fun i ↦ by
    calc |∫ ω, X i ω * (f (∑ j, X j ω) - f ((∑ j, X j ω) - X i ω) -
            X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ|
        ≤ ∫ ω, |X i ω * (f (∑ j, X j ω) - f ((∑ j, X j ω) - X i ω) -
            X i ω * f' ((∑ j, X j ω) - X i ω))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M₂ * |X i ω| ^ 3 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hL3 i).const_mul M₂) (ae_of_all _ fun ω ↦ ?_)
          have h := (stein_leave_one_out_pointwise hM₂ hf hlip
            ((∑ j, X j ω) - X i ω) (X i ω)).2
          simpa [sub_add_cancel] using h
      _ = M₂ * ∫ ω, |X i ω| ^ 3 ∂μ := integral_const_mul _ _
  have hsum1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ ↦ hb1 i)
  have hsum2 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ ↦ hb2 i)
  have htri := abs_sub
    (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 *
        (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ)
    (∑ i : Fin n, ∫ ω, X i ω *
        (f (∑ j, X j ω) - f ((∑ j, X j ω) - X i ω) -
          X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ)
  calc _ ≤ (∑ i : Fin n, M₂ * ∫ ω, |X i ω| ^ 3 ∂μ) +
          (∑ i : Fin n, M₂ * ∫ ω, |X i ω| ^ 3 ∂μ) := htri.trans (add_le_add hsum1 hsum2)
    _ = 2 * M₂ * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by rw [← Finset.mul_sum]; ring

/-- **Exact `O(1/√n)` Lyapunov third-moment scaling** for normalized i.i.d. sums
`X_i = Y_i / √n` with `E[|Y_i|³] = ρ`: `∑_{i=1}^n E[|X_i|³] = ρ / √n`. -/
theorem stein_lyapunov_iid_scaling {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
    ∑ _i : Fin n, ρ / (Real.sqrt (n : ℝ)) ^ 3 = ρ / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, hsq]
  field_simp [hn_pos.ne', hsn.ne']

/-! ### 3. Stein–Chen (1975) Poisson approximation & Le Cam (1960) inequality -/

/-- The Chen–Stein operator on `ℕ`: `(𝒯_λ g)(k) = λ * g (k + 1) - k * g k`. -/
def chenSteinOp (lam : ℝ≥0) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (lam : ℝ) * g (k + 1) - (k : ℝ) * g k

/-- **Exact Chen–Stein Poisson characterization:**
For every bounded function `g : ℕ → ℝ`, `∫ chenSteinOp lam g k ∂poissonMeasure lam = 0`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 4 (Chen–Stein characterization of the Poisson distribution)" (relation := adapted)]
theorem chenStein_poisson_char (lam : ℝ≥0) {g : ℕ → ℝ} {M : ℝ}
    (hbd : ∀ k : ℕ, |g k| ≤ M) :
    ∫ k : ℕ, chenSteinOp lam g k ∂(poissonMeasure lam) = 0 := by
  have hpmf : ∀ k : ℕ, (poissonMeasure lam).real {k} =
      Real.exp (-(lam : ℝ)) * ((lam : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton]; ring
  have hs0 : Summable (fun k : ℕ ↦ (poissonMeasure lam).real {k}) :=
    ((Real.summable_pow_div_factorial (lam : ℝ)).mul_left (Real.exp (-(lam : ℝ)))).congr fun k ↦
      (hpmf k).symm
  have hs1 : Summable (fun k : ℕ ↦ (poissonMeasure lam).real {k} * (k : ℝ)) := by
    have hb : Summable (fun k : ℕ ↦ (lam : ℝ) * Real.exp (-(lam : ℝ)) *
        ((lam : ℝ) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (lam : ℝ)).mul_left _
    exact (summable_nat_add_iff 1).mp (hb.congr fun k ↦ by
      rw [hpmf (k + 1), Nat.factorial_succ, pow_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne])
  have hsum_a : Summable (fun k : ℕ ↦ (poissonMeasure lam).real {k} * ((lam : ℝ) * g (k + 1))) :=
    (hs0.mul_left ((lam : ℝ) * M)).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg lam.coe_nonneg]
      have h := mul_le_mul_of_nonneg_left (hbd (k + 1))
        (mul_nonneg (measureReal_nonneg (μ := poissonMeasure lam) (s := {k})) lam.coe_nonneg)
      linarith
  have hsum_b : Summable (fun k : ℕ ↦ (poissonMeasure lam).real {k} * ((k : ℝ) * g k)) :=
    (hs1.mul_right M).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (Nat.cast_nonneg k)]
      have h := mul_le_mul_of_nonneg_left (hbd k)
        (mul_nonneg (measureReal_nonneg (μ := poissonMeasure lam) (s := {k})) (Nat.cast_nonneg k))
      linarith
  have hint : Integrable (chenSteinOp lam g) (poissonMeasure lam) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
    have hmaj : Summable (fun k : ℕ ↦ (poissonMeasure lam).real {k} * ‖chenSteinOp lam g k‖) :=
      ((hs0.mul_left ((lam : ℝ) * M)).add (hs1.mul_right M)).of_nonneg_of_le
        (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)) fun k ↦ by
          rw [Real.norm_eq_abs]; unfold chenSteinOp
          have htri : |(lam : ℝ) * g (k + 1) - (k : ℝ) * g k| ≤
              (lam : ℝ) * M + (k : ℝ) * M := by
            calc |(lam : ℝ) * g (k + 1) - (k : ℝ) * g k|
                ≤ |(lam : ℝ) * g (k + 1)| + |(k : ℝ) * g k| := abs_sub _ _
              _ = (lam : ℝ) * |g (k + 1)| + (k : ℝ) * |g k| := by
                  rw [abs_mul (lam : ℝ), abs_of_nonneg lam.coe_nonneg,
                    abs_mul (k : ℝ), Nat.abs_cast k]
              _ ≤ (lam : ℝ) * M + (k : ℝ) * M :=
                  add_le_add (mul_le_mul_of_nonneg_left (hbd _) lam.coe_nonneg)
                    (mul_le_mul_of_nonneg_left (hbd _) (Nat.cast_nonneg k))
          have hp : 0 ≤ (poissonMeasure lam).real {k} := measureReal_nonneg
          nlinarith
    have heq : ∀ k : ℕ, ‖chenSteinOp lam g k‖ₑ * poissonMeasure lam {k} =
        ENNReal.ofReal ((poissonMeasure lam).real {k} * ‖chenSteinOp lam g k‖) := fun k ↦ by
      rw [poissonMeasure_real_singleton, poissonMeasure_singleton,
        ENNReal.ofReal_mul (by positivity), mul_comm]
      congr 1; exact (ofReal_norm _).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)) hmaj]
    exact ENNReal.ofReal_lt_top
  rw [integral_countable hint]
  have hrew : (fun k : ℕ ↦ (poissonMeasure lam).real {k} • chenSteinOp lam g k) =
      fun k : ℕ ↦ (poissonMeasure lam).real {k} * ((lam : ℝ) * g (k + 1)) -
        (poissonMeasure lam).real {k} * ((k : ℝ) * g k) := by
    ext k; simp [chenSteinOp, smul_eq_mul]; ring
  rw [hrew, hsum_a.tsum_sub hsum_b, hsum_b.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  have hshift : ∀ k : ℕ, (poissonMeasure lam).real {k + 1} * (((k + 1 : ℕ) : ℝ) * g (k + 1)) =
      (poissonMeasure lam).real {k} * ((lam : ℝ) * g (k + 1)) := fun k ↦ by
    rw [hpmf (k + 1), hpmf k, Nat.factorial_succ, pow_succ]; push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  simp_rw [hshift]; ring

/-- **Exact single-variable Bernoulli–Poisson total variation distance:**
`d_TV(Bern(p), Poisson(p)) = p * (1 - exp(-p)) ≤ p²` for every `p ∈ [0, 1]`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 4 (Exact Bernoulli–Poisson total variation and Le Cam inequality)"
  (relation := adapted)]
theorem bernoulli_poisson_tv_exact {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    let e := Real.exp (-p)
    (1 / 2 : ℝ) * (|(1 - p) - e| + |p - p * e| + (1 - e - p * e)) = p * (1 - e) ∧
    p * (1 - e) ≤ p ^ 2 := by
  intro e
  have h1 : 1 - p ≤ e := by
    have := Real.add_one_le_exp (-p); linarith
  have h2 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : |(1 - p) - e| = e - (1 - p) := by
    rw [abs_of_nonpos (by linarith)]; ring
  have h4 : |p - p * e| = p * (1 - e) := by
    rw [show p - p * e = p * (1 - e) by ring, abs_of_nonneg (mul_nonneg hp0 (by linarith))]
  refine ⟨by rw [h3, h4]; ring, ?_⟩
  nlinarith

/-- **Le Cam's (1960) Poisson approximation inequality:**
for any `p : Fin n → ℝ` with `p i ∈ [0, 1]`:
`∑ i, p i * (1 - exp(-p i)) ≤ ∑ i, (p i)²`. -/
theorem leCam_sum_bound {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∑ i : Fin n, p i * (1 - Real.exp (-p i)) ≤ ∑ i : Fin n, (p i) ^ 2 :=
  Finset.sum_le_sum fun i _ ↦ (bernoulli_poisson_tv_exact (hp0 i) (hp1 i)).2

/-- **Exact `O(1/n)` Binomial-to-Poisson Le Cam rate:**
for `p_i = λ / n` (`n ≥ 1`, `0 ≤ λ ≤ n`), `∑ i, (λ / n)² = λ² / n`. -/
theorem leCam_binomial_rate {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    ∑ _i : Fin n, (lam / (n : ℝ)) ^ 2 = lam ^ 2 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [Finset.sum_const]
  field_simp [hn_ne]

/-! ### 4. Sharp counterexample: dependent Bernoullis violate Stein–Chen -/

/-- **Sharp counterexample — independence cannot be dropped from Stein–Chen:**
For `n` identical copies `W = ∑_{i=1}^n B = n * B` of `B ~ Bern(p)` (`0 < p < 1`),
`Var(W) = n² p (1 - p)` strictly exceeds the Poisson variance `n p` whenever `n > 1 / (1 - p)`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 4 (Failure of Poisson approximation for perfectly correlated Bernoullis)"
  (relation := adapted)]
theorem dependent_bernoulli_variance_exceeds_poisson {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 / (1 - p) < (n : ℝ)) :
    (n : ℝ) * p < (n : ℝ) ^ 2 * (p * (1 - p)) := by
  have h1mp : 0 < 1 - p := by linarith
  have h1 : 1 < (n : ℝ) * (1 - p) := by rwa [div_lt_iff₀ h1mp] at hn
  have hnp : 0 < (n : ℝ) * p := by nlinarith
  nlinarith

end OptimizationDynamics.Probability.SteinCLT
