/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Hypercube & Gross (1975) Gaussian Log-Sobolev Inequality, Borell–TIS & Poincaré

Builds directly on `EntropyTensorizationAndHerbst.lean` (`ce27d4d`) and Mathlib's `gaussianReal`
([kallenberg2021], Chapter 27):

1. **Symmetric two-point & dimension-free hypercube Gross LSI (`Fin n → Bool`):**
   - `two_point_lsi_ineq`: sharp Gross (1975) Lemma 2.1 with constant `1 / 2`.
   - `hypercube_gross_lsi`: sharp dimension-free LSI on `Fin n → Bool` via `lsi_tensorize_pi`.
2. **Gaussian Stein IBP & Ornstein–Uhlenbeck Mehler semigroup:**
   - `gaussian_stein_ibp`: `∫ x * h x dγ = ∫ h' x dγ` via improper FTC on `(-∞, 0]` and `[0, ∞)`.
   - `gaussian_rotation_invariant` & `ouSemigroup_integral_eq`: Mehler invariance via
     `gaussianReal_map_const_mul` and `gaussianReal_conv_gaussianReal`.
3. **Gross (1975) 1D & `d`-D Gaussian Log-Sobolev Inequality (ALL `d : ℕ`, `v > 0`):**
   - `gaussian_gross_lsi_1d`: `muEnt (gaussianReal 0 1) (f²) ≤ 2 * ∫ (f')²` (Bakry–Émery flow).
   - `gaussian_gross_lsi_var`: exact constant `2 * v` on `gaussianReal 0 v`.
   - `gaussian_gross_lsi_pi`: exact dimension-free constant `2 * v` on `Measure.pi`.
4. **Dimension-free Borell–TIS Concentration, Talagrand `T₁` & Gaussian Poincaré:**
   - `gaussian_concentration_tail`, `gaussian_talagrand_t1`, and `gaussian_poincare_pi`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
open scoped ENNReal NNReal BigOperators Convolution

set_option linter.style.longFile 3500

namespace OptimizationDynamics.Probability.GrossGaussianLSI

/-! ### Private reusable helpers -/

private lemma bdd_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma abs_log_Icc_le {x a b : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    |Real.log x| ≤ max |Real.log a| |Real.log b| := by
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log ha hlo, neg_abs_le (Real.log a),
      le_max_left |Real.log a| |Real.log b|],
    by linarith [Real.log_le_log (lt_of_lt_of_le ha hlo) hhi, le_abs_self (Real.log b),
      le_max_right |Real.log a| |Real.log b|]⟩

private lemma bdd_mul_log_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) {a b : ℝ} (ha : 0 < a)
    (hbd : ∀ x, a ≤ g x ∧ g x ≤ b) :
    Integrable (fun x ↦ g x * Real.log (g x)) μ :=
  (integrable_const (b * max |Real.log a| |Real.log b|)).mono'
    (hg.aestronglyMeasurable.mul (Real.measurable_log.comp_aemeasurable hg).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      have ⟨hlo, hhi⟩ := hbd x
      have hx : 0 < g x := lt_of_lt_of_le ha hlo
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx]
      exact mul_le_mul hhi (abs_log_Icc_le ha hlo hhi) (abs_nonneg _) (hx.trans_le hhi).le)

private lemma avg_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) {a b : ℝ} (hbd : ∀ x, a ≤ g x ∧ g x ≤ b) :
    a ≤ ∫ x, g x ∂μ ∧ ∫ x, g x ∂μ ≤ b :=
  ⟨by calc a = ∫ _x, a ∂μ := by simp
        _ ≤ _ := integral_mono (integrable_const _) hg fun x ↦ (hbd x).1,
   by calc _ ≤ ∫ _x, b ∂μ := integral_mono hg (integrable_const _) fun x ↦ (hbd x).2
        _ = b := by simp⟩

private lemma mono_Ici_of_hd {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t : ℝ, a ≤ t → HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, a < t → 0 ≤ f' t) :
    MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (by
      rw [interior_Ici] at ht; exact ht.le)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hgt : a < t := by rw [interior_Ici] at ht; exact ht
      rw [(hd t hgt.le).deriv]; exact hnn t hgt)

private lemma mono_Icc_of_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))

/-! ### 1. Two-Point Bernoulli LSI & Dimension-Free Hypercube LSI (Gross 1975) -/

/-- **Sharp two-point Bernoulli log-Sobolev inequality** (Gross 1975, Lemma 2.1):
for all `a, b ≥ 0`,
`(a² log a² + b² log b²) / 2 - ((a² + b²) / 2) log ((a² + b²) / 2) ≤ (a - b)² / 2`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Chapter 27 (Two-point Bernoulli log-Sobolev inequality)" (relation := adapted)]
theorem two_point_lsi_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤
    (a - b) ^ 2 / 2 := by
  have hord : ∀ u v : ℝ, 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 := by
    intro u v hv hvu
    by_cases hv0 : v = 0
    · subst hv0
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hup : 0 < u := lt_of_le_of_ne (hv.trans hvu) (Ne.symm hu0)
        have hl2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have heq : (u ^ 2 * Real.log (u ^ 2) + 0 ^ 2 * Real.log (0 ^ 2)) / 2 -
            ((u ^ 2 + 0 ^ 2) / 2) * Real.log ((u ^ 2 + 0 ^ 2) / 2) =
            u ^ 2 / 2 * Real.log 2 := by
          rw [show (u ^ 2 + 0 ^ 2) / 2 = u ^ 2 / 2 by ring,
            Real.log_div (sq_pos_of_pos hup).ne' (by norm_num)]; ring
        rw [heq]; nlinarith [sq_nonneg u]
    · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      set x : ℝ := u / v
      have hx : 1 ≤ x := (one_le_div hvp).mpr hvu
      let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 - t ^ 2 * Real.log (t ^ 2) +
        (t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2)
      let φ1 : ℝ → ℝ := fun t ↦ 2 * (t - 1) - 2 * t * Real.log (2 * t ^ 2 / (t ^ 2 + 1))
      let φ2 : ℝ → ℝ := fun t ↦ 2 - 2 * Real.log (2 * t ^ 2 / (t ^ 2 + 1)) - 4 / (t ^ 2 + 1)
      have hrat_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 / (s ^ 2 + 1))
          (4 * t / (t ^ 2 + 1) ^ 2) t := fun t ↦ by
        have hpos : 0 < t ^ 2 + 1 := by positivity
        have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t :=
          ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
        have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t :=
          ((hasDerivAt_pow 2 t).add_const 1).congr_deriv (by ring)
        exact (hnum.div hden hpos.ne').congr_deriv (by field_simp [hpos.ne']; ring)
      have hφ2_d : ∀ t : ℝ, 1 ≤ t →
          HasDerivAt φ2 (4 * (t ^ 2 - 1) / (t * (t ^ 2 + 1) ^ 2)) t := fun t ht ↦ by
        have htp : 0 < t := by linarith
        have hpos : 0 < t ^ 2 + 1 := by positivity
        have hl := ((hrat_d t).log (by positivity : 2 * t ^ 2 / (t ^ 2 + 1) ≠ 0)).const_mul 2
        have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t :=
          ((hasDerivAt_pow 2 t).add_const 1).congr_deriv (by ring)
        have hi := (hasDerivAt_const t (4 : ℝ)).div hden hpos.ne'
        exact (((hasDerivAt_const t (2 : ℝ)).sub hl).sub hi).congr_deriv
          (by field_simp [htp.ne', hpos.ne']; ring)
      have hφ2_nn : ∀ t : ℝ, 1 < t → 0 ≤ φ2 t := fun t ht ↦ by
        have hm := mono_Ici_of_hd hφ2_d fun s hs ↦ div_nonneg (by nlinarith) (by positivity)
        have h1 : φ2 1 = 0 := by dsimp only [φ2]; norm_num
        exact h1 ▸ hm le_rfl ht.le ht.le
      have hφ1_d : ∀ t : ℝ, 1 ≤ t → HasDerivAt φ1 (φ2 t) t := fun t ht ↦ by
        have htp : 0 < t := by linarith
        have hpos : 0 < t ^ 2 + 1 := by positivity
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t :=
          (((hasDerivAt_id t).sub_const 1).const_mul 2).congr_deriv (by ring)
        have hmul := ((hasDerivAt_id t).const_mul 2).mul
          ((hrat_d t).log (by positivity : 2 * t ^ 2 / (t ^ 2 + 1) ≠ 0))
        exact (hlin.sub hmul).congr_deriv (by
          dsimp only [φ2, id_eq]; field_simp [htp.ne', hpos.ne']; ring)
      have hφ1_nn : ∀ t : ℝ, 1 < t → 0 ≤ φ1 t := fun t ht ↦ by
        have hm := mono_Ici_of_hd hφ1_d fun s hs ↦ hφ2_nn s hs
        have h1 : φ1 1 = 0 := by dsimp only [φ1]; norm_num
        exact h1 ▸ hm le_rfl ht.le ht.le
      have hφ_d : ∀ t : ℝ, 1 ≤ t → HasDerivAt φ (φ1 t) t := fun t ht ↦ by
        have htp : 0 < t := by linarith
        have hpos : 0 < t ^ 2 + 1 := by positivity
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t :=
          (((hasDerivAt_id t).sub_const 1).pow 2).congr_deriv (by simp)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.log (s ^ 2))
            (2 * t * Real.log (t ^ 2) + 2 * t) t := by
          have hs2 := hasDerivAt_pow 2 t
          exact (hs2.mul (hs2.log (sq_pos_of_pos htp).ne')).congr_deriv
            (by simp; field_simp [htp.ne'])
        have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) * Real.log ((s ^ 2 + 1) / 2))
            (2 * t * Real.log ((t ^ 2 + 1) / 2) + 2 * t) t := by
          have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t :=
            ((hasDerivAt_pow 2 t).add_const 1).congr_deriv (by ring)
          exact (hq.mul ((hq.div_const 2).log (by positivity))).congr_deriv
            (by simp; field_simp [hpos.ne'])
        exact ((h1.sub h2).add h3).congr_deriv (by
          dsimp only [φ1]
          rw [Real.log_div (by positivity : 2 * t ^ 2 ≠ 0) hpos.ne',
            Real.log_mul (by norm_num) (sq_pos_of_pos htp).ne',
            Real.log_div hpos.ne' (by norm_num)]
          ring)
      have hφ_nn : 0 ≤ φ x := by
        have hm := mono_Ici_of_hd hφ_d hφ1_nn
        have h1 : φ 1 = 0 := by dsimp only [φ]; norm_num
        exact h1 ▸ hm le_rfl hx hx
      have hscale : (u - v) ^ 2 / 2 -
          ((u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
            ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2)) =
          v ^ 2 / 2 * φ x := by
        have hu_eq : u = v * x := by dsimp only [x]; field_simp [hvp.ne']
        have hxp : 0 < x := by linarith
        rw [hu_eq]; dsimp only [φ]
        rw [show (v * x) ^ 2 = v ^ 2 * x ^ 2 by ring,
          show v ^ 2 * x ^ 2 + v ^ 2 = v ^ 2 * (x ^ 2 + 1) by ring,
          show v ^ 2 * (x ^ 2 + 1) / 2 = v ^ 2 * ((x ^ 2 + 1) / 2) by ring,
          Real.log_mul (sq_pos_of_pos hvp).ne' (sq_pos_of_pos hxp).ne',
          Real.log_mul (sq_pos_of_pos hvp).ne' (by positivity)]
        ring
      linarith [show 0 ≤ v ^ 2 / 2 * φ x by positivity]
  rcases le_total b a with h | h
  · exact hord a b hb h
  · have := hord b a ha h; ring_nf at this ⊢; linarith

/-- Uniform Bernoulli probability measure on `Bool` (`(1/2) δ_true + (1/2) δ_false`). -/
def uniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbUniformBool : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma integral_uniformBool (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂uniformBool = (g true + g false) / 2 := by
  have hi : ∀ b₀ : Bool, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac b₀) := fun b₀ ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformBool, integral_add_measure (hi true) (hi false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Dimension-free Gross LSI on the symmetric discrete hypercube `Fin n → Bool`**.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Chapter 27 (Gross log-Sobolev inequality on the discrete hypercube)" (relation := adapted)]
theorem hypercube_gross_lsi (n : ℕ) {f : (Fin n → Bool) → ℝ} (hf_pos : ∀ x, 0 < f x) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    muEnt γ (fun x ↦ (f x) ^ 2) ≤
      (1 / 2) * ∑ i : Fin n, ∫ x, (f x - f (Function.update x i (!x i))) ^ 2 ∂γ := by
  intro γ
  let x₀ : Fin n → Bool := fun _ ↦ false
  obtain ⟨xm, _, hxm⟩ := Finset.exists_min_image Finset.univ f ⟨x₀, Finset.mem_univ x₀⟩
  obtain ⟨xM, _, hxM⟩ := Finset.exists_max_image Finset.univ f ⟨x₀, Finset.mem_univ x₀⟩
  let D : ∀ _i : Fin n, (Bool → ℝ) → ℝ := fun _ g ↦ (g true - g false) ^ 2
  have hlsi := lsi_tensorize_pi (fun _ : Fin n ↦ uniformBool) (D := D) (c := 1 / 4)
    (measurable_of_countable f) (hf_pos xm)
    (fun x ↦ ⟨hxm x (Finset.mem_univ x), hxM x (Finset.mem_univ x)⟩)
    (fun i x ↦ by
      unfold muEnt D; rw [integral_uniformBool, integral_uniformBool]
      linarith [two_point_lsi_ineq (hf_pos (Function.update x i true)).le
        (hf_pos (Function.update x i false)).le])
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hdir : ∀ i : Fin n,
      ∫ x, D i (fun y ↦ f (Function.update x i y)) ∂γ =
      ∫ x, (f x - f (Function.update x i (!x i))) ^ 2 ∂γ := fun i ↦
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [D]
      cases hx : x i
      · have h1 : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
        rw [h1, Bool.not_false]; ring
      · have h1 : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
        rw [h1, Bool.not_true])
  rw [Finset.sum_congr rfl fun i _ ↦ hdir i] at hlsi
  linarith

/-! ### 2. Gaussian Stein IBP & Ornstein–Uhlenbeck Mehler Semigroup -/

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    funext fun y ↦ by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
  exact (hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma tendsto_mul_gaussianPDFReal_atTop {C : ℝ} {h : ℝ → ℝ} (hh : ∀ x, |h x| ≤ C) :
    Tendsto (fun x : ℝ ↦ h x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
      (by norm_num))
  have hlim : Tendsto (fun x : ℝ ↦ C * gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
    (by simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).const_mul C :
      Tendsto (fun x : ℝ ↦ C * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))))
        atTop (𝓝 0)).congr fun x ↦ by
          rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  refine squeeze_zero_norm (fun x ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_right (hh x) (gaussianPDFReal_nonneg 0 1 x)

private lemma tendsto_mul_gaussianPDFReal_atBot {C : ℝ} {h : ℝ → ℝ} (hh : ∀ x, |h x| ≤ C) :
    Tendsto (fun x : ℝ ↦ h x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      ((((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).atTop_div_const
        (by norm_num : (0 : ℝ) < 2)).congr fun x ↦ by dsimp only [Function.comp_def]; ring)
  have hlim : Tendsto (fun x : ℝ ↦ C * gaussianPDFReal 0 1 x) atBot (𝓝 0) :=
    (by simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).const_mul C :
      Tendsto (fun x : ℝ ↦ C * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))))
        atBot (𝓝 0)).congr fun x ↦ by
          rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  refine squeeze_zero_norm (fun x ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_mul_of_nonneg_right (hh x) (gaussianPDFReal_nonneg 0 1 x)

private lemma integrable_abs_gaussianReal : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) := by
  have ha := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hb := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  refine (ha.add hb).mono' continuous_abs.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_abs]; dsimp only [Pi.add_apply]
    simp only [one_mul, neg_one_mul]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x), Real.exp_pos x])

/-- **1D Gaussian Stein integration-by-parts identity:**
`∫ x * h x ∂(gaussianReal 0 1) = ∫ h' x ∂(gaussianReal 0 1)` for bounded `h, h'`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gaussian Stein integration-by-parts identity)" (relation := adapted)]
theorem gaussian_stein_ibp {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hh'_m : Measurable h') {C C' : ℝ} (hh : ∀ x, |h x| ≤ C) (hh' : ∀ x, |h' x| ≤ C') :
    ∫ x, x * h x ∂(gaussianReal 0 1) = ∫ x, h' x ∂(gaussianReal 0 1) := by
  have hm_h : Measurable h :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).measurable
  have hi_h' := bdd_int (gaussianReal 0 1) hh'_m hh'
  have hi_xh : Integrable (fun x : ℝ ↦ x * h x) (gaussianReal 0 1) :=
    (integrable_abs_gaussianReal.const_mul C).mono' (measurable_id.mul hm_h).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C |x|]
        exact mul_le_mul_of_nonneg_left (hh x) (abs_nonneg x))
  have hint_g : Integrable (fun x ↦ h' x - x * h x) (gaussianReal 0 1) := hi_h'.sub hi_xh
  have hint_v : Integrable (fun x ↦ (h' x - x * h x) * gaussianPDFReal 0 1 x) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun x ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)] at hint_g
    exact hint_g.congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm])
  have hpd : ∀ x, HasDerivAt (fun y ↦ h y * gaussianPDFReal 0 1 y)
      ((h' x - x * h x) * gaussianPDFReal 0 1 x) x := fun x ↦
    ((hd x).mul (hasDerivAt_gaussianPDFReal_std x)).congr_deriv (by ring)
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (fun x _ ↦ hpd x) hint_v.integrableOn (tendsto_mul_gaussianPDFReal_atTop hh)
  have hIic := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (fun x _ ↦ hpd x) hint_v.integrableOn (tendsto_mul_gaussianPDFReal_atBot hh)
  have htot : ∫ x, (h' x - x * h x) * gaussianPDFReal 0 1 x ∂volume = 0 := by
    rw [← integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_v, Set.compl_Iic,
      hIic, hIoi]; ring
  have htot_g : ∫ x, (h' x - x * h x) ∂(gaussianReal 0 1) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun x ↦ by simp [gaussianPDF_def])]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans htot
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
      mul_comm]
  rw [integral_sub hi_h' hi_xh] at htot_g; linarith

/-- **Ornstein–Uhlenbeck Mehler semigroup** `P_t g(x) = E[g(e^{-t} x + √(1 - e^{-2t}) Z)]`. -/
def ouSemigroup (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, g (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * z) ∂(gaussianReal 0 1)

/-- **Exact Mehler rotation invariance** under `gaussianReal 0 1` (`c² + s² = 1`). -/
theorem gaussian_rotation_invariant {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {F : ℝ → ℝ} (hFm : Measurable F) {C : ℝ} (hF : ∀ y, |F y| ≤ C) :
    ∫ x, (∫ z, F (c * x + s * z) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
      ∫ y, F y ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 (1 : ℝ≥0)
  have hmap_mul : ∀ a : ℝ, γ.map (fun x : ℝ ↦ a * x) =
      gaussianReal 0 (⟨a ^ 2, sq_nonneg a⟩ : ℝ≥0) := fun a ↦ by
    rw [gaussianReal_map_const_mul]
    congr 1; · simp
    · exact Subtype.ext (by simp)
  have hconv : (γ.prod γ).map (fun p : ℝ × ℝ ↦ c * p.1 + s * p.2) = γ := by
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦ (c * p.1, s * p.2)) :=
      (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
    have hcomp : (fun p : ℝ × ℝ ↦ c * p.1 + s * p.2) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun p : ℝ × ℝ ↦ (c * p.1, s * p.2)) := rfl
    rw [hcomp, ← Measure.map_map (g := fun q : ℝ × ℝ ↦ q.1 + q.2)
        (f := fun p : ℝ × ℝ ↦ (c * p.1, s * p.2)) measurable_add hm_pair,
      show (γ.prod γ).map (fun p : ℝ × ℝ ↦ (c * p.1, s * p.2)) =
          (γ.map (fun x ↦ c * x)).prod (γ.map (fun z ↦ s * z)) from
        (Measure.map_prod_map γ γ (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id)).symm,
      hmap_mul c, hmap_mul s]
    have hcg := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
      (v₁ := ⟨c ^ 2, sq_nonneg c⟩) (v₂ := ⟨s ^ 2, sq_nonneg s⟩)
    change gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ ∗ gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩ = γ
    rw [hcg]
    simp only [add_zero]
    congr 1; exact Subtype.ext (by change c ^ 2 + s ^ 2 = 1; exact hcs)
  have hprod_i := bdd_int (γ.prod γ) (g := fun p : ℝ × ℝ ↦ F (c * p.1 + s * p.2))
    (hFm.comp ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd))) fun p ↦ hF (c * p.1 + s * p.2)
  rw [← integral_prod _ hprod_i, ← integral_map (φ := fun p : ℝ × ℝ ↦ c * p.1 + s * p.2)
    ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)).aemeasurable hFm.aestronglyMeasurable, hconv]

/-- **Mehler invariance of `ouSemigroup`**: `∫ P_t g ∂γ = ∫ g ∂γ` for all `t ≥ 0`. -/
theorem ouSemigroup_integral_eq {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hgm : Measurable g) {C : ℝ} (hg : ∀ y, |g y| ≤ C) :
    ∫ x, ouSemigroup t g x ∂(gaussianReal 0 1) = ∫ y, g y ∂(gaussianReal 0 1) := by
  refine gaussian_rotation_invariant ?_ hgm hg
  have h1 : 0 ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
  rw [Real.sq_sqrt h1, ← Real.exp_nat_mul]; push_cast
  have : Real.exp ((2 : ℝ) * (-t)) = Real.exp (-2 * t) := congrArg Real.exp (by ring)
  linarith

/-! ### 3. Gross (1975) 1D & `d`-D Gaussian Log-Sobolev Inequality -/

/-- **Gross (1975) 1D Gaussian Log-Sobolev Inequality** (Bakry–Émery OU heat-flow proof).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (1D Gaussian log-Sobolev inequality)" (relation := adapted)]
theorem gaussian_gross_lsi_1d {f f' f'' : ℝ → ℝ}
    (hf_d : ∀ x, HasDerivAt f (f' x) x) (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_m : Measurable f'') {m M C₁ C₂ : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hf'_bd : ∀ x, |f' x| ≤ C₁) (hf''_bd : ∀ x, |f'' x| ≤ C₂) :
    muEnt (gaussianReal 0 1) (fun x ↦ (f x) ^ 2) ≤
      2 * ∫ x, (f' x) ^ 2 ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 (1 : ℝ≥0)
  have hM_pos : 0 < M := lt_of_lt_of_le hm ((hf_bd 0).1.trans (hf_bd 0).2)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hf'_bd 0)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hf''_bd 0)
  have hf_m : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_d x).continuousAt).measurable
  have hf'_m : Measurable f' :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_d x).continuousAt).measurable
  let g : ℝ → ℝ := fun x ↦ (f x) ^ 2
  let g' : ℝ → ℝ := fun x ↦ 2 * f x * f' x
  let g'' : ℝ → ℝ := fun x ↦ 2 * (f' x ^ 2 + f x * f'' x)
  have hg_d : ∀ x, HasDerivAt g (g' x) x := fun x ↦
    ((hf_d x).pow 2).congr_deriv (by dsimp only [g']; ring)
  have hg'_d : ∀ x, HasDerivAt g' (g'' x) x := fun x ↦
    (((hf_d x).const_mul 2).mul (hf'_d x)).congr_deriv (by dsimp only [g'']; ring)
  have hg_bd : ∀ x, m ^ 2 ≤ g x ∧ g x ≤ M ^ 2 := fun x ↦
    ⟨pow_le_pow_left₀ hm.le (hf_bd x).1 2,
     pow_le_pow_left₀ (lt_of_lt_of_le hm (hf_bd x).1).le (hf_bd x).2 2⟩
  have hg_abs_bd : ∀ y, |g y| ≤ M ^ 2 := fun y ↦ by
    rw [abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hm) (hg_bd y).1)]; exact (hg_bd y).2
  let G1 : ℝ := 2 * M * C₁
  let G2 : ℝ := 2 * (C₁ ^ 2 + M * C₂)
  have hG1_nn : 0 ≤ G1 := by positivity
  have hG2_nn : 0 ≤ G2 := by positivity
  have hg'_bd : ∀ x, |g' x| ≤ G1 := fun x ↦ by
    dsimp only [g', G1]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (lt_of_lt_of_le hm (hf_bd x).1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd x).2 (by norm_num)) (hf'_bd x)
      (abs_nonneg _) (by positivity)
  have hg''_bd : ∀ x, |g'' x| ≤ G2 := fun x ↦ by
    dsimp only [g'', G2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf'_bd x) 2
    · rw [abs_mul, abs_of_pos (lt_of_lt_of_le hm (hf_bd x).1)]
      exact mul_le_mul (hf_bd x).2 (hf''_bd x) (abs_nonneg _) hM_pos.le
  have hg_m : Measurable g := hf_m.pow_const 2
  have hg'_m : Measurable g' := (measurable_const.mul hf_m).mul hf'_m
  have hg''_m : Measurable g'' := measurable_const.mul ((hf'_m.pow_const 2).add (hf_m.mul hf''_m))
  let I : ℝ := ∫ x, (g' x) ^ 2 / g x ∂γ
  have hI_eq : I = 4 * ∫ x, (f' x) ^ 2 ∂γ := by
    dsimp only [I]
    have hpt : (fun x ↦ (g' x) ^ 2 / g x) = fun x ↦ 4 * (f' x) ^ 2 := funext fun x ↦ by
      dsimp only [g', g]; field_simp [(lt_of_lt_of_le hm (hf_bd x).1).ne']; ring
    rw [hpt, integral_const_mul]
  let c : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (1 - Real.exp (-2 * t))
  let u : ℝ → ℝ → ℝ := fun t x ↦ ouSemigroup t g x
  let ux : ℝ → ℝ → ℝ := fun t x ↦ c t * ouSemigroup t g' x
  let uxx : ℝ → ℝ → ℝ := fun t x ↦ (c t) ^ 2 * ouSemigroup t g'' x
  let ut : ℝ → ℝ → ℝ := fun t x ↦ uxx t x - x * ux t x
  have hc_bd : ∀ t : ℝ, 0 ≤ t → 0 < c t ∧ c t ≤ 1 := fun t ht ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have h_ou_m : ∀ (t x : ℝ) {φ : ℝ → ℝ}, Measurable φ →
      Measurable fun z ↦ φ (c t * x + s t * z) := fun t x _ hφm ↦
    hφm.comp (measurable_const.add (measurable_const.mul measurable_id))
  have h_ou_i : ∀ (t x : ℝ) {φ : ℝ → ℝ} {B : ℝ}, Measurable φ → (∀ y, |φ y| ≤ B) →
      Integrable (fun z ↦ φ (c t * x + s t * z)) γ := fun t x _ _ hφm hB ↦
    bdd_int γ (h_ou_m t x hφm) fun z ↦ hB _
  have hu_bd : ∀ t x, m ^ 2 ≤ u t x ∧ u t x ≤ M ^ 2 := fun t x ↦
    avg_Icc γ (h_ou_i t x hg_m hg_abs_bd) fun z ↦ hg_bd _
  have hux_bd : ∀ t, 0 ≤ t → ∀ x, |ux t x| ≤ G1 := fun t ht x ↦ by
    dsimp only [ux]; rw [abs_mul, abs_of_pos (hc_bd t ht).1]
    have h1 : |ouSemigroup t g' x| ≤ G1 := abs_integral_le_integral_abs.trans
      (avg_Icc γ (h_ou_i t x hg'_m hg'_bd).abs fun z ↦ ⟨abs_nonneg _, hg'_bd _⟩).2
    exact (mul_le_mul (hc_bd t ht).2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have huxx_bd : ∀ t, 0 ≤ t → ∀ x, |uxx t x| ≤ G2 := fun t ht x ↦ by
    dsimp only [uxx]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |ouSemigroup t g'' x| ≤ G2 := abs_integral_le_integral_abs.trans
      (avg_Icc γ (h_ou_i t x hg''_m hg''_bd).abs fun z ↦ ⟨abs_nonneg _, hg''_bd _⟩).2
    have hc2 : (c t) ^ 2 ≤ 1 := by nlinarith [(hc_bd t ht).1, (hc_bd t ht).2]
    exact (mul_le_mul hc2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu_dx : ∀ t x, HasDerivAt (u t) (ux t x) x := fun t x ↦
    ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z ↦ g (c t * y + s t * z)) (F' := fun y z ↦ c t * g' (c t * y + s t * z))
      (bound := fun _ ↦ |c t| * G1) (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y ↦ (h_ou_m t y hg_m).aestronglyMeasurable)
      (h_ou_i t x hg_m hg_abs_bd)
      (measurable_const.mul (h_ou_m t x hg'_m)).aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hg'_bd _) (abs_nonneg _))
      (integrable_const _)
      (ae_of_all _ fun z y _ ↦ ((hg_d _).comp y
        (((hasDerivAt_id y).const_mul (c t)).add_const _)).congr_deriv
        (by dsimp only [id_eq]; ring))).2).congr_deriv
        (by dsimp only [ux, ouSemigroup]; exact integral_const_mul _ _)
  have hux_dx : ∀ t x, HasDerivAt (ux t) (uxx t x) x := fun t x ↦
    (((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z ↦ g' (c t * y + s t * z)) (F' := fun y z ↦ c t * g'' (c t * y + s t * z))
      (bound := fun _ ↦ |c t| * G2) (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y ↦ (h_ou_m t y hg'_m).aestronglyMeasurable)
      (h_ou_i t x hg'_m hg'_bd)
      (measurable_const.mul (h_ou_m t x hg''_m)).aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hg''_bd _) (abs_nonneg _))
      (integrable_const _)
      (ae_of_all _ fun z y _ ↦ ((hg'_d _).comp y
        (((hasDerivAt_id y).const_mul (c t)).add_const _)).congr_deriv
        (by dsimp only [id_eq]; ring))).2).const_mul (c t)).congr_deriv (by
      dsimp only [uxx, ouSemigroup]; rw [integral_const_mul]; ring)
  have hu_dt : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r ↦ u r x) (ut t x) t := fun t ht x ↦ by
    have hs_pos : 0 < s t := Real.sqrt_pos.mpr
      (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)])
    have hc_d : ∀ r, HasDerivAt c (-c r) r := fun r ↦
      ((hasDerivAt_id r).neg.exp).congr_deriv
        (by change Real.exp (-r) * -1 = -Real.exp (-r); ring)
    have hs_d : ∀ r, 0 < r → HasDerivAt s ((c r) ^ 2 / s r) r := fun r hr ↦ by
      have hp : 0 < 1 - Real.exp (-2 * r) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)]
      have harg : HasDerivAt (fun w ↦ 1 - Real.exp (-2 * w)) (2 * Real.exp (-2 * r)) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub
          (((hasDerivAt_id r).const_mul (-2)).exp)).congr_deriv
          (by dsimp only [id_eq]; ring)
      refine (harg.sqrt hp.ne').congr_deriv ?_
      dsimp only [c, s]; rw [← Real.exp_nat_mul]; push_cast
      rw [show Real.exp ((2 : ℝ) * (-r)) = Real.exp (-2 * r) from congrArg Real.exp (by ring)]
      field_simp [(Real.sqrt_pos.mpr hp).ne']
    let δ : ℝ := t / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hs_lo : 0 < s δ := Real.sqrt_pos.mpr
      (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * δ < 0)])
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z ↦ g (c r * x + s r * z))
      (F' := fun r z ↦ g' (c r * x + s r * z) * (-c r * x + ((c r) ^ 2 / s r) * z))
      (bound := fun z ↦ G1 * (|x| + |z| / s δ)) (Metric.ball_mem_nhds t hδ)
      (Eventually.of_forall fun r ↦ (h_ou_m r x hg_m).aestronglyMeasurable)
      (h_ou_i t x hg_m hg_abs_bd)
      ((h_ou_m t x hg'_m).mul (measurable_const.add
        (measurable_const.mul measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun z r hr ↦ by
        have hr_gt : δ < r := by
          have : |r - t| < δ := by simpa [Real.dist_eq] using hr
          dsimp only [δ] at *; linarith [(abs_lt.mp this).1]
        have hr_pos : 0 < r := lt_trans hδ hr_gt
        have hsr_ge : s δ ≤ s r := Real.sqrt_le_sqrt
          (by linarith [Real.exp_le_exp.mpr (by linarith : -2 * r ≤ -2 * δ)])
        have hcr := hc_bd r hr_pos.le
        have hcr2 : (c r) ^ 2 ≤ 1 := by nlinarith [hcr.1, hcr.2]
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hg'_bd _) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (abs_nonneg _) hG1_nn
        · rw [abs_mul, abs_neg, abs_of_pos hcr.1]
          exact (mul_le_mul_of_nonneg_right hcr.2 (abs_nonneg x)).trans_eq (one_mul _)
        · rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hcr.1) (lt_of_lt_of_le hs_lo hsr_ge))]
          exact (mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one hcr2 hs_lo hsr_ge)
            (abs_nonneg z)).trans_eq (by ring))
      (((integrable_const |x|).add (integrable_abs_gaussianReal.div_const (s δ))).const_mul G1)
      (ae_of_all _ fun z r hr ↦ by
        have hr_pos : 0 < r := by
          have : |r - t| < δ := by simpa [Real.dist_eq] using hr
          dsimp only [δ] at *; linarith [(abs_lt.mp this).1]
        exact (hg_d _).comp r (((hc_d r).mul_const x).add ((hs_d r hr_pos).mul_const z)))).2
    have hsplit : ∫ z, g' (c t * x + s t * z) * (-c t * x + ((c t) ^ 2 / s t) * z) ∂γ =
        (-c t * x) * ouSemigroup t g' x +
          ((c t) ^ 2 / s t) * ∫ z, z * g' (c t * x + s t * z) ∂γ := by
      have hi1 := (h_ou_i t x hg'_m hg'_bd).const_mul (-c t * x)
      have hi2 : Integrable (fun z ↦ ((c t) ^ 2 / s t) * (z * g' (c t * x + s t * z))) γ :=
        ((integrable_abs_gaussianReal.const_mul G1).mono'
          (measurable_id.mul (h_ou_m t x hg'_m)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            dsimp only [Pi.mul_apply, id_eq]
            rw [Real.norm_eq_abs, abs_mul, mul_comm G1 |z|]
            exact mul_le_mul_of_nonneg_left (hg'_bd _) (abs_nonneg z))).const_mul _
      rw [show (fun z ↦ g' (c t * x + s t * z) * (-c t * x + ((c t) ^ 2 / s t) * z)) =
            fun z ↦ (-c t * x) * g' (c t * x + s t * z) +
              ((c t) ^ 2 / s t) * (z * g' (c t * x + s t * z)) from funext fun z ↦ by ring,
        integral_add
          (f := fun z ↦ (-c t * x) * g' (c t * x + s t * z))
          (g := fun z ↦ ((c t) ^ 2 / s t) * (z * g' (c t * x + s t * z))) hi1 hi2,
        integral_const_mul, integral_const_mul]
      simp only [ouSemigroup, c, s, neg_mul]; rfl
    have hstein : ∫ z, z * g' (c t * x + s t * z) ∂γ = s t * ouSemigroup t g'' x := by
      have hst := gaussian_stein_ibp
        (h := fun z ↦ g' (c t * x + s t * z))
        (h' := fun z ↦ s t * g'' (c t * x + s t * z))
        (fun z ↦ ((hg'_d _).comp z
          (((hasDerivAt_id z).const_mul (s t)).const_add (c t * x))).congr_deriv
          (by dsimp only [id_eq]; ring))
        (measurable_const.mul (h_ou_m t x hg''_m))
        (fun z ↦ hg'_bd _)
        (fun z ↦ by
          rw [abs_mul, abs_of_pos hs_pos]
          exact mul_le_mul_of_nonneg_left (hg''_bd _) hs_pos.le)
      rw [hst, integral_const_mul]; rfl
    refine hd_int.congr_deriv ?_
    rw [hsplit, hstein]; dsimp only [ut, uxx, ux]; field_simp [hs_pos.ne']; ring
  let Φ : ℝ → ℝ := fun t ↦ ∫ x, u t x * Real.log (u t x) ∂γ
  let Lmax : ℝ := max |Real.log (m ^ 2)| |Real.log (M ^ 2)|
  have hu_meas : ∀ t, Measurable (u t) := fun t ↦
    (continuous_iff_continuousAt.mpr fun x ↦ (hu_dx t x).continuousAt).measurable
  have hux_meas : ∀ t, Measurable (ux t) := fun t ↦
    (continuous_iff_continuousAt.mpr fun x ↦ (hux_dx t x).continuousAt).measurable
  have huxx_meas : ∀ t, Measurable (uxx t) := fun t ↦ by
    have heq : uxx t = deriv (ux t) := funext fun x ↦ (hux_dx t x).deriv.symm
    rw [heq]; exact measurable_deriv (ux t)
  have hlog_bd : ∀ t x, |Real.log (u t x)| ≤ Lmax := fun t x ↦
    abs_log_Icc_le (sq_pos_of_pos hm) (hu_bd t x).1 (hu_bd t x).2
  have hΦ_d : ∀ t : ℝ, 0 < t → HasDerivAt Φ (- ∫ x, (ux t x) ^ 2 / u t x ∂γ) t := fun t ht ↦ by
    let δ : ℝ := t / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hd_Φ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r x ↦ u r x * Real.log (u r x))
      (F' := fun r x ↦ (Real.log (u r x) + 1) * ut r x)
      (bound := fun x ↦ (Lmax + 1) * (G2 + |x| * G1)) (Metric.ball_mem_nhds t hδ)
      (Eventually.of_forall fun r ↦
        ((hu_meas r).mul (Real.measurable_log.comp (hu_meas r))).aestronglyMeasurable)
      (bdd_mul_log_int γ (hu_meas t).aemeasurable (sq_pos_of_pos hm) (hu_bd t))
      (((Real.measurable_log.comp (hu_meas t)).add measurable_const).mul
        ((huxx_meas t).sub (measurable_id.mul (hux_meas t)))).aestronglyMeasurable
      (ae_of_all _ fun x r hr ↦ by
        have hr_pos : 0 < r := by
          have : |r - t| < δ := by simpa [Real.dist_eq] using hr
          dsimp only [δ] at *; linarith [(abs_lt.mp this).1]
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hlog_bd r x) (by norm_num)))
          ((abs_sub _ _).trans (add_le_add (huxx_bd r hr_pos.le x) ?_)) (abs_nonneg _)
          (by positivity)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hux_bd r hr_pos.le x) (abs_nonneg x))
      (((integrable_const G2).add (integrable_abs_gaussianReal.mul_const G1)).const_mul (Lmax + 1))
      (ae_of_all _ fun x r hr ↦ by
        have hr_pos : 0 < r := by
          have : |r - t| < δ := by simpa [Real.dist_eq] using hr
          dsimp only [δ] at *; linarith [(abs_lt.mp this).1]
        have hu_pos : 0 < u r x := lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd r x).1
        have hdt := hu_dt r hr_pos x
        exact (hdt.mul (hdt.log hu_pos.ne')).congr_deriv (by field_simp [hu_pos.ne']))).2
    have hibp : ∫ x, (Real.log (u t x) + 1) * ut t x ∂γ = - ∫ x, (ux t x) ^ 2 / u t x ∂γ := by
      have hw_bd : ∀ x, |Real.log (u t x) + 1| ≤ Lmax + 1 := fun x ↦
        (abs_add_le _ _).trans (add_le_add (hlog_bd t x) (by norm_num))
      have hi_a := bdd_int γ
        ((huxx_meas t).mul ((Real.measurable_log.comp (hu_meas t)).add measurable_const))
        (C := G2 * (Lmax + 1)) fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_def]
          rw [abs_mul]; exact mul_le_mul (huxx_bd t ht.le x) (hw_bd x) (abs_nonneg _) hG2_nn
      have hi_b := bdd_int γ (((hux_meas t).pow_const 2).div (hu_meas t))
        (C := G1 ^ 2 / m ^ 2) fun x ↦ by
          dsimp only [Pi.div_apply]
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _)
            (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1).le)]
          exact div_le_div₀ (sq_nonneg G1)
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hux_bd t ht.le x) 2)
            (sq_pos_of_pos hm) (hu_bd t x).1
      have hi_x : Integrable (fun x ↦ x * (ux t x * (Real.log (u t x) + 1))) γ :=
        (integrable_abs_gaussianReal.mul_const (G1 * (Lmax + 1))).mono'
          (measurable_id.mul ((hux_meas t).mul
            ((Real.measurable_log.comp (hu_meas t)).add measurable_const))).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hux_bd t ht.le x) (hw_bd x) (abs_nonneg _) hG1_nn) (abs_nonneg x))
      have hst := gaussian_stein_ibp
        (h := fun x ↦ ux t x * (Real.log (u t x) + 1))
        (h' := fun x ↦ uxx t x * (Real.log (u t x) + 1) + (ux t x) ^ 2 / u t x)
        (fun x ↦ by
          have hp : 0 < u t x := lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1
          exact ((hux_dx t x).mul (((hu_dx t x).log hp.ne').add_const 1)).congr_deriv
            (by field_simp [hp.ne']))
        (((huxx_meas t).mul ((Real.measurable_log.comp (hu_meas t)).add measurable_const)).add
          (((hux_meas t).pow_const 2).div (hu_meas t)))
        (C := G1 * (Lmax + 1)) (fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hux_bd t ht.le x) (hw_bd x) (abs_nonneg _) hG1_nn)
        (C' := G2 * (Lmax + 1) + G1 ^ 2 / m ^ 2) (fun x ↦
          (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul]; exact mul_le_mul (huxx_bd t ht.le x) (hw_bd x) (abs_nonneg _) hG2_nn)
            (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _)
                  (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1).le)]
                exact div_le_div₀ (sq_nonneg G1)
                  (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hux_bd t ht.le x) 2)
                  (sq_pos_of_pos hm) (hu_bd t x).1)))
      have hadd := integral_add
        (f := fun x ↦ uxx t x * (Real.log (u t x) + 1))
        (g := fun x ↦ (ux t x) ^ 2 / u t x) hi_a hi_b
      rw [hadd] at hst
      rw [show (fun x ↦ (Real.log (u t x) + 1) * ut t x) =
            fun x ↦ uxx t x * (Real.log (u t x) + 1) - x * (ux t x * (Real.log (u t x) + 1)) from
          funext fun x ↦ by dsimp only [ut]; ring,
        integral_sub (f := fun x ↦ uxx t x * (Real.log (u t x) + 1))
          (g := fun x ↦ x * (ux t x * (Real.log (u t x) + 1))) hi_a hi_x]
      linarith
    exact hd_Φ.congr_deriv hibp
  have hfish_bd : ∀ y, |(g' y) ^ 2 / g y| ≤ G1 ^ 2 / m ^ 2 := fun y ↦ by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _)
      (lt_of_lt_of_le (sq_pos_of_pos hm) (hg_bd y).1).le)]
    exact div_le_div₀ (sq_nonneg G1)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg'_bd y) 2)
      (sq_pos_of_pos hm) (hg_bd y).1
  have hfish_le : ∀ t : ℝ, 0 ≤ t →
      ∫ x, (ux t x) ^ 2 / u t x ∂γ ≤ Real.exp (-2 * t) * I := fun t ht ↦ by
    have hpt : ∀ x, (ux t x) ^ 2 / u t x ≤
        Real.exp (-2 * t) * ouSemigroup t (fun y ↦ (g' y) ^ 2 / g y) x := fun x ↦ by
      have hu_pos : 0 < u t x := lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1
      have h1 := h_ou_i t x hg'_m hg'_bd
      have h2 := h_ou_i t x ((hg'_m.pow_const 2).div hg_m) hfish_bd
      have h3 := h_ou_i t x hg_m hg_abs_bd
      set α : ℝ := ouSemigroup t g' x / u t x
      have hnn : 0 ≤ ∫ z, (g' (c t * x + s t * z) - α * g (c t * x + s t * z)) ^ 2 /
          g (c t * x + s t * z) ∂γ :=
        integral_nonneg fun z ↦ div_nonneg (sq_nonneg _)
          (lt_of_lt_of_le (sq_pos_of_pos hm) (hg_bd _).1).le
      rw [show (fun z ↦ (g' (c t * x + s t * z) - α * g (c t * x + s t * z)) ^ 2 /
            g (c t * x + s t * z)) =
            fun z ↦ ((g' (c t * x + s t * z)) ^ 2 / g (c t * x + s t * z) -
              2 * α * g' (c t * x + s t * z)) + α ^ 2 * g (c t * x + s t * z) from
          funext fun z ↦ by
            field_simp [(lt_of_lt_of_le (sq_pos_of_pos hm) (hg_bd _).1).ne']; ring,
        integral_add (f := fun z ↦ (g' (c t * x + s t * z)) ^ 2 / g (c t * x + s t * z) -
            2 * α * g' (c t * x + s t * z)) (g := fun z ↦ α ^ 2 * g (c t * x + s t * z))
          (h2.sub (h1.const_mul _)) (h3.const_mul _),
        integral_sub (f := fun z ↦ (g' (c t * x + s t * z)) ^ 2 / g (c t * x + s t * z))
          (g := fun z ↦ 2 * α * g' (c t * x + s t * z)) h2 (h1.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
      have hq : 2 * α * ouSemigroup t g' x - α ^ 2 * u t x =
          (ouSemigroup t g' x) ^ 2 / u t x := by dsimp only [α]; field_simp [hu_pos.ne']; ring
      have hcs : (ouSemigroup t g' x) ^ 2 ≤
          ouSemigroup t (fun y ↦ (g' y) ^ 2 / g y) x * u t x :=
        (div_le_iff₀ hu_pos).mp (by dsimp only [ouSemigroup, u] at *; linarith)
      have hc2 : (c t) ^ 2 = Real.exp (-2 * t) := by
        dsimp only [c]; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
      dsimp only [ux]; rw [mul_pow, hc2, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hu_pos).mpr hcs) (Real.exp_pos _).le
    have hux_i := bdd_int γ (((hux_meas t).pow_const 2).div (hu_meas t))
      (C := G1 ^ 2 / m ^ 2) fun x ↦ by
        dsimp only [Pi.div_apply]
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _)
          (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1).le)]
        exact div_le_div₀ (sq_nonneg G1)
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hux_bd t ht x) 2)
          (sq_pos_of_pos hm) (hu_bd t x).1
    have hP_i : Integrable (fun x ↦ ouSemigroup t (fun y ↦ (g' y) ^ 2 / g y) x) γ :=
      (bdd_int (γ.prod γ)
        (g := fun p : ℝ × ℝ ↦ (g' (c t * p.1 + s t * p.2)) ^ 2 / g (c t * p.1 + s t * p.2))
        (((hg'_m.pow_const 2).div hg_m).comp
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
        fun p ↦ hfish_bd _).integral_prod_left
    calc ∫ x, (ux t x) ^ 2 / u t x ∂γ
        ≤ ∫ x, Real.exp (-2 * t) * ouSemigroup t (fun y ↦ (g' y) ^ 2 / g y) x ∂γ :=
          integral_mono (f := fun x ↦ (ux t x) ^ 2 / u t x)
            (g := fun x ↦ Real.exp (-2 * t) * ouSemigroup t (fun y ↦ (g' y) ^ 2 / g y) x)
            hux_i (hP_i.const_mul _) hpt
      _ = Real.exp (-2 * t) * I := by
          rw [integral_const_mul,
            ouSemigroup_integral_eq ht (g := fun y ↦ (g' y) ^ 2 / g y)
              ((hg'_m.pow_const 2).div hg_m) hfish_bd]
  let Ψ : ℝ → ℝ := fun t ↦ Φ t - (1 / 2) * Real.exp (-2 * t) * I
  have hu_tendsto : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] {t₀ : ℝ},
      Tendsto c l (𝓝 (c t₀)) → Tendsto s l (𝓝 (s t₀)) →
      ∀ x, Tendsto (fun t ↦ u t x) l (𝓝 (u t₀ x)) := fun hc hs x ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun r ↦ (h_ou_m r x hg_m).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact hg_abs_bd _)
      (integrable_const _)
      (ae_of_all _ fun z ↦
        (continuous_iff_continuousAt.mpr fun y ↦ (hg_d y).continuousAt).continuousAt.tendsto.comp
          ((hc.mul_const x).add (hs.mul_const z)))
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) := fun t _ ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2 * Lmax)
      (Eventually.of_forall fun r ↦
        ((hu_meas r).mul (Real.measurable_log.comp (hu_meas r))).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd r x).1)]
        exact mul_le_mul (hu_bd r x).2 (hlog_bd r x) (abs_nonneg _) (sq_nonneg M))
      (integrable_const _)
      (ae_of_all _ fun x ↦
        (continuousAt_id.mul (Real.continuousAt_log
          (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd t x).1).ne')).tendsto.comp
          (hu_tendsto ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            ((Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) x))
  have hΨ_d : ∀ t : ℝ, 0 < t →
      HasDerivAt Ψ (- ∫ x, (ux t x) ^ 2 / u t x ∂γ + Real.exp (-2 * t) * I) t := fun t ht ↦ by
    have hd2 : HasDerivAt (fun r ↦ (1 / 2) * Real.exp (-2 * r) * I) (-(Real.exp (-2 * t) * I)) t :=
      (((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (1 / 2)).mul_const I).congr_deriv
        (by change (1 / 2) * (Real.exp (-2 * t) * (-2 * 1)) * I = -(Real.exp (-2 * t) * I); ring)
    exact ((hΦ_d t ht).sub hd2).congr_deriv (by ring)
  have hΨ_mono : MonotoneOn Ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hΦ_cont.sub (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (1 / 2)).mul continuous_const).continuousOn)
      (fun t ht ↦ (hΨ_d t (by
        rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hp : 0 < t := by rw [interior_Ici] at ht; exact ht
        rw [(hΨ_d t hp).deriv]; linarith [hfish_le t hp.le])
  have hΨ0 : Ψ 0 = ∫ x, g x * Real.log (g x) ∂γ - (1 / 2) * I := by
    have hu0 : ∀ x, u 0 x = g x := fun x ↦ by dsimp only [u, ouSemigroup]; simp
    dsimp only [Ψ, Φ]; simp_rw [hu0]; simp
  have hΨ_lim : Tendsto Ψ atTop (𝓝 ((∫ y, g y ∂γ) * Real.log (∫ y, g y ∂γ))) := by
    have h2 : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hu_lim : ∀ x, Tendsto (fun t : ℝ ↦ u t x) atTop (𝓝 (∫ y, g y ∂γ)) := fun x ↦
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
        (Eventually.of_forall fun r ↦ (h_ou_m r x hg_m).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact hg_abs_bd _)
        (integrable_const _)
        (ae_of_all _ fun z ↦ by
          have hlim : Tendsto (fun r : ℝ ↦ c r * x + s r * z) atTop (𝓝 z) := by
            have hraw := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x).add
              (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).sqrt.mul_const z)
            simpa only [c, s, Function.comp_def, neg_mul, zero_mul, one_mul, zero_add, sub_zero,
              Real.sqrt_one] using hraw
          exact (continuous_iff_continuousAt.mpr
            fun y ↦ (hg_d y).continuousAt).continuousAt.tendsto.comp hlim)
    have hΦ_lim : Tendsto Φ atTop (𝓝 ((∫ y, g y ∂γ) * Real.log (∫ y, g y ∂γ))) := by
      have hgp : 0 < ∫ y, g y ∂γ :=
        lt_of_lt_of_le (sq_pos_of_pos hm) (avg_Icc γ (bdd_int γ hg_m hg_abs_bd) hg_bd).1
      simpa using tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ M ^ 2 * Lmax)
        (Eventually.of_forall fun r ↦
          ((hu_meas r).mul (Real.measurable_log.comp (hu_meas r))).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_def]
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hm) (hu_bd r x).1)]
          exact mul_le_mul (hu_bd r x).2 (hlog_bd r x) (abs_nonneg _) (sq_nonneg M))
        (integrable_const _)
        (ae_of_all _ fun x ↦ (continuousAt_id.mul (Real.continuousAt_log hgp.ne')).tendsto.comp
          (hu_lim x))
    have hI_lim : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.exp (-2 * t) * I) atTop (𝓝 0) := by
      have htmp := (h2.const_mul (1 / 2)).mul_const I
      simpa only [zero_mul, mul_zero] using htmp
    simpa [Ψ] using hΦ_lim.sub hI_lim
  have hle : Ψ 0 ≤ (∫ y, g y ∂γ) * Real.log (∫ y, g y ∂γ) :=
    ge_of_tendsto hΨ_lim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hΨ_mono le_rfl ht ht)
  rw [hΨ0, hI_eq] at hle; unfold muEnt; linarith

/-- **Scaled 1D Gross Gaussian LSI** on `gaussianReal 0 v` (`v > 0`): sharp constant `2 * v`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (Scaled 1D Gaussian log-Sobolev inequality)" (relation := adapted)]
theorem gaussian_gross_lsi_var {v : ℝ≥0} (hv : 0 < v) {f f' f'' : ℝ → ℝ}
    (hf_d : ∀ x, HasDerivAt f (f' x) x) (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_m : Measurable f'') {m M C₁ C₂ : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hf'_bd : ∀ x, |f' x| ≤ C₁) (hf''_bd : ∀ x, |f'' x| ≤ C₂) :
    muEnt (gaussianReal 0 v) (fun x ↦ (f x) ^ 2) ≤
      2 * (v : ℝ) * ∫ x, (f' x) ^ 2 ∂(gaussianReal 0 v) := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  have hmap : (gaussianReal 0 (1 : ℝ≥0)).map (fun y ↦ σ * y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; congr 1; · simp
    · exact Subtype.ext (by simp [hσ_sq])
  have h1 := gaussian_gross_lsi_1d
    (f := fun y ↦ f (σ * y)) (f' := fun y ↦ σ * f' (σ * y)) (f'' := fun y ↦ σ ^ 2 * f'' (σ * y))
    (fun y ↦ ((hf_d (σ * y)).comp y
      (((hasDerivAt_id y).const_mul σ).congr_deriv (by ring))).congr_deriv (by ring))
    (fun y ↦ (((hf'_d (σ * y)).comp y
      (((hasDerivAt_id y).const_mul σ).congr_deriv (by ring))).const_mul σ).congr_deriv (by ring))
    (measurable_const.mul (hf''_m.comp (measurable_const.mul measurable_id)))
    hm (fun y ↦ hf_bd _)
    (C₁ := σ * C₁) (fun y ↦ by
      rw [abs_mul, abs_of_pos hσ_pos]; exact mul_le_mul_of_nonneg_left (hf'_bd _) hσ_pos.le)
    (C₂ := σ ^ 2 * C₂) (fun y ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      exact mul_le_mul_of_nonneg_left (hf''_bd _) (sq_nonneg σ))
  have hf_m : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_d x).continuousAt).measurable
  have hf'_m : Measurable f' :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_d x).continuousAt).measurable
  have hent_eq : muEnt (gaussianReal 0 1) (fun y ↦ (f (σ * y)) ^ 2) =
      muEnt (gaussianReal 0 v) (fun x ↦ (f x) ^ 2) := by
    unfold muEnt
    have hmul_aem : AEMeasurable (fun y : ℝ ↦ σ * y) (gaussianReal 0 1) :=
      (measurable_const.mul measurable_id).aemeasurable
    have hf2_m : Measurable (fun x : ℝ ↦ (f x) ^ 2) := hf_m.pow_const 2
    rw [← hmap,
      integral_map hmul_aem (f := fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2))
        (hf2_m.mul (Real.measurable_log.comp hf2_m)).aestronglyMeasurable,
      integral_map hmul_aem (f := fun x ↦ (f x) ^ 2) hf2_m.aestronglyMeasurable]
  have hdir_eq : ∫ y, (σ * f' (σ * y)) ^ 2 ∂(gaussianReal 0 1) =
      (v : ℝ) * ∫ x, (f' x) ^ 2 ∂(gaussianReal 0 v) := by
    simp_rw [mul_pow, hσ_sq, integral_const_mul]
    have hmul_aem : AEMeasurable (fun y : ℝ ↦ σ * y) (gaussianReal 0 1) :=
      (measurable_const.mul measurable_id).aemeasurable
    rw [← hmap, integral_map hmul_aem (f := fun x ↦ (f' x) ^ 2)
      (hf'_m.pow_const 2).aestronglyMeasurable]
  rw [hent_eq, hdir_eq] at h1; linarith

private lemma measurePreserving_update_pi {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    MeasurePreserving (fun q : (Fin d → ℝ) × ℝ ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable (fun q : (Fin d → ℝ) × ℝ ↦ Function.update q.1 i q.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · have hfn : (fun q : (Fin d → ℝ) × ℝ ↦ Function.update q.1 i q.2 j) = fun q ↦ q.1 j :=
          funext fun q ↦ Function.update_of_ne hj _ _
        rw [hfn]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (Fin d → ℝ) × ℝ ↦ Function.update q.1 i q.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨t, y⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · intro ⟨h1, h2⟩ j; by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ μ j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Dimension-free `d`-D Gross (1975) Gaussian Log-Sobolev Inequality** (ALL `d : ℕ`, `v > 0`).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (Dimension-free d-dimensional Gaussian log-Sobolev inequality)"
  (relation := adapted)]
theorem gaussian_gross_lsi_pi (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {f : (Fin d → ℝ) → ℝ} (hf_m : Measurable f)
    {f' f'' : Fin d → (Fin d → ℝ) → ℝ}
    (hf_d : ∀ i x, HasDerivAt (fun y ↦ f (Function.update x i y)) (f' i x) (x i))
    (hf'_d : ∀ i x, HasDerivAt (fun y ↦ f' i (Function.update x i y)) (f'' i x) (x i))
    (hf'_m : ∀ i, Measurable (f' i)) (hf''_m : ∀ i, Measurable (f'' i))
    {m M C₁ C₂ : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hf'_bd : ∀ i x, |f' i x| ≤ C₁) (hf''_bd : ∀ i x, |f'' i x| ≤ C₂) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    muEnt γ (fun x ↦ (f x) ^ 2) ≤
      2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (f' i x) ^ 2 ∂γ := by
  intro γ
  let D : ∀ _i : Fin d, (ℝ → ℝ) → ℝ := fun _ g ↦ ∫ y, (deriv g y) ^ 2 ∂(gaussianReal 0 v)
  have hup_d : ∀ (i : Fin d) (x : Fin d → ℝ) (y : ℝ),
      deriv (fun z ↦ f (Function.update x i z)) y = f' i (Function.update x i y) := fun i x y ↦ by
    have h := hf_d i (Function.update x i y)
    simp only [Function.update_self, Function.update_idem] at h; exact h.deriv
  have hdir_int : ∀ i : Fin d, Integrable (fun x ↦ (f' i x) ^ 2) γ := fun i ↦
    bdd_int γ ((hf'_m i).pow_const 2) (C := C₁ ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf'_bd i x) 2
  have hbd2 : ∀ x, m ^ 2 ≤ (f x) ^ 2 ∧ (f x) ^ 2 ≤ M ^ 2 := fun x ↦
    ⟨pow_le_pow_left₀ hm.le (hf_bd x).1 2,
     pow_le_pow_left₀ (lt_of_lt_of_le hm (hf_bd x).1).le (hf_bd x).2 2⟩
  have hlsi := lsi_tensorize_pi (fun _ : Fin d ↦ gaussianReal 0 v) (D := D) (c := (v : ℝ))
    hf_m hm hf_bd
    (fun i x ↦ (gaussian_gross_lsi_var hv
      (f := fun y ↦ f (Function.update x i y)) (f' := fun y ↦ f' i (Function.update x i y))
      (f'' := fun y ↦ f'' i (Function.update x i y))
      (fun y ↦ by have h := hf_d i (Function.update x i y); simpa [Function.update_idem] using h)
      (fun y ↦ by have h := hf'_d i (Function.update x i y); simpa [Function.update_idem] using h)
      ((hf''_m i).comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa [Function.update_self] using (by fun_prop : Measurable (fun y : ℝ ↦ y))
        · have : (fun y : ℝ ↦ Function.update x i y j) = fun _ ↦ x j :=
            funext fun _ ↦ Function.update_of_ne hj _ _
          rw [this]; exact measurable_const))
      hm (fun y ↦ hf_bd _) (fun y ↦ hf'_bd i _) (fun y ↦ hf''_bd i _)).trans_eq
      (congrArg (2 * (v : ℝ) * ·)
        (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hup_d]))))
    (fun i ↦ ((measurePreserving_update_pi (fun _ : Fin d ↦ gaussianReal 0 v) i)
      |>.integrable_comp_of_integrable (hdir_int i)).integral_prod_left.congr
      (ae_of_all _ fun x ↦ by
        dsimp only [D, Function.comp_def]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hup_d])))
    (fun i ↦ by
      have hfu_m : Measurable fun q : (Fin d → ℝ) × ℝ ↦ (f (Function.update q.1 i q.2)) ^ 2 :=
        (hf_m.pow_const 2).comp
          (measurePreserving_update_pi (fun _ : Fin d ↦ gaussianReal 0 v) i).measurable
      have hfl_i := bdd_mul_log_int (γ.prod (gaussianReal 0 v)) hfu_m.aemeasurable
        (sq_pos_of_pos hm) fun q ↦ hbd2 _
      have hf2_i := bdd_int (γ.prod (gaussianReal 0 v)) hfu_m (C := M ^ 2) fun q ↦ by
        rw [abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hm) (hbd2 _).1)]; exact (hbd2 _).2
      have hgl_i := bdd_mul_log_int γ hf2_i.integral_prod_left.aemeasurable (sq_pos_of_pos hm)
        fun x ↦ avg_Icc (gaussianReal 0 v)
          (bdd_int (gaussianReal 0 v) (g := fun y ↦ (f (Function.update x i y)) ^ 2)
            (hfu_m.comp (measurable_const.prodMk measurable_id)) (C := M ^ 2) fun y ↦ by
              rw [abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hm) (hbd2 _).1)]; exact (hbd2 _).2)
          fun y ↦ hbd2 _
      exact hfl_i.integral_prod_left.sub hgl_i)
  have hdir_eq : ∀ i : Fin d,
      ∫ x, D i (fun y ↦ f (Function.update x i y)) ∂γ = ∫ x, (f' i x) ^ 2 ∂γ := fun i ↦ by
    have hmp := measurePreserving_update_pi (fun _ : Fin d ↦ gaussianReal 0 v) i
    calc ∫ x, D i (fun y ↦ f (Function.update x i y)) ∂γ
        = ∫ x, ∫ y, (f' i (Function.update x i y)) ^ 2 ∂(gaussianReal 0 v) ∂γ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [D]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hup_d]))
      _ = ∫ q : (Fin d → ℝ) × ℝ, (f' i (Function.update q.1 i q.2)) ^ 2
            ∂(γ.prod (gaussianReal 0 v)) :=
          (integral_prod (fun q : (Fin d → ℝ) × ℝ ↦ (f' i (Function.update q.1 i q.2)) ^ 2)
            (hmp.integrable_comp_of_integrable (hdir_int i))).symm
      _ = ∫ x, (f' i x) ^ 2 ∂γ := by
          have := integral_map (μ := γ.prod (gaussianReal 0 v)) hmp.measurable.aemeasurable
            (f := fun x : Fin d → ℝ ↦ (f' i x) ^ 2) ((hf'_m i).pow_const 2).aestronglyMeasurable
          rw [hmp.map_eq] at this; exact this.symm
  rw [Finset.sum_congr rfl fun i _ ↦ hdir_eq i] at hlsi; exact hlsi

/-! ### 4. Dimension-Free Borell–TIS Concentration, Talagrand `T₁` & Gaussian Poincaré -/

private lemma gaussian_exp_lsi {d : ℕ} {v : ℝ≥0} (hv : 0 < v)
    {g : (Fin d → ℝ) → ℝ} (hg_m : Measurable g)
    {g' g'' : Fin d → (Fin d → ℝ) → ℝ}
    (hg_d : ∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g' i x) (x i))
    (hg'_d : ∀ i x, HasDerivAt (fun y ↦ g' i (Function.update x i y)) (g'' i x) (x i))
    (hg'_m : ∀ i, Measurable (g' i)) (hg''_m : ∀ i, Measurable (g'' i))
    {C C₁ C₂ : ℝ} (hg_bd : ∀ x, |g x| ≤ C)
    (hg'_bd : ∀ i x, |g' i x| ≤ C₁) (hg''_bd : ∀ i x, |g'' i x| ≤ C₂)
    (hlip : ∀ x, ∑ i : Fin d, (g' i x) ^ 2 ≤ 1) (lam : ℝ) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    muEnt γ (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂γ))) ≤
      ((v : ℝ) / 2) * lam ^ 2 * ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂γ)) ∂γ := by
  intro γ
  let g₀ : (Fin d → ℝ) → ℝ := fun x ↦ g x - ∫ y, g y ∂γ
  let B : ℝ := C + |∫ y, g y ∂γ|
  have hB : ∀ x, |g₀ x| ≤ B := fun x ↦ (abs_sub _ _).trans (add_le_add (hg_bd x) le_rfl)
  let f : (Fin d → ℝ) → ℝ := fun x ↦ Real.exp (lam / 2 * g₀ x)
  let f' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ (lam / 2 * g' i x) * f x
  let f'' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    (lam / 2 * g'' i x + (lam / 2 * g' i x) ^ 2) * f x
  have hC₁_nn : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂_nn : 0 ≤ max C₂ 0 := le_max_right _ _
  have hf_bd : ∀ x, Real.exp (-(|lam / 2| * B)) ≤ f x ∧
      f x ≤ Real.exp (|lam / 2| * B) := fun x ↦ by
    have habs : |lam / 2 * g₀ x| ≤ |lam / 2| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
    exact ⟨Real.exp_le_exp.mpr (by linarith [neg_abs_le (lam / 2 * g₀ x)]),
      Real.exp_le_exp.mpr ((le_abs_self _).trans habs)⟩
  have hf'_bd : ∀ i x, |f' i x| ≤ |lam / 2| * max C₁ 0 * Real.exp (|lam / 2| * B) := fun i x ↦ by
    dsimp only [f']; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hg'_bd i x).trans (le_max_left _ _))
      (abs_nonneg _)) (hf_bd x).2 (Real.exp_pos _).le (by positivity)
  have hlsi := gaussian_gross_lsi_pi d hv (f := f) (f' := f') (f'' := f'')
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_m.sub measurable_const)))
    (fun i x ↦ ((((hg_d i x).sub_const _).const_mul (lam / 2)).exp).congr_deriv (by
      dsimp only [f', f, g₀]; rw [Function.update_eq_self]; ring))
    (fun i x ↦ (((hg'_d i x).const_mul (lam / 2)).mul
      (((hg_d i x).sub_const _).const_mul (lam / 2)).exp).congr_deriv (by
      dsimp only [f'', f, g₀]; rw [Function.update_eq_self]; ring))
    (fun i ↦ (measurable_const.mul (hg'_m i)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_m.sub measurable_const))))
    (fun i ↦ ((measurable_const.mul (hg''_m i)).add
      ((measurable_const.mul (hg'_m i)).pow_const 2)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_m.sub measurable_const))))
    (Real.exp_pos _) hf_bd hf'_bd
    (C₂ := (|lam / 2| * max C₂ 0 + (|lam / 2| * max C₁ 0) ^ 2) * Real.exp (|lam / 2| * B))
    (fun i x ↦ by
      dsimp only [f'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hf_bd x).2
        (Real.exp_pos _).le (by positivity)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hg''_bd i x).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left ((hg'_bd i x).trans (le_max_left _ _)) (abs_nonneg _)) 2)
  have hf2_eq : (fun x ↦ (f x) ^ 2) = fun x ↦ Real.exp (lam * g₀ x) := funext fun x ↦ by
    dsimp only [f]; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hsum_i : ∀ i : Fin d, Integrable (fun x ↦ (f' i x) ^ 2) γ := fun i ↦
    bdd_int γ (((measurable_const.mul (hg'_m i)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hg_m.sub measurable_const)))).pow_const 2)
      (C := (|lam / 2| * max C₁ 0 * Real.exp (|lam / 2| * B)) ^ 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf'_bd i x) 2
  have hexp_i := bdd_int γ (g := fun x ↦ Real.exp (lam * g₀ x))
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hg_m.sub measurable_const)))
    (C := Real.exp (|lam| * B)) fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)))
  rw [hf2_eq] at hlsi
  calc muEnt γ (fun x ↦ Real.exp (lam * g₀ x))
      ≤ 2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (f' i x) ^ 2 ∂γ := hlsi
    _ = 2 * (v : ℝ) * ∫ x, ∑ i : Fin d, (f' i x) ^ 2 ∂γ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hsum_i i]
    _ ≤ 2 * (v : ℝ) * ∫ x, (lam ^ 2 / 4) * Real.exp (lam * g₀ x) ∂γ := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hsum_i i)
            (hexp_i.const_mul _) fun x ↦ ?_) (by positivity)
        have hsum_eq : ∑ i : Fin d, (f' i x) ^ 2 =
            (lam ^ 2 / 4) * (∑ i : Fin d, (g' i x) ^ 2) * Real.exp (lam * g₀ x) := by
          have : ∀ i : Fin d, (f' i x) ^ 2 =
              (lam ^ 2 / 4) * (g' i x) ^ 2 * Real.exp (lam * g₀ x) := fun i ↦ by
            dsimp only [f']; rw [mul_pow, mul_pow, show (f x) ^ 2 = Real.exp (lam * g₀ x) from
              congrFun hf2_eq x]; ring
          simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsum_eq]
        have h1 := mul_le_mul_of_nonneg_left (hlip x) (by positivity : 0 ≤ lam ^ 2 / 4)
        rw [mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((v : ℝ) / 2) * lam ^ 2 * ∫ x, Real.exp (lam * g₀ x) ∂γ := by
        rw [integral_const_mul]; ring

/-- **Dimension-free Borell–TIS Gaussian concentration tail inequality** (ALL `d : ℕ`, `v > 0`).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Borell–TIS Gaussian concentration (consequence of Theorem 1)"
  (relation := adapted)]
theorem gaussian_concentration_tail (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {g : (Fin d → ℝ) → ℝ} (hg_m : Measurable g)
    {g' g'' : Fin d → (Fin d → ℝ) → ℝ}
    (hg_d : ∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g' i x) (x i))
    (hg'_d : ∀ i x, HasDerivAt (fun y ↦ g' i (Function.update x i y)) (g'' i x) (x i))
    (hg'_m : ∀ i, Measurable (g' i)) (hg''_m : ∀ i, Measurable (g'' i))
    {C C₁ C₂ : ℝ} (hg_bd : ∀ x, |g x| ≤ C)
    (hg'_bd : ∀ i x, |g' i x| ≤ C₁) (hg''_bd : ∀ i x, |g'' i x| ≤ C₂)
    (hlip : ∀ x, ∑ i : Fin d, (g' i x) ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    γ.real {x | t ≤ g x - ∫ y, g y ∂γ} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
  herbst_subgaussian_tail _ hg_m (NNReal.coe_pos.mpr hv) hg_bd
    (gaussian_exp_lsi hv hg_m hg_d hg'_d hg'_m hg''_m hg_bd hg'_bd hg''_bd hlip) ht

/-- **Dimension-free Gaussian Talagrand `T₁` transport-entropy inequality** (ALL `d : ℕ`).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Gaussian Talagrand T₁ inequality (consequence of Theorem 1)" (relation := adapted)]
theorem gaussian_talagrand_t1 (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν]
    {g : (Fin d → ℝ) → ℝ} (hg_m : Measurable g)
    {g' g'' : Fin d → (Fin d → ℝ) → ℝ}
    (hg_d : ∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g' i x) (x i))
    (hg'_d : ∀ i x, HasDerivAt (fun y ↦ g' i (Function.update x i y)) (g'' i x) (x i))
    (hg'_m : ∀ i, Measurable (g' i)) (hg''_m : ∀ i, Measurable (g'' i))
    {C C₁ C₂ : ℝ} (hg_bd : ∀ x, |g x| ≤ C)
    (hg'_bd : ∀ i x, |g' i x| ≤ C₁) (hg''_bd : ∀ i x, |g'' i x| ≤ C₂)
    (hlip : ∀ x, ∑ i : Fin d, (g' i x) ^ 2 ≤ 1)
    (hkl : klDiv ν (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) ≠ ∞) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    ∫ x, g x ∂ν - ∫ x, g x ∂γ ≤ Real.sqrt (2 * (v : ℝ) * (klDiv ν γ).toReal) :=
  herbst_transport_entropy hg_m (NNReal.coe_pos.mpr hv) hg_bd
    (gaussian_exp_lsi hv hg_m hg_d hg'_d hg'_m hg''_m hg_bd hg'_bd hg''_bd hlip) hkl

private lemma poincare_scalar_lb {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * t ^ 2 - 2 * |t| ^ 3 ≤ (1 + t) ^ 2 * Real.log ((1 + t) ^ 2) - (1 + t) ^ 2 + 1 := by
  have hbranch : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * s ^ 2 - 2 * s ^ 3 ≤
        (1 + σ * s) ^ 2 * Real.log ((1 + σ * s) ^ 2) - (1 + σ * s) ^ 2 + 1 := by
    intro σ hσ s hs
    let φ : ℝ → ℝ := fun u ↦ (1 + σ * u) ^ 2 * Real.log ((1 + σ * u) ^ 2) -
      (1 + σ * u) ^ 2 + 1 - (2 * u ^ 2 - 2 * u ^ 3)
    let φ1 : ℝ → ℝ := fun u ↦ 2 * σ * (1 + σ * u) * Real.log ((1 + σ * u) ^ 2) - 4 * u + 6 * u ^ 2
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    have hpos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 + σ * u := fun u hu ↦ by
      rcases hσ with h | h <;> rw [h] <;> linarith [hu.1, hu.2]
    have hφ1_d : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt φ1 (2 * Real.log ((1 + σ * u) ^ 2) + 12 * u) u := fun u hu ↦ by
      have hp := hpos u hu
      have hd1 : HasDerivAt (fun w : ℝ ↦ 1 + σ * w) σ u :=
        (((hasDerivAt_id u).const_mul σ).const_add 1).congr_deriv (by ring)
      have hd2 := hd1.pow 2
      have hpr := (hd1.const_mul (2 * σ)).mul (hd2.log (sq_pos_of_pos hp).ne')
      have hlin : HasDerivAt (fun w : ℝ ↦ 4 * w - 6 * w ^ 2) (4 - 12 * u) u :=
        (((hasDerivAt_id u).const_mul 4).sub
          ((hasDerivAt_pow 2 u).const_mul 6)).congr_deriv (by ring)
      have hsub_eq : φ1 = fun w ↦ (2 * σ * (1 + σ * w)) * Real.log ((1 + σ * w) ^ 2) -
          (4 * w - 6 * w ^ 2) := funext fun w ↦ by dsimp only [φ1]; ring
      rw [hsub_eq]
      refine (hpr.sub hlin).congr_deriv ?_
      dsimp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq]
      field_simp [hp.ne']; rcases hσ with h | h <;> rw [h] <;> ring
    have hφ2_nn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ 2 * Real.log ((1 + σ * u) ^ 2) + 12 * u :=
      fun u hu ↦ by
        rcases hσ with h | h
        · rw [h]; linarith [Real.log_nonneg (by nlinarith [hu.1] : (1 : ℝ) ≤ (1 + 1 * u) ^ 2), hu.1]
        · rw [h]
          have hp : 0 < 1 - u := by linarith [hu.2]
          have hlog : Real.log ((1 + (-1) * u) ^ 2) = 2 * Real.log (1 - u) := by
            rw [show 1 + (-1) * u = 1 - u by ring]; simp [Real.log_pow]
          have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
          rw [Real.log_inv] at hsub
          have hdiv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
            have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hp.ne']; ring
            rw [this, div_le_iff₀ hp]; nlinarith [hu.1, hu.2]
          rw [show (1 + (-1) * u) = 1 - u by ring,
            show Real.log ((1 - u) ^ 2) = 2 * Real.log (1 - u) by simp [Real.log_pow]]
          linarith [hu.1]
    have hφ1_nn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ φ1 u := fun u hu ↦ by
      have hm := mono_Icc_of_hd hφ1_d hφ2_nn
      have h0 : φ1 0 = 0 := by dsimp only [φ1]; norm_num
      exact h0 ▸ hm ⟨le_rfl, by norm_num⟩ hu hu.1
    have hφ_d : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt φ (φ1 u) u := fun u hu ↦ by
      have hp := hpos u hu
      have hd1 : HasDerivAt (fun w : ℝ ↦ 1 + σ * w) σ u :=
        (((hasDerivAt_id u).const_mul σ).const_add 1).congr_deriv (by ring)
      have hd2 := hd1.pow 2
      have h1 := hd2.mul (hd2.log (sq_pos_of_pos hp).ne')
      have h2 := ((hasDerivAt_pow 2 u).const_mul 2).sub ((hasDerivAt_pow 3 u).const_mul 2)
      refine (((h1.sub hd2).add_const 1).sub h2).congr_deriv ?_
      dsimp only [φ1, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq]
      norm_num; field_simp [hp.ne']; ring
    have h0 : φ 0 = 0 := by dsimp only [φ]; norm_num
    have := h0 ▸ (mono_Icc_of_hd hφ_d hφ1_nn) ⟨le_rfl, by norm_num⟩ hs hs.1
    dsimp only [φ] at this; linarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    simpa using hbranch 1 (Or.inl rfl) t ⟨h, by rwa [abs_of_nonneg h] at ht⟩
  · rw [abs_of_nonpos h]
    simpa using hbranch (-1) (Or.inr rfl) (-t) ⟨by linarith, by rwa [abs_of_nonpos h] at ht⟩

/-- **Dimension-free `d`-D Gaussian Poincaré inequality** (sharp constant `v`, ALL `d : ℕ`).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Gaussian Poincaré inequality (consequence of Theorem 1)" (relation := adapted)]
theorem gaussian_poincare_pi (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {g : (Fin d → ℝ) → ℝ} (hg_m : Measurable g)
    {g' g'' : Fin d → (Fin d → ℝ) → ℝ}
    (hg_d : ∀ i x, HasDerivAt (fun y ↦ g (Function.update x i y)) (g' i x) (x i))
    (hg'_d : ∀ i x, HasDerivAt (fun y ↦ g' i (Function.update x i y)) (g'' i x) (x i))
    (hg'_m : ∀ i, Measurable (g' i)) (hg''_m : ∀ i, Measurable (g'' i))
    {C C₁ C₂ : ℝ} (hg_bd : ∀ x, |g x| ≤ C)
    (hg'_bd : ∀ i x, |g' i x| ≤ C₁) (hg''_bd : ∀ i x, |g'' i x| ≤ C₂) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    variance g γ ≤ (v : ℝ) * ∑ i : Fin d, ∫ x, (g' i x) ^ 2 ∂γ := by
  intro γ
  let g₀ : (Fin d → ℝ) → ℝ := fun x ↦ g x - ∫ y, g y ∂γ
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hg_bd 0)
  let B : ℝ := C + |∫ y, g y ∂γ| + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB : ∀ x, |g₀ x| ≤ B := fun x ↦ by
    dsimp only [B]; linarith [(abs_sub (g x) (∫ y, g y ∂γ)).trans (add_le_add (hg_bd x) le_rfl)]
  have hg₀_int := bdd_int γ (hg_m.sub measurable_const) hB
  have hg₀_mean : ∫ x, g₀ x ∂γ = 0 := by
    dsimp only [g₀]; rw [integral_sub (bdd_int γ hg_m hg_bd) (integrable_const _), integral_const]
    simp
  set V : ℝ := ∫ x, (g₀ x) ^ 2 ∂γ
  set D : ℝ := (v : ℝ) * ∑ i : Fin d, ∫ x, (g' i x) ^ 2 ∂γ
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * B) →
      V - ε * B ^ 3 - ε ^ 2 * V ^ 2 / 2 ≤ D := fun ε hε hεB ↦ by
    have hεB_le : ∀ x, |ε * g₀ x| ≤ 1 / 2 := fun x ↦ by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |g₀ x| ≤ (1 / (2 * B)) * B := mul_le_mul hεB (hB x) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    let f : (Fin d → ℝ) → ℝ := fun x ↦ 1 + ε * g₀ x
    have hf_m : Measurable f :=
      measurable_const.add (measurable_const.mul (hg_m.sub measurable_const))
    have hf_bd : ∀ x, 1 / 2 ≤ f x ∧ f x ≤ 3 / 2 := fun x ↦ by
      have := abs_le.mp (hεB_le x); dsimp only [f]; exact ⟨by linarith, by linarith⟩
    have hlsi := gaussian_gross_lsi_pi d hv (f := f) (f' := fun i x ↦ ε * g' i x)
      (f'' := fun i x ↦ ε * g'' i x) hf_m
      (fun i x ↦ ((((hg_d i x).sub_const _).const_mul ε).const_add 1).congr_deriv (by ring))
      (fun i x ↦ ((hg'_d i x).const_mul ε).congr_deriv (by ring))
      (fun i ↦ measurable_const.mul (hg'_m i)) (fun i ↦ measurable_const.mul (hg''_m i))
      (by norm_num : (0 : ℝ) < 1 / 2) hf_bd
      (C₁ := ε * max C₁ 0) (fun i x ↦ by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left ((hg'_bd i x).trans (le_max_left _ _)) hε.le)
      (C₂ := ε * max C₂ 0) (fun i x ↦ by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left ((hg''_bd i x).trans (le_max_left _ _)) hε.le)
    have hrhs : 2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (ε * g' i x) ^ 2 ∂γ = 2 * ε ^ 2 * D := by
      simp_rw [mul_pow, integral_const_mul, ← Finset.mul_sum]; dsimp only [D]; ring
    have hg₀2_i := bdd_int γ ((hg_m.sub measurable_const).pow_const 2) (C := B ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    have hbd2 : ∀ x, (1 / 2 : ℝ) ^ 2 ≤ (f x) ^ 2 ∧ (f x) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := fun x ↦
      ⟨pow_le_pow_left₀ (by norm_num) (hf_bd x).1 2,
       pow_le_pow_left₀ (by linarith [(hf_bd x).1]) (hf_bd x).2 2⟩
    have hf2_i := bdd_int γ (hf_m.pow_const 2) (C := (3 / 2 : ℝ) ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (hbd2 x).2
    have hfl_i := bdd_mul_log_int γ (hf_m.pow_const 2).aemeasurable
      (by norm_num : (0 : ℝ) < (1 / 2) ^ 2)
      hbd2
    have hf2_avg : ∫ x, (f x) ^ 2 ∂γ = 1 + ε ^ 2 * V := by
      rw [show (fun x ↦ (f x) ^ 2) = fun x ↦ (1 + (2 * ε) * g₀ x) + ε ^ 2 * (g₀ x) ^ 2 from
            funext fun x ↦ by dsimp only [f]; ring,
        integral_add (f := fun x ↦ 1 + (2 * ε) * g₀ x) (g := fun x ↦ ε ^ 2 * (g₀ x) ^ 2)
          ((integrable_const 1).add (hg₀_int.const_mul _)) (hg₀2_i.const_mul _),
        integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ (2 * ε) * g₀ x)
          (integrable_const 1) (hg₀_int.const_mul _),
        integral_const, integral_const_mul, integral_const_mul, hg₀_mean]
      simp [V]
    have hlb_int := integral_mono
      ((hg₀2_i.const_mul (2 * ε ^ 2)).sub (integrable_const (2 * ε ^ 3 * B ^ 3)))
      ((hfl_i.sub hf2_i).add (integrable_const 1)) fun x ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        have hsc := poincare_scalar_lb (hεB_le x)
        have hcub : |ε * g₀ x| ^ 3 ≤ ε ^ 3 * B ^ 3 := by
          rw [abs_mul, abs_of_pos hε, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB x) 3) (by positivity)
        dsimp only [f]; linarith
    dsimp only [Pi.add_apply, Pi.sub_apply] at hlb_int
    rw [integral_sub (f := fun x ↦ 2 * ε ^ 2 * (g₀ x) ^ 2)
        (g := fun _ ↦ 2 * ε ^ 3 * B ^ 3) (hg₀2_i.const_mul _) (integrable_const _),
      integral_const_mul, integral_const,
      integral_add (f := fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2) - (f x) ^ 2)
        (g := fun _ ↦ (1 : ℝ)) (hfl_i.sub hf2_i) (integrable_const 1),
      integral_sub (f := fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) (g := fun x ↦ (f x) ^ 2)
        hfl_i hf2_i,
      integral_const, hf2_avg] at hlb_int
    simp only [probReal_univ, smul_eq_mul, one_mul] at hlb_int
    have hlog_ub : (1 + ε ^ 2 * V) * Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V + ε ^ 4 * V ^ 2 := by
      have := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε ^ 2 * V))
        (by positivity : 0 ≤ 1 + ε ^ 2 * V)
      linarith
    have hmu_lb : 2 * ε ^ 2 * V - 2 * ε ^ 3 * B ^ 3 - ε ^ 4 * V ^ 2 ≤
        muEnt γ (fun x ↦ (f x) ^ 2) := by unfold muEnt; rw [hf2_avg]; linarith
    dsimp only [γ] at hlsi; rw [hrhs] at hlsi
    exact le_of_mul_le_mul_left (by linarith : 2 * ε ^ 2 * (V - ε * B ^ 3 - ε ^ 2 * V ^ 2 / 2) ≤
      2 * ε ^ 2 * D) (by positivity)
  rw [variance_eq_integral hg_m.aemeasurable]
  by_contra hlt; push Not at hlt
  set δ : ℝ := V - D
  have hδ : 0 < δ := by linarith
  let ε : ℝ := min (1 / (2 * B)) (min (δ / (4 * B ^ 3)) (δ / (2 * (V ^ 2 + 1))))
  have hε_pos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / (2 * B) := min_le_left _ _
  have hε2 : ε ≤ δ / (4 * B ^ 3) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ δ / (2 * (V ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have ht1 : ε * B ^ 3 ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right hε2 (by positivity)).trans_eq (by field_simp [hB_pos.ne'])
  have hε_le1 : ε ≤ 1 := hε1.trans ((div_le_one (by positivity)).mpr
    (by dsimp only [B]; linarith [abs_nonneg (∫ y, g y ∂γ)]))
  have ht2 : ε ^ 2 * V ^ 2 / 2 ≤ δ / 4 := by
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith
    calc ε ^ 2 * V ^ 2 / 2 ≤ ε * (V ^ 2 + 1) / 2 := by nlinarith
      _ ≤ (δ / (2 * (V ^ 2 + 1))) * (V ^ 2 + 1) / 2 := by gcongr
      _ = δ / 4 := by field_simp; ring
  linarith [hstep ε hε_pos hε1]

/-! ### 5. Full `H¹(γ_d)` and Lipschitz Gross (1975) Gaussian Log-Sobolev Inequality -/

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_one_nn {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod_nn s h0 h1).trans_eq (by simp)

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hl : HasDerivWithinAt f f' (Set.Iic x) x) (hr : HasDerivWithinAt f f' (Set.Ici x) x) :
    HasDerivAt f f' x := by
  have hu := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma gaussianRealPi_eq_withDensity : ∀ (d : ℕ) {v : ℝ≥0} (_hv : 0 < v),
    Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) =
      volume.withDensity (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 v (x i))
  | 0, v, _ => by
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 v) := inferInstance
    ext s hs
    have h0 : (fun x : Fin 0 → ℝ ↦ ∏ i : Fin 0, gaussianPDF 0 v (x i)) = 1 :=
      funext fun _ ↦ rfl
    rw [h0, withDensity_one]
    by_cases h : (fun i : Fin 0 ↦ i.elim0) ∈ s
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        convert h
      subst huniv
      have hv0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ, Fintype.prod_empty]
      rw [measure_univ, hv0]
    · have hempty : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        h (by convert hx)
      subst hempty; rw [measure_empty, measure_empty]
  | k + 1, v, hv => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp_g := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal 0 v) 0).symm e
    have hmp_v := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm e
    have h1 : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) :=
      gaussianReal_of_var_ne_zero 0 hv.ne'
    have ih := gaussianRealPi_eq_withDensity k hv
    have hprod : (gaussianReal 0 v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v) =
        (volume.prod volume).withDensity
          (fun p : ℝ × (Fin k → ℝ) ↦ gaussianPDF 0 v p.1 *
            ∏ i : Fin k, gaussianPDF 0 v (p.2 i)) := by
      have hsub : Measure.pi (fun _ : Fin k ↦ gaussianReal 0 v) =
          volume.withDensity (fun y : Fin k → ℝ ↦ ∏ i : Fin k, gaussianPDF 0 v (y i)) := ih
      have h1' : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) := h1
      calc (gaussianReal 0 v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v)
          = (volume.withDensity (gaussianPDF 0 v)).prod
              (volume.withDensity (fun y : Fin k → ℝ ↦ ∏ i : Fin k, gaussianPDF 0 v (y i))) := by
              congr 1
        _ = (volume.prod volume).withDensity (fun p : ℝ × (Fin k → ℝ) ↦
              gaussianPDF 0 v p.1 * ∏ i : Fin k, gaussianPDF 0 v (p.2 i)) :=
            MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 v)
              (Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 v).comp
                (measurable_pi_apply i))
    have hmap : Measure.pi (fun _ : Fin (k + 1) ↦ gaussianReal 0 v) =
        Measure.map e.symm ((volume.prod volume).withDensity
          (fun p : ℝ × (Fin k → ℝ) ↦ gaussianPDF 0 v p.1 *
            ∏ i : Fin k, gaussianPDF 0 v (p.2 i))) := by
      rw [← hmp_g.map_eq, hprod]
    rw [hmap]
    ext s hs
    rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
      withDensity_apply _ hs]
    have hchg := hmp_v.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun x : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), gaussianPDF 0 v (x i)) s
    rw [← hchg]
    refine setLIntegral_congr_fun (e.symm.measurable hs) fun p _ ↦ ?_
    rw [Fin.prod_univ_succ]
    have h0 : e.symm p 0 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
    have hsc : ∀ j : Fin k, e.symm p j.succ = p.2 j := fun j ↦
      congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
    simp only [h0, hsc]

/-- Quintic Hermite switch function: `1` on `(-∞, 0]`, `0` on `[1, ∞)`, and
`1 - 10 t³ + 15 t⁴ - 6 t⁵` on `[0, 1]`. It is `C²(ℝ)` with `0 ≤ herm5 ≤ 1`,
`|herm5'| ≤ 2`, and `|herm5''| ≤ 10`. -/
private def herm5 (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if 1 ≤ t then 0 else 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5

private def herm5' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4

private def herm5'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else -60 * t + 180 * t ^ 2 - 120 * t ^ 3

private lemma herm5_mem_Icc (t : ℝ) : 0 ≤ herm5 t ∧ herm5 t ≤ 1 := by
  unfold herm5
  split_ifs with h0 h1
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h0 h1
    constructor
    · have : 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 =
          (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
      rw [this]; positivity
    · have : 1 - (1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5) =
          t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by ring
      have hq : 0 ≤ 10 - 15 * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (t - 5 / 4)]
      linarith [mul_nonneg (pow_nonneg h0.le 3) hq]

private lemma abs_herm5'_le (t : ℝ) : |herm5' t| ≤ 2 := by
  unfold herm5'
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hfac : -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 = -30 * (t * (1 - t)) ^ 2 := by ring
    have hprod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
      ⟨mul_nonneg h0.le (by linarith), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
    have hsq : (t * (1 - t)) ^ 2 ≤ 1 / 16 := by nlinarith [hprod.1, hprod.2]
    rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30),
      abs_of_nonneg (sq_nonneg _)]
    linarith

private lemma abs_herm5''_le (t : ℝ) : |herm5'' t| ≤ 15 := by
  unfold herm5''
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have h1' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hfac : -60 * t + 180 * t ^ 2 - 120 * t ^ 3 = 60 * t * (1 - t) * (2 * t - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 60 * t * (1 - t))]
    have h2 : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (2 * t - 1)]

private lemma hasDerivAt_herm5 (t : ℝ) : HasDerivAt herm5 (herm5' t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5)
      (-30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4) t := by
    have := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 3 t).const_mul 10)).add
      ((hasDerivAt_pow 4 t).const_mul 15)).sub ((hasDerivAt_pow 5 t).const_mul 6)
    exact this.congr_deriv (by ring)
  by_cases h0 : t < 0
  · have hev : herm5 =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with u hu
      unfold herm5; rw [ite_eq_left hu.le]
    have hd : herm5' t = 0 := by unfold herm5'; rw [ite_eq_left h0.le]
    rw [hd]; exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h1 : 1 < t
    · have hev : herm5 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with u (hu : 1 < u)
        unfold herm5; rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hu.le]
      have hd : herm5' t = 0 := by
        unfold herm5'; rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left h1.le]
      rw [hd]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · push Not at h0 h1
      by_cases ht0 : t = 0
      · subst ht0
        have hd0 : herm5' 0 = 0 := by unfold herm5'; simp
        rw [hd0]; refine hasDerivAt_of_Iic_Ici ?_ ?_
        · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (1 : ℝ)).congr ?_ (by
            unfold herm5; simp)
          intro u hu; unfold herm5
          have hu0 : u ≤ (0 : ℝ) := hu
          rw [ite_eq_left hu0]
        · have h0r : HasDerivWithinAt herm5 0 (Set.Icc 0 1) 0 :=
            (hp.hasDerivWithinAt (s := Set.Icc 0 1) |>.congr_deriv (by norm_num)).congr
              (fun u hu ↦ by
                by_cases hu0 : u = 0
                · subst hu0; unfold herm5; norm_num
                · by_cases hu1 : u = 1
                  · subst hu1; unfold herm5; norm_num
                  · unfold herm5; rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hu0))),
                      ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.2 hu1))])
              (by unfold herm5; norm_num)
          exact h0r.mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Set.Iio 1, Iio_mem_nhds one_pos, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩)
      · by_cases ht1 : t = 1
        · subst ht1
          have hd1 : herm5' 1 = 0 := by unfold herm5'; norm_num
          rw [hd1]; refine hasDerivAt_of_Iic_Ici ?_ ?_
          · have h1r : HasDerivWithinAt herm5 0 (Set.Icc 0 1) 1 :=
              (hp.hasDerivWithinAt (s := Set.Icc 0 1) |>.congr_deriv (by norm_num)).congr
                (fun u hu ↦ by
                  by_cases hu0 : u = 0
                  · subst hu0; unfold herm5; norm_num
                  · by_cases hu1 : u = 1
                    · subst hu1; unfold herm5; norm_num
                    · unfold herm5
                      rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hu0))),
                        ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.2 hu1))])
                (by unfold herm5; norm_num)
            exact h1r.mono_of_mem_nhdsWithin (by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Set.Ioi 0, Ioi_mem_nhds one_pos, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩)
          · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr ?_ (by
              unfold herm5; norm_num)
            intro u hu; unfold herm5
            have h1u : (1 : ℝ) ≤ u := hu
            rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left h1u]
        · have ht0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
          have ht1' : t < 1 := lt_of_le_of_ne h1 ht1
          have hev : herm5 =ᶠ[𝓝 t] fun u ↦ 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 := by
            filter_upwards [Ioo_mem_nhds ht0' ht1'] with u hu
            unfold herm5; rw [ite_eq_right (by linarith [hu.1]), ite_eq_right (by linarith [hu.2])]
          have hd : herm5' t = -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 := by
            unfold herm5'; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
          rw [hd]; exact hp.congr_of_eventuallyEq hev

private lemma hasDerivAt_herm5' (t : ℝ) : HasDerivAt herm5' (herm5'' t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ -30 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4)
      (-60 * t + 180 * t ^ 2 - 120 * t ^ 3) t := by
    have := (((hasDerivAt_pow 2 t).const_mul (-30)).add
      ((hasDerivAt_pow 3 t).const_mul 60)).sub ((hasDerivAt_pow 4 t).const_mul 30)
    exact this.congr_deriv (by ring)
  by_cases h0 : t < 0
  · have hev : herm5' =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with u hu; unfold herm5'; rw [ite_eq_left hu.le]
    have hd : herm5'' t = 0 := by unfold herm5''; rw [ite_eq_left h0.le]
    rw [hd]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h1 : 1 < t
    · have hev : herm5' =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with u (hu : 1 < u)
        unfold herm5'; rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hu.le]
      have hd : herm5'' t = 0 := by
        unfold herm5''; rw [ite_eq_right (by linarith), ite_eq_left h1.le]
      rw [hd]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · push Not at h0 h1
      by_cases ht0 : t = 0
      · subst ht0
        have hd0 : herm5'' 0 = 0 := by unfold herm5''; simp
        rw [hd0]; refine hasDerivAt_of_Iic_Ici ?_ ?_
        · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr ?_ (by
            unfold herm5'; simp)
          intro u hu; unfold herm5'
          have hu0 : u ≤ (0 : ℝ) := hu
          rw [ite_eq_left hu0]
        · have h0r : HasDerivWithinAt herm5' 0 (Set.Icc 0 1) 0 :=
            (hp.hasDerivWithinAt (s := Set.Icc 0 1) |>.congr_deriv (by norm_num)).congr
              (fun u hu ↦ by
                by_cases hu0 : u = 0
                · subst hu0; unfold herm5'; norm_num
                · by_cases hu1 : u = 1
                  · subst hu1; unfold herm5'; norm_num
                  · unfold herm5'
                    rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hu0))),
                      ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.2 hu1))])
              (by unfold herm5'; norm_num)
          exact h0r.mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Set.Iio 1, Iio_mem_nhds one_pos, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩)
      · by_cases ht1 : t = 1
        · subst ht1
          have hd1 : herm5'' 1 = 0 := by unfold herm5''; norm_num
          rw [hd1]; refine hasDerivAt_of_Iic_Ici ?_ ?_
          · have h1r : HasDerivWithinAt herm5' 0 (Set.Icc 0 1) 1 :=
              (hp.hasDerivWithinAt (s := Set.Icc 0 1) |>.congr_deriv (by norm_num)).congr
                (fun u hu ↦ by
                  by_cases hu0 : u = 0
                  · subst hu0; unfold herm5'; norm_num
                  · by_cases hu1 : u = 1
                    · subst hu1; unfold herm5'; norm_num
                    · unfold herm5'
                      rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hu0))),
                        ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.2 hu1))])
                (by unfold herm5'; norm_num)
            exact h1r.mono_of_mem_nhdsWithin (by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Set.Ioi 0, Ioi_mem_nhds one_pos, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩)
          · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr ?_ (by
              unfold herm5'; norm_num)
            intro u hu; unfold herm5'
            have h1u : (1 : ℝ) ≤ u := hu
            rw [ite_eq_right (by linarith), ite_eq_left h1u]
        · have ht0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
          have ht1' : t < 1 := lt_of_le_of_ne h1 ht1
          have hev : herm5' =ᶠ[𝓝 t] fun u ↦ -30 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4 := by
            filter_upwards [Ioo_mem_nhds ht0' ht1'] with u hu
            unfold herm5'; rw [ite_eq_right (by linarith [hu.1]), ite_eq_right (by linarith [hu.2])]
          have hd : herm5'' t = -60 * t + 180 * t ^ 2 - 120 * t ^ 3 := by
            unfold herm5''; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
          rw [hd]; exact hp.congr_of_eventuallyEq hev

private lemma continuous_herm5 : Continuous herm5 :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_herm5 t).continuousAt

private lemma continuous_herm5' : Continuous herm5' :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_herm5' t).continuousAt

private lemma measurable_herm5'' : Measurable herm5'' := by
  unfold herm5''
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Ici measurable_const (by fun_prop)

/-- Smooth `C²_c(ℝ)` cutoff: `1` on `[-R, R]`, `0` outside `(-2R, 2R)`, `0 ≤ χ_R ≤ 1`,
`|χ_R'| ≤ 2 / R`, `|χ_R''| ≤ 10 / R²`. -/
private def cutoffR (R x : ℝ) : ℝ := herm5 ((|x| - R) / R)

private lemma continuous_cutoffR (R : ℝ) : Continuous (cutoffR R) :=
  continuous_herm5.comp ((continuous_abs.sub continuous_const).div_const R)

private def cutoffR' (R x : ℝ) : ℝ :=
  if 0 ≤ x then herm5' ((x - R) / R) / R else -herm5' ((-x - R) / R) / R

private def cutoffR'' (R x : ℝ) : ℝ := herm5'' ((|x| - R) / R) / R ^ 2

private lemma cutoffR_mem_Icc (R x : ℝ) : 0 ≤ cutoffR R x ∧ cutoffR R x ≤ 1 :=
  herm5_mem_Icc _

private lemma cutoffR_eq_one {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) : cutoffR R x = 1 := by
  unfold cutoffR herm5; rw [ite_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]

private lemma cutoffR_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) : cutoffR R x = 0 := by
  unfold cutoffR herm5
  have h1 : 1 ≤ (|x| - R) / R := (le_div_iff₀ hR).mpr (by linarith)
  rw [ite_eq_right (by linarith), ite_eq_left h1]

private lemma abs_cutoffR'_le {R x : ℝ} (hR : 0 < R) : |cutoffR' R x| ≤ 2 / R := by
  unfold cutoffR'
  split_ifs
  · rw [abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_herm5'_le _) hR.le
  · rw [abs_div, abs_neg, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_herm5'_le _) hR.le

private lemma abs_cutoffR''_le {R x : ℝ} (hR : 0 < R) : |cutoffR'' R x| ≤ 15 / R ^ 2 := by
  unfold cutoffR''; rw [abs_div, abs_of_pos (sq_pos_of_pos hR)]
  exact div_le_div_of_nonneg_right (abs_herm5''_le _) (sq_nonneg R)

private lemma hasDerivAt_cutoffR {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (cutoffR R) (cutoffR' R x) x := by
  by_cases hxp : 0 < x
  · have hev : cutoffR R =ᶠ[𝓝 x] fun u ↦ herm5 ((u - R) / R) := by
      filter_upwards [Ioi_mem_nhds hxp] with u (hu : 0 < u)
      unfold cutoffR; rw [abs_of_pos hu]
    have hd : cutoffR' R x = herm5' ((x - R) / R) / R := by unfold cutoffR'; rw [ite_eq_left hxp.le]
    rw [hd]
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - R) / R) (1 / R) x :=
      ((hasDerivAt_id x).sub_const R).div_const R
    exact (((hasDerivAt_herm5 _).comp x hlin).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · by_cases hxn : x < 0
    · have hev : cutoffR R =ᶠ[𝓝 x] fun u ↦ herm5 ((-u - R) / R) := by
        filter_upwards [Iio_mem_nhds hxn] with u (hu : u < 0)
        unfold cutoffR; rw [abs_of_neg hu]
      have hd : cutoffR' R x = -herm5' ((-x - R) / R) / R := by
        unfold cutoffR'; rw [ite_eq_right (not_le.mpr hxn)]
      rw [hd]
      have hlin : HasDerivAt (fun u : ℝ ↦ (-u - R) / R) (-1 / R) x :=
        (((hasDerivAt_id x).neg).sub_const R).div_const R
      exact (((hasDerivAt_herm5 _).comp x hlin).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hxp) (not_lt.mp hxn)
      subst hx0
      have hev : cutoffR R =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with u hu
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
        exact cutoffR_eq_one hR hu.le
      have hd : cutoffR' R 0 = 0 := by
        unfold cutoffR' herm5'; simp [div_nonpos_of_nonpos_of_nonneg (by linarith : -R ≤ 0) hR.le]
      rw [hd]; exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_cutoffR' {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (cutoffR' R) (cutoffR'' R x) x := by
  by_cases hxp : 0 < x
  · have hev : cutoffR' R =ᶠ[𝓝 x] fun u ↦ herm5' ((u - R) / R) / R := by
      filter_upwards [Ioi_mem_nhds hxp] with u (hu : 0 < u)
      unfold cutoffR'; rw [ite_eq_left hu.le]
    have hd : cutoffR'' R x = herm5'' ((x - R) / R) / R ^ 2 := by
      unfold cutoffR''; rw [abs_of_pos hxp]
    rw [hd]
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - R) / R) (1 / R) x :=
      ((hasDerivAt_id x).sub_const R).div_const R
    exact ((((hasDerivAt_herm5' _).comp x hlin).div_const R).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  · by_cases hxn : x < 0
    · have hev : cutoffR' R =ᶠ[𝓝 x] fun u ↦ -herm5' ((-u - R) / R) / R := by
        filter_upwards [Iio_mem_nhds hxn] with u (hu : u < 0)
        unfold cutoffR'; rw [ite_eq_right (not_le.mpr hu)]
      have hd : cutoffR'' R x = herm5'' ((-x - R) / R) / R ^ 2 := by
        unfold cutoffR''; rw [abs_of_neg hxn]
      rw [hd]
      have hlin : HasDerivAt (fun u : ℝ ↦ (-u - R) / R) (-1 / R) x :=
        (((hasDerivAt_id x).neg).sub_const R).div_const R
      exact ((((hasDerivAt_herm5' _).comp x hlin).neg.div_const R).congr_deriv
        (by ring)).congr_of_eventuallyEq hev
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hxp) (not_lt.mp hxn)
      subst hx0
      have hev : cutoffR' R =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with u hu
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
        unfold cutoffR' herm5'
        by_cases h0 : 0 ≤ u
        · have hle : (u - R) / R ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_lt.mp hu).2]) hR.le
          rw [ite_eq_left h0, ite_eq_left hle, zero_div]
        · have hle : (-u - R) / R ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_lt.mp hu).1]) hR.le
          rw [ite_eq_right h0, ite_eq_left hle, neg_zero, zero_div]
      have hd : cutoffR'' R 0 = 0 := by
        unfold cutoffR'' herm5''; simp [div_nonpos_of_nonpos_of_nonneg (by linarith : -R ≤ 0) hR.le]
      rw [hd]; exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev

/-- Smooth odd `C²(ℝ)` truncation `ψ_M(u) = ∫_0^u herm5 (|s| - M) ds`:
equals `u` on `[-M, M]`, `|ψ_M(u)| ≤ min |u| (M + 1)`, `0 ≤ ψ_M' ≤ 1`, `|ψ_M''| ≤ 2`. -/
private def truncC2' (M u : ℝ) : ℝ := herm5 (|u| - M)

private def truncC2'' (M u : ℝ) : ℝ :=
  if 0 ≤ u then herm5' (u - M) else -herm5' (-u - M)

private def truncC2 (M u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, truncC2' M s

private lemma truncC2'_mem_Icc (M u : ℝ) : 0 ≤ truncC2' M u ∧ truncC2' M u ≤ 1 :=
  herm5_mem_Icc _

private lemma abs_truncC2''_le (M u : ℝ) : |truncC2'' M u| ≤ 2 := by
  unfold truncC2''; split_ifs
  · exact abs_herm5'_le _
  · rw [abs_neg]; exact abs_herm5'_le _

private lemma continuous_truncC2' (M : ℝ) : Continuous (truncC2' M) :=
  continuous_herm5.comp (continuous_abs.sub continuous_const)

private lemma hasDerivAt_truncC2 (M u : ℝ) :
    HasDerivAt (truncC2 M) (truncC2' M u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_truncC2' M).intervalIntegrable 0 u)
    ((continuous_truncC2' M).stronglyMeasurableAtFilter volume (𝓝 u))
    (continuous_truncC2' M).continuousAt

private lemma hasDerivAt_truncC2' {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    HasDerivAt (truncC2' M) (truncC2'' M u) u := by
  by_cases hup : 0 < u
  · have hev : truncC2' M =ᶠ[𝓝 u] fun s ↦ herm5 (s - M) := by
      filter_upwards [Ioi_mem_nhds hup] with s (hs : 0 < s)
      unfold truncC2'; rw [abs_of_pos hs]
    have hd : truncC2'' M u = herm5' (u - M) := by unfold truncC2''; rw [ite_eq_left hup.le]
    rw [hd]
    exact (((hasDerivAt_herm5 _).comp u ((hasDerivAt_id u).sub_const M)).congr_deriv
      (by dsimp only [id_eq]; ring)).congr_of_eventuallyEq hev
  · by_cases hun : u < 0
    · have hev : truncC2' M =ᶠ[𝓝 u] fun s ↦ herm5 (-s - M) := by
        filter_upwards [Iio_mem_nhds hun] with s (hs : s < 0)
        unfold truncC2'; rw [abs_of_neg hs]
      have hd : truncC2'' M u = -herm5' (-u - M) := by
        unfold truncC2''; rw [ite_eq_right (not_le.mpr hun)]
      rw [hd]
      have hlin : HasDerivAt (fun s : ℝ ↦ -s - M) (-1) u :=
        (((hasDerivAt_id u).neg).sub_const M).congr_deriv (by ring)
      have hcomp : HasDerivAt (herm5 ∘ fun s : ℝ ↦ -s - M) (-herm5' (-u - M)) u :=
        ((hasDerivAt_herm5 (-u - M)).comp u hlin).congr_deriv (by ring)
      exact hcomp.congr_of_eventuallyEq hev
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hup) (not_lt.mp hun)
      subst hu0
      by_cases hMp : 0 < M
      · have hev : truncC2' M =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hMp] with s hs
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          unfold truncC2' herm5; rw [ite_eq_left (by linarith)]
        have hd : truncC2'' M 0 = 0 := by unfold truncC2'' herm5'; simp [hM]
        rw [hd]; exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
      · have hM0 : M = 0 := le_antisymm (not_lt.mp hMp) hM
        subst hM0
        have hd0 : truncC2'' 0 0 = 0 := by unfold truncC2'' herm5'; simp
        rw [hd0]; refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hl : HasDerivAt (fun s : ℝ ↦ herm5 (-s)) 0 0 := by
            have := (hasDerivAt_herm5 (-0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
            exact this.congr_deriv (show herm5' (-0) * -1 = 0 by
              rw [neg_zero]; unfold herm5'; norm_num)
          exact hl.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ by
            unfold truncC2'; rw [abs_of_nonpos hs, sub_zero])
            (by unfold truncC2'; simp)
        · have hr : HasDerivAt herm5 0 0 :=
            (hasDerivAt_herm5 0).congr_deriv (by unfold herm5'; norm_num)
          exact hr.hasDerivWithinAt.congr (fun s (hs : 0 ≤ s) ↦ by
            unfold truncC2'; rw [abs_of_nonneg hs, sub_zero])
            (by unfold truncC2'; simp)

private lemma truncC2_eq_self {M u : ℝ} (hu : |u| ≤ M) : truncC2 M u = u := by
  unfold truncC2
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) u, truncC2' M s = 1 := fun s hs ↦ by
    have hs_le : |s| ≤ M := by
      rcases le_or_gt 0 u with h | h
      · rw [Set.uIcc_of_le h] at hs
        rw [abs_of_nonneg hs.1]; exact hs.2.trans (by rwa [abs_of_nonneg h] at hu)
      · rw [Set.uIcc_of_ge h.le] at hs
        rw [abs_of_nonpos hs.2]; linarith [hs.1, abs_of_neg h]
    unfold truncC2' herm5; rw [ite_eq_left (by linarith)]
  rw [intervalIntegral.integral_congr h1]; simp

private lemma abs_truncC2_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    |truncC2 M u| ≤ min |u| (M + 1) := by
  refine le_min ?_ ?_
  · unfold truncC2
    rcases le_or_gt 0 u with hu | hu
    · have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, truncC2' M s :=
        intervalIntegral.integral_nonneg hu fun s _ ↦ (truncC2'_mem_Icc M s).1
      rw [abs_of_nonneg hnn, abs_of_nonneg hu]
      calc ∫ s in (0 : ℝ)..u, truncC2' M s
          ≤ ∫ _s in (0 : ℝ)..u, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hu ((continuous_truncC2' M).intervalIntegrable 0 u)
              intervalIntegrable_const fun s _ ↦ (truncC2'_mem_Icc M s).2
        _ = u := by simp
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_neg hu]
      have hnn : 0 ≤ ∫ s in u..(0 : ℝ), truncC2' M s :=
        intervalIntegral.integral_nonneg hu.le fun s _ ↦ (truncC2'_mem_Icc M s).1
      rw [abs_of_nonneg hnn]
      calc ∫ s in u..(0 : ℝ), truncC2' M s
          ≤ ∫ _s in u..(0 : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on hu.le
              ((continuous_truncC2' M).intervalIntegrable u 0)
              intervalIntegrable_const fun s _ ↦ (truncC2'_mem_Icc M s).2
        _ = -u := by simp
  · have hpos_bd : ∀ y : ℝ, 0 ≤ y → |truncC2 M y| ≤ M + 1 := fun y hy ↦ by
      unfold truncC2
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..y, truncC2' M s :=
        intervalIntegral.integral_nonneg hy fun s _ ↦ (truncC2'_mem_Icc M s).1
      rw [abs_of_nonneg hnn]
      by_cases hyM : y ≤ M + 1
      · calc ∫ s in (0 : ℝ)..y, truncC2' M s
            ≤ ∫ _s in (0 : ℝ)..y, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hy
                ((continuous_truncC2' M).intervalIntegrable 0 y)
                (intervalIntegrable_const) fun s _ ↦ (truncC2'_mem_Icc M s).2
          _ = y := by simp
          _ ≤ M + 1 := hyM
      · push Not at hyM
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((continuous_truncC2' M).intervalIntegrable 0 (M + 1))
          ((continuous_truncC2' M).intervalIntegrable (M + 1) y)]
        have hzero : ∫ s in (M + 1)..y, truncC2' M s = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
            (by simp)
          rw [Set.uIcc_of_le hyM.le] at hs
          unfold truncC2' herm5
          rw [abs_of_nonneg (by linarith [hs.1]), ite_eq_right (by linarith [hs.1]),
            ite_eq_left (by linarith [hs.1])]
        rw [hzero, add_zero]
        calc ∫ s in (0 : ℝ)..(M + 1), truncC2' M s
            ≤ ∫ _s in (0 : ℝ)..(M + 1), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((continuous_truncC2' M).intervalIntegrable 0 (M + 1))
                intervalIntegrable_const fun s _ ↦ (truncC2'_mem_Icc M s).2
          _ = M + 1 := by simp
    rcases le_or_gt 0 u with hu | hu
    · exact hpos_bd u hu
    · have hodd : truncC2 M u = -truncC2 M (-u) := by
        unfold truncC2
        have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -u) (truncC2' M)
        have hev : ∀ s : ℝ, truncC2' M (-s) = truncC2' M s := fun s ↦ by
          unfold truncC2'; rw [abs_neg]
        simp_rw [hev, neg_zero, neg_neg] at h
        rw [intervalIntegral.integral_symm]; linarith
      rw [hodd, abs_neg]; exact hpos_bd (-u) (by linarith)

/-- Local integrability w.r.t. Lebesgue measure from `MemLp f 2 (gaussianRealPi d v)`. -/
private lemma locallyIntegrable_of_memLp_gaussianRealPi (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)) :
    LocallyIntegrable f volume := by
  let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  have hf_int : Integrable f γ := hf.integrable one_le_two
  have hv_pos : (0 : ℝ) < v := hv
  have hγ_eq : γ = volume.withDensity
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 v (x i)) := by
    change Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) = _
    exact gaussianRealPi_eq_withDensity d hv
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  have hR_nn : 0 ≤ max R 0 := le_max_right _ _
  let c0 : ℝ := ((Real.sqrt (2 * Real.pi * v))⁻¹ *
    Real.exp (-(max R 0) ^ 2 / (2 * v))) ^ d
  have hc0_pos : 0 < c0 := by positivity
  have hlb : ∀ x ∈ K, ENNReal.ofReal c0 ≤ ∏ i : Fin d, gaussianPDF 0 v (x i) := fun x hx ↦ by
    have hxR : ∀ i : Fin d, |x i| ≤ max R 0 := fun i ↦ by
      have h := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at h
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := norm_le_pi_norm x i
        _ ≤ R := h
        _ ≤ max R 0 := le_max_left _ _
    have hprod : c0 ≤ ∏ i : Fin d, gaussianPDFReal 0 v (x i) := by
      rw [show c0 = ∏ _i : Fin d, ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(max R 0) ^ 2 / (2 * v))) by simp [c0]]
      refine prod_le_prod_nn _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      rw [gaussianPDFReal_def]; simp only [sub_zero, neg_div]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : (x i) ^ 2 ≤ (max R 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxR i) 2
      have : (x i) ^ 2 / (2 * (v : ℝ)) ≤ (max R 0) ^ 2 / (2 * (v : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
    calc ENNReal.ofReal c0
        ≤ ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 v (x i)) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = ∏ i : Fin d, gaussianPDF 0 v (x i) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg 0 v _]; rfl
  have hfin : ∫⁻ x in K, ‖f x‖ₑ ∂volume < ∞ := by
    have h1 : ∫⁻ x in K, ENNReal.ofReal c0 * ‖f x‖ₑ ∂volume ≤
        ∫⁻ x, (∏ i : Fin d, gaussianPDF 0 v (x i)) * ‖f x‖ₑ ∂volume := by
      calc ∫⁻ x in K, ENNReal.ofReal c0 * ‖f x‖ₑ ∂volume
          ≤ ∫⁻ x in K, (∏ i : Fin d, gaussianPDF 0 v (x i)) * ‖f x‖ₑ ∂volume :=
            setLIntegral_mono' hK.measurableSet fun x hx ↦
              mul_le_mul_of_nonneg_right (hlb x hx) bot_le
        _ ≤ ∫⁻ x, (∏ i : Fin d, gaussianPDF 0 v (x i)) * ‖f x‖ₑ ∂volume :=
            setLIntegral_le_lintegral _ _
    have h2 : ∫⁻ x, (∏ i : Fin d, gaussianPDF 0 v (x i)) * ‖f x‖ₑ ∂volume < ∞ := by
      have hh := hf_int.2
      have hdens : Measurable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 v (x i)) :=
        Finset.measurable_prod _ fun i _ ↦
          (measurable_gaussianPDF 0 v).comp (measurable_pi_apply i)
      rw [hasFiniteIntegral_def, hγ_eq] at hh
      have hvol_m : AEMeasurable (fun x : Fin d → ℝ ↦ ‖f x‖ₑ) volume := by
        have h := hf_int.1
        rw [hγ_eq] at h
        have hac : volume ≪ γ := by
          rw [hγ_eq]; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
          rw [withDensity_apply _ hs] at h0
          have hne0 : ∀ x : Fin d → ℝ, ∏ i : Fin d, gaussianPDF 0 v (x i) ≠ 0 := fun x ↦
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.ofReal_pos.mpr (by
              rw [gaussianPDFReal_def]; positivity)).ne'
          have hz := (setLIntegral_eq_zero_iff hs hdens).mp h0
          exact measure_mono_null
            (fun x hx ↦ show ¬(x ∈ s → ∏ i, gaussianPDF 0 v (x i) = 0) from
              fun h' ↦ hne0 x (h' hx))
            (ae_iff.mp hz)
        exact (h.mono_ac (by rw [← hγ_eq]; exact hac)).enorm
      rw [lintegral_withDensity_eq_lintegral_mul₀ hdens.aemeasurable hvol_m] at hh
      exact hh
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have hlt := lt_of_le_of_lt h1 h2
    by_contra hn
    rw [top_le_iff.mp (not_lt.mp hn),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0_pos).ne'] at hlt
    exact not_top_lt hlt
  have hasm : AEStronglyMeasurable f (volume.restrict K) := by
    have hγm := hf_int.1
    rw [hγ_eq] at hγm
    have hac : volume.restrict K ≪ γ := by
      rw [hγ_eq]; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      rw [Measure.restrict_apply hs]
      rw [withDensity_apply _ hs] at h0
      have hsub : ∫⁻ x in s ∩ K, ENNReal.ofReal c0 ∂volume ≤
          ∫⁻ x in s, ∏ i : Fin d, gaussianPDF 0 v (x i) ∂volume := by
        calc ∫⁻ x in s ∩ K, ENNReal.ofReal c0 ∂volume
            ≤ ∫⁻ x in s ∩ K, ∏ i : Fin d, gaussianPDF 0 v (x i) ∂volume :=
              setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx ↦ hlb x hx.2
          _ ≤ ∫⁻ x in s, ∏ i : Fin d, gaussianPDF 0 v (x i) ∂volume :=
              lintegral_mono_set Set.inter_subset_left
      rw [h0, nonpos_iff_eq_zero, setLIntegral_const, mul_eq_zero] at hsub
      exact hsub.resolve_left (ENNReal.ofReal_pos.mpr hc0_pos).ne'
    exact hγm.mono_ac (by rw [← hγ_eq]; exact hac)
  exact ⟨hasm, hfin⟩

/-- **Full `H¹(γ_d)` Gross (1975) Gaussian Log-Sobolev Inequality** (all `d : ℕ`, all `v > 0`):
for any `f ∈ L²(γ_d)` with weak partial derivatives `g : Fin d → (Fin d → ℝ) → ℝ` in `L²(γ_d)`
(no `C²`, no positivity, no boundedness assumptions!), `f² log f²` is `γ_d`-integrable and
`muEnt γ_d (f²) ≤ 2 * v * ∑ i, ∫ (g i)² ∂γ_d`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (Gross Gaussian log-Sobolev inequality in H¹(γ_d), all d ≥ 0, v > 0)"
  (relation := adapted)]
theorem gaussian_gross_lsi_pi_h1 (d : ℕ) {v : ℝ≥0} (hv : 0 < v)
    {f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hf_mem : MemLp f 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v))
    (hg_mem : ∀ i : Fin d, MemLp (g i) 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v))
    (hweak : ∀ (i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (Pi.single i 1) ∂volume = -∫ x, g i x * φ x ∂volume) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
    Integrable (fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) γ ∧
    muEnt γ (fun x ↦ (f x) ^ 2) ≤ 2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ := by
  intro γ
  have hv_pos : (0 : ℝ) < v := hv
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_of_memLp_gaussianRealPi d hv hf_mem
  have hg_loc : ∀ i : Fin d, LocallyIntegrable (g i) volume := fun i ↦
    locallyIntegrable_of_memLp_gaussianRealPi d hv (hg_mem i)
  have hf_sq_int : Integrable (fun x ↦ (f x) ^ 2) γ := hf_mem.integrable_sq
  have hg_sq_int : ∀ i : Fin d, Integrable (fun x ↦ (g i x) ^ 2) γ := fun i ↦
    (hg_mem i).integrable_sq
  have hγ_eq : γ = volume.withDensity
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 v (x i)) := by
    change Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) = _
    exact gaussianRealPi_eq_withDensity d hv
  have hγ_ac : γ ≪ volume := by
    rw [hγ_eq]; exact withDensity_absolutelyContinuous _ _
  -- Special case d = 0
  by_cases hd0 : d = 0
  · subst hd0
    let x0 : Fin 0 → ℝ := fun i ↦ i.elim0
    have hconst : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂γ = h x0 := fun h ↦ by
      rw [show h = fun _ ↦ h x0 from funext fun x ↦ congrArg h (funext fun i ↦ i.elim0),
        integral_const, probReal_univ, one_smul]
    refine ⟨bdd_int γ (by
      rw [show (fun x : Fin 0 → ℝ ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) =
          fun _ ↦ (f x0) ^ 2 * Real.log ((f x0) ^ 2) from
        funext fun x ↦ by rw [show x = x0 from funext fun i ↦ i.elim0]]
      exact measurable_const) (C := |(f x0) ^ 2 * Real.log ((f x0) ^ 2)|) (fun x ↦ by
        rw [show x = x0 from funext fun i ↦ i.elim0]), ?_⟩
    unfold muEnt; rw [hconst, hconst]; simp
  -- Main case d ≥ 1: build mollifier sequence `ρ_n` with `rOut = 1 / (n + 1)`, `rIn = rOut / 2`
  let φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n ↦
    { rIn := (1 / ((n : ℝ) + 1)) / 2
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith }
  let ρ : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ (φ n).normed volume
  let fn : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let gn : ℕ → Fin d → (Fin d → ℝ) → ℝ := fun n i ↦
    ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g i)
  have hfn_c2 : ∀ n, ContDiff ℝ (2 : ℕ∞) (fn n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((φ n).contDiff_normed (n := (2 : ℕ∞))) hf_loc
  have hgn_c2 : ∀ n i, ContDiff ℝ (2 : ℕ∞) (gn n i) := fun n i ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((φ n).contDiff_normed (n := (2 : ℕ∞))) (hg_loc i)
  have hfn_tend : ∀ᵐ x ∂γ, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) :=
    hγ_ac (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ by dsimp only [φ]; linarith) hf_loc)
  -- Exact partial derivative identity: `∂_i (ρ_n ⋆ f) = ρ_n ⋆ (g i)`
  have hfn_pd : ∀ n i x,
      HasDerivAt (fun y ↦ fn n (Function.update x i y)) (gn n i x) (x i) := fun n i x ↦ by
    have hdiff : DifferentiableAt ℝ (fn n) x :=
      (hfn_c2 n).differentiable (by norm_num) x
    have hlin : HasDerivAt (fun y : ℝ ↦ Function.update x i y) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = i
      · subst hj
        exact ((hasDerivAt_id (x j)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ Function.update_self j y x)).congr_deriv
          (by simp [Pi.single_eq_same])
      · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
    have hup : Function.update x i (x i) = x := Function.update_eq_self i x
    have hcomp := ((by rwa [hup] : DifferentiableAt ℝ (fn n) (Function.update x i (x i)))
      |>.hasFDerivAt.comp_hasDerivAt (x i) hlin)
    rw [hup] at hcomp
    refine hcomp.congr_deriv ?_
    have hfd_eq : fderiv ℝ (fn n) x (Pi.single i (1 : ℝ)) =
        ∫ y, fderiv ℝ (ρ n) (x - y) (Pi.single i (1 : ℝ)) * f y ∂volume := by
      have hconv_hd :=
        ((φ n).hasCompactSupport_normed (μ := (volume : Measure (Fin d → ℝ))))
          |>.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (((φ n).contDiff_normed (μ := (volume : Measure (Fin d → ℝ))) (n := (2 : ℕ∞)))
              |>.of_le (by norm_num)) hf_loc x
      have hfn_fd := hconv_hd.fderiv
      rw [hfn_fd, convolution_def]
      have hfd_c : Continuous (fderiv ℝ (ρ n)) :=
        ((φ n).contDiff_normed (μ := (volume : Measure (Fin d → ℝ))) (n := (2 : ℕ∞)))
          |>.continuous_fderiv (by norm_num)
      have hfd_supp : HasCompactSupport (fderiv ℝ (ρ n)) :=
        ((φ n).hasCompactSupport_normed (μ := (volume : Measure (Fin d → ℝ)))).fderiv ℝ
      have h_int : Integrable (fun y : Fin d → ℝ ↦
          ContinuousLinearMap.precompL (Fin d → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
            (fderiv ℝ (ρ n) y) (f (x - y))) volume := by
        obtain ⟨C, hC⟩ := hfd_supp.isCompact.exists_bound_of_continuousOn hfd_c.continuousOn
        have hloc_f : IntegrableOn (fun y ↦ f (x - y))
            (tsupport (fderiv ℝ (ρ n))) volume := by
          have h1 := hf_loc.integrableOn_isCompact
            (hfd_supp.isCompact.image (f := fun y : Fin d → ℝ ↦ x - y)
              (continuous_const.sub continuous_id))
          have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x
          have hpre : (fun y : Fin d → ℝ ↦ x - y) ⁻¹'
              ((fun y ↦ x - y) '' tsupport (fderiv ℝ (ρ n))) =
              tsupport (fderiv ℝ (ρ n)) :=
            Set.preimage_image_eq _ (sub_right_injective)
          rw [IntegrableOn, ← hpre]
          exact (hmp.restrict_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding _
            ).integrable_comp_of_integrable h1
        have hsub : Integrable (Set.indicator (tsupport (fderiv ℝ (ρ n)))
            (fun y ↦ max C 0 * ‖f (x - y)‖)) volume := by
          rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
          exact hloc_f.norm.const_mul (max C 0)
        refine hsub.mono' ?_ (ae_of_all _ fun y ↦ ?_)
        · have h2m : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ f (x - y)) volume :=
            hf_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
          exact (h2m.smul hfd_c.aestronglyMeasurable).congr (ae_of_all _ fun y ↦ by
            ext z; simp [ContinuousLinearMap.precompL_apply, mul_comm])
        · by_cases hy : y ∈ tsupport (fderiv ℝ (ρ n))
          · rw [Set.indicator_of_mem hy]
            calc ‖(ContinuousLinearMap.precompL (Fin d → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
                    (fderiv ℝ (ρ n) y)) (f (x - y))‖
                ≤ ‖fderiv ℝ (ρ n) y‖ * ‖f (x - y)‖ := by
                  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
                  simp only [ContinuousLinearMap.precompL_apply,
                    ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
                  have := ContinuousLinearMap.le_opNorm (fderiv ℝ (ρ n) y) z
                  rw [Real.norm_eq_abs] at this
                  calc |fderiv ℝ (ρ n) y z| * |f (x - y)|
                      ≤ (‖fderiv ℝ (ρ n) y‖ * ‖z‖) * |f (x - y)| :=
                        mul_le_mul_of_nonneg_right this (abs_nonneg _)
                    _ = ‖fderiv ℝ (ρ n) y‖ * |f (x - y)| * ‖z‖ := by ring
              _ ≤ max C 0 * ‖f (x - y)‖ :=
                  mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]; simp
      rw [ContinuousLinearMap.integral_apply h_int (Pi.single i 1)]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun t ↦ fderiv ℝ (ρ n) (x - t) (Pi.single i 1) * f t) volume x]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp [sub_sub_cancel, ContinuousLinearMap.precompL_apply])
    rw [hfd_eq]
    let ψ : (Fin d → ℝ) → ℝ := fun y ↦ ρ n (x - y)
    have hψ_c1 : ContDiff ℝ 1 ψ :=
      ((φ n).contDiff_normed (n := (1 : ℕ∞))).comp (contDiff_const.sub contDiff_id)
    have hψ_supp : HasCompactSupport ψ :=
      (φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have hψ_fd : ∀ y, fderiv ℝ ψ y (Pi.single i (1 : ℝ)) =
        -fderiv ℝ (ρ n) (x - y) (Pi.single i (1 : ℝ)) := fun y ↦ by
      have h1 : HasFDerivAt (ρ n) (fderiv ℝ (ρ n) (x - y)) (x - y) :=
        (((φ n).contDiff_normed (n := (1 : ℕ∞))).differentiable one_ne_zero (x - y)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Fin d → ℝ ↦ x - z)
          (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) y :=
        (hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by ext z; simp)
      have h3 : fderiv ℝ ψ y = (fderiv ℝ (ρ n) (x - y)).comp
          (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) := (h1.comp y h2).fderiv
      rw [h3]; simp
    have hw := hweak i ψ hψ_c1 hψ_supp
    have hrew : (fun y ↦ fderiv ℝ (ρ n) (x - y) (Pi.single i (1 : ℝ)) * f y) =
        fun y ↦ -(f y * fderiv ℝ ψ y (Pi.single i (1 : ℝ))) := funext fun y ↦ by
      rw [hψ_fd y]; ring
    rw [hrew, integral_neg, hw, neg_neg]
    change ∫ y, g i y * ρ n (x - y) ∂volume = ∫ t, ρ n t * g i (x - t) ∂volume
    rw [← MeasureTheory.integral_sub_left_eq_self (fun y ↦ g i y * ρ n (x - y)) volume x]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [sub_sub_cancel, mul_comm])
  -- Local L² bound for `ρ_n ⋆ g_i` on `closedBall 0 (2R)` using the Gaussian density ratio
  have hgn_l2_ball : ∀ (n : ℕ) (i : Fin d) {R : ℝ}, 1 ≤ R →
      ∫ x in Metric.closedBall (0 : Fin d → ℝ) (2 * R), (gn n i x) ^ 2 ∂γ ≤
        Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
          ∫ u, (g i u) ^ 2 ∂γ := fun n i {R} hR ↦ by
    set σ := 1 / ((n : ℝ) + 1)
    have hσ_pos : 0 < σ := by positivity
    have hσ_le1 : σ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hρ_int : ∫ y, ρ n y ∂volume = 1 := (φ n).integral_normed
    have hρ_nn : ∀ y, 0 ≤ ρ n y := (φ n).nonneg_normed
    have hρ_supp : ∀ y, y ∉ Metric.ball (0 : Fin d → ℝ) σ → ρ n y = 0 := fun y hy ↦ by
      by_contra hne
      have : y ∈ Function.support (ρ n) := hne
      rw [(φ n).support_normed_eq] at this
      exact hy this
    have hρ_c : Continuous (ρ n) := ((φ n).contDiff_normed (n := (0 : ℕ∞))).continuous
    have hρ_bd : ∃ C, 0 ≤ C ∧ ∀ y, ρ n y ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) σ).exists_bound_of_continuousOn
        hρ_c.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
      by_cases hy : y ∈ Metric.ball (0 : Fin d → ℝ) σ
      · have hcl : y ∈ Metric.closedBall (0 : Fin d → ℝ) σ :=
          Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le
        exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hcl)).trans
          (le_max_left _ _)
      · rw [hρ_supp y hy]; exact le_max_right _ _
    obtain ⟨Cρ, hCρ_nn, hCρ⟩ := hρ_bd
    have hγ_eq' : γ = volume.withDensity
        (fun x : Fin d → ℝ ↦ ∏ j : Fin d, gaussianPDF 0 v (x j)) := hγ_eq
    have hdens_m : Measurable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, gaussianPDF 0 v (x j)) :=
      Finset.measurable_prod _ fun j _ ↦ (measurable_gaussianPDF 0 v).comp (measurable_pi_apply j)
    -- Pointwise Cauchy–Schwarz on `ρ n y dy` (probability measure):
    -- `(∫ ρ(y) g_i(x - y) dy)² ≤ ∫ ρ(y) g_i(x - y)² dy`
    have hjensen : ∀ x, ENNReal.ofReal ((gn n i x) ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal (ρ n y * (g i (x - y)) ^ 2) ∂volume := fun x ↦ by
      have hgi_loc_int : IntegrableOn (fun y ↦ g i (x - y)) (Metric.closedBall 0 σ) volume := by
        have h1 : IntegrableOn (g i) (Metric.closedBall x σ) volume :=
          (hg_loc i).integrableOn_isCompact (isCompact_closedBall x σ)
        have hmp : MeasurePreserving (fun y : Fin d → ℝ ↦ x - y) volume volume :=
          Measure.measurePreserving_sub_left volume x
        have himg : (fun y : Fin d → ℝ ↦ x - y) ⁻¹' Metric.closedBall x σ =
            Metric.closedBall 0 σ := by
          ext y; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [IntegrableOn, ← himg]
        exact (hmp.restrict_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
          (Metric.closedBall x σ)).integrable_comp_of_integrable h1
      let μρ : Measure (Fin d → ℝ) := volume.withDensity fun y ↦ ENNReal.ofReal (ρ n y)
      have : IsProbabilityMeasure μρ := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (φ n).integrable_normed
            (ae_of_all _ hρ_nn), hρ_int, ENNReal.ofReal_one]⟩
      have hgi_int_ρ : Integrable (fun y ↦ g i (x - y)) μρ := by
        have hsub : Integrable (Set.indicator (Metric.closedBall 0 σ)
            (fun y ↦ Cρ * |g i (x - y)|)) volume := by
          rw [integrable_indicator_iff measurableSet_closedBall]
          exact hgi_loc_int.norm.const_mul Cρ
        have hprod_i : Integrable (fun y ↦ ρ n y * g i (x - y)) volume :=
          hsub.mono' (hρ_c.aestronglyMeasurable.mul
            ((hg_loc i).aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
              by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) σ
              · rw [Set.indicator_of_mem hy]
                exact mul_le_mul_of_nonneg_right (hCρ y) (abs_nonneg _)
              · rw [Set.indicator_of_notMem hy,
                  hρ_supp y (fun h ↦ hy (Metric.mem_closedBall.mpr
                    (Metric.mem_ball.mp h).le)), zero_mul])
        refine ⟨(hg_loc i).aestronglyMeasurable.comp_quasiMeasurePreserving
            ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
          |>.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
        have hcomp_asm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ g i (x - y)) volume :=
          (hg_loc i).aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
        rw [hasFiniteIntegral_def]
        dsimp only [μρ]
        rw [lintegral_withDensity_eq_lintegral_mul₀
          hρ_c.measurable.ennreal_ofReal.aemeasurable hcomp_asm.enorm]
        refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hprod_i.2
        dsimp only [Pi.mul_apply]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hρ_nn y),
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
      by_cases hfin_r : ∫⁻ y, ENNReal.ofReal (ρ n y * (g i (x - y)) ^ 2) ∂volume = ∞
      · rw [hfin_r]; exact le_top
      · have hsq_int_ρ : Integrable (fun y ↦ (g i (x - y)) ^ 2) μρ :=
          ⟨hgi_int_ρ.1.pow 2, by
            rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
            dsimp only [μρ]
            change ∫⁻ y, ENNReal.ofReal ((g i (x - y)) ^ 2)
                ∂(volume.withDensity fun y ↦ ENNReal.ofReal (ρ n y)) < ∞
            have hcomp_sq_m : AEMeasurable
                (fun y : Fin d → ℝ ↦ ENNReal.ofReal ((g i (x - y)) ^ 2)) volume :=
              (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
                (((hg_loc i).aestronglyMeasurable.comp_quasiMeasurePreserving
                  (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
                  |>.pow 2))).aemeasurable
            rw [lintegral_withDensity_eq_lintegral_mul₀
              hρ_c.measurable.ennreal_ofReal.aemeasurable hcomp_sq_m]
            refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) (lt_top_iff_ne_top.mpr hfin_r)
            dsimp only [Pi.mul_apply]
            rw [← ENNReal.ofReal_mul (hρ_nn y)]⟩
        have hconv_eq : gn n i x = ∫ y, g i (x - y) ∂μρ := by
          rw [integral_withDensity_eq_integral_toReal_smul hρ_c.measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            change ρ n y * g i (x - y) = (ENNReal.ofReal (ρ n y)).toReal • g i (x - y)
            rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn y)])
        have hj : (∫ y, g i (x - y) ∂μρ) ^ 2 ≤ ∫ y, (g i (x - y)) ^ 2 ∂μρ := by
          set c0 := ∫ y, g i (x - y) ∂μρ
          have hnn : 0 ≤ ∫ y, (g i (x - y) - c0) ^ 2 ∂μρ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : (fun y ↦ (g i (x - y) - c0) ^ 2) =
              fun y ↦ (g i (x - y)) ^ 2 - 2 * c0 * g i (x - y) + c0 ^ 2 :=
            funext fun _ ↦ by ring
          have h1 := integral_add (hsq_int_ρ.sub (hgi_int_ρ.const_mul (2 * c0)))
            (integrable_const (c0 ^ 2))
          have h2 := integral_sub hsq_int_ρ (hgi_int_ρ.const_mul (2 * c0))
          rw [integral_const_mul] at h2
          rw [integral_const, probReal_univ, one_smul] at h1
          dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
          rw [hexp] at hnn; linarith
        rw [← hconv_eq] at hj
        have hR : ∫ y, (g i (x - y)) ^ 2 ∂μρ =
            (∫⁻ y, ENNReal.ofReal (ρ n y * (g i (x - y)) ^ 2) ∂volume).toReal := by
          rw [integral_withDensity_eq_integral_toReal_smul hρ_c.measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun y ↦
            mul_nonneg (hρ_nn y) (sq_nonneg _)),
            ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (hρ_nn y) (sq_nonneg _))]
          · exact integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn y)])
          · have hgi_v_asm : AEStronglyMeasurable (fun y ↦ g i (x - y)) volume :=
              ((hg_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
                (measurable_const.sub measurable_id)).aestronglyMeasurable.congr
                (by
                  have hveq : g i =ᵐ[volume] (hg_mem i).aestronglyMeasurable.mk (g i) := by
                    have hγ_ac_v : volume ≪ γ := by
                      rw [hγ_eq']; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
                      rw [withDensity_apply _ hs] at h0
                      have hne0 : ∀ z : Fin d → ℝ, ∏ j : Fin d, gaussianPDF 0 v (z j) ≠ 0 :=
                        fun z ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
                          (ENNReal.ofReal_pos.mpr (by rw [gaussianPDFReal_def]; positivity)).ne'
                      have hz := (setLIntegral_eq_zero_iff hs hdens_m).mp h0
                      exact measure_mono_null
                        (fun z hz' ↦ show ¬(z ∈ s → ∏ j, gaussianPDF 0 v (z j) = 0) from
                          fun h' ↦ hne0 z (h' hz'))
                        (ae_iff.mp hz)
                    exact hγ_ac_v (hg_mem i).aestronglyMeasurable.ae_eq_mk
                  exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
                    hveq.symm)
            exact ⟨hρ_c.aestronglyMeasurable.mul (hgi_v_asm.pow 2), by
              rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦
                mul_nonneg (hρ_nn y) (sq_nonneg _))]
              exact lt_top_iff_ne_top.mpr hfin_r⟩
        calc ENNReal.ofReal ((gn n i x) ^ 2)
            ≤ ENNReal.ofReal (∫ y, (g i (x - y)) ^ 2 ∂μρ) := ENNReal.ofReal_le_ofReal hj
          _ = ∫⁻ y, ENNReal.ofReal (ρ n y * (g i (x - y)) ^ 2) ∂volume := by
                rw [hR, ENNReal.ofReal_toReal hfin_r]
    -- Gaussian density ratio bound for `|x j| ≤ 2R` and `|y j| ≤ σ ≤ 1`
    have hratio : ∀ (x y : Fin d → ℝ),
        x ∈ Metric.closedBall (0 : Fin d → ℝ) (2 * R) →
        y ∈ Metric.ball (0 : Fin d → ℝ) σ →
        ∏ j : Fin d, gaussianPDF 0 v (x j) ≤
          ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
            ∏ j : Fin d, gaussianPDF 0 v (x j - y j) := fun x y hx hy ↦ by
      have hcoord : ∀ j : Fin d,
          gaussianPDFReal 0 v (x j) ≤
            Real.exp ((2 * R + 1) * σ / v) * gaussianPDFReal 0 v (x j - y j) := fun j ↦ by
        have hxj : |x j| ≤ 2 * R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x j).trans hx)
        have hyj : |y j| ≤ σ := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm y j).trans hy.le)
        simp only [gaussianPDFReal_def, sub_zero, neg_div]
        rw [mul_left_comm (Real.exp _), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hnum : -x j * y j + (y j) ^ 2 / 2 ≤ (2 * R + 1) * σ := by
          have h1 : -x j * y j ≤ 2 * R * σ := by
            calc -x j * y j ≤ |-x j * y j| := le_abs_self _
              _ = |x j| * |y j| := by rw [abs_mul, abs_neg]
              _ ≤ 2 * R * σ := mul_le_mul hxj hyj (abs_nonneg _) (by linarith)
          have h2 : (y j) ^ 2 / 2 ≤ σ := by
            rw [← sq_abs]
            have : |y j| ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hyj 2
            nlinarith [hσ_pos, hσ_le1]
          linarith
        have hle' : (-x j * y j + (y j) ^ 2 / 2) / (v : ℝ) ≤ (2 * R + 1) * σ / (v : ℝ) :=
          div_le_div_of_nonneg_right hnum hv_pos.le
        calc -((x j) ^ 2 / (2 * (v : ℝ)))
            = (-x j * y j + (y j) ^ 2 / 2) / (v : ℝ) + -((x j - y j) ^ 2 / (2 * (v : ℝ))) := by
                field_simp [hv_pos.ne']; ring
          _ ≤ (2 * R + 1) * σ / (v : ℝ) + -((x j - y j) ^ 2 / (2 * (v : ℝ))) := by linarith
      calc ∏ j : Fin d, gaussianPDF 0 v (x j)
          = ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal 0 v (x j)) := by
              rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg 0 v _]; rfl
        _ ≤ ENNReal.ofReal (∏ j : Fin d,
              (Real.exp ((2 * R + 1) * σ / v) * gaussianPDFReal 0 v (x j - y j))) :=
            ENNReal.ofReal_le_ofReal (prod_le_prod_nn _
              (fun _ _ ↦ gaussianPDFReal_nonneg 0 v _) fun j _ ↦ hcoord j)
        _ = ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
              ∏ j : Fin d, gaussianPDF 0 v (x j - y j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg 0 v _]
            congr 1; congr 1; congr 1; ring
    -- Apply Tonelli + `hratio` + translation invariance of Lebesgue measure
    have hlint : ∫⁻ x in Metric.closedBall (0 : Fin d → ℝ) (2 * R),
          ENNReal.ofReal ((gn n i x) ^ 2) ∂γ ≤
        ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v) *
          ∫ u, (g i u) ^ 2 ∂γ) := by
      let gi0 : (Fin d → ℝ) → ℝ := (hg_mem i).aestronglyMeasurable.mk (g i)
      have hgi0_m : Measurable gi0 :=
        (hg_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hgi_ae_v : g i =ᵐ[volume] gi0 := by
        have hγ_ac_v : volume ≪ γ := by
          rw [hγ_eq']; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
          rw [withDensity_apply _ hs] at h0
          have hne0 : ∀ z : Fin d → ℝ, ∏ j : Fin d, gaussianPDF 0 v (z j) ≠ 0 := fun z ↦
            Finset.prod_ne_zero_iff.mpr fun j _ ↦
              (ENNReal.ofReal_pos.mpr (by rw [gaussianPDFReal_def]; positivity)).ne'
          have hz := (setLIntegral_eq_zero_iff hs hdens_m).mp h0
          exact measure_mono_null
            (fun z hz'' ↦ show ¬(z ∈ s → ∏ j, gaussianPDF 0 v (z j) = 0) from
              fun h' ↦ hne0 z (h' hz''))
            (ae_iff.mp hz)
        exact hγ_ac_v ((hg_mem i).aestronglyMeasurable.ae_eq_mk)
      let S := Metric.closedBall (0 : Fin d → ℝ) (2 * R)
      have hstep1 : ∫⁻ x in S, ENNReal.ofReal ((gn n i x) ^ 2) ∂γ ≤
          ∫⁻ x in S, ∫⁻ y, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂volume ∂γ :=
        setLIntegral_mono' measurableSet_closedBall fun x _ ↦
          (hjensen x).trans_eq (lintegral_congr_ae (by
            have hq :=
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hgi_ae_v
            exact hq.mono fun y hy ↦ by dsimp only; rw [hy]))
      have hstep2 : ∫⁻ x in S, ∫⁻ y, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂volume ∂γ =
          ∫⁻ y, ∫⁻ x in S, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂γ ∂volume := by
        have hm_p : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            ENNReal.ofReal (ρ n p.2 * (gi0 (p.1 - p.2)) ^ 2)) :=
          ((hρ_c.measurable.comp measurable_snd).mul
            ((hgi0_m.comp (measurable_fst.sub measurable_snd)).pow_const 2)).ennreal_ofReal
        exact lintegral_lintegral_swap hm_p.aemeasurable
      refine (hstep1.trans_eq hstep2).trans ?_
      have hstep3 : ∀ y : Fin d → ℝ,
          ∫⁻ x in S, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂γ ≤
            ENNReal.ofReal (ρ n y) *
              (ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                ∫⁻ u, ENNReal.ofReal ((gi0 u) ^ 2) ∂γ) := fun y ↦ by
        by_cases hy : y ∈ Metric.ball (0 : Fin d → ℝ) σ
        · rw [show ∫⁻ x in S, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂γ =
              ENNReal.ofReal (ρ n y) * ∫⁻ x in S, ENNReal.ofReal ((gi0 (x - y)) ^ 2) ∂γ from by
            simp_rw [ENNReal.ofReal_mul (hρ_nn y)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          dsimp only [S]
          have hm_y : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal ((gi0 (x - y)) ^ 2)) :=
            ((hgi0_m.comp (measurable_id.sub measurable_const)).pow_const 2).ennreal_ofReal
          rw [hγ_eq', setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_m hm_y
            measurableSet_closedBall]
          dsimp only [Pi.mul_apply]; rw [← hγ_eq']
          calc ∫⁻ x in S, (∏ j : Fin d, gaussianPDF 0 v (x j)) *
                  ENNReal.ofReal ((gi0 (x - y)) ^ 2) ∂volume
              ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                  ∏ j : Fin d, gaussianPDF 0 v (x j - y j)) *
                  ENNReal.ofReal ((gi0 (x - y)) ^ 2) ∂volume :=
                setLIntegral_mono' measurableSet_closedBall fun x hx ↦
                  mul_le_mul_of_nonneg_right (hratio x y hx hy) bot_le
            _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                  ((∏ j : Fin d, gaussianPDF 0 v (x j - y j)) *
                    ENNReal.ofReal ((gi0 (x - y)) ^ 2)) ∂volume := by
                simp_rw [mul_assoc]; exact setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                  ∫⁻ u, (∏ j : Fin d, gaussianPDF 0 v (u j)) *
                    ENNReal.ofReal ((gi0 u) ^ 2) ∂volume := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                exact lintegral_sub_right_eq_self (fun u : Fin d → ℝ ↦
                  (∏ j : Fin d, gaussianPDF 0 v (u j)) * ENNReal.ofReal ((gi0 u) ^ 2)) y
            _ = ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                  ∫⁻ u, ENNReal.ofReal ((gi0 u) ^ 2) ∂γ := by
                congr 1
                have h := lintegral_withDensity_eq_lintegral_mul volume hdens_m
                  (hgi0_m.pow_const 2).ennreal_ofReal
                rw [← hγ_eq'] at h; exact h.symm
        · simp [hρ_supp y hy]
      calc ∫⁻ y, ∫⁻ x in S, ENNReal.ofReal (ρ n y * (gi0 (x - y)) ^ 2) ∂γ ∂volume
          ≤ ∫⁻ y, ENNReal.ofReal (ρ n y) *
              (ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                ∫⁻ u, ENNReal.ofReal ((gi0 u) ^ 2) ∂γ) ∂volume := lintegral_mono hstep3
        _ = (∫⁻ y, ENNReal.ofReal (ρ n y) ∂volume) *
              (ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v)) *
                ∫⁻ u, ENNReal.ofReal ((gi0 u) ^ 2) ∂γ) :=
          lintegral_mul_const _ hρ_c.measurable.ennreal_ofReal
        _ = ENNReal.ofReal (Real.exp ((d : ℝ) * (2 * R + 1) * σ / v) *
              ∫ u, (g i u) ^ 2 ∂γ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (φ n).integrable_normed
                (ae_of_all _ hρ_nn), hρ_int, ENNReal.ofReal_one, one_mul,
              lintegral_congr_ae (show (fun u ↦ ENNReal.ofReal ((gi0 u) ^ 2)) =ᵐ[γ]
                fun u ↦ ENNReal.ofReal ((g i u) ^ 2) from
                ((hg_mem i).aestronglyMeasurable.ae_eq_mk).symm.mono fun u hu ↦ by
                  change ENNReal.ofReal ((gi0 u) ^ 2) = ENNReal.ofReal ((g i u) ^ 2)
                  dsimp only [gi0]; rw [hu]),
              ← ofReal_integral_eq_lintegral_ofReal (hg_sq_int i) (ae_of_all _ fun _ ↦ sq_nonneg _),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hgn_int_S : IntegrableOn (fun x ↦ (gn n i x) ^ 2)
        (Metric.closedBall (0 : Fin d → ℝ) (2 * R)) γ := by
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (2 * R)).exists_bound_of_continuousOn
        ((hgn_c2 n i).continuous.pow 2).continuousOn
      exact (integrableOn_const (hs := measure_lt_top γ _ |>.ne) (C := max B 0)).mono'
        ((hgn_c2 n i).continuous.pow 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦
          (hB x hx).trans (le_max_left _ _))
    rw [← ofReal_integral_eq_lintegral_ofReal hgn_int_S (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlint
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    have hnn_l : 0 ≤ ∫ x in Metric.closedBall (0 : Fin d → ℝ) (2 * R), (gn n i x) ^ 2 ∂γ :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
    have hnn_r : 0 ≤ Real.exp ((d : ℝ) * (2 * R + 1) * σ / v) * ∫ u, (g i u) ^ 2 ∂γ :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    rwa [ENNReal.toReal_ofReal hnn_l, ENNReal.toReal_ofReal hnn_r] at h
  -- Step 1: C²_c approximation inequality for fixed `M ≥ 0`, `ε > 0`, `R ≥ 1`, `η > 0`, `n : ℕ`
  have hstep_m : ∀ (M ε : ℝ), 0 ≤ M → 0 < ε →
      muEnt γ (fun x ↦ (truncC2 M (f x)) ^ 2 + ε) ≤
        2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ := fun M ε hM hε ↦ by
    have hη_step : ∀ η : ℝ, 0 < η →
        muEnt γ (fun x ↦ (truncC2 M (f x)) ^ 2 + ε) ≤
          2 * (v : ℝ) * (1 + η) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ := fun η hη ↦ by
      have hR_step : ∀ R : ℝ, 1 ≤ R →
          muEnt γ (fun x ↦ ((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (f x)) ^ 2 + ε) ≤
            2 * (v : ℝ) * ((1 + η) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ +
              (1 + η⁻¹) * (d : ℝ) * (2 / R) ^ 2 * (M + 1) ^ 2) := fun R hR ↦ by
        have hRp : 0 < R := by linarith
        have hn_step : ∀ n : ℕ,
            let u_n : (Fin d → ℝ) → ℝ := fun x ↦
              (∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)
            let h_n : (Fin d → ℝ) → ℝ := fun x ↦ Real.sqrt ((u_n x) ^ 2 + ε)
            muEnt γ (fun x ↦ (u_n x) ^ 2 + ε) ≤
              2 * (v : ℝ) * ((1 + η) *
                (Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
                  ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ) +
                (1 + η⁻¹) * (d : ℝ) * (2 / R) ^ 2 * (M + 1) ^ 2) := fun n ↦ by
          intro u_n h_n
          let χd : (Fin d → ℝ) → ℝ := fun x ↦ ∏ j : Fin d, cutoffR R (x j)
          let χd' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
            cutoffR' R (x i) * ∏ j ∈ Finset.univ.erase i, cutoffR R (x j)
          let χd'' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
            cutoffR'' R (x i) * ∏ j ∈ Finset.univ.erase i, cutoffR R (x j)
          let gn2 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ fderiv ℝ (gn n i) x (Pi.single i 1)
          let u_n' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
            χd' i x * truncC2 M (fn n x) + χd x * truncC2' M (fn n x) * gn n i x
          let u_n'' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
            χd'' i x * truncC2 M (fn n x) + 2 * χd' i x * truncC2' M (fn n x) * gn n i x +
              χd x * (truncC2'' M (fn n x) * (gn n i x) ^ 2 + truncC2' M (fn n x) * gn2 i x)
          let h_n' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ u_n x * u_n' i x / h_n x
          let h_n'' : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
            ((u_n' i x) ^ 2 + u_n x * u_n'' i x) / h_n x -
              (u_n x * u_n' i x) ^ 2 / (h_n x) ^ 3
          have hχ_bd : ∀ x, 0 ≤ χd x ∧ χd x ≤ 1 := fun x ↦
            ⟨Finset.prod_nonneg fun j _ ↦ (cutoffR_mem_Icc R (x j)).1,
             prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)
               (fun j _ ↦ (cutoffR_mem_Icc R (x j)).2)⟩
          have hu_bd : ∀ x, |u_n x| ≤ M + 1 := fun x ↦ by
            rw [abs_mul, abs_of_nonneg (hχ_bd x).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_bd x).2).trans
              ((abs_truncC2_le hM (fn n x)).trans (min_le_right _ _))
          have hh_bd : ∀ x, Real.sqrt ε ≤ h_n x ∧ h_n x ≤ Real.sqrt ((M + 1) ^ 2 + ε) :=
            fun x ↦ ⟨Real.sqrt_le_sqrt (by linarith [sq_nonneg (u_n x)]),
              Real.sqrt_le_sqrt (by
                have := pow_le_pow_left₀ (abs_nonneg _) (hu_bd x) 2
                rw [sq_abs] at this; linarith)⟩
          have hh_pos : ∀ x, 0 < h_n x := fun x ↦ lt_of_lt_of_le (Real.sqrt_pos.mpr hε) (hh_bd x).1
          have hχ_d : ∀ i x, HasDerivAt (fun y ↦ χd (Function.update x i y)) (χd' i x) (x i) :=
            fun i x ↦ by
              have hprod : (fun y ↦ χd (Function.update x i y)) = fun y ↦
                  cutoffR R y * ∏ j ∈ Finset.univ.erase i, cutoffR R (x j) := funext fun y ↦ by
                dsimp only [χd]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  Function.update_self]
                congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hprod]; exact (hasDerivAt_cutoffR hRp (x i)).mul_const _
          have hχ'_d : ∀ i x, HasDerivAt (fun y ↦ χd' i (Function.update x i y))
              (χd'' i x) (x i) := fun i x ↦ by
            have hprod : (fun y ↦ χd' i (Function.update x i y)) = fun y ↦
                cutoffR' R y * ∏ j ∈ Finset.univ.erase i, cutoffR R (x j) := funext fun y ↦ by
              dsimp only [χd']; rw [Function.update_self]
              congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hprod]; exact (hasDerivAt_cutoffR' hRp (x i)).mul_const _
          have hgn_pd : ∀ i x, HasDerivAt (fun y ↦ gn n i (Function.update x i y))
              (gn2 i x) (x i) := fun i x ↦ by
            have hdiff : DifferentiableAt ℝ (gn n i) x :=
              (hgn_c2 n i).differentiable (by norm_num) x
            have hlin : HasDerivAt (fun y : ℝ ↦ Function.update x i y)
                (Pi.single i (1 : ℝ)) (x i) := by
              rw [hasDerivAt_pi]; intro j
              by_cases hj : j = i
              · subst hj
                exact ((hasDerivAt_id (x j)).congr_of_eventuallyEq
                  (Eventually.of_forall fun y ↦ Function.update_self j y x)).congr_deriv
                  (by simp [Pi.single_eq_same])
              · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
                  hasDerivAt_const (x i) (x j)
            have hup : Function.update x i (x i) = x := Function.update_eq_self i x
            have hc := ((by rwa [hup] : DifferentiableAt ℝ (gn n i) (Function.update x i (x i)))
              |>.hasFDerivAt.comp_hasDerivAt (x i) hlin)
            rwa [hup] at hc
          have hu_d : ∀ i x, HasDerivAt (fun y ↦ u_n (Function.update x i y))
              (u_n' i x) (x i) := fun i x ↦ by
            have h1 := hχ_d i x
            have h2 := (hasDerivAt_truncC2 M (fn n (Function.update x i (x i)))).comp (x i)
              (hfn_pd n i x)
            exact (h1.mul h2).congr_deriv (by
              simp only [Function.comp_def, Function.update_eq_self]; dsimp only [u_n']; ring)
          have hu'_d : ∀ i x, HasDerivAt (fun y ↦ u_n' i (Function.update x i y))
              (u_n'' i x) (x i) := fun i x ↦ by
            have h1 := (hχ'_d i x).mul
              ((hasDerivAt_truncC2 M (fn n (Function.update x i (x i)))).comp (x i)
                (hfn_pd n i x))
            have h2a := (hχ_d i x).mul
              ((hasDerivAt_truncC2' hM (fn n (Function.update x i (x i)))).comp (x i)
                (hfn_pd n i x))
            have h2 := h2a.mul (hgn_pd i x)
            exact (h1.add h2).congr_deriv (by
              dsimp only [Pi.mul_apply, Function.comp_def, u_n'']
              simp only [Function.update_eq_self]; ring)
          have hh_d : ∀ i x, HasDerivAt (fun y ↦ h_n (Function.update x i y))
              (h_n' i x) (x i) := fun i x ↦ by
            have hs : HasDerivAt (fun y ↦ (u_n (Function.update x i y)) ^ 2 + ε)
                (2 * u_n x * u_n' i x) (x i) :=
              (((hu_d i x).pow 2).add_const ε).congr_deriv (by
                simp only [Function.update_eq_self]; ring)
            exact (hs.sqrt (by positivity)).congr_deriv (by
              dsimp only [h_n', h_n]
              have hne : Real.sqrt ((u_n x) ^ 2 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp [hne]; rw [Function.update_eq_self])
          have hh'_d : ∀ i x, HasDerivAt (fun y ↦ h_n' i (Function.update x i y))
              (h_n'' i x) (x i) := fun i x ↦ by
            have hnum := (hu_d i x).mul (hu'_d i x)
            have hden := hh_d i x
            exact (hnum.div hden (by rw [Function.update_eq_self]; exact (hh_pos x).ne'))
              |>.congr_deriv
              (by
                simp only [Pi.mul_apply, Function.update_eq_self]; dsimp only [h_n'', h_n']
                field_simp [(hh_pos x).ne'])
          -- Uniform bounds on `h_n'` and `h_n''` from compact support in `closedBall 0 (2R)`
          have hsupp : ∀ x, x ∉ Metric.closedBall (0 : Fin d → ℝ) (2 * R) →
              ∃ j, 2 * R < |x j| := fun x hx ↦ by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
            have : ∃ j : Fin d, 2 * R < ‖x j‖ := by
              by_contra hall; push Not at hall
              exact hx.not_ge ((pi_norm_le_iff_of_nonneg (by linarith)).mpr hall)
            obtain ⟨j, hj⟩ := this; exact ⟨j, by rwa [← Real.norm_eq_abs]⟩
          have hzero_out : ∀ i x, x ∉ Metric.closedBall (0 : Fin d → ℝ) (2 * R) →
              h_n' i x = 0 ∧ h_n'' i x = 0 := fun i x hx ↦ by
            obtain ⟨j, hj⟩ := hsupp x hx
            have hχz : χd x = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
              (cutoffR_eq_zero hRp hj.le)
            have huz : u_n x = 0 := by dsimp only [u_n, χd] at hχz ⊢; rw [hχz, zero_mul]
            have hupz : u_n' i x = 0 := by
              by_cases hji : j = i
              · subst hji
                have hc1 : cutoffR' R (x j) = 0 := by
                  unfold cutoffR' herm5'
                  by_cases hs : 0 ≤ x j
                  · rw [abs_of_nonneg hs] at hj
                    have hgt : 1 < (x j - R) / R := (lt_div_iff₀ hRp).mpr (by linarith)
                    rw [ite_eq_left hs, ite_eq_right (by linarith), ite_eq_left hgt.le, zero_div]
                  · rw [abs_of_neg (not_le.mp hs)] at hj
                    have hgt : 1 < (-x j - R) / R := (lt_div_iff₀ hRp).mpr (by linarith)
                    rw [ite_eq_right hs, ite_eq_right (by linarith), ite_eq_left hgt.le,
                      neg_zero, zero_div]
                dsimp only [u_n', χd']; rw [hc1, hχz]; ring
              · have hpz : ∏ m ∈ Finset.univ.erase i, cutoffR R (x m) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
                    (cutoffR_eq_zero hRp hj.le)
                dsimp only [u_n', χd']; rw [hpz, hχz]; ring
            exact ⟨by dsimp only [h_n']; rw [huz, hupz]; simp,
              by dsimp only [h_n'']; rw [huz, hupz]; simp⟩
          have hχ_c : Continuous χd :=
            continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_cutoffR R).comp (continuous_apply j)
          have hχ'_c : ∀ i, Continuous (χd' i) := fun i ↦
            ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cutoffR' hRp t).continuousAt).comp
              (continuous_apply i)).mul
              (continuous_finsetProd (Finset.univ.erase i) fun j _ ↦
                (continuous_cutoffR R).comp (continuous_apply j))
          have hu_c : Continuous u_n :=
            hχ_c.mul ((intervalIntegral.continuous_primitive
              (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0).comp
              ((hfn_c2 n).continuous))
          have hgn_c : ∀ i, Continuous (gn n i) := fun i ↦ (hgn_c2 n i).continuous
          have hu'_c : ∀ i, Continuous (u_n' i) := fun i ↦
            ((hχ'_c i).mul ((intervalIntegral.continuous_primitive
              (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0).comp
              ((hfn_c2 n).continuous))).add
            ((hχ_c.mul ((continuous_truncC2' M).comp (hfn_c2 n).continuous)).mul (hgn_c i))
          have hh_c : Continuous h_n :=
            Real.continuous_sqrt.comp ((hu_c.pow 2).add continuous_const)
          have hh'_c : ∀ i, Continuous (h_n' i) := fun i ↦
            (hu_c.mul (hu'_c i)).div hh_c fun x ↦ (hh_pos x).ne'
          have hχ''_m : ∀ i, Measurable (χd'' i) := fun i ↦
            ((measurable_herm5''.comp (((continuous_abs.sub continuous_const).div_const R
              |>.measurable).comp (measurable_pi_apply i))).div_const (R ^ 2)).mul
              (Finset.measurable_prod (Finset.univ.erase i) fun j _ ↦
                ((continuous_cutoffR R).comp (continuous_apply j)).measurable)
          have hgn2_c : ∀ i, Continuous (gn2 i) := fun i ↦
            (((hgn_c2 n i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
          have ht2''_m : Measurable (truncC2'' M) := by
            unfold truncC2''
            exact Measurable.ite measurableSet_Ici
              (continuous_herm5'.measurable.comp (measurable_id.sub measurable_const))
              ((continuous_herm5'.measurable.comp (measurable_id.neg.sub measurable_const)).neg)
          have hu''_m : ∀ i, Measurable (u_n'' i) := fun i ↦
            (((hχ''_m i).mul ((intervalIntegral.continuous_primitive
              (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0).comp
              ((hfn_c2 n).continuous)).measurable).add
            ((((measurable_const.mul (hχ'_c i).measurable).mul
              ((continuous_truncC2' M).comp (hfn_c2 n).continuous).measurable).mul
              (hgn_c i).measurable))).add
            (hχ_c.measurable.mul
              (((ht2''_m.comp (hfn_c2 n).continuous.measurable).mul
                ((hgn_c i).measurable.pow_const 2)).add
              (((continuous_truncC2' M).comp (hfn_c2 n).continuous).measurable.mul
                (hgn2_c i).measurable)))
          have hh''_m : ∀ i, Measurable (h_n'' i) := fun i ↦
            ((((hu'_c i).measurable.pow_const 2).add (hu_c.measurable.mul (hu''_m i))).div
              hh_c.measurable).sub
            (((hu_c.measurable.mul (hu'_c i).measurable).pow_const 2).div
              (hh_c.measurable.pow_const 3))
          have hbd1 : ∀ i, ∃ C, ∀ x, |h_n' i x| ≤ C := fun i ↦ by
            obtain ⟨C, hC⟩ :=
              (isCompact_closedBall (0 : Fin d → ℝ) (2 * R)).exists_bound_of_continuousOn
              (hh'_c i).continuousOn
            refine ⟨max C 0, fun x ↦ ?_⟩
            by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (2 * R)
            · exact (show |h_n' i x| ≤ C by simpa [Real.norm_eq_abs] using hC x hx).trans
                (le_max_left _ _)
            · rw [(hzero_out i x hx).1, abs_zero]; exact le_max_right _ _
          have hbd2 : ∀ i, ∃ C, ∀ x, |h_n'' i x| ≤ C := fun i ↦ by
            have hK := isCompact_closedBall (0 : Fin d → ℝ) (2 * R)
            obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn ((hu'_c i).continuousOn)
            obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn ((hgn_c i).continuousOn)
            obtain ⟨B3, hB3⟩ := hK.exists_bound_of_continuousOn ((hgn2_c i).continuousOn)
            let B := max B1 0; let G2 := max B2 0; let G3 := max B3 0
            let C := (B ^ 2 + (M + 1) * (15 / R ^ 2 * (M + 1) + 2 * (2 / R) * G2 +
                (2 * G2 ^ 2 + G3))) / Real.sqrt ε +
              ((M + 1) * B) ^ 2 / (Real.sqrt ε) ^ 3
            refine ⟨max C 0, fun x ↦ ?_⟩
            by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (2 * R)
            · have h1x : |u_n' i x| ≤ B :=
                (show |u_n' i x| ≤ B1 by simpa [Real.norm_eq_abs] using hB1 x hx).trans
                  (le_max_left _ _)
              have h2x : |gn n i x| ≤ G2 :=
                (show |gn n i x| ≤ B2 by simpa [Real.norm_eq_abs] using hB2 x hx).trans
                  (le_max_left _ _)
              have h3x : |gn2 i x| ≤ G3 :=
                (show |gn2 i x| ≤ B3 by simpa [Real.norm_eq_abs] using hB3 x hx).trans
                  (le_max_left _ _)
              have hχ1 : |χd' i x| ≤ 2 / R := by
                dsimp only [χd']; rw [abs_mul]
                refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_cutoffR'_le hRp)
                rw [Finset.abs_prod]
                exact prod_le_one_nn _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                  rw [abs_of_nonneg (cutoffR_mem_Icc R _).1]; exact (cutoffR_mem_Icc R _).2
              have hχ2 : |χd'' i x| ≤ 15 / R ^ 2 := by
                dsimp only [χd'']; rw [abs_mul]
                refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_cutoffR''_le hRp)
                rw [Finset.abs_prod]
                exact prod_le_one_nn _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                  rw [abs_of_nonneg (cutoffR_mem_Icc R _).1]; exact (cutoffR_mem_Icc R _).2
              have hu2_bd : |u_n'' i x| ≤ 15 / R ^ 2 * (M + 1) + 2 * (2 / R) * G2 +
                  (2 * G2 ^ 2 + G3) := by
                dsimp only [u_n'']
                refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
                refine add_le_add (add_le_add ?_ ?_) ?_
                · rw [abs_mul]
                  exact mul_le_mul hχ2 ((abs_truncC2_le hM _).trans (min_le_right _ _))
                    (abs_nonneg _) (by positivity)
                · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                    abs_of_nonneg (truncC2'_mem_Icc M _).1]
                  calc 2 * |χd' i x| * truncC2' M (fn n x) * |gn n i x|
                      ≤ 2 * (2 / R) * 1 * G2 := by
                        refine mul_le_mul ?_ h2x (abs_nonneg _) (by positivity)
                        refine mul_le_mul (mul_le_mul_of_nonneg_left hχ1 (by norm_num))
                          (truncC2'_mem_Icc M _).2 (truncC2'_mem_Icc M _).1 (by positivity)
                    _ = 2 * (2 / R) * G2 := by ring
                · rw [abs_mul, abs_of_nonneg (hχ_bd x).1]
                  refine (mul_le_of_le_one_left (abs_nonneg _) (hχ_bd x).2).trans ?_
                  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul, abs_of_nonneg (sq_nonneg (gn n i x)), ← sq_abs (gn n i x)]
                    exact mul_le_mul (abs_truncC2''_le M _)
                      (pow_le_pow_left₀ (abs_nonneg _) h2x 2) (sq_nonneg _) (by norm_num)
                  · rw [abs_mul, abs_of_nonneg (truncC2'_mem_Icc M _).1]
                    exact (mul_le_of_le_one_left (abs_nonneg _) (truncC2'_mem_Icc M _).2).trans h3x
              refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans (le_max_left C 0))
              · rw [abs_div, abs_of_pos (hh_pos x)]
                refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr hε) (hh_bd x).1
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) h1x 2
                · rw [abs_mul]; exact mul_le_mul (hu_bd x) hu2_bd (abs_nonneg _) (by positivity)
              · rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos (hh_pos x) 3),
                  ← sq_abs, abs_mul]
                refine div_le_div₀ (by positivity) ?_
                  (pow_pos (Real.sqrt_pos.mpr hε) 3)
                  (pow_le_pow_left₀ (Real.sqrt_pos.mpr hε).le (hh_bd x).1 3)
                exact pow_le_pow_left₀ (by positivity)
                  (mul_le_mul (hu_bd x) h1x (abs_nonneg _) (by positivity)) 2
            · rw [(hzero_out i x hx).2, abs_zero]; exact le_max_right _ _
          choose C1 hC1 using hbd1
          choose C2 hC2 using hbd2
          let C1m := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ C1
          let C2m := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ C2
          have hlsi := gaussian_gross_lsi_pi d hv hh_c.measurable hh_d hh'_d
            (fun i ↦ (hh'_c i).measurable) hh''_m (Real.sqrt_pos.mpr hε) hh_bd
            (C₁ := C1m) (C₂ := C2m)
            (fun i x ↦ (hC1 i x).trans (Finset.le_sup' C1 (Finset.mem_univ i)))
            (fun i x ↦ (hC2 i x).trans (Finset.le_sup' C2 (Finset.mem_univ i)))
          have hh_sq : (fun x ↦ (h_n x) ^ 2) = fun x ↦ (u_n x) ^ 2 + ε :=
            funext fun x ↦ Real.sq_sqrt (by positivity)
          rw [hh_sq] at hlsi
          refine hlsi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          -- Bound each coordinate by `(1 + η) ∫_{B_{2R}} (gn n i)² + (1 + η⁻¹)(2/R)²(M+1)²`
          have hcoord : ∀ i : Fin d, ∫ x, (h_n' i x) ^ 2 ∂γ ≤
              (1 + η) * (Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
                ∫ x, (g i x) ^ 2 ∂γ) +
              (1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2 := fun i ↦ by
            have hpt : ∀ x, (h_n' i x) ^ 2 ≤
                (1 + η) * Set.indicator (Metric.closedBall (0 : Fin d → ℝ) (2 * R))
                  (fun y ↦ (gn n i y) ^ 2) x +
                (1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2 := fun x ↦ by
              by_cases hx : x ∈ Metric.closedBall (0 : Fin d → ℝ) (2 * R)
              · rw [Set.indicator_of_mem hx]
                have hfrac : (h_n' i x) ^ 2 ≤ (u_n' i x) ^ 2 := by
                  dsimp only [h_n']
                  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
                  have : (u_n x) ^ 2 / ((u_n x) ^ 2 + ε) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by linarith)
                  rw [mul_comm ((u_n x) ^ 2), mul_div_assoc]
                  exact mul_le_of_le_one_right (sq_nonneg _) this
                have hyoung : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 :=
                  fun a b ↦ by
                    have h := sq_nonneg (Real.sqrt η * a - b / Real.sqrt η)
                    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hη.le] at h
                    have : 2 * (Real.sqrt η * a) * (b / Real.sqrt η) = 2 * a * b := by
                      field_simp [(Real.sqrt_pos.mpr hη).ne']
                    rw [this] at h; rw [show (b ^ 2) / η = η⁻¹ * b ^ 2 by ring] at h; linarith
                have hA : |χd x * truncC2' M (fn n x) * gn n i x| ≤ |gn n i x| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bd x).1,
                    abs_of_nonneg (truncC2'_mem_Icc M _).1]
                  exact mul_le_of_le_one_left (abs_nonneg _)
                    ((mul_le_of_le_one_left (truncC2'_mem_Icc M _).1 (hχ_bd x).2).trans
                      (truncC2'_mem_Icc M _).2)
                have hB : |χd' i x * truncC2 M (fn n x)| ≤ 2 / R * (M + 1) := by
                  rw [abs_mul]
                  have hχ1 : |χd' i x| ≤ 2 / R := by
                    dsimp only [χd']; rw [abs_mul]
                    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_cutoffR'_le hRp)
                    rw [Finset.abs_prod]
                    exact prod_le_one_nn _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                      rw [abs_of_nonneg (cutoffR_mem_Icc R _).1]; exact (cutoffR_mem_Icc R _).2
                  exact mul_le_mul hχ1 ((abs_truncC2_le hM _).trans (min_le_right _ _))
                    (abs_nonneg _) (by positivity)
                calc (h_n' i x) ^ 2 ≤ (u_n' i x) ^ 2 := hfrac
                  _ = (χd x * truncC2' M (fn n x) * gn n i x +
                        χd' i x * truncC2 M (fn n x)) ^ 2 := by dsimp only [u_n']; ring
                  _ ≤ (1 + η) * (χd x * truncC2' M (fn n x) * gn n i x) ^ 2 +
                        (1 + η⁻¹) * (χd' i x * truncC2 M (fn n x)) ^ 2 := hyoung _ _
                  _ ≤ (1 + η) * (gn n i x) ^ 2 + (1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2 := by
                        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
                        · rw [← sq_abs, ← sq_abs (gn n i x)]
                          exact pow_le_pow_left₀ (abs_nonneg _) hA 2
                        · calc (1 + η⁻¹) * (χd' i x * truncC2 M (fn n x)) ^ 2
                              ≤ (1 + η⁻¹) * (2 / R * (M + 1)) ^ 2 := by
                                rw [← sq_abs (χd' i x * truncC2 M (fn n x))]
                                exact mul_le_mul_of_nonneg_left
                                  (pow_le_pow_left₀ (abs_nonneg _) hB 2) (by positivity)
                            _ = (1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2 := by ring
              · rw [(hzero_out i x hx).1, Set.indicator_of_notMem hx,
                  zero_pow (by norm_num), mul_zero, zero_add]
                positivity
            have hi_ind : Integrable (Set.indicator (Metric.closedBall (0 : Fin d → ℝ) (2 * R))
                (fun y ↦ (gn n i y) ^ 2)) γ := by
              rw [integrable_indicator_iff measurableSet_closedBall]
              obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (2 * R))
                |>.exists_bound_of_continuousOn ((hgn_c i).pow 2).continuousOn
              exact (integrableOn_const (hs := (measure_lt_top γ _).ne) (C := max B 0)).mono'
                ((hgn_c i).pow 2).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦
                  (hB y hy).trans (le_max_left _ _))
            have hle_i := integral_mono
              (bdd_int γ ((hh'_c i).measurable.pow_const 2) (C := (C1 i) ^ 2) fun x ↦ by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hC1 i x) 2)
              ((hi_ind.const_mul (1 + η)).add (integrable_const _)) hpt
            have hadd_i := integral_add (hi_ind.const_mul (1 + η))
              (integrable_const ((1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2))
            dsimp only [Pi.add_apply] at hle_i
            rw [hadd_i, integral_const_mul, integral_const, probReal_univ, one_smul,
              integral_indicator measurableSet_closedBall] at hle_i
            exact hle_i.trans (add_le_add (mul_le_mul_of_nonneg_left
              (hgn_l2_ball n i hR) (by positivity)) le_rfl)
          calc ∑ i : Fin d, ∫ x, (h_n' i x) ^ 2 ∂γ
              ≤ ∑ i : Fin d, ((1 + η) *
                  (Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
                    ∫ x, (g i x) ^ 2 ∂γ) +
                  (1 + η⁻¹) * (2 / R) ^ 2 * (M + 1) ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
            _ = (1 + η) * (Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
                  ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ) +
                (1 + η⁻¹) * (d : ℝ) * (2 / R) ^ 2 * (M + 1) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        -- Pass `n → ∞` by DCT
        let u_R : (Fin d → ℝ) → ℝ := fun x ↦
          (∏ j : Fin d, cutoffR R (x j)) * truncC2 M (f x)
        have hu_R_bd : ∀ x, |u_R x| ≤ M + 1 := fun x ↦ by
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)
              (fun j _ ↦ (cutoffR_mem_Icc R (x j)).2))).trans
            ((abs_truncC2_le hM (f x)).trans (min_le_right _ _))
        have hu_n_t : ∀ᵐ x ∂γ, Tendsto (fun n ↦
            ((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 + ε)
            atTop (𝓝 ((u_R x) ^ 2 + ε)) := by
          filter_upwards [hfn_tend] with x hx
          have htc : Continuous (truncC2 M) :=
            intervalIntegral.continuous_primitive
              (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0
          exact (((htc.continuousAt.tendsto.comp hx).const_mul _).pow 2).add tendsto_const_nhds
        have hI1 : Tendsto (fun n ↦ ∫ x,
            (((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 + ε) ∂γ)
            atTop (𝓝 (∫ x, ((u_R x) ^ 2 + ε) ∂γ)) :=
          tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ 2 + ε)
            (fun n ↦ by
              have hχ_c : Continuous (fun x : Fin d → ℝ ↦ ∏ j : Fin d, cutoffR R (x j)) :=
                continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_cutoffR R).comp (continuous_apply j)
              have htc : Continuous (truncC2 M) :=
                intervalIntegral.continuous_primitive
                  (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0
              exact (((hχ_c.mul (htc.comp (hfn_c2 n).continuous)).pow 2).add
                continuous_const).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun x ↦ by
              have hb : |(∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)| ≤ M + 1 := by
                rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg
                  fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)]
                exact (mul_le_of_le_one_left (abs_nonneg _)
                  (prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)
                    (fun j _ ↦ (cutoffR_mem_Icc R (x j)).2))).trans
                  ((abs_truncC2_le hM (fn n x)).trans (min_le_right _ _))
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have := pow_le_pow_left₀ (abs_nonneg _) hb 2; rw [sq_abs] at this; linarith)
            hu_n_t
        have hI2 : Tendsto (fun n ↦ ∫ x,
            ((((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 + ε) *
              Real.log (((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 + ε)) ∂γ)
            atTop (𝓝 (∫ x, (((u_R x) ^ 2 + ε) * Real.log ((u_R x) ^ 2 + ε)) ∂γ)) :=
          tendsto_integral_of_dominated_convergence
            (fun _ ↦ ((M + 1) ^ 2 + ε) * max |Real.log ε| |Real.log ((M + 1) ^ 2 + ε)|)
            (fun n ↦ by
              have hχ_c : Continuous (fun x : Fin d → ℝ ↦ ∏ j : Fin d, cutoffR R (x j)) :=
                continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_cutoffR R).comp (continuous_apply j)
              have htc : Continuous (truncC2 M) :=
                intervalIntegral.continuous_primitive
                  (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0
              exact (Real.continuous_mul_log.comp
                (((hχ_c.mul (htc.comp (hfn_c2 n).continuous)).pow 2).add
                  continuous_const)).aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ ae_of_all _ fun x ↦ by
              have hb : |(∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)| ≤ M + 1 := by
                rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg
                  fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)]
                exact (mul_le_of_le_one_left (abs_nonneg _)
                  (prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc R (x j)).1)
                    (fun j _ ↦ (cutoffR_mem_Icc R (x j)).2))).trans
                  ((abs_truncC2_le hM (fn n x)).trans (min_le_right _ _))
              have hsq : ((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 ≤
                  (M + 1) ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) hb 2; rwa [sq_abs] at this
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul (by linarith)
                (abs_log_Icc_le hε (by linarith [sq_nonneg ((∏ j : Fin d, cutoffR R (x j)) *
                  truncC2 M (fn n x))]) (by linarith)) (abs_nonneg _) (by positivity))
            (hu_n_t.mono fun x hx ↦ Real.continuous_mul_log.continuousAt.tendsto.comp hx)
        have hL_t : Tendsto (fun n ↦ muEnt γ (fun x ↦
            ((∏ j : Fin d, cutoffR R (x j)) * truncC2 M (fn n x)) ^ 2 + ε))
            atTop (𝓝 (muEnt γ (fun x ↦ (u_R x) ^ 2 + ε))) :=
          hI2.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hI1)
        have hR_t : Tendsto (fun n : ℕ ↦ 2 * (v : ℝ) * ((1 + η) *
            (Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v) *
              ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ) +
            (1 + η⁻¹) * (d : ℝ) * (2 / R) ^ 2 * (M + 1) ^ 2))
            atTop (𝓝 (2 * (v : ℝ) * ((1 + η) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ +
              (1 + η⁻¹) * (d : ℝ) * (2 / R) ^ 2 * (M + 1) ^ 2))) := by
          have hexp : Tendsto (fun n : ℕ ↦
              Real.exp ((d : ℝ) * (2 * R + 1) * (1 / ((n : ℝ) + 1)) / v))
              atTop (𝓝 1) := by
            simpa [Function.comp_def] using
              (Real.continuous_exp.comp
                (((continuous_const.mul continuous_id).div_const (v : ℝ)))).continuousAt (x := 0)
                |>.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [one_mul] using ((hexp.mul tendsto_const_nhds |>.const_mul (1 + η)).add
            tendsto_const_nhds).const_mul (2 * (v : ℝ))
        exact le_of_tendsto_of_tendsto hL_t hR_t (Eventually.of_forall hn_step)
      -- Pass `R → ∞` along `R = n + 1`
      have hχ_pt : ∀ x : Fin d → ℝ,
          Tendsto (fun n : ℕ ↦ (∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x))
            atTop (𝓝 (truncC2 M (f x))) := fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have h1 : ∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j) = 1 :=
          Finset.prod_eq_one fun j _ ↦ cutoffR_eq_one (by positivity)
            (calc |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖x‖ := norm_le_pi_norm x j
              _ ≤ (N : ℝ) := hN
              _ ≤ (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])
        rw [h1, one_mul]
      have hf_asm : AEStronglyMeasurable f γ := hf_mem.aestronglyMeasurable
      have htc : Continuous (truncC2 M) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0
      have hI1 : Tendsto (fun n : ℕ ↦ ∫ x,
          (((∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)) ^ 2 + ε) ∂γ)
          atTop (𝓝 (∫ x, ((truncC2 M (f x)) ^ 2 + ε) ∂γ)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ 2 + ε)
          (fun n ↦ (((((continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_cutoffR ((n : ℝ) + 1)).comp (continuous_apply j)
              ).aestronglyMeasurable.mul
            (htc.comp_aestronglyMeasurable hf_asm)).pow 2).add aestronglyMeasurable_const)))
          (integrable_const _)
          (fun n ↦ ae_of_all _ fun x ↦ by
            have hb : |(∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)| ≤ M + 1 := by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg
                fun j _ ↦ (cutoffR_mem_Icc _ (x j)).1)]
              exact (mul_le_of_le_one_left (abs_nonneg _)
                (prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc _ (x j)).1)
                  (fun j _ ↦ (cutoffR_mem_Icc _ (x j)).2))).trans
                ((abs_truncC2_le hM (f x)).trans (min_le_right _ _))
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have := pow_le_pow_left₀ (abs_nonneg _) hb 2; rw [sq_abs] at this; linarith)
          (ae_of_all _ fun x ↦ ((hχ_pt x).pow 2).add tendsto_const_nhds)
      have hI2 : Tendsto (fun n : ℕ ↦ ∫ x,
          ((((∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)) ^ 2 + ε) *
            Real.log (((∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)) ^ 2 + ε)) ∂γ)
          atTop (𝓝 (∫ x, (((truncC2 M (f x)) ^ 2 + ε) *
            Real.log ((truncC2 M (f x)) ^ 2 + ε)) ∂γ)) :=
        tendsto_integral_of_dominated_convergence
          (fun _ ↦ ((M + 1) ^ 2 + ε) * max |Real.log ε| |Real.log ((M + 1) ^ 2 + ε)|)
          (fun n ↦ Real.continuous_mul_log.comp_aestronglyMeasurable
            ((((continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_cutoffR ((n : ℝ) + 1)).comp (continuous_apply j)
              ).aestronglyMeasurable.mul
            (htc.comp_aestronglyMeasurable hf_asm)).pow 2).add aestronglyMeasurable_const))
          (integrable_const _)
          (fun n ↦ ae_of_all _ fun x ↦ by
            have hb : |(∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)| ≤ M + 1 := by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg
                fun j _ ↦ (cutoffR_mem_Icc _ (x j)).1)]
              exact (mul_le_of_le_one_left (abs_nonneg _)
                (prod_le_one_nn _ (fun j _ ↦ (cutoffR_mem_Icc _ (x j)).1)
                  (fun j _ ↦ (cutoffR_mem_Icc _ (x j)).2))).trans
                ((abs_truncC2_le hM (f x)).trans (min_le_right _ _))
            have hsq : ((∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) * truncC2 M (f x)) ^ 2 ≤
                (M + 1) ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) hb 2; rwa [sq_abs] at this
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (by linarith)
              (abs_log_Icc_le hε
                (by
                  have hsq0 : 0 ≤ ((∏ j : Fin d, cutoffR ((n : ℝ) + 1) (x j)) *
                      truncC2 M (f x)) ^ 2 := sq_nonneg _
                  linarith)
                (by linarith))
              (abs_nonneg _) (by positivity))
          (ae_of_all _ fun x ↦
            Real.continuous_mul_log.continuousAt.tendsto.comp
              (((hχ_pt x).pow 2).add tendsto_const_nhds))
      have hL_t := hI2.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hI1)
      have hR_t : Tendsto (fun n : ℕ ↦ 2 * (v : ℝ) *
          ((1 + η) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ +
            (1 + η⁻¹) * (d : ℝ) * (2 / ((n : ℝ) + 1)) ^ 2 * (M + 1) ^ 2))
          atTop (𝓝 (2 * (v : ℝ) * (1 + η) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (2 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)).pow 2)
        simpa [mul_assoc] using (tendsto_const_nhds.add
          ((h0.const_mul ((1 + η⁻¹) * (d : ℝ))).mul tendsto_const_nhds)).const_mul (2 * (v : ℝ))
      exact le_of_tendsto_of_tendsto hL_t hR_t
        (Eventually.of_forall fun n ↦ hR_step ((n : ℝ) + 1) (by linarith))
    -- Pass `η → 0⁺`
    have hη_t : Tendsto (fun n : ℕ ↦
        2 * (v : ℝ) * (1 + 1 / ((n : ℝ) + 1)) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ)
        atTop (𝓝 (2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ)) := by
      simpa only [add_zero, mul_one] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
          |>.const_mul (2 * (v : ℝ))).mul
          (tendsto_const_nhds (x := ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ))
    exact ge_of_tendsto hη_t (Eventually.of_forall fun n : ℕ ↦ hη_step (1 / ((n : ℝ) + 1))
      (one_div_pos.mpr (Nat.cast_add_one_pos n)))
  -- Step 2: Pass `ε → 0⁺` for fixed `M ≥ 0`
  have hM_step : ∀ M : ℝ, 0 ≤ M →
      muEnt γ (fun x ↦ (truncC2 M (f x)) ^ 2) ≤
        2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ := fun M hM ↦ by
    have htc : Continuous (truncC2 M) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_truncC2' M).intervalIntegrable a b) 0
    have hf_asm := hf_mem.aestronglyMeasurable
    have hI1 : Tendsto (fun n : ℕ ↦ ∫ x, ((truncC2 M (f x)) ^ 2 + 1 / ((n : ℝ) + 1)) ∂γ)
        atTop (𝓝 (∫ x, (truncC2 M (f x)) ^ 2 ∂γ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ 2 + 1)
        (fun n ↦ ((htc.comp_aestronglyMeasurable hf_asm).pow 2).add aestronglyMeasurable_const)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun x ↦ by
          have hb : (truncC2 M (f x)) ^ 2 ≤ (M + 1) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _)
              ((abs_truncC2_le hM (f x)).trans (min_le_right _ _)) 2
            rwa [sq_abs] at this
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
        (ae_of_all _ fun x ↦ by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := (truncC2 M (f x)) ^ 2)).add
              tendsto_one_div_add_atTop_nhds_zero_nat)
    let BL : ℝ := max (Real.exp (-1)) (((M + 1) ^ 2 + 1) * |Real.log ((M + 1) ^ 2 + 1)|)
    have hI2 : Tendsto (fun n : ℕ ↦ ∫ x,
        (((truncC2 M (f x)) ^ 2 + 1 / ((n : ℝ) + 1)) *
          Real.log ((truncC2 M (f x)) ^ 2 + 1 / ((n : ℝ) + 1))) ∂γ)
        atTop (𝓝 (∫ x, ((truncC2 M (f x)) ^ 2 * Real.log ((truncC2 M (f x)) ^ 2)) ∂γ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ BL)
        (fun n ↦ Real.continuous_mul_log.comp_aestronglyMeasurable
          (((htc.comp_aestronglyMeasurable hf_asm).pow 2).add aestronglyMeasurable_const))
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun x ↦ by
          set s := (truncC2 M (f x)) ^ 2 + 1 / ((n : ℝ) + 1)
          have hs_p : 0 < s := by positivity
          have hs_le : s ≤ (M + 1) ^ 2 + 1 := by
            have hb : (truncC2 M (f x)) ^ 2 ≤ (M + 1) ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _)
                ((abs_truncC2_le hM (f x)).trans (min_le_right _ _)) 2
              rwa [sq_abs] at this
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · have hlo : -Real.exp (-1) ≤ s * Real.log s := by
              have h2 := Real.log_le_sub_one_of_pos (show 0 < (s * Real.exp 1)⁻¹ by positivity)
              rw [Real.log_inv, Real.log_mul hs_p.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
              have hmul := mul_le_mul_of_nonneg_left
                (show -Real.log s ≤ (s * Real.exp 1)⁻¹ by linarith) hs_p.le
              have hcancel : s * (s * Real.exp 1)⁻¹ = Real.exp (-1) := by
                rw [Real.exp_neg]; field_simp [hs_p.ne', (Real.exp_pos 1).ne']
              linarith
            linarith [le_max_left (Real.exp (-1))
              (((M + 1) ^ 2 + 1) * |Real.log ((M + 1) ^ 2 + 1)|)]
          · by_cases hs1 : s ≤ 1
            · exact (mul_nonpos_of_nonneg_of_nonpos hs_p.le (Real.log_nonpos hs_p.le hs1)).trans
                (by positivity)
            · push Not at hs1
              have : s * Real.log s ≤ ((M + 1) ^ 2 + 1) * |Real.log ((M + 1) ^ 2 + 1)| :=
                mul_le_mul hs_le ((Real.log_le_log hs_p hs_le).trans (le_abs_self _))
                  (Real.log_nonneg hs1.le) (by positivity)
              exact this.trans (le_max_right _ _))
        (ae_of_all _ fun x ↦ by
          have ht : Tendsto (fun n : ℕ ↦ (truncC2 M (f x)) ^ 2 + 1 / ((n : ℝ) + 1))
              atTop (𝓝 ((truncC2 M (f x)) ^ 2)) := by
            simpa only [add_zero] using
              (tendsto_const_nhds (x := (truncC2 M (f x)) ^ 2)).add
                tendsto_one_div_add_atTop_nhds_zero_nat
          exact Real.continuous_mul_log.continuousAt.tendsto.comp ht)
    have hL_t := hI2.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hI1)
    exact le_of_tendsto hL_t (Eventually.of_forall fun n ↦
      hstep_m M (1 / ((n : ℝ) + 1)) hM (by positivity))
  -- Step 3: Pass `M → ∞` via DCT for `∫ (ψ_M f)²` and Fatou on `s log s + e⁻¹ ≥ 0`
  have hfM_tend : ∀ x, Tendsto (fun n : ℕ ↦ (truncC2 (n : ℝ) (f x)) ^ 2) atTop (𝓝 ((f x) ^ 2)) :=
    fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |f x|
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [truncC2_eq_self (hN.trans (Nat.cast_le.mpr hn))]
  have hI1_M : Tendsto (fun n : ℕ ↦ ∫ x, (truncC2 (n : ℝ) (f x)) ^ 2 ∂γ)
      atTop (𝓝 (∫ x, (f x) ^ 2 ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (f x) ^ 2)
      (fun n ↦ (((intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_truncC2' (n : ℝ)).intervalIntegrable a b) 0)
        |>.comp_aestronglyMeasurable hf_mem.aestronglyMeasurable).pow 2))
      hf_sq_int
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_truncC2_le (Nat.cast_nonneg n) (f x)).trans (min_le_left _ _)) 2)
      (ae_of_all _ hfM_tend)
  have hmul_log_lb : ∀ s : ℝ, 0 ≤ s → 0 ≤ s * Real.log s + Real.exp (-1) := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0; rw [zero_mul, zero_add]; exact (Real.exp_pos _).le
    · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (s * Real.exp 1)⁻¹ by positivity)
      rw [Real.log_inv, Real.log_mul hsp.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
      have hm := mul_le_mul_of_nonneg_left (show -Real.log s ≤ (s * Real.exp 1)⁻¹ + 1 - 1 by
        linarith) hsp.le
      have : s * ((s * Real.exp 1)⁻¹ + 1 - 1) = Real.exp (-1) := by
        rw [Real.exp_neg]; field_simp [hsp.ne', (Real.exp_pos 1).ne']; ring
      linarith
  let RHS : ℝ := 2 * (v : ℝ) * ∑ i : Fin d, ∫ x, (g i x) ^ 2 ∂γ
  have hfatou_step : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((truncC2 (n : ℝ) (f x)) ^ 2 *
        Real.log ((truncC2 (n : ℝ) (f x)) ^ 2) + Real.exp (-1)) ∂γ ≤
      ENNReal.ofReal (RHS + (∫ x, (truncC2 (n : ℝ) (f x)) ^ 2 ∂γ) *
        Real.log (∫ x, (truncC2 (n : ℝ) (f x)) ^ 2 ∂γ) + Real.exp (-1)) := fun n ↦ by
    have htc : Continuous (truncC2 (n : ℝ)) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_truncC2' (n : ℝ)).intervalIntegrable a b) 0
    have hint_n : Integrable (fun x ↦ (truncC2 (n : ℝ) (f x)) ^ 2 *
        Real.log ((truncC2 (n : ℝ) (f x)) ^ 2) + Real.exp (-1)) γ := by
      let B := (n : ℝ) + 1
      have hlog_bd : ∀ x, |(truncC2 (n : ℝ) (f x)) ^ 2 *
          Real.log ((truncC2 (n : ℝ) (f x)) ^ 2)| ≤
          max (Real.exp (-1)) (B ^ 2 * |Real.log (B ^ 2)|) := fun x ↦ by
        set s := (truncC2 (n : ℝ) (f x)) ^ 2
        have hs_nn : 0 ≤ s := sq_nonneg _
        have hs_le : s ≤ B ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _)
            ((abs_truncC2_le (Nat.cast_nonneg n) (f x)).trans (min_le_right _ _)) 2
          rwa [sq_abs] at this
        rw [abs_le]; constructor
        · linarith [hmul_log_lb s hs_nn, le_max_left (Real.exp (-1)) (B ^ 2 * |Real.log (B ^ 2)|)]
        · by_cases hs1 : s ≤ 1
          · exact (mul_nonpos_of_nonneg_of_nonpos hs_nn (Real.log_nonpos hs_nn hs1)).trans
              (by positivity)
          · push Not at hs1
            exact (mul_le_mul hs_le ((Real.log_le_log (by linarith) hs_le).trans (le_abs_self _))
              (Real.log_nonneg hs1.le) (by positivity)).trans (le_max_right _ _)
      refine (integrable_const _).mono'
        ((Real.continuous_mul_log.comp_aestronglyMeasurable
          ((htc.comp_aestronglyMeasurable hf_mem.aestronglyMeasurable).pow 2)).add
          aestronglyMeasurable_const)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans
            (add_le_add (hlog_bd x) (by rw [abs_of_pos (Real.exp_pos _)])))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_of_all _ fun x ↦ hmul_log_lb _ (sq_nonneg _))]
    have hlog_int : Integrable (fun x ↦ (truncC2 (n : ℝ) (f x)) ^ 2 *
        Real.log ((truncC2 (n : ℝ) (f x)) ^ 2)) γ :=
      (hint_n.sub (integrable_const (Real.exp (-1)))).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hadd := integral_add hlog_int (integrable_const (Real.exp (-1)))
    rw [integral_const, probReal_univ, one_smul] at hadd
    have hlsi_n := hM_step (n : ℝ) (Nat.cast_nonneg n)
    unfold muEnt at hlsi_n
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlint_lim : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2 * Real.log ((f x) ^ 2) + Real.exp (-1)) ∂γ ≤
      ENNReal.ofReal (RHS + (∫ x, (f x) ^ 2 ∂γ) *
        Real.log (∫ x, (f x) ^ 2 ∂γ) + Real.exp (-1)) := by
    have hfatou : ∫⁻ x, Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((truncC2 (n : ℝ) (f x)) ^ 2 *
          Real.log ((truncC2 (n : ℝ) (f x)) ^ 2) + Real.exp (-1))) atTop ∂γ ≤
        Filter.liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((truncC2 (n : ℝ) (f x)) ^ 2 *
          Real.log ((truncC2 (n : ℝ) (f x)) ^ 2) + Real.exp (-1)) ∂γ) atTop :=
      lintegral_liminf_le' fun n ↦
        (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          ((Real.continuous_mul_log.comp_aestronglyMeasurable
            (((intervalIntegral.continuous_primitive
              (fun a b ↦ (continuous_truncC2' (n : ℝ)).intervalIntegrable a b) 0)
              |>.comp_aestronglyMeasurable hf_mem.aestronglyMeasurable).pow 2)).add
            aestronglyMeasurable_const)).aemeasurable
    have hlim_pt : ∀ x, ENNReal.ofReal ((f x) ^ 2 * Real.log ((f x) ^ 2) + Real.exp (-1)) =
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((truncC2 (n : ℝ) (f x)) ^ 2 *
          Real.log ((truncC2 (n : ℝ) (f x)) ^ 2) + Real.exp (-1))) atTop := fun x ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_mul_log.continuousAt.tendsto.comp (hfM_tend x)).add
          tendsto_const_nhds)).liminf_eq.symm
    have hRHS_t : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (RHS +
        (∫ x, (truncC2 (n : ℝ) (f x)) ^ 2 ∂γ) * Real.log (∫ x, (truncC2 (n : ℝ) (f x)) ^ 2 ∂γ) +
        Real.exp (-1))) atTop
        (𝓝 (ENNReal.ofReal (RHS + (∫ x, (f x) ^ 2 ∂γ) *
          Real.log (∫ x, (f x) ^ 2 ∂γ) + Real.exp (-1)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.add (Real.continuous_mul_log.continuousAt.tendsto.comp hI1_M)).add
          tendsto_const_nhds)
    rw [lintegral_congr hlim_pt]
    exact hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall hfatou_step)).trans_eq
      hRHS_t.liminf_eq)
  have hint_shift : Integrable
      (fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2) + Real.exp (-1)) γ :=
    ⟨(Real.continuous_mul_log.comp_aestronglyMeasurable
        (hf_mem.aestronglyMeasurable.pow 2)).add aestronglyMeasurable_const, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ hmul_log_lb _ (sq_nonneg _))]
      exact lt_of_le_of_lt hlint_lim ENNReal.ofReal_lt_top⟩
  have hint_log : Integrable (fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) γ :=
    (hint_shift.sub (integrable_const (Real.exp (-1)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  refine ⟨hint_log, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_shift
    (ae_of_all _ fun x ↦ hmul_log_lb _ (sq_nonneg _))] at hlint_lim
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_lim
  have hnn_l : 0 ≤ ∫ x, ((f x) ^ 2 * Real.log ((f x) ^ 2) + Real.exp (-1)) ∂γ :=
    integral_nonneg fun x ↦ hmul_log_lb _ (sq_nonneg _)
  have hnn_r : 0 ≤ RHS + (∫ x, (f x) ^ 2 ∂γ) * Real.log (∫ x, (f x) ^ 2 ∂γ) + Real.exp (-1) := by
    have hRHS_nn : 0 ≤ RHS := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [hmul_log_lb (∫ x, (f x) ^ 2 ∂γ) (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [ENNReal.toReal_ofReal hnn_l, ENNReal.toReal_ofReal hnn_r] at hreal
  have hadd := integral_add hint_log (integrable_const (Real.exp (-1)))
  rw [integral_const, probReal_univ, one_smul] at hadd
  unfold muEnt; linarith

/-- **Full 1D `H¹(γ_v)` Gross (1975) Gaussian Log-Sobolev Inequality** (all `v > 0`):
immediate `d = 1` corollary of `gaussian_gross_lsi_pi_h1`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (1D Gross Gaussian log-Sobolev inequality in H¹(γ_v), all v > 0)"
  (relation := adapted)]
theorem gaussian_gross_lsi_1d_h1 {v : ℝ≥0} (hv : 0 < v) {f g : ℝ → ℝ}
    (hf_mem : MemLp f 2 (gaussianReal 0 v))
    (hg_mem : MemLp g 2 (gaussianReal 0 v))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x ∂volume = -∫ x, g x * φ x ∂volume) :
    Integrable (fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) (gaussianReal 0 v) ∧
    muEnt (gaussianReal 0 v) (fun x ↦ (f x) ^ 2) ≤
      2 * (v : ℝ) * ∫ x, (g x) ^ 2 ∂(gaussianReal 0 v) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp_γ : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 v)
      (gaussianReal 0 v) := measurePreserving_funUnique (gaussianReal 0 v) (Fin 1)
  have hmp_v : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ)
  have hres := gaussian_gross_lsi_pi_h1 1 hv (f := f ∘ e) (g := fun _ ↦ g ∘ e)
    (hf_mem.comp_measurePreserving hmp_γ) (fun _ ↦ hg_mem.comp_measurePreserving hmp_γ)
    (fun i φ hφc hφs ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      let ψ : ℝ → ℝ := φ ∘ e.symm
      have hψc : ContDiff ℝ 1 ψ := hφc.comp (by
        exact (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.contDiff)
      have hψs : HasCompactSupport ψ :=
        hφs.comp_homeomorph (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toHomeomorph
      have hd : ∀ x : Fin 1 → ℝ, fderiv ℝ φ x (Pi.single 0 1) = deriv ψ (e x) := fun x ↦ by
        have hcomp : φ = ψ ∘ e := funext fun y ↦ by
          dsimp only [ψ, Function.comp_def]; rw [e.symm_apply_apply]
        have hlin : HasDerivAt (fun t : ℝ ↦ Function.update x 0 t) (Pi.single 0 1) (x 0) := by
          rw [hasDerivAt_pi]; intro j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          exact ((hasDerivAt_id (x 0)).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ Function.update_self 0 y x)).congr_deriv
            (by simp [Pi.single_eq_same])
        have hup : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
        have h1 := ((by
          rw [hup]; exact hφc.differentiable one_ne_zero x : DifferentiableAt ℝ φ
            (Function.update x 0 (x 0))).hasFDerivAt.comp_hasDerivAt (x 0) hlin)
        rw [hup] at h1
        have h2 : (φ ∘ Function.update x 0) = ψ := funext fun t ↦ by
          dsimp only [Function.comp_def]; rw [hcomp]; dsimp only [Function.comp_def, e]
          have he_up : e (Function.update x 0 t) = t := by
            change Function.update x 0 t 0 = t
            exact Function.update_self (0 : Fin 1) t x
          exact congrArg ψ he_up
        rw [h2] at h1; exact h1.deriv.symm
      have hL : ∫ x, (f ∘ e) x * fderiv ℝ φ x (Pi.single 0 1) ∂volume =
          ∫ y, f y * deriv ψ y ∂volume := by
        rw [← hmp_v.integral_comp' (fun y ↦ f y * deriv ψ y)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Function.comp_def]; rw [hd x])
      have hR : ∫ x, (g ∘ e) x * φ x ∂volume = ∫ y, g y * ψ y ∂volume := by
        rw [← hmp_v.integral_comp' (fun y ↦ g y * ψ y)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only [ψ, Function.comp_def]; rw [e.symm_apply_apply])
      rw [hL, hR]; exact hweak ψ hψc hψs)
  refine ⟨?_, ?_⟩
  · have h := hres.1
    exact (hmp_γ.symm e).integrable_comp_of_integrable h |>.congr (ae_of_all _ fun y ↦ by
      dsimp only [Function.comp_def]; rw [e.apply_symm_apply])
  · have hL : muEnt (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 v) (fun x ↦ (f (e x)) ^ 2) =
        muEnt (gaussianReal 0 v) (fun y ↦ (f y) ^ 2) := by
      unfold muEnt
      rw [hmp_γ.integral_comp' (fun y ↦ (f y) ^ 2 * Real.log ((f y) ^ 2)),
        hmp_γ.integral_comp' (fun y ↦ (f y) ^ 2)]
    have hR : ∫ x, (g (e x)) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 v) =
        ∫ y, (g y) ^ 2 ∂(gaussianReal 0 v) :=
      hmp_γ.integral_comp' (fun y ↦ (g y) ^ 2)
    simpa [hL, hR] using hres.2

/-- **1D Lipschitz Gross (1975) Gaussian Log-Sobolev Inequality** (all `v > 0`):
for ANY globally `K`-Lipschitz `f : ℝ → ℝ`, `f² log f²` is `γ_v`-integrable and
`muEnt γ_v (f²) ≤ 2 * v * ∫ (deriv f x)² ∂γ_v ≤ 2 * v * K²`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 1 (Sharp 1D Lipschitz Gross Gaussian log-Sobolev inequality, all v > 0)"
  (relation := adapted)]
theorem gaussian_gross_lsi_1d_lip {v K : ℝ≥0} (hv : 0 < v) {f : ℝ → ℝ}
    (hLip : LipschitzWith K f) :
    let γ := gaussianReal 0 v
    Integrable (fun x ↦ (f x) ^ 2 * Real.log ((f x) ^ 2)) γ ∧
    muEnt γ (fun x ↦ (f x) ^ 2) ≤ 2 * (v : ℝ) * ∫ x, (deriv f x) ^ 2 ∂γ ∧
    muEnt γ (fun x ↦ (f x) ^ 2) ≤ 2 * (v : ℝ) * (K : ℝ) ^ 2 := by
  intro γ
  have hf_mem : MemLp f 2 γ := by
    have hlin : MemLp (fun x : ℝ ↦ |f 0| + (K : ℝ) * |x|) 2 γ :=
      (memLp_const |f 0|).add ((memLp_id_gaussianReal 2 (μ := 0) (v := v)).norm.const_mul (K : ℝ))
    refine hlin.mono' hLip.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 := hLip.dist_le_mul x 0
    simp only [Real.dist_eq, sub_zero] at h1
    rw [Real.norm_eq_abs]
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ (K : ℝ) * |x| + |f 0| := by linarith
      _ = |f 0| + (K : ℝ) * |x| := by ring
  have hd_bd : ∀ x, |deriv f x| ≤ (K : ℝ) := fun x ↦ by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (f := f) (x₀ := x) hLip
  have hd_mem : MemLp (deriv f) 2 γ :=
    MemLp.of_bound (measurable_deriv f).aestronglyMeasurable (K : ℝ)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hd_bd x)
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, f x * deriv φ x ∂volume = -∫ x, deriv f x * φ x ∂volume := fun φ hφc hφs ↦ by
    obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall (0 : ℝ)
    set a := -(max R 0 + 1); set b := max R 0 + 1
    have hφ_out : ∀ x, x ∉ Set.Ioo a b → φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hm := hR (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hx ⟨by linarith [(abs_le.mp hm).1, le_max_left R 0],
        by linarith [(abs_le.mp hm).2, le_max_left R 0]⟩
    have hφ'_out : ∀ x, x ∉ Set.Ioo a b → deriv φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hm := hR (tsupport_deriv_subset (subset_tsupport _ hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hx ⟨by linarith [(abs_le.mp hm).1, le_max_left R 0],
        by linarith [(abs_le.mp hm).2, le_max_left R 0]⟩
    have hab : a ≤ b := by dsimp only [a, b]; linarith [le_max_right R 0]
    have hfac := hLip.lipschitzOnWith (s := Set.uIcc a b) |>.absolutelyContinuousOnInterval
    have hφac := hφc.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
    have hibp := hfac.integral_deriv_mul_eq_sub hφac
    rw [hφ_out b (by simp), hφ_out a (by simp)] at hibp; simp only [mul_zero, sub_self] at hibp
    have hL : ∫ x, f x * deriv φ x ∂volume = ∫ x in a..b, f x * deriv φ x := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem hx]
        · dsimp only; rw [Set.indicator_of_notMem hx,
            hφ'_out x (fun h ↦ hx ⟨h.1, h.2.le⟩), mul_zero])
    have hR' : ∫ x, deriv f x * φ x ∂volume = ∫ x in a..b, deriv f x * φ x := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem hx]
        · dsimp only; rw [Set.indicator_of_notMem hx,
            hφ_out x (fun h ↦ hx ⟨h.1, h.2.le⟩), mul_zero])
    have hadd := intervalIntegral.integral_add
      (a := a) (b := b) (μ := volume)
      (f := fun x ↦ deriv f x * φ x) (g := fun x ↦ f x * deriv φ x)
      (by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
          hφc.continuous.continuousOn
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (K : ℝ) * max C 0)).mono'
          ((measurable_deriv f).mul hφc.continuous.measurable).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hφx : |φ x| ≤ max C 0 :=
              (show |φ x| ≤ C by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2⟩).trans
                (le_max_left _ _)
            exact mul_le_mul (hd_bd x) hφx (abs_nonneg _) (NNReal.coe_nonneg K)))
      ((hLip.continuous.mul (hφc.continuous_deriv le_rfl)).intervalIntegrable a b)
    rw [hL, hR']; linarith [hibp, hadd]
  obtain ⟨hint, hlsi⟩ := gaussian_gross_lsi_1d_h1 hv hf_mem hd_mem hweak
  refine ⟨hint, hlsi, hlsi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  calc ∫ x, (deriv f x) ^ 2 ∂γ
      ≤ ∫ _x, (K : ℝ) ^ 2 ∂γ :=
        integral_mono hd_mem.integrable_sq (integrable_const _) fun x ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_bd x) 2
    _ = (K : ℝ) ^ 2 := by rw [integral_const, probReal_univ, one_smul]

end OptimizationDynamics.Probability.GrossGaussianLSI
