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
open scoped ENNReal NNReal BigOperators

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
`(a² log a² + b² log b²) / 2 - ((a² + b²) / 2) log ((a² + b²) / 2) ≤ (a - b)² / 2`. -/
@[main_result, cite kallenberg2021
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

/-- **Dimension-free Gross LSI on the symmetric discrete hypercube `Fin n → Bool`**. -/
@[main_result, cite kallenberg2021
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
`∫ x * h x ∂(gaussianReal 0 1) = ∫ h' x ∂(gaussianReal 0 1)` for bounded `h, h'`. -/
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

/-- **Gross (1975) 1D Gaussian Log-Sobolev Inequality** (Bakry–Émery OU heat-flow proof). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gross 1D Gaussian log-Sobolev inequality)" (relation := adapted)]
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

/-- **Scaled 1D Gross Gaussian LSI** on `gaussianReal 0 v` (`v > 0`): sharp constant `2 * v`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Scaled 1D Gross Gaussian log-Sobolev inequality)" (relation := adapted)]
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

/-- **Dimension-free `d`-D Gross (1975) Gaussian Log-Sobolev Inequality** (ALL `d : ℕ`, `v > 0`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dimension-free d-dimensional Gross Gaussian log-Sobolev inequality)"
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

/-- **Dimension-free Borell–TIS Gaussian concentration tail inequality** (ALL `d : ℕ`, `v > 0`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dimension-free Borell–TIS Gaussian concentration inequality)"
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

/-- **Dimension-free Gaussian Talagrand `T₁` transport-entropy inequality** (ALL `d : ℕ`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dimension-free Gaussian Talagrand T₁ inequality)" (relation := adapted)]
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

/-- **Dimension-free `d`-D Gaussian Poincaré inequality** (sharp constant `v`, ALL `d : ℕ`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dimension-free Gaussian Poincaré inequality)" (relation := adapted)]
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

end OptimizationDynamics.Probability.GrossGaussianLSI
