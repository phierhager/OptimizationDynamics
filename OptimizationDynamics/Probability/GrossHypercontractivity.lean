/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GrossGaussianLSI
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.BrezisLiebAndYoung
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Gross (1975) Equivalence, Bonami–Beckner & Nelson (1973) OU Hypercontractivity

Builds directly on `GrossGaussianLSI.lean` (`1845fbf`), `EntropyTensorizationAndHerbst.lean`
(`ce27d4d`), and `BrezisLiebAndYoung.minkowski_lintegral_le` (`c97e8ca`)
([kallenberg2021], Chapter 27):

1. **Abstract Gross (1975) ODE Equivalence Theorem (ANY `c > 0`, `1 < p ≤ q < ∞`):**
   - `gross_hypercontractivity_of_lsi`: `LSI(c)` along `q(t) = 1 + (p - 1) e^{2 t / c}` yields
     `(M T)^{1/q(T)} ≤ (M 0)^{1/p}`.
   - `gross_lsi_of_hypercontractivity`: converse recovering `ent0 ≤ 2 c E0` at `t = 0⁺`.
2. **Bonami–Beckner Hypercontractivity on `Fin n → Bool` (ALL `n`, `1 < p ≤ q < ∞`):**
   - `two_point_gross_lemma`: Gross (1975) Lemma 2.2 via Cauchy–Schwarz / FTC.
   - `boolNoisePair_hypercontractive`: sharp 2-point bound for `0 ≤ ρ ≤ √((p - 1) / (q - 1))`.
   - `bonami_beckner_hypercontractivity`: full `n`-D hypercontractivity for arbitrary `f` via
     `minkowski_lintegral_le`.
   - `walshChar`, `boolNoiseOp_walshChar`, `bonami_beckner_l4_l2_degree`: `‖f‖₄ ≤ 3^{k/2} ‖f‖₂`.
3. **Nelson (1973) 1D & `d`-D Ornstein–Uhlenbeck Hypercontractivity (`gaussianReal 0 1`):**
   - `nelson_ou_hypercontractivity_1d`: sharp 1D bound for `e^{-2 t} ≤ (p - 1) / (q - 1)`.
   - `ouSemigroupPi` & `nelson_ou_hypercontractivity_pi`: dimension-free `d`-D tensorization via
     `minkowski_lintegral_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
open OptimizationDynamics.Probability.GrossGaussianLSI
open OptimizationDynamics.Foundations.MeasureTheory.BrezisLiebAndYoung
open scoped ENNReal NNReal BigOperators

set_option linter.style.longFile 4300

namespace OptimizationDynamics.Probability.GrossHypercontractivity

/-! ### Private reusable helpers -/

private lemma integrable_abs_std_gauss : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))).mono'
    continuous_abs.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]; dsimp only [Pi.add_apply]
      simp only [one_mul, neg_one_mul]
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; linarith [Real.add_one_le_exp z, Real.exp_pos (-z)]
      · rw [abs_of_nonpos hz]; linarith [Real.add_one_le_exp (-z), Real.exp_pos z])

private lemma rpow_le_max_endpoints {x a b α : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with h | h
  · exact (Real.rpow_le_rpow (lt_of_lt_of_le ha hlo).le hhi h).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo h).trans (le_max_left _ _)

private lemma bdd_rpow_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hbd : ∀ x, a ≤ g x ∧ g x ≤ b) : Integrable (fun x ↦ (g x) ^ r) μ :=
  (integrable_const (b ^ r)).mono' (hg.pow_const r).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      have hx : 0 < g x := lt_of_lt_of_le ha (hbd x).1
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
      exact Real.rpow_le_rpow hx.le (hbd x).2 hr)

private lemma abs_log_le_max {x a b : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    |Real.log x| ≤ max |Real.log a| |Real.log b| :=
  abs_le.mpr ⟨by linarith [Real.log_le_log ha hlo, neg_abs_le (Real.log a),
      le_max_left |Real.log a| |Real.log b|],
    by linarith [Real.log_le_log (lt_of_lt_of_le ha hlo) hhi, le_abs_self (Real.log b),
      le_max_right |Real.log a| |Real.log b|]⟩

private lemma bdd_int_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma avg_Icc_of_bd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) {a b : ℝ}
    (hbd : ∀ x, a ≤ g x ∧ g x ≤ b) : a ≤ ∫ x, g x ∂μ ∧ ∫ x, g x ∂μ ≤ b :=
  ⟨(by simp : ∫ _x, a ∂μ = a) ▸ integral_mono (integrable_const a) hg fun x ↦ (hbd x).1,
   (integral_mono hg (integrable_const b) fun x ↦ (hbd x).2).trans_eq (by simp)⟩

private lemma e_symm_zero {k : ℕ} (a : ℝ) (w : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (a, w) 0 = a :=
  congrArg Prod.fst
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).apply_symm_apply (a, w))

private lemma e_symm_succ {k : ℕ} (a : ℝ) (w : Fin k → ℝ) (i : Fin k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (a, w) i.succ = w i :=
  congrFun (congrArg Prod.snd
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).apply_symm_apply _)) i

private lemma lp_norm_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_m : Measurable g) {a b : ℝ} (ha : 0 < a)
    (hg_bd : ∀ x, a ≤ g x ∧ g x ≤ b) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (∫ x, (g x) ^ r ∂μ) ^ (1 / r) ≤ (∫ x, (g x) ^ s ∂μ) ^ (1 / s) := by
  have hθ : 1 ≤ s / r := (one_le_div hr).mpr hrs; have hsr : 0 < s := lt_of_lt_of_le hr hrs
  have hi_r := bdd_rpow_int μ hg_m ha hr.le hg_bd
  have hi_s := bdd_rpow_int μ hg_m ha hsr.le hg_bd
  have hpos_r : 0 < ∫ x, (g x) ^ r ∂μ := by
    calc 0 < a ^ r := Real.rpow_pos_of_pos ha r
      _ = ∫ _x, a ^ r ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi_r fun x ↦
          Real.rpow_le_rpow ha.le (hg_bd x).1 hr.le
  have hcvx : (∫ x, (g x) ^ r ∂μ) ^ (s / r) ≤ ∫ x, (g x) ^ s ∂μ := by
    have hj := (convexOn_rpow hθ).map_integral_le
      (Real.continuous_rpow_const (by linarith : 0 ≤ s / r)).continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le ha (hg_bd x).1) r).le)
      hi_r (hi_s.congr (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_def]; rw [← Real.rpow_mul (lt_of_lt_of_le ha (hg_bd x).1).le]
        congr 1; field_simp [hr.ne']))
    refine hj.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (lt_of_lt_of_le ha (hg_bd x).1).le]; congr 1; field_simp [hr.ne']
  calc (∫ x, (g x) ^ r ∂μ) ^ (1 / r)
      = ((∫ x, (g x) ^ r ∂μ) ^ (s / r)) ^ (1 / s) := by
        rw [← Real.rpow_mul hpos_r.le]; congr 1; field_simp [hr.ne', hsr.ne']
    _ ≤ (∫ x, (g x) ^ s ∂μ) ^ (1 / s) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hpos_r _).le hcvx (by positivity)

private lemma minkowski_real_rpow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : β → α → ℝ} (hgm : Measurable (Function.uncurry g)) {B p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hB : 0 ≤ B) (hnn : ∀ b a, 0 ≤ g b a) (hbd : ∀ b a, g b a ≤ B) :
    Integrable (fun a ↦ (∫ b, g b a ^ p ∂ν) ^ (q / p)) μ ∧
    Integrable (fun b ↦ (∫ a, g b a ^ q ∂μ) ^ (p / q)) ν ∧
    (∫ a, (∫ b, g b a ^ p ∂ν) ^ (q / p) ∂μ) ^ (p / q) ≤
      ∫ b, (∫ a, g b a ^ q ∂μ) ^ (p / q) ∂ν := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq; have hBp : 0 ≤ B := hB
  have hgp_a : ∀ a, Integrable (fun b ↦ g b a ^ p) ν := fun a ↦
    bdd_int_abs ν ((hgm.comp (measurable_id.prodMk measurable_const)).pow_const p) fun b ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hnn b a) _)]
      exact Real.rpow_le_rpow (hnn b a) (hbd b a) hp.le
  have hgq_b : ∀ b, Integrable (fun a ↦ g b a ^ q) μ := fun b ↦
    bdd_int_abs μ ((hgm.comp (measurable_const.prodMk measurable_id)).pow_const q) fun a ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hnn b a) _)]
      exact Real.rpow_le_rpow (hnn b a) (hbd b a) hq.le
  have hL_i : Integrable (fun a ↦ (∫ b, g b a ^ p ∂ν) ^ (q / p)) μ := by
    have hm_sw : Measurable (Function.uncurry fun a b ↦ g b a ^ p) :=
      (hgm.pow_const p).comp measurable_swap
    refine (integrable_const (B ^ q)).mono'
      (hm_sw.stronglyMeasurable.integral_prod_right.measurable.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        have hn : 0 ≤ ∫ b, g b a ^ p ∂ν := integral_nonneg fun b ↦ Real.rpow_nonneg (hnn b a) p
        have hle : ∫ b, g b a ^ p ∂ν ≤ B ^ p :=
          (integral_mono (hgp_a a) (integrable_const (B ^ p)) fun b ↦
            Real.rpow_le_rpow (hnn b a) (hbd b a) hp.le).trans_eq (by simp)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn _)]
        exact (Real.rpow_le_rpow hn hle (by positivity)).trans_eq
          (by rw [← Real.rpow_mul hBp, mul_div_cancel₀ q hp.ne']))
  have hR_i : Integrable (fun b ↦ (∫ a, g b a ^ q ∂μ) ^ (p / q)) ν :=
    (integrable_const (B ^ p)).mono'
      ((hgm.pow_const q).stronglyMeasurable.integral_prod_right.measurable.pow_const _
        ).aestronglyMeasurable
      (ae_of_all _ fun b ↦ by
        have hn : 0 ≤ ∫ a, g b a ^ q ∂μ := integral_nonneg fun a ↦ Real.rpow_nonneg (hnn b a) q
        have hle : ∫ a, g b a ^ q ∂μ ≤ B ^ q :=
          (integral_mono (hgq_b b) (integrable_const (B ^ q)) fun a ↦
            Real.rpow_le_rpow (hnn b a) (hbd b a) hq.le).trans_eq (by simp)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn _)]
        exact (Real.rpow_le_rpow hn hle (by positivity)).trans_eq
          (by rw [← Real.rpow_mul hBp, mul_div_cancel₀ p hq.ne']))
  have hm := minkowski_lintegral_le (μ := μ) (ν := ν) (p := q / p)
    ((one_le_div hp).mpr hpq) (F := fun a b ↦ ENNReal.ofReal (g b a ^ p))
    (((hgm.comp measurable_swap).pow_const p).ennreal_ofReal).aemeasurable
  have hl : (∫⁻ a, (∫⁻ b, ENNReal.ofReal (g b a ^ p) ∂ν) ^ (q / p) ∂μ) ^ (1 / (q / p)) =
      ENNReal.ofReal ((∫ a, (∫ b, g b a ^ p ∂ν) ^ (q / p) ∂μ) ^ (p / q)) := by
    have hp_nn : ∀ a, 0 ≤ ∫ b, g b a ^ p ∂ν := fun a ↦
      integral_nonneg fun b ↦ Real.rpow_nonneg (hnn b a) p
    rw [lintegral_congr fun a ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hgp_a a)
                (ae_of_all _ fun b ↦ Real.rpow_nonneg (hnn b a) p),
            ENNReal.ofReal_rpow_of_nonneg (hp_nn a) (by positivity)],
      ← ofReal_integral_eq_lintegral_ofReal hL_i
          (ae_of_all _ fun a ↦ Real.rpow_nonneg (hp_nn a) _),
      ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun a ↦ Real.rpow_nonneg (hp_nn a) _) (by positivity), one_div_div]
  have hr : ∫⁻ b, (∫⁻ a, ENNReal.ofReal (g b a ^ p) ^ (q / p) ∂μ) ^ (1 / (q / p)) ∂ν =
      ENNReal.ofReal (∫ b, (∫ a, g b a ^ q ∂μ) ^ (p / q) ∂ν) := by
    have hq_nn : ∀ b, 0 ≤ ∫ a, g b a ^ q ∂μ := fun b ↦
      integral_nonneg fun a ↦ Real.rpow_nonneg (hnn b a) q
    rw [lintegral_congr fun b ↦ by
          rw [lintegral_congr fun a ↦ by
                rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hnn b a) p) (by positivity),
                  ← Real.rpow_mul (hnn b a), mul_div_cancel₀ q hp.ne'],
            ← ofReal_integral_eq_lintegral_ofReal (hgq_b b)
                (ae_of_all _ fun a ↦ Real.rpow_nonneg (hnn b a) q),
            ENNReal.ofReal_rpow_of_nonneg (hq_nn b) (by positivity), one_div_div]]
    exact (ofReal_integral_eq_lintegral_ofReal hR_i
      (ae_of_all _ fun b ↦ Real.rpow_nonneg (hq_nn b) _)).symm
  rw [hl, hr] at hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun a ↦ Real.rpow_nonneg
        (integral_nonneg fun b ↦ Real.rpow_nonneg (hnn b a) p) _) _),
    ENNReal.toReal_ofReal (integral_nonneg fun b ↦ Real.rpow_nonneg
      (integral_nonneg fun a ↦ Real.rpow_nonneg (hnn b a) q) _)] at hreal
  exact ⟨hL_i, hR_i, hreal⟩

private lemma integral_berBias (b : Bool) {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) (h : Bool → ℝ) :
    ∫ y, h y ∂(ENNReal.ofReal ((1 + ρ) / 2) • Measure.dirac b +
      ENNReal.ofReal ((1 - ρ) / 2) • Measure.dirac (!b)) =
      (1 + ρ) / 2 * h b + (1 - ρ) / 2 * h (!b) := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 + ρ) / 2),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - ρ) / 2), smul_eq_mul]

private lemma integral_uniformBool_eq (h : Bool → ℝ) :
    ∫ b : Bool, h b ∂uniformBool = (h true + h false) / 2 := by
  rw [uniformBool, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-! ### 1. Abstract Gross (1975) ODE Equivalence (`LSI ⇔ Hypercontractivity`) -/

/-- **Gross (1975) abstract hypercontractivity from LSI**: along `q(t) = 1 + (p - 1) e^{2 t / c}`,
if `M` is continuous on `[0, T]` and satisfies the Gross dissipation inequality on `(0, T)`, then
`(M T)^{1/q(T)} ≤ (M 0)^{1/p}`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 2 (LSI implies hypercontractivity)" (relation := adapted)]
theorem gross_hypercontractivity_of_lsi {c p T : ℝ} (hc : 0 < c) (hp : 1 < p) (hT : 0 ≤ T)
    {M E D : ℝ → ℝ} (hM_cont : ContinuousOn M (Set.Icc 0 T))
    (hM_pos : ∀ t ∈ Set.Icc 0 T, 0 < M t)
    (hM_d : ∀ t ∈ Set.Ioo 0 T, ∃ m' : ℝ,
      let q := 1 + (p - 1) * Real.exp (2 * t / c)
      let q' := (2 / c) * (p - 1) * Real.exp (2 * t / c)
      HasDerivAt M m' t ∧ m' ≤ (q' / q) * (D t + M t * Real.log (M t)) - (4 * (q - 1) / q) * E t)
    (hlsi : ∀ t ∈ Set.Ioo 0 T, D t ≤ 2 * c * E t) :
    let qT := 1 + (p - 1) * Real.exp (2 * T / c)
    (M T) ^ (1 / qT) ≤ (M 0) ^ (1 / p) := by
  intro qT; let q := fun t ↦ 1 + (p - 1) * Real.exp (2 * t / c)
  let q' := fun t ↦ (2 / c) * (p - 1) * Real.exp (2 * t / c)
  have hq_gt : ∀ t, 1 < q t := fun t ↦ by
    dsimp only [q]; linarith [mul_pos (sub_pos.mpr hp) (Real.exp_pos (2 * t / c))]
  have hq'_pos : ∀ t, 0 < q' t := fun _ ↦
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hp)) (Real.exp_pos _)
  have hq_d : ∀ t, HasDerivAt q (q' t) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).add (((((hasDerivAt_id t).const_mul 2).div_const c).exp).const_mul
      (p - 1))).congr_deriv (by dsimp only [q', id_eq]; ring)
  let F : ℝ → ℝ := fun t ↦ (1 / q t) * Real.log (M t)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (continuousOn_const.div (fun t _ ↦ (hq_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (lt_trans zero_lt_one (hq_gt t)).ne')).mul
      (fun t ht ↦ (Real.continuousAt_log (hM_pos t ht).ne').comp_continuousWithinAt (hM_cont t ht))
  have hF_anti : AntitoneOn F (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨m', hm', _⟩ := hM_d t ht
        have hqt : 0 < q t := lt_trans zero_lt_one (hq_gt t)
        exact (((hasDerivAt_const t (1 : ℝ)).div (hq_d t) hqt.ne').mul
          (hm'.log (hM_pos t (Set.Ioo_subset_Icc_self ht)).ne')).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨m', hm', hle_m'⟩ := hM_d t ht
        have hqt : 0 < q t := lt_trans zero_lt_one (hq_gt t)
        have hMt : 0 < M t := hM_pos t (Set.Ioo_subset_Icc_self ht)
        have hinv : HasDerivAt (fun s : ℝ ↦ 1 / q s) (-(q' t) / (q t) ^ 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).div (hq_d t) hqt.ne').congr_deriv (by ring)
        change deriv ((fun s ↦ 1 / q s) * fun y ↦ Real.log (M y)) t ≤ 0
        rw [(hinv.mul (hm'.log hMt.ne')).deriv]
        have hstep1 : -(q' t) / (q t) ^ 2 * Real.log (M t) + 1 / q t * (m' / M t) ≤
            -(q' t) / (q t) ^ 2 * Real.log (M t) +
              1 / q t * (((q' t / q t) * (D t + M t * Real.log (M t)) -
                (4 * (q t - 1) / q t) * E t) / M t) :=
          by gcongr
        have hq_rel : q' t = (2 / c) * (q t - 1) := by dsimp only [q, q']; ring
        have hsimp : -(q' t) / (q t) ^ 2 * Real.log (M t) +
              1 / q t * (((q' t / q t) * (D t + M t * Real.log (M t)) -
                (4 * (q t - 1) / q t) * E t) / M t) =
            (q' t / ((q t) ^ 2 * M t)) * (D t - 2 * c * E t) := by
          rw [hq_rel]; field_simp [hqt.ne', hMt.ne', hc.ne', (sub_pos.mpr (hq_gt t)).ne']; ring
        refine hstep1.trans (hsimp.le.trans (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hq'_pos t).le (mul_nonneg (sq_nonneg _) hMt.le))
          (by linarith [hlsi t ht]))))
  have hle : (1 / qT) * Real.log (M T) ≤ (1 / p) * Real.log (M 0) :=
    (show F 0 = (1 / p) * Real.log (M 0) by dsimp only [F, q]; simp) ▸
      (hF_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
  rw [Real.rpow_def_of_pos (hM_pos T ⟨hT, le_rfl⟩), Real.rpow_def_of_pos (hM_pos 0 ⟨le_rfl, hT⟩)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Gross (1975) converse: hypercontractivity implies LSI** (differentiating at `t = 0⁺`).
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Theorem 2 (Hypercontractivity implies LSI)" (relation := adapted)]
theorem gross_lsi_of_hypercontractivity {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {M : ℝ → ℝ} {ent0 E0 : ℝ} (hM0 : 0 < M 0)
    (hM_d0 : HasDerivAt M ((1 / c) * (ent0 + M 0 * Real.log (M 0)) - 2 * E0) 0)
    (hhc : ∀ t ∈ Set.Icc 0 δ,
      (M t) ^ (1 / (1 + Real.exp (2 * t / c))) ≤ (M 0) ^ (1 / (2 : ℝ))) :
    ent0 ≤ 2 * c * E0 := by
  let q := fun t ↦ 1 + Real.exp (2 * t / c); let F := fun t ↦ (1 / q t) * Real.log (M t)
  have hq_d0 : HasDerivAt q (2 / c) 0 := ((hasDerivAt_const 0 (1 : ℝ)).add
    ((((hasDerivAt_id 0).const_mul 2).div_const c).exp)).congr_deriv (by simp)
  have hq0 : q 0 = 2 := by dsimp only [q]; norm_num
  have hF_d0 : HasDerivAt F ((1 / (2 * c * M 0)) * (ent0 - 2 * c * E0)) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).div hq_d0 (by rw [hq0]; norm_num)).congr_deriv
      (by rw [hq0]; ring : _ = -(2 / c) / 4)).mul (hM_d0.log hM0.ne')).congr_deriv
      (by dsimp only [Pi.div_apply]; rw [hq0]; field_simp [hc.ne', hM0.ne']; ring)
  have hF_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ≤ F 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ, hM_d0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      |>.eventually (Ioi_mem_nhds hM0)] with t ht hMt
    have h := hhc t ⟨ht.1.le, ht.2.le⟩
    rw [Real.rpow_def_of_pos hMt, Real.rpow_def_of_pos hM0] at h
    have hl := Real.exp_le_exp.mp h
    dsimp only [F, q]; rw [show 1 + Real.exp (2 * 0 / c) = (2 : ℝ) by norm_num]
    linarith [hl]
  have hlim : Tendsto (fun t : ℝ ↦ (F t - F 0) / t) (𝓝[>] 0)
      (𝓝 ((1 / (2 * c * M 0)) * (ent0 - 2 * c * E0))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hF_d0).mono_left
      (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne')).congr fun _ ↦ by simp [slope_def_field]
  have hd_np : (1 / (2 * c * M 0)) * (ent0 - 2 * c * E0) ≤ 0 :=
    le_of_tendsto hlim (by
      filter_upwards [hF_le, self_mem_nhdsWithin] with t hle (ht : 0 < t)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
  linarith [((mul_nonpos_iff.mp hd_np).resolve_right
    (fun h ↦ by linarith [h.1, show 0 < 1 / (2 * c * M 0) by positivity])).2]

/-! ### 2. Bonami–Beckner Hypercontractivity on `Fin n → Bool` -/

/-- **Gross (1975) Lemma 2.2** for all `a, b ≥ 0` and `q > 1`:
`(a^{q/2} - b^{q/2})² ≤ (q² / (4 (q - 1))) * (a - b) * (a^{q-1} - b^{q-1})`.
Adapted from [gross1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite gross1975
  "Lemma 2.2 (Two-point power inequality)" (relation := adapted)]
theorem two_point_gross_lemma {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
      (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
  have hord : ∀ u v : ℝ, 0 ≤ v → v ≤ u →
      (u ^ (q / 2) - v ^ (q / 2)) ^ 2 ≤
        (q ^ 2 / (4 * (q - 1))) * (u - v) * (u ^ (q - 1) - v ^ (q - 1)) := by
    intro u v hv hvu
    by_cases heq : u = v
    · subst heq; simp
    · have hlt : v < u := lt_of_le_of_ne hvu (Ne.symm heq)
      have hstep : ∀ w : ℝ, 0 < w → w < u →
          (u ^ (q / 2) - w ^ (q / 2)) ^ 2 ≤
            (q ^ 2 / (4 * (q - 1))) * (u - w) * (u ^ (q - 1) - w ^ (q - 1)) := by
        intro w hw hwu
        have hc : ∀ α : ℝ, ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Icc w u) := fun α s hs ↦
          (Real.continuousAt_rpow_const s α (Or.inl (lt_of_lt_of_le hw hs.1).ne')
            ).continuousWithinAt
        have hI1 : ∫ s in w..u, s ^ (q / 2 - 1) = (u ^ (q / 2) - w ^ (q / 2)) / (q / 2) := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ ↦ s ^ (q / 2) / (q / 2)) (f' := fun s : ℝ ↦ s ^ (q / 2 - 1))
            (fun s hs ↦ by
              have hsp : 0 < s := lt_of_lt_of_le hw
                (by rw [Set.uIcc_of_le hwu.le] at hs; exact hs.1)
              exact ((Real.hasDerivAt_rpow_const (Or.inl hsp.ne')).div_const (q / 2)).congr_deriv
                (by field_simp [(by linarith : q / 2 ≠ 0)]))
            ((hc (q / 2 - 1)).intervalIntegrable_of_Icc hwu.le)
          rw [← sub_div] at this; exact this
        have hI2 : ∫ s in w..u, s ^ (q - 2) = (u ^ (q - 1) - w ^ (q - 1)) / (q - 1) := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ ↦ s ^ (q - 1) / (q - 1)) (f' := fun s : ℝ ↦ s ^ (q - 2))
            (fun s hs ↦ by
              have hsp : 0 < s := lt_of_lt_of_le hw
                (by rw [Set.uIcc_of_le hwu.le] at hs; exact hs.1)
              exact ((Real.hasDerivAt_rpow_const (Or.inl hsp.ne')).div_const (q - 1)).congr_deriv
                (by rw [show q - 1 - 1 = q - 2 by ring]; field_simp [(by linarith : q - 1 ≠ 0)]))
            ((hc (q - 2)).intervalIntegrable_of_Icc hwu.le)
          rw [← sub_div] at this; exact this
        set α : ℝ := (∫ s in w..u, s ^ (q / 2 - 1)) / (u - w)
        have hnn : 0 ≤ ∫ s in w..u, (s ^ (q / 2 - 1) - α) ^ 2 :=
          intervalIntegral.integral_nonneg hwu.le fun _ _ ↦ sq_nonneg _
        have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (q - 2)) volume w u :=
          (hc (q - 2)).intervalIntegrable_of_Icc hwu.le
        have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (q / 2 - 1)) volume w u :=
          (hc (q / 2 - 1)).intervalIntegrable_of_Icc hwu.le
        rw [intervalIntegral.integral_congr (fun s hs ↦ by
              have hsp : 0 < s := lt_of_lt_of_le hw
                (by rw [Set.uIcc_of_le hwu.le] at hs; exact hs.1)
              have hp : (s ^ (q / 2 - 1)) ^ 2 = s ^ (q - 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hsp.le]; congr 1; push_cast; ring
              linarith [hp] : ∀ s ∈ Set.uIcc w u,
                (s ^ (q / 2 - 1) - α) ^ 2 = (s ^ (q - 2) - 2 * α * s ^ (q / 2 - 1)) + α ^ 2),
          intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
        have hsub_p : 0 < u - w := sub_pos.mpr hwu
        have hq1 : 2 * α * (∫ s in w..u, s ^ (q / 2 - 1)) - (u - w) * α ^ 2 =
            (∫ s in w..u, s ^ (q / 2 - 1)) ^ 2 / (u - w) := by
          dsimp only [α]; field_simp [hsub_p.ne']; ring
        have hcs := (div_le_iff₀ hsub_p).mp (by linarith :
          (∫ s in w..u, s ^ (q / 2 - 1)) ^ 2 / (u - w) ≤ ∫ s in w..u, s ^ (q - 2))
        rw [hI1, hI2] at hcs
        have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (q / 2) ^ 2)
        have hl : (q / 2) ^ 2 * ((u ^ (q / 2) - w ^ (q / 2)) / (q / 2)) ^ 2 =
            (u ^ (q / 2) - w ^ (q / 2)) ^ 2 := by field_simp [(by linarith : q / 2 ≠ 0)]
        have hr : (q / 2) ^ 2 * (((u ^ (q - 1) - w ^ (q - 1)) / (q - 1)) * (u - w)) =
            (q ^ 2 / (4 * (q - 1))) * (u - w) * (u ^ (q - 1) - w ^ (q - 1)) := by
          field_simp [(by linarith : q - 1 ≠ 0)]; ring
        linarith
      by_cases hv0 : v = 0
      · subst hv0
        have hl : Tendsto (fun w : ℝ ↦ (u ^ (q / 2) - w ^ (q / 2)) ^ 2)
            (𝓝[>] 0) (𝓝 ((u ^ (q / 2) - 0 ^ (q / 2)) ^ 2)) :=
          ((tendsto_const_nhds (x := u ^ (q / 2))).sub
            ((Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)).pow 2
        have hr : Tendsto (fun w : ℝ ↦
            (q ^ 2 / (4 * (q - 1))) * (u - w) * (u ^ (q - 1) - w ^ (q - 1)))
            (𝓝[>] 0) (𝓝 ((q ^ 2 / (4 * (q - 1))) * (u - 0) * (u ^ (q - 1) - 0 ^ (q - 1)))) :=
          ((tendsto_const_nhds (x := q ^ 2 / (4 * (q - 1)))).mul
            ((tendsto_const_nhds (x := u)).sub
              (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))).mul
            ((tendsto_const_nhds (x := u ^ (q - 1))).sub
              ((Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds))
        exact le_of_tendsto_of_tendsto hl hr (by
          filter_upwards [Ioo_mem_nhdsGT hlt] with w hw using hstep w hw.1 hw.2)
      · exact hstep v (lt_of_le_of_ne hv (Ne.symm hv0)) hlt
  rcases le_total b a with h | h
  · exact hord a b hb h
  · have := hord b a ha h; ring_nf at this ⊢; linarith

/-- Biased Bernoulli measure on `Bool` for Bonami–Beckner noise `ρ ∈ [-1, 1]`. -/
def berBias (b : Bool) (ρ : ℝ) : Measure Bool :=
  ENNReal.ofReal ((1 + ρ) / 2) • Measure.dirac b +
  ENNReal.ofReal ((1 - ρ) / 2) • Measure.dirac (!b)

private lemma isProbBerBias (b : Bool) {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    IsProbabilityMeasure (berBias b ρ) := ⟨by
  simp only [berBias, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1 + ρ) / 2 + (1 - ρ) / 2 = 1 by ring]; norm_num⟩

/-- One-coordinate Bonami–Beckner noise action on a pair `(a, b)`. -/
def boolNoisePair (ρ a b : ℝ) : ℝ := (1 + ρ) / 2 * a + (1 - ρ) / 2 * b

/-- **Sharp two-point Bonami–Beckner hypercontractivity**. -/
theorem boolNoisePair_hypercontractive {p q ρ a b : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt ((p - 1) / (q - 1))) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((boolNoisePair ρ a b ^ q + boolNoisePair ρ b a ^ q) / 2) ^ (1 / q) ≤
      ((a ^ p + b ^ p) / 2) ^ (1 / p) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq; have hρ_le1 : ρ ≤ 1 := hρ.trans (Real.sqrt_le_one.mpr
    ((div_le_one (by linarith)).mpr (by linarith)))
  have hpos_case : ∀ {u v : ℝ}, 0 < u → 0 < v →
      ((boolNoisePair ρ u v ^ q + boolNoisePair ρ v u ^ q) / 2) ^ (1 / q) ≤
        ((u ^ p + v ^ p) / 2) ^ (1 / p) := by
    intro u v hu hv
    by_cases hρz : ρ = 0
    · subst hρz
      have hcvx := (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr hu.le) (Set.mem_Ici.mpr hv.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hcvx
      have heq : ((boolNoisePair 0 u v ^ q + boolNoisePair 0 v u ^ q) / 2) ^ (1 / q) =
          (u + v) / 2 := by
        simp only [boolNoisePair, add_zero, sub_zero]
        have havg : ((1 / 2 * u + 1 / 2 * v) ^ q + (1 / 2 * v + 1 / 2 * u) ^ q) / 2 =
            ((u + v) / 2) ^ q := by
          rw [show 1 / 2 * v + 1 / 2 * u = (u + v) / 2 by ring,
            show 1 / 2 * u + 1 / 2 * v = (u + v) / 2 by ring]; ring
        rw [havg, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith : q ≠ 0),
          Real.rpow_one]
      rw [heq]
      calc (u + v) / 2 = (((u + v) / 2) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
        _ ≤ ((u ^ p + v ^ p) / 2) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity)
              (by rw [show (u + v) / 2 = 1 / 2 * u + 1 / 2 * v by ring]; linarith [hcvx])
              (by positivity)
    · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
      set T : ℝ := -Real.log ρ
      have hT : 0 ≤ T := by dsimp only [T]; linarith [Real.log_nonpos hρ0 hρ_le1]
      have hρ_eq : Real.exp (-T) = ρ := by dsimp only [T]; rw [neg_neg, Real.exp_log hρp]
      set qT : ℝ := 1 + (p - 1) * Real.exp (2 * T / 1)
      have hq_le_qT : q ≤ qT := by
        have hsq : ρ ^ 2 ≤ (p - 1) / (q - 1) := by
          have := pow_le_pow_left₀ hρ0 hρ 2
          rwa [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at this
        have hexp : Real.exp (2 * T) = (ρ ^ 2)⁻¹ := by
          rw [show 2 * T = -(2 * (-T)) by ring, Real.exp_neg,
            show (2 : ℝ) * (-T) = ((2 : ℕ) : ℝ) * (-T) by norm_num, Real.exp_nat_mul, hρ_eq]
        dsimp only [qT]; rw [div_one, hexp]
        have : q - 1 ≤ (p - 1) * (ρ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hρp)]
          linarith [(le_div_iff₀ (sub_pos.mpr hq)).mp hsq]
        linarith
      let Qt : ℝ → ℝ := fun t ↦ 1 + (p - 1) * Real.exp (2 * t / 1)
      let Ut : ℝ → ℝ := fun t ↦ boolNoisePair (Real.exp (-t)) u v
      let Vt : ℝ → ℝ := fun t ↦ boolNoisePair (Real.exp (-t)) v u
      let M : ℝ → ℝ := fun t ↦ (Ut t ^ Qt t + Vt t ^ Qt t) / 2
      let D : ℝ → ℝ := fun t ↦
        (Ut t ^ Qt t * Real.log (Ut t ^ Qt t) + Vt t ^ Qt t * Real.log (Vt t ^ Qt t)) / 2 -
          M t * Real.log (M t)
      let E : ℝ → ℝ := fun t ↦ (1 / 4) * (Ut t ^ (Qt t / 2) - Vt t ^ (Qt t / 2)) ^ 2
      have hUVp : ∀ x y t : ℝ, 0 < x → 0 < y → 0 ≤ t →
          0 < boolNoisePair (Real.exp (-t)) x y := fun _ _ t hx hy ht ↦ by
        dsimp only [boolNoisePair]
        nlinarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0), Real.exp_pos (-t)]
      have hU_pos : ∀ t : ℝ, 0 ≤ t → 0 < Ut t := fun t ht ↦ hUVp u v t hu hv ht
      have hV_pos : ∀ t : ℝ, 0 ≤ t → 0 < Vt t := fun t ht ↦ hUVp v u t hv hu ht
      have hM_pos : ∀ t ∈ Set.Icc 0 T, 0 < M t := fun t ht ↦ by
        dsimp only [M]
        linarith [Real.rpow_pos_of_pos (hU_pos t ht.1) (Qt t),
          Real.rpow_pos_of_pos (hV_pos t ht.1) (Qt t)]
      have hM_cont : ContinuousOn M (Set.Icc 0 T) := fun t ht ↦ by
        have hec : Continuous (fun r : ℝ ↦ Real.exp (-r)) := Real.continuous_exp.comp continuous_neg
        have hlc : ∀ x y : ℝ, Continuous (fun r ↦ boolNoisePair (Real.exp (-r)) x y) := fun _ _ ↦
          (((continuous_const.add hec).div_const 2).mul continuous_const).add
            (((continuous_const.sub hec).div_const 2).mul continuous_const)
        have hUc := hlc u v; have hVc := hlc v u
        have hQc : Continuous Qt :=
          continuous_const.add (continuous_const.mul
            (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 1)))
        exact (((hUc.continuousAt.rpow hQc.continuousAt (Or.inl (hU_pos t ht.1).ne')).add
          (hVc.continuousAt.rpow hQc.continuousAt (Or.inl (hV_pos t ht.1).ne'))).div_const
          2).continuousWithinAt
      have hhc := gross_hypercontractivity_of_lsi (c := 1) (p := p) (T := T) zero_lt_one hp hT
        (M := M) (E := E) (D := D) hM_cont hM_pos
        (fun t ht ↦ by
          have hUt_p := hU_pos t ht.1.le; have hVt_p := hV_pos t ht.1.le
          have hqt : 1 < Qt t := by
            dsimp only [Qt]; linarith [mul_pos (sub_pos.mpr hp) (Real.exp_pos (2 * t / 1))]
          have hq_pos : 0 < Qt t := by linarith
          have hq_d : HasDerivAt Qt (2 / 1 * (p - 1) * Real.exp (2 * t / 1)) t :=
            ((hasDerivAt_const t (1 : ℝ)).add
              ((((hasDerivAt_id t).const_mul 2).div_const 1).exp.const_mul (p - 1))).congr_deriv
              (by dsimp only [id_eq]; ring)
          have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
            ((hasDerivAt_id t).neg.exp).congr_deriv
              (by change Real.exp (-t) * -1 = -Real.exp (-t); ring)
          have hUVd : ∀ x y : ℝ, HasDerivAt (fun s ↦ boolNoisePair (Real.exp (-s)) x y)
              (-(boolNoisePair (Real.exp (-t)) x y - boolNoisePair (Real.exp (-t)) y x) / 2) t :=
            fun _ _ ↦ ((((hexp_d.const_add 1).div_const 2).mul_const _).add
              ((((hasDerivAt_const t 1).sub hexp_d).div_const 2).mul_const _)).congr_deriv
              (by dsimp only [boolNoisePair]; ring)
          have hU_d : HasDerivAt Ut (-(Ut t - Vt t) / 2) t := hUVd u v
          have hV_d : HasDerivAt Vt (-(Vt t - Ut t) / 2) t := hUVd v u
          have hpd : ∀ (tx : ℝ → ℝ) (dx : ℝ), 0 < tx t → HasDerivAt tx dx t →
              HasDerivAt (fun s ↦ tx s ^ Qt s)
                ((2 / 1 * (p - 1) * Real.exp (2 * t / 1) / Qt t) *
                    (tx t ^ Qt t * Real.log (tx t ^ Qt t)) +
                  Qt t * tx t ^ (Qt t - 1) * dx) t := fun tx dx htx hd ↦
            (hd.rpow hq_d htx).congr_deriv (by
              rw [Real.log_rpow htx, ← (by rw [← Real.rpow_sub_one htx.ne'] :
                tx t ^ Qt t / tx t = tx t ^ (Qt t - 1))]; field_simp [hq_pos.ne', htx.ne']; ring)
          have hUd := hpd Ut _ hUt_p hU_d; have hVd := hpd Vt _ hVt_p hV_d
          refine ⟨_, (hUd.add hVd).div_const 2, ?_⟩
          have hgl := two_point_gross_lemma hqt hUt_p.le hVt_p.le
          have hm := mul_le_mul_of_nonneg_left hgl (by positivity : 0 ≤ (Qt t - 1) / Qt t)
          have hr : (Qt t - 1) / Qt t * ((Qt t ^ 2 / (4 * (Qt t - 1))) *
              (Ut t - Vt t) * (Ut t ^ (Qt t - 1) - Vt t ^ (Qt t - 1))) =
              (Qt t / 4) * (Ut t - Vt t) * (Ut t ^ (Qt t - 1) - Vt t ^ (Qt t - 1)) := by
            field_simp [hq_pos.ne', (sub_pos.mpr hqt).ne']
          have hfac : (Qt t * Ut t ^ (Qt t - 1) * (-(Ut t - Vt t) / 2) +
              Qt t * Vt t ^ (Qt t - 1) * (-(Vt t - Ut t) / 2)) / 2 =
              -(Qt t / 4) * (Ut t - Vt t) * (Ut t ^ (Qt t - 1) - Vt t ^ (Qt t - 1)) := by ring
          have hD_rew : ((2 / 1 * (p - 1) * Real.exp (2 * t / 1) / Qt t) *
              (Ut t ^ Qt t * Real.log (Ut t ^ Qt t)) +
              (2 / 1 * (p - 1) * Real.exp (2 * t / 1) / Qt t) *
              (Vt t ^ Qt t * Real.log (Vt t ^ Qt t))) / 2 =
              (2 / 1 * (p - 1) * Real.exp (2 * t / 1) / Qt t) * (D t + M t * Real.log (M t)) := by
            dsimp only [D]; ring
          have hE_eq : 4 * (Qt t - 1) / Qt t * E t =
              (Qt t - 1) / Qt t * (Ut t ^ (Qt t / 2) - Vt t ^ (Qt t / 2)) ^ 2 := by
            dsimp only [E]; ring
          linarith [hfac, hm, hr, hD_rew, hE_eq])
        (fun t ht ↦ by
          have h2 := two_point_lsi_ineq
            (Real.rpow_pos_of_pos (hU_pos t ht.1.le) (Qt t / 2)).le
            (Real.rpow_pos_of_pos (hV_pos t ht.1.le) (Qt t / 2)).le
          have hs : ∀ x : ℝ, 0 < x → (x ^ (Qt t / 2)) ^ 2 = x ^ Qt t := fun x hx ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
          rw [hs _ (hU_pos t ht.1.le), hs _ (hV_pos t ht.1.le)] at h2
          dsimp only [D, M, E]; linarith)
      rw [show M 0 = (u ^ p + v ^ p) / 2 by dsimp only [M, Ut, Vt, Qt, boolNoisePair]; norm_num,
        show M T = (boolNoisePair ρ u v ^ qT + boolNoisePair ρ v u ^ qT) / 2 by
          dsimp only [M, Ut, Vt, qT]; rw [hρ_eq]] at hhc
      have hmono := lp_norm_mono uniformBool (measurable_of_countable
        fun b : Bool ↦ if b then boolNoisePair ρ u v else boolNoisePair ρ v u)
        (a := min (boolNoisePair ρ u v) (boolNoisePair ρ v u))
        (b := max (boolNoisePair ρ u v) (boolNoisePair ρ v u))
        (lt_min (hρ_eq ▸ hU_pos T hT) (hρ_eq ▸ hV_pos T hT))
        (fun b ↦ by cases b <;> simp)
        (by linarith) hq_le_qT
      rw [integral_uniformBool_eq, integral_uniformBool_eq] at hmono; simp only [↓reduceIte,
        Bool.false_eq_true] at hmono; exact hmono.trans hhc
  have h1 : Tendsto (fun ε : ℝ ↦
      ((boolNoisePair ρ (a + ε) (b + ε) ^ q + boolNoisePair ρ (b + ε) (a + ε) ^ q) / 2) ^ (1 / q))
      (𝓝[>] 0) (𝓝 (((boolNoisePair ρ a b ^ q + boolNoisePair ρ b a ^ q) / 2) ^ (1 / q))) := by
    have hlin : ∀ x y : ℝ, Continuous (fun ε : ℝ ↦ boolNoisePair ρ (x + ε) (y + ε)) := fun _ _ ↦
      (continuous_const.mul (continuous_const.add continuous_id)).add
        (continuous_const.mul (continuous_const.add continuous_id))
    have hcont : Continuous (fun ε : ℝ ↦
        ((boolNoisePair ρ (a + ε) (b + ε) ^ q + boolNoisePair ρ (b + ε) (a + ε) ^ q) / 2) ^
          (1 / q)) :=
      ((((hlin a b).rpow_const fun _ ↦ Or.inr (by linarith)).add
        ((hlin b a).rpow_const fun _ ↦ Or.inr (by linarith))).div_const 2).rpow_const
        fun _ ↦ Or.inr (by positivity)
    simpa [add_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 : Tendsto (fun ε : ℝ ↦ (((a + ε) ^ p + (b + ε) ^ p) / 2) ^ (1 / p))
      (𝓝[>] 0) (𝓝 (((a ^ p + b ^ p) / 2) ^ (1 / p))) := by
    have hcont : Continuous (fun ε : ℝ ↦ (((a + ε) ^ p + (b + ε) ^ p) / 2) ^ (1 / p)) :=
      ((((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).add
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).div_const
        2).rpow_const fun _ ↦ Or.inr (by positivity)
    simpa [add_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hpos_case (by linarith) (by linarith))

/-- `n`-coordinate Bonami–Beckner noise operator on `(Fin n → Bool) → ℝ`. -/
def boolNoiseOp (n : ℕ) (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∫ y, f y ∂(Measure.pi fun i : Fin n ↦ berBias (x i) ρ)

/-- **Bonami–Beckner Hypercontractivity Theorem** on `Fin n → Bool` (ALL `n`, `1 < p ≤ q < ∞`,
`0 ≤ ρ ≤ √((p - 1) / (q - 1))`, arbitrary `f`).
Adapted from [bonami1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite bonami1970
  "Bonami–Beckner hypercontractivity on the discrete hypercube" (relation := adapted)]
theorem bonami_beckner_hypercontractivity : ∀ (n : ℕ) {p q ρ : ℝ}, 1 < p → p ≤ q →
    0 ≤ ρ → ρ ≤ Real.sqrt ((p - 1) / (q - 1)) →
    ∀ (f : (Fin n → Bool) → ℝ),
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    (∫ x, |boolNoiseOp n ρ f x| ^ q ∂γ) ^ (1 / q) ≤ (∫ x, |f x| ^ p ∂γ) ^ (1 / p)
  | 0, p, q, ρ, hp, hpq, _, _, f => by
    intro γ
    let x₀ : Fin 0 → Bool := fun i ↦ i.elim0
    have hconst : ∀ g : (Fin 0 → Bool) → ℝ, ∫ x, g x ∂γ = g x₀ := fun g ↦ by
      rw [show g = fun _ ↦ g x₀ from funext fun x ↦ congrArg g (funext fun i ↦ i.elim0),
        integral_const]; simp
    have hT : boolNoiseOp 0 ρ f x₀ = f x₀ := by
      unfold boolNoiseOp
      have : ∀ i : Fin 0, IsProbabilityMeasure (berBias (x₀ i) ρ) := fun i ↦ i.elim0
      rw [show f = fun _ ↦ f x₀ from funext fun x ↦ congrArg f (funext fun i ↦ i.elim0),
        integral_const]; simp
    rw [hconst (fun x ↦ |boolNoiseOp 0 ρ f x| ^ q), hconst (fun x ↦ |f x| ^ p), hT,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel (by linarith), mul_one_div_cancel (by linarith)]
  | k + 1, p, q, ρ, hp, hpq, hρ0, hρ, f => by
    intro γ
    have hq : 1 < q := lt_of_lt_of_le hp hpq
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hρ1 : ρ ≤ 1 := hρ.trans (Real.sqrt_le_one.mpr
      ((div_le_one (by linarith)).mpr (by linarith)))
    have hρ_bd : -1 ≤ ρ ∧ ρ ≤ 1 := ⟨by linarith, hρ1⟩
    have : ∀ b : Bool, IsProbabilityMeasure (berBias b ρ) := fun b ↦ isProbBerBias b hρ_bd
    let γk := Measure.pi fun _ : Fin k ↦ uniformBool
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    have hmp_γ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ uniformBool) 0).symm e
    let g : Bool → (Fin k → Bool) → ℝ := fun b t ↦ boolNoiseOp k ρ (fun s ↦ f (e.symm (b, s))) t
    have hfact : ∀ x : Fin (k + 1) → Bool,
        boolNoiseOp (k + 1) ρ f x =
          boolNoisePair ρ (g (x 0) (fun i ↦ x i.succ)) (g (!x 0) (fun i ↦ x i.succ)) := fun x ↦ by
      unfold boolNoiseOp
      have hmp_b :=
        (measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ berBias (x i) ρ) 0).symm e
      rw [← hmp_b.integral_comp' f, integral_prod _ Integrable.of_finite]
      have hber := integral_berBias (x 0) hρ_bd fun b ↦
        ∫ t, f (e.symm (b, t)) ∂(Measure.pi fun i : Fin k ↦ berBias (x i.succ) ρ)
      exact hber
    have hstep1 : ∀ t : Fin k → Bool,
        (|boolNoisePair ρ (g true t) (g false t)| ^ q +
          |boolNoisePair ρ (g false t) (g true t)| ^ q) / 2 ≤
        ((|g true t| ^ p + |g false t| ^ p) / 2) ^ (q / p) := fun t ↦ by
      have htri : ∀ b₁ b₂ : Bool, |boolNoisePair ρ (g b₁ t) (g b₂ t)| ≤
          boolNoisePair ρ |g b₁ t| |g b₂ t| := fun b₁ b₂ ↦ by
        dsimp only [boolNoisePair]
        exact (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_of_nonneg (by linarith)])
          (by rw [abs_mul, abs_of_nonneg (by linarith)]))
      have hle := (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (add_le_add
          (Real.rpow_le_rpow (abs_nonneg _) (htri true false) hq0.le)
          (Real.rpow_le_rpow (abs_nonneg _) (htri false true) hq0.le)) (by norm_num))
        (by positivity : 0 ≤ 1 / q)).trans
        (boolNoisePair_hypercontractive hp hpq hρ0 hρ (abs_nonneg _) (abs_nonneg _))
      have hp_q := Real.rpow_le_rpow (by positivity) hle hq0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hp_q
      exact hp_q
    have hlhs_eq : ∫ x, |boolNoiseOp (k + 1) ρ f x| ^ q ∂γ =
        ∫ t, (|boolNoisePair ρ (g true t) (g false t)| ^ q +
          |boolNoisePair ρ (g false t) (g true t)| ^ q) / 2 ∂γk := by
      rw [← hmp_γ.integral_comp' (fun x ↦ |boolNoiseOp (k + 1) ρ f x| ^ q),
        integral_prod_symm _ Integrable.of_finite]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hrew : ∀ b : Bool, |boolNoiseOp (k + 1) ρ f (e.symm (b, t))| ^ q =
          |boolNoisePair ρ (g b t) (g (!b) t)| ^ q := fun b ↦ by
        rw [hfact (e.symm (b, t)),
          show e.symm (b, t) 0 = b from congrArg Prod.fst (e.apply_symm_apply (b, t)),
          show (fun i : Fin k ↦ e.symm (b, t) i.succ) = t from
            congrArg Prod.snd (e.apply_symm_apply (b, t))]
      dsimp only; rw [integral_uniformBool_eq]; simp [hrew]
    have hmink : (∫ t, ((|g true t| ^ p + |g false t| ^ p) / 2) ^ (q / p) ∂γk) ^ (p / q) ≤
        ((∫ t, |f (e.symm (true, t))| ^ p ∂γk) + (∫ t, |f (e.symm (false, t))| ^ p ∂γk)) / 2 := by
      let x₀ : Fin (k + 1) → Bool := e.symm (true, fun _ ↦ false)
      let B : ℝ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ fun x ↦ |f x|
      have hB_nn : 0 ≤ B :=
        (abs_nonneg _).trans (Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x₀))
      have hm := (minkowski_real_rpow γk uniformBool (g := fun b t ↦ |g b t|)
        (measurable_of_countable _) hp0 hpq hB_nn (fun _ _ ↦ abs_nonneg _)
        (fun b t ↦ abs_integral_le_integral_abs.trans ((integral_mono Integrable.of_finite
          (integrable_const B) fun s ↦ Finset.le_sup' (fun y ↦ |f y|)
            (Finset.mem_univ (e.symm (b, s)))).trans_eq (by simp)))).2.2
      have hl_rew : ∫ t, (∫ b, |g b t| ^ p ∂uniformBool) ^ (q / p) ∂γk =
          ∫ t, ((|g true t| ^ p + |g false t| ^ p) / 2) ^ (q / p) ∂γk :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [integral_uniformBool_eq])
      rw [hl_rew, integral_uniformBool_eq] at hm
      have hih : ∀ b, (∫ t, |g b t| ^ q ∂γk) ^ (p / q) ≤ ∫ t, |f (e.symm (b, t))| ^ p ∂γk :=
        fun b ↦ by
          have h1 := bonami_beckner_hypercontractivity k hp hpq hρ0 hρ (fun s ↦ f (e.symm (b, s)))
          have hp_r := Real.rpow_le_rpow (by positivity) h1 hp0.le
          rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div,
            ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
            one_div_mul_cancel hp0.ne', Real.rpow_one] at hp_r
          exact hp_r
      linarith [hm, hih true, hih false]
    have hrhs_eq : ∫ x, |f x| ^ p ∂γ =
        ((∫ t, |f (e.symm (true, t))| ^ p ∂γk) + (∫ t, |f (e.symm (false, t))| ^ p ∂γk)) / 2 := by
      rw [← hmp_γ.integral_comp' (fun x ↦ |f x| ^ p), integral_prod _ Integrable.of_finite,
        integral_uniformBool_eq]
    rw [hlhs_eq]
    have h1q := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (integral_mono Integrable.of_finite (Integrable.of_finite (μ := γk)) hstep1)
      (by positivity : 0 ≤ 1 / q)
    have hfin := Real.rpow_le_rpow (by positivity) hmink (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']] at hfin
    exact h1q.trans (hfin.trans_eq (congrArg (· ^ (1 / p)) hrhs_eq.symm))

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `Fin n → Bool`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- **Exact eigenfunction identity:** `boolNoiseOp n ρ (walshChar S) = ρ^|S| * walshChar S`. -/
theorem boolNoiseOp_walshChar {n : ℕ} {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    boolNoiseOp n ρ (walshChar S) x = ρ ^ S.card * walshChar S x := by
  unfold boolNoiseOp walshChar
  let φ : Fin n → Bool → ℝ := fun i b ↦ if i ∈ S then (if b then (-1 : ℝ) else 1) else 1
  have hprod : (fun y : Fin n → Bool ↦ ∏ i ∈ S, if y i then (-1 : ℝ) else 1) =
      fun y ↦ ∏ i : Fin n, φ i (y i) := funext fun y ↦ by
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [φ, hi])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [φ, hi]
  have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) ρ) := fun i ↦ isProbBerBias (x i) hρ
  rw [hprod, integral_fintype_prod_eq_prod (f := φ)]
  have hfac : ∀ i : Fin n, ∫ b, φ i b ∂(berBias (x i) ρ) =
      if i ∈ S then ρ * (if x i then (-1 : ℝ) else 1) else 1 := fun i ↦ by
    have := isProbBerBias (x i) hρ; rw [berBias, integral_berBias (x i) hρ]
    by_cases hi : i ∈ S
    · simp only [φ, hi, ↓reduceIte]; cases x i <;> norm_num <;> ring
    · simp only [φ, hi, ↓reduceIte]; ring
  simp_rw [hfac]
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi]),
    Finset.prod_congr rfl (fun i hi ↦ by simp [hi] : ∀ i ∈ S,
      (if i ∈ S then ρ * (if x i then (-1 : ℝ) else 1) else 1) =
        ρ * (if x i then (-1 : ℝ) else 1)),
    Finset.prod_mul_distrib, Finset.prod_const]

/-- **Bonami–Beckner `L⁴–L²` inequality for degree-`≤ k` Walsh polynomials**.
Adapted from [beckner1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite beckner1975
  "Bonami–Beckner L⁴–L² inequality for degree-k Boolean functions"
  (relation := adapted)]
theorem bonami_beckner_l4_l2_degree {n k : ℕ}
    (c : Finset (Fin n) → ℝ) (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    let f : (Fin n → Bool) → ℝ := fun x ↦ ∑ S : Finset (Fin n), c S * walshChar S x
    (∫ x, (f x) ^ 4 ∂γ) ^ (1 / (4 : ℝ)) ≤
      (3 : ℝ) ^ ((k : ℝ) / 2) * (∫ x, (f x) ^ 2 ∂γ) ^ (1 / (2 : ℝ)) := by
  intro γ f
  let ρ : ℝ := 1 / Real.sqrt 3
  have hρ_le : ρ ≤ Real.sqrt ((2 - 1) / (4 - 1)) := by
    dsimp only [ρ]
    rw [show ((2 : ℝ) - 1) / (4 - 1) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  let g : (Fin n → Bool) → ℝ :=
    fun x ↦ ∑ S : Finset (Fin n), (Real.sqrt 3) ^ S.card * c S * walshChar S x
  have hTg : boolNoiseOp n ρ g = f := funext fun x ↦ by
    unfold boolNoiseOp
    have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) ρ) := fun i ↦
      isProbBerBias (x i) ⟨by linarith [show 0 < ρ by positivity],
        hρ_le.trans (Real.sqrt_le_one.mpr (by norm_num))⟩
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_const_mul]
    have heig := boolNoiseOp_walshChar ⟨by linarith [show 0 < ρ by positivity],
      hρ_le.trans (Real.sqrt_le_one.mpr (by norm_num))⟩ S x
    unfold boolNoiseOp at heig
    have hmul : ρ * Real.sqrt 3 = 1 :=
      div_mul_cancel₀ 1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    rw [heig]
    have hrew : (Real.sqrt 3) ^ S.card * c S * (ρ ^ S.card * walshChar S x) =
        (ρ * Real.sqrt 3) ^ S.card * (c S * walshChar S x) := by rw [mul_pow]; ring
    rw [hrew, hmul, one_pow, one_mul]
  have hbb := bonami_beckner_hypercontractivity n (p := 2) (q := 4) (ρ := ρ)
    (by norm_num) (by norm_num) (by positivity) hρ_le g
  rw [hTg] at hbb
  have horth : ∀ S T : Finset (Fin n),
      ∫ x, walshChar S x * walshChar T x ∂γ = if S = T then 1 else 0 := fun S T ↦ by
    let φ : Fin n → Bool → ℝ := fun i b ↦ (if i ∈ S then (if b then (-1 : ℝ) else 1) else 1) *
      (if i ∈ T then (if b then (-1 : ℝ) else 1) else 1)
    have hp : (fun x : Fin n → Bool ↦ walshChar S x * walshChar T x) =
        fun x ↦ ∏ i : Fin n, φ i (x i) := funext fun x ↦ by
      unfold walshChar
      have hsub : ∀ U : Finset (Fin n), (∏ i ∈ U, if x i then (-1 : ℝ) else 1) =
          ∏ i : Fin n, if i ∈ U then (if x i then (-1 : ℝ) else 1) else 1 := fun U ↦
        (Finset.prod_congr rfl fun i hi ↦ (ite_eq_left hi).symm).trans
          (Finset.prod_subset (Finset.subset_univ U) fun i _ hi ↦ ite_eq_right hi)
      rw [hsub S, hsub T, ← Finset.prod_mul_distrib]
    rw [hp, integral_fintype_prod_eq_prod (f := φ)]
    have hfac : ∀ i : Fin n, ∫ b, φ i b ∂uniformBool = if (i ∈ S ↔ i ∈ T) then 1 else 0 :=
      fun i ↦ by
        rw [integral_uniformBool_eq]
        by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [φ, hS, hT]
    simp_rw [hfac]
    by_cases hST : S = T
    · subst hST; simp
    · rw [ite_eq_right hST]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬(i ∈ S ↔ i ∈ T) := by
        by_contra h; push Not at h; exact hST (Finset.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hparseval : ∀ a : Finset (Fin n) → ℝ, ∫ x, (∑ S, a S * walshChar S x) ^ 2 ∂γ =
      ∑ S, (a S) ^ 2 := fun a ↦ by
    simp_rw [show ∀ x : Fin n → Bool,
        (∑ S : Finset (Fin n), a S * walshChar S x) ^ 2 =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), (a S * a T) *
          (walshChar S x * walshChar T x) from fun x ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_const_mul, horth]; simp [sq]
  have hgf_le : ∫ x, |g x| ^ (2 : ℝ) ∂γ ≤ (3 : ℝ) ^ k * ∫ x, |f x| ^ (2 : ℝ) ∂γ := by
    have hrew : ∀ h : (Fin n → Bool) → ℝ, ∫ x, |h x| ^ (2 : ℝ) ∂γ = ∫ x, (h x) ^ 2 ∂γ :=
      fun h ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs])
    rw [hrew g, hrew f, hparseval (fun S ↦ (Real.sqrt 3) ^ S.card * c S), hparseval c,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hS : k < S.card
    · simp [hdeg S hS]
    · push Not at hS
      rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt (by norm_num)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hS) (sq_nonneg _)
  have hf4 : ∀ x, |f x| ^ (4 : ℝ) = (f x) ^ 4 := fun x ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hf2 : ∀ x, |f x| ^ (2 : ℝ) = (f x) ^ 2 := fun x ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp_rw [hf4] at hbb
  refine hbb.trans ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hgf_le
    (by positivity)).trans_eq ?_)
  simp_rw [hf2]
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2; ring

/-! ### 3. Nelson (1973) 1D & `d`-D Ornstein–Uhlenbeck Hypercontractivity -/

private lemma ou_abs_le (r : ℝ) {φ : ℝ → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ y, |φ y| ≤ B)
    (x : ℝ) : |ouSemigroup r φ x| ≤ B :=
  abs_integral_le_integral_abs.trans ((integral_mono
    (bdd_int_abs _ (hφ.comp (measurable_const.add (measurable_const.mul measurable_id)))
      fun _ ↦ hB _).abs (integrable_const B) fun _ ↦ hB _).trans_eq (by simp))

private lemma ou_hasDerivAt_space (r : ℝ) {φ φ' : ℝ → ℝ} {B B' : ℝ}
    (hφd : ∀ y, HasDerivAt φ (φ' y) y) (hφ'm : Measurable φ')
    (hB : ∀ y, |φ y| ≤ B) (hB' : ∀ y, |φ' y| ≤ B') (x : ℝ) :
    HasDerivAt (ouSemigroup r φ) (Real.exp (-r) * ouSemigroup r φ' x) x := by
  have hφm := (continuous_iff_continuousAt.mpr fun y ↦ (hφd y).continuousAt).measurable
  have hm : ∀ y, Measurable fun z ↦
      φ (Real.exp (-r) * y + Real.sqrt (1 - Real.exp (-2 * r)) * z) :=
    fun _ ↦ hφm.comp (measurable_const.add (measurable_const.mul measurable_id))
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun y z ↦ φ (Real.exp (-r) * y + Real.sqrt (1 - Real.exp (-2 * r)) * z))
    (F' := fun y z ↦ Real.exp (-r) *
      φ' (Real.exp (-r) * y + Real.sqrt (1 - Real.exp (-2 * r)) * z))
    (bound := fun _ ↦ |Real.exp (-r)| * B') (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y ↦ (hm y).aestronglyMeasurable) (bdd_int_abs _ (hm x) fun _ ↦ hB _)
    (measurable_const.mul (hφ'm.comp (measurable_const.add
      (measurable_const.mul measurable_id)))).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hB' _) (abs_nonneg _))
    (integrable_const _) (ae_of_all _ fun _ y _ ↦ ((hφd _).comp y
      (((hasDerivAt_id y).const_mul _).add_const _)).congr_deriv
      (by dsimp only [id_eq]; ring))).2).congr_deriv (integral_const_mul _ _)

/-- **Nelson (1973) 1D Ornstein–Uhlenbeck hypercontractivity** for `C²` `f` with `0 < m ≤ f ≤ M`,
bounded `f', f''`, `1 < p ≤ q`, and `e^{-2 t} ≤ (p - 1) / (q - 1)`.
Adapted from [nelson1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite nelson1973
  "Theorem 3 (1D Ornstein–Uhlenbeck hypercontractivity)" (relation := adapted)]
theorem nelson_ou_hypercontractivity_1d {f f' f'' : ℝ → ℝ}
    (hf_d : ∀ x, HasDerivAt f (f' x) x) (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_m : Measurable f'') {m M C₁ C₂ p q t : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M) (hf'_bd : ∀ x, |f' x| ≤ C₁) (hf''_bd : ∀ x, |f'' x| ≤ C₂)
    (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t) (hsharp : Real.exp (-2 * t) ≤ (p - 1) / (q - 1)) :
    (∫ x, (ouSemigroup t f x) ^ q ∂(gaussianReal 0 1)) ^ (1 / q) ≤
      (∫ x, (f x) ^ p ∂(gaussianReal 0 1)) ^ (1 / p) := by
  let γ := gaussianReal 0 (1 : ℝ≥0); have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hMp : 0 < M := lt_of_lt_of_le hm ((hf_bd 0).1.trans (hf_bd 0).2)
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (hf'_bd 0)
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_d x).continuousAt).measurable
  have hf'm : Measurable f' :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_d x).continuousAt).measurable
  let c : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let s : ℝ → ℝ := fun r ↦ Real.sqrt (1 - Real.exp (-2 * r))
  let u := fun r x ↦ ouSemigroup r f x; let ux := fun r x ↦ c r * ouSemigroup r f' x
  let uxx := fun r x ↦ (c r) ^ 2 * ouSemigroup r f'' x
  let qt : ℝ → ℝ := fun r ↦ 1 + (p - 1) * Real.exp (2 * r / 1)
  have hqt_ge : ∀ r, 0 ≤ r → p ≤ qt r := fun r hr ↦ by
    dsimp only [qt]; rw [div_one]; nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2 * r)]
  have hq_le_qt : q ≤ qt t := by
    have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr hq)).mp hsharp)
      (Real.exp_pos (2 * t)).le
    rw [mul_right_comm (Real.exp (-2 * t)), ← Real.exp_add,
      show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul] at h2
    dsimp only [qt]; rw [div_one]; linarith
  have hf_abs : ∀ y, |f y| ≤ M := fun y ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd y).1)]; exact (hf_bd y).2
  have h_m : ∀ r x {φ : ℝ → ℝ}, Measurable φ → Measurable fun z ↦ φ (c r * x + s r * z) :=
    fun _ _ _ hφ ↦ hφ.comp (measurable_const.add (measurable_const.mul measurable_id))
  have h_i : ∀ r x {φ : ℝ → ℝ} {B : ℝ}, Measurable φ → (∀ y, |φ y| ≤ B) →
      Integrable (fun z ↦ φ (c r * x + s r * z)) γ := fun r x _ _ hφ hB ↦
    bdd_int_abs γ (h_m r x hφ) fun _ ↦ hB _
  have hub : ∀ r x, m ≤ u r x ∧ u r x ≤ M := fun r x ↦
    avg_Icc_of_bd γ (h_i r x hfm hf_abs) fun _ ↦ hf_bd _
  have huxb : ∀ r, 0 ≤ r → ∀ x, |ux r x| ≤ C₁ := fun r hr x ↦ by
    dsimp only [ux]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (ou_abs_le r hf'm hf'_bd x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have huxxb : ∀ r, 0 ≤ r → ∀ x, |uxx r x| ≤ C₂ := fun r hr x ↦ by
    dsimp only [uxx]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hc1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_mul (by nlinarith [Real.exp_pos (-r)]) (ou_abs_le r hf''_m hf''_bd x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu_dx : ∀ r x, HasDerivAt (u r) (ux r x) x := fun r x ↦
    ou_hasDerivAt_space r hf_d hf'm hf_abs hf'_bd x
  have hux_dx : ∀ r x, HasDerivAt (ux r) (uxx r x) x := fun r x ↦
    ((ou_hasDerivAt_space r hf'_d hf''_m hf'_bd hf''_bd x).const_mul (c r)).congr_deriv
      (by dsimp only [uxx, c]; ring)
  have hum : ∀ r, Measurable (u r) := fun r ↦ (continuous_iff_continuousAt.mpr
    fun x ↦ (hu_dx r x).continuousAt).measurable
  have huxm : ∀ r, Measurable (ux r) := fun r ↦ (continuous_iff_continuousAt.mpr
    fun x ↦ (hux_dx r x).continuousAt).measurable
  have huxxm : ∀ r, Measurable (uxx r) := fun r ↦ by
    rw [show uxx r = deriv (ux r) from funext fun x ↦ (hux_dx r x).deriv.symm]
    exact measurable_deriv (ux r)
  let Mf : ℝ → ℝ := fun r ↦ ∫ x, (u r x) ^ qt r ∂γ
  let Df : ℝ → ℝ := fun r ↦
    ∫ x, (u r x) ^ qt r * Real.log ((u r x) ^ qt r) ∂γ - Mf r * Real.log (Mf r)
  let Ef : ℝ → ℝ := fun r ↦ ∫ x, ((qt r / 2) * (u r x) ^ (qt r / 2 - 1) * ux r x) ^ 2 ∂γ
  have hMp_f : ∀ r ∈ Set.Icc 0 t, 0 < Mf r := fun r hr ↦
    have hq0 : 0 ≤ qt r := by linarith [hqt_ge r hr.1]
    lt_of_lt_of_le (Real.rpow_pos_of_pos hm _) (avg_Icc_of_bd γ (bdd_rpow_int γ (hum r) hm hq0
      (hub r)) fun x ↦ ⟨Real.rpow_le_rpow hm.le (hub r x).1 hq0,
        Real.rpow_le_rpow (lt_of_lt_of_le hm (hub r x).1).le (hub r x).2 hq0⟩).1
  have hlsi : ∀ r ∈ Set.Ioo 0 t, Df r ≤ 2 * 1 * Ef r := fun r hr ↦ by
    have h1 := gaussian_gross_lsi_1d (f := fun x ↦ (u r x) ^ (qt r / 2))
      (f' := fun x ↦ (qt r / 2) * (u r x) ^ (qt r / 2 - 1) * ux r x)
      (f'' := fun x ↦ (qt r / 2) * ((qt r / 2 - 1) * (u r x) ^ (qt r / 2 - 2) * (ux r x) ^ 2 +
        (u r x) ^ (qt r / 2 - 1) * uxx r x))
      (fun x ↦ ((hu_dx r x).rpow_const (Or.inl (lt_of_lt_of_le hm (hub r x).1).ne')).congr_deriv
        (by ring))
      (fun x ↦ ((((hu_dx r x).rpow_const (Or.inl (lt_of_lt_of_le hm (hub r x).1).ne')).const_mul
        (qt r / 2)).mul (hux_dx r x)).congr_deriv (by
          rw [show qt r / 2 - 1 - 1 = qt r / 2 - 2 by ring]; ring))
      (measurable_const.mul (((measurable_const.mul ((hum r).pow_const (qt r / 2 - 2))).mul
        ((huxm r).pow_const 2)).add (((hum r).pow_const (qt r / 2 - 1)).mul (huxxm r))))
      (m := m ^ (qt r / 2)) (M := M ^ (qt r / 2)) (Real.rpow_pos_of_pos hm _)
      (fun x ↦ ⟨Real.rpow_le_rpow hm.le (hub r x).1 (by linarith [hqt_ge r hr.1.le]),
        Real.rpow_le_rpow (lt_of_lt_of_le hm (hub r x).1).le (hub r x).2
          (by linarith [hqt_ge r hr.1.le])⟩)
      (C₁ := |qt r / 2| * max (m ^ (qt r / 2 - 1)) (M ^ (qt r / 2 - 1)) * C₁)
      (fun x ↦ by
        have hpu : 0 < u r x := lt_of_lt_of_le hm (hub r x).1
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpu _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (rpow_le_max_endpoints hm (hub r x).1 (hub r x).2) (abs_nonneg _))
          (huxb r hr.1.le x) (abs_nonneg _) (by positivity))
      (C₂ := |qt r / 2| *
        (|qt r / 2 - 1| * max (m ^ (qt r / 2 - 2)) (M ^ (qt r / 2 - 2)) * C₁ ^ 2 +
        max (m ^ (qt r / 2 - 1)) (M ^ (qt r / 2 - 1)) * C₂))
      (fun x ↦ by
        have hpu : 0 < u r x := lt_of_lt_of_le hm (hub r x).1; rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpu _),
            abs_of_nonneg (sq_nonneg (ux r x))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (rpow_le_max_endpoints hm (hub r x).1 (hub r x).2) (abs_nonneg _))
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (huxb r hr.1.le x) 2)
            (sq_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpu _)]
          exact mul_le_mul (rpow_le_max_endpoints hm (hub r x).1 (hub r x).2)
            (huxxb r hr.1.le x) (abs_nonneg _) (by positivity))
    rw [show (fun x ↦ ((u r x) ^ (qt r / 2)) ^ 2) = fun x ↦ (u r x) ^ qt r from funext fun x ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (lt_of_lt_of_le hm (hub r x).1).le]
      congr 1; push_cast; ring] at h1
    unfold Df Ef; unfold muEnt at h1; dsimp only [Mf, γ] at *; linarith [h1]
  have hM_cont : ContinuousOn Mf (Set.Icc 0 t) := fun r hr ↦ by
    have hqc : Continuous qt := continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 1)))
    have hu_c : ∀ x, Tendsto (fun r' ↦ u r' x) (𝓝[Set.Icc 0 t] r) (𝓝 (u r x)) := fun x ↦
      tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ M)
        (Eventually.of_forall fun r' ↦ (h_m r' x hfm).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_abs _)
        (integrable_const _) (ae_of_all _ fun z ↦
          (continuous_iff_continuousAt.mpr fun y ↦ (hf_d y).continuousAt).continuousAt.tendsto.comp
            ((((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).mul_const x).add
              (((Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)))).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds).mul_const z)))
    refine tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ max 1 (M ^ qt t))
      (Eventually.of_forall fun r' ↦ ((hum r').pow_const _).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with r' (hr' : r' ∈ Set.Icc 0 t)
        exact ae_of_all _ fun x ↦ by
          have hpu : 0 < u r' x := lt_of_lt_of_le hm (hub r' x).1
          have hql : 0 ≤ qt r' := by linarith [hqt_ge r' hr'.1]
          have hqh : qt r' ≤ qt t := by dsimp only [qt]; gcongr; exact hr'.2
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpu _)]
          refine (Real.rpow_le_rpow hpu.le (hub r' x).2 hql).trans ?_
          exact (le_total 1 M).elim
            (fun h ↦ (Real.rpow_le_rpow_of_exponent_le h hqh).trans (le_max_right _ _))
            (fun h ↦ (Real.rpow_le_one hMp.le h hql).trans (le_max_left _ _)))
      (integrable_const _) (ae_of_all _ fun x ↦ (hu_c x).rpow
        (hqc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Or.inl (lt_of_lt_of_le hm (hub r x).1).ne'))
  have hM_d : ∀ r ∈ Set.Ioo 0 t, ∃ m' : ℝ,
      let qr := 1 + (p - 1) * Real.exp (2 * r / 1)
      let qr' := (2 / 1) * (p - 1) * Real.exp (2 * r / 1)
      HasDerivAt Mf m' r ∧
        m' ≤ (qr' / qr) * (Df r + Mf r * Real.log (Mf r)) - (4 * (qr - 1) / qr) * Ef r := by
    intro r hr
    let δ : ℝ := min (r / 2) ((t - r) / 2)
    have hδ : 0 < δ := lt_min (by linarith [hr.1]) (by linarith [hr.2])
    have hsub : ∀ r' ∈ Metric.ball r δ, r' ∈ Set.Ioo 0 t := fun r' hr' ↦ by
      have hab : |r' - r| < δ := by simpa [Real.dist_eq] using hr'
      have h1 : δ ≤ r / 2 := min_le_left _ _; have h2 : δ ≤ (t - r) / 2 := min_le_right _ _
      exact ⟨by linarith [(abs_lt.mp hab).1], by linarith [(abs_lt.mp hab).2]⟩
    have hu_dt : ∀ r' ∈ Set.Ioo 0 t, ∀ x,
        HasDerivAt (fun w ↦ u w x) (uxx r' x - x * ux r' x) r' := fun r' hr' x ↦ by
      have hsp : 0 < s r' := Real.sqrt_pos.mpr
        (by linarith [Real.exp_lt_one_iff.mpr (by linarith [hr'.1] : -2 * r' < 0)])
      have hcd : ∀ w, HasDerivAt c (-c w) w := fun w ↦ ((hasDerivAt_id w).neg.exp).congr_deriv
        (by change Real.exp (-w) * -1 = -Real.exp (-w); ring)
      have hsd : ∀ w, 0 < w → HasDerivAt s ((c w) ^ 2 / s w) w := fun w hw ↦ by
        have hpw : 0 < 1 - Real.exp (-2 * w) := by
          linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)]
        have harg : HasDerivAt (fun z ↦ 1 - Real.exp (-2 * z)) (2 * Real.exp (-2 * w)) w := by
          have h1 := ((hasDerivAt_id w).const_mul (-2)).exp
          exact ((hasDerivAt_const w (1 : ℝ)).sub h1).congr_deriv (by
            change 0 - Real.exp (-2 * w) * (-2 * 1) = 2 * Real.exp (-2 * w); ring)
        refine (harg.sqrt hpw.ne').congr_deriv ?_
        change 2 * Real.exp (-2 * w) / (2 * Real.sqrt (1 - Real.exp (-2 * w))) =
          Real.exp (-w) ^ 2 / Real.sqrt (1 - Real.exp (-2 * w))
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-w) = -2 * w by push_cast; ring]
        field_simp [(Real.sqrt_pos.mpr hpw).ne']
      have hs_lo : 0 < s (r' / 2) := Real.sqrt_pos.mpr
        (by linarith [Real.exp_lt_one_iff.mpr (by linarith [hr'.1] : -2 * (r' / 2) < 0)])
      have hdi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun w z ↦ f (c w * x + s w * z))
        (F' := fun w z ↦ f' (c w * x + s w * z) * (-c w * x + ((c w) ^ 2 / s w) * z))
        (bound := fun z ↦ C₁ * (|x| + |z| / s (r' / 2)))
        (Metric.ball_mem_nhds r' (by linarith [hr'.1] : 0 < r' / 2))
        (Eventually.of_forall fun w ↦ (h_m w x hfm).aestronglyMeasurable) (h_i r' x hfm hf_abs)
        ((h_m r' x hf'm).mul (measurable_const.add
          (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun z w hw ↦ by
          have hgt : r' / 2 < w := by
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hw : |w - r'| < r' / 2)).1]
          have hsw : s (r' / 2) ≤ s w := Real.sqrt_le_sqrt
            (by linarith [Real.exp_le_exp.mpr (by linarith : -2 * w ≤ -2 * (r' / 2))])
          have hc1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr'.1])
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (hf'_bd _) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_nonneg _) hC1
          · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul_of_nonneg_right hc1 (abs_nonneg x)).trans_eq (one_mul _)
          · rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos (Real.exp_pos _))
              (lt_of_lt_of_le hs_lo hsw))]
            exact (mul_le_mul_of_nonneg_right
              (div_le_div₀ zero_le_one (by nlinarith [Real.exp_pos (-w)]) hs_lo hsw)
              (abs_nonneg z)).trans_eq (by ring))
        (((integrable_const |x|).add
          (integrable_abs_std_gauss.div_const (s (r' / 2)))).const_mul C₁)
        (ae_of_all _ fun z w hw ↦ (hf_d _).comp w (((hcd w).mul_const x).add
          ((hsd w (by
            have hab : |w - r'| < r' / 2 := by simpa [Real.dist_eq] using hw
            linarith [(abs_lt.mp hab).1, hr'.1])
            ).mul_const z)))).2
      have hi1 := (h_i r' x hf'm hf'_bd).const_mul (-c r' * x)
      have hi2 := ((integrable_abs_std_gauss.const_mul C₁).mono'
        (measurable_id.mul (h_m r' x hf'm)).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          dsimp only [Pi.mul_apply, id_eq]; rw [Real.norm_eq_abs, abs_mul, mul_comm C₁ |z|]
          exact mul_le_mul_of_nonneg_left (hf'_bd _) (abs_nonneg z))).const_mul ((c r') ^ 2 / s r')
      have hst := gaussian_stein_ibp (h := fun z ↦ f' (c r' * x + s r' * z))
        (h' := fun z ↦ s r' * f'' (c r' * x + s r' * z))
        (fun z ↦ ((hf'_d _).comp z (((hasDerivAt_id z).const_mul (s r')).const_add
          (c r' * x))).congr_deriv (by dsimp only [id_eq]; ring))
        (measurable_const.mul (h_m r' x hf''_m)) (fun _ ↦ hf'_bd _)
        (fun _ ↦ by
          rw [abs_mul, abs_of_pos hsp]; exact mul_le_mul_of_nonneg_left (hf''_bd _) hsp.le)
      refine hdi.congr_deriv ?_
      rw [show (fun z ↦ f' (c r' * x + s r' * z) * (-c r' * x + ((c r') ^ 2 / s r') * z)) =
            fun z ↦ (-c r' * x) * f' (c r' * x + s r' * z) +
              ((c r') ^ 2 / s r') * (z * f' (c r' * x + s r' * z)) from funext fun _ ↦ by ring,
        integral_add (f := fun z ↦ (-c r' * x) * f' (c r' * x + s r' * z))
          (g := fun z ↦ ((c r') ^ 2 / s r') * (z * f' (c r' * x + s r' * z))) hi1 hi2,
        integral_const_mul, integral_const_mul, hst, integral_const_mul]
      simp only [uxx, ux, ouSemigroup, c, s, neg_mul]
      have hsp2 : Real.sqrt (1 - Real.exp (-(r' * 2))) ≠ 0 := by
        rw [show 1 - Real.exp (-(r' * 2)) = 1 - Real.exp (-2 * r') by congr 2; ring]; exact hsp.ne'
      dsimp only [γ]; field_simp [hsp2]; ring
    let qr := qt r; let qr' := (2 / 1) * (p - 1) * Real.exp (2 * r / 1)
    let B1 := max 1 (M ^ qt t); let B2 := max 1 (M ^ (qt t - 1))
    let Bq' := (2 / 1) * (p - 1) * Real.exp (2 * t / 1); let Lmax := max |Real.log m| |Real.log M|
    have hqr_p : 0 < qr := lt_trans zero_lt_one (lt_of_lt_of_le hp (hqt_ge r hr.1.le))
    have hrb : ∀ {α : ℝ} (w : ℝ) x, (u w x) ^ α ≤ max (m ^ α) (M ^ α) := fun w x ↦
      rpow_le_max_endpoints hm (hub w x).1 (hub w x).2
    have hrb1 : ∀ (w : ℝ), w ∈ Set.Ioo 0 t → ∀ x, (u w x) ^ (qt w - 1) ≤ B2 := fun w hw x ↦ by
      have hpu : 0 < u w x := lt_of_lt_of_le hm (hub w x).1
      have hqw : p ≤ qt w := hqt_ge w hw.1.le
      refine (Real.rpow_le_rpow hpu.le (hub w x).2 (by linarith)).trans ((le_total 1 M).elim
        (fun h ↦ (Real.rpow_le_rpow_of_exponent_le h (by dsimp only [qt]; gcongr; exact hw.2.le)
          ).trans (le_max_right _ _))
        (fun h ↦ (Real.rpow_le_one hMp.le h (by linarith)).trans (le_max_left _ _)))
    have hd_Mf := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x ↦ (u w x) ^ qt w)
      (F' := fun w x ↦ (2 / 1 * (p - 1) * Real.exp (2 * w / 1) / qt w) *
          ((u w x) ^ qt w * Real.log ((u w x) ^ qt w)) +
        qt w * (u w x) ^ (qt w - 1) * (uxx w x - x * ux w x))
      (bound := fun x ↦ Bq' * B1 * Lmax + qt t * B2 * (C₂ + |x| * C₁))
      (Metric.ball_mem_nhds r hδ)
      (Eventually.of_forall fun w ↦ ((hum w).pow_const _).aestronglyMeasurable)
      (bdd_rpow_int γ (hum r) hm hqr_p.le (hub r))
      (((measurable_const.mul (((hum r).pow_const _).mul (Real.measurable_log.comp
          ((hum r).pow_const _)))).add ((measurable_const.mul ((hum r).pow_const _)).mul
          ((huxxm r).sub (measurable_id.mul (huxm r)))))).aestronglyMeasurable
      (ae_of_all _ fun x w hw ↦ by
        have hw' := hsub w hw; have hpu : 0 < u w x := lt_of_lt_of_le hm (hub w x).1
        have hqw : p ≤ qt w := hqt_ge w hw'.1.le
        have hqh : qt w ≤ qt t := by dsimp only [qt]; gcongr; exact hw'.2.le
        have hqwp : 0 < qt w := by linarith
        have huq : (u w x) ^ qt w ≤ B1 :=
          (Real.rpow_le_rpow hpu.le (hub w x).2 hqwp.le).trans ((le_total 1 M).elim
            (fun h ↦ (Real.rpow_le_rpow_of_exponent_le h hqh).trans (le_max_right _ _))
            (fun h ↦ (Real.rpow_le_one hMp.le h hqwp.le).trans (le_max_left _ _)))
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Real.log_rpow hpu, show 2 / 1 * (p - 1) * Real.exp (2 * w / 1) / qt w *
              ((u w x) ^ qt w * (qt w * Real.log (u w x))) =
              (2 / 1 * (p - 1) * Real.exp (2 * w / 1)) * (u w x) ^ qt w * Real.log (u w x) by
                field_simp [hqwp.ne'],
            abs_mul, abs_mul,
            abs_of_pos (by positivity : 0 < 2 / 1 * (p - 1) * Real.exp (2 * w / 1)),
            abs_of_pos (Real.rpow_pos_of_pos hpu _)]
          have hl : |Real.log (u w x)| ≤ Lmax := abs_log_le_max hm (hub w x).1 (hub w x).2
          exact mul_le_mul (mul_le_mul (by dsimp only [Bq']; gcongr; exact hw'.2.le) huq
            (Real.rpow_pos_of_pos hpu _).le (by positivity)) hl (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_of_pos hqwp, abs_of_pos (Real.rpow_pos_of_pos hpu _)]
          refine mul_le_mul (mul_le_mul hqh (hrb1 w hw' x) (Real.rpow_pos_of_pos hpu _).le
              (by linarith)) ((abs_sub _ _).trans (add_le_add (huxxb w hw'.1.le x) ?_))
            (abs_nonneg _) (by positivity)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxb w hw'.1.le x) (abs_nonneg x))
      ((integrable_const (Bq' * B1 * Lmax)).add
        (((integrable_const C₂).add (integrable_abs_std_gauss.mul_const C₁)).const_mul (qt t * B2)))
      (ae_of_all _ fun x w hw ↦ by
        have hw' := hsub w hw; have hpu : 0 < u w x := lt_of_lt_of_le hm (hub w x).1
        have hqd : HasDerivAt qt (2 / 1 * (p - 1) * Real.exp (2 * w / 1)) w :=
          ((hasDerivAt_const w (1 : ℝ)).add ((((hasDerivAt_id w).const_mul 2).div_const 1).exp
            |>.const_mul (p - 1))).congr_deriv (by dsimp only [id_eq]; ring)
        refine ((hu_dt w hw' x).rpow hqd hpu).congr_deriv ?_
        rw [Real.log_rpow hpu]; field_simp [(by linarith [hqt_ge w hw'.1.le] : qt w ≠ 0), hpu.ne']
        ring)).2
    have hibp : ∫ x, qr * (u r x) ^ (qr - 1) * (uxx r x - x * ux r x) ∂γ =
        -(4 * (qr - 1) / qr) * Ef r := by
      let Bur := max (m ^ (qr - 1)) (M ^ (qr - 1)); let Bur2 := max (m ^ (qr - 2)) (M ^ (qr - 2))
      have hqr1 : 0 ≤ qr - 1 := by
        linarith [lt_of_lt_of_le hp (hqt_ge r hr.1.le)]
      have h_bA : ∀ x, |qr * (qr - 1) * (u r x) ^ (qr - 2) * (ux r x) ^ 2| ≤
          qr * (qr - 1) * Bur2 * C₁ ^ 2 := fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hqr_p.le hqr1)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub r x).1) _).le) (sq_nonneg _))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hrb r x) (mul_nonneg hqr_p.le hqr1))
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (huxb r hr.1.le x) 2)
          (sq_nonneg _) (mul_nonneg (mul_nonneg hqr_p.le hqr1)
            ((Real.rpow_pos_of_pos hm _).le.trans (le_max_left _ _)))
      have h_bB : ∀ x, |qr * (u r x) ^ (qr - 1) * uxx r x| ≤ qr * Bur * C₂ := fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos hqr_p,
          abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub r x).1) _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hrb r x) hqr_p.le)
          (huxxb r hr.1.le x) (abs_nonneg _) (by positivity)
      have hi_a := bdd_int_abs γ
        ((measurable_const.mul ((hum r).pow_const _)).mul ((huxm r).pow_const 2)) h_bA
      have hi_b := bdd_int_abs γ ((measurable_const.mul ((hum r).pow_const _)).mul (huxxm r)) h_bB
      have hi_x := (integrable_abs_std_gauss.mul_const (qr * Bur * C₁)).mono'
        (measurable_id.mul ((measurable_const (a := qr).mul ((hum r).pow_const (qr - 1))).mul
          (huxm r))).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          have hpu : 0 < u r x := lt_of_lt_of_le hm (hub r x).1
          dsimp only [Pi.mul_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hqr_p,
            abs_of_pos (Real.rpow_pos_of_pos hpu (qr - 1))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hrb r x)
            hqr_p.le) (huxb r hr.1.le x) (abs_nonneg _) (by positivity)) (abs_nonneg x))
      have hst := gaussian_stein_ibp (h := fun x ↦ qr * (u r x) ^ (qr - 1) * ux r x)
        (h' := fun x ↦ qr * (qr - 1) * (u r x) ^ (qr - 2) * (ux r x) ^ 2 +
          qr * (u r x) ^ (qr - 1) * uxx r x)
        (fun x ↦ ((((hu_dx r x).rpow_const (Or.inl (lt_of_lt_of_le hm (hub r x).1).ne')).const_mul
          qr).mul (hux_dx r x)).congr_deriv (by rw [show qr - 1 - 1 = qr - 2 by ring]; ring))
        (((measurable_const.mul ((hum r).pow_const (qr - 2))).mul ((huxm r).pow_const 2)).add
          ((measurable_const.mul ((hum r).pow_const (qr - 1))).mul (huxxm r)))
        (C := qr * Bur * C₁) (fun x ↦ by
          rw [abs_mul, abs_mul, abs_of_pos hqr_p,
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub r x).1) _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hrb r x) hqr_p.le)
            (huxb r hr.1.le x) (abs_nonneg _) (by positivity))
        (C' := qr * (qr - 1) * Bur2 * C₁ ^ 2 + qr * Bur * C₂)
        (fun x ↦ (abs_add_le _ _).trans (add_le_add (h_bA x) (h_bB x)))
      rw [integral_add (f := fun x ↦ qr * (qr - 1) * (u r x) ^ (qr - 2) * (ux r x) ^ 2)
        (g := fun x ↦ qr * (u r x) ^ (qr - 1) * uxx r x) hi_a hi_b] at hst
      have hEf_eq : ∫ x, qr * (qr - 1) * (u r x) ^ (qr - 2) * (ux r x) ^ 2 ∂γ =
          (4 * (qr - 1) / qr) * Ef r := by
        dsimp only [Ef]; rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hsq : ((u r x) ^ (qr / 2 - 1)) ^ 2 = (u r x) ^ (qr - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (lt_of_lt_of_le hm (hub r x).1).le]
          congr 1; push_cast; ring
        dsimp only [ux]; rw [show qt r = qr from rfl, mul_pow, mul_pow, mul_pow, hsq]
        field_simp [hqr_p.ne']; ring
      rw [show (fun x ↦ qr * (u r x) ^ (qr - 1) * (uxx r x - x * ux r x)) =
            fun x ↦ qr * (u r x) ^ (qr - 1) * uxx r x - x * (qr * (u r x) ^ (qr - 1) * ux r x) from
          funext fun _ ↦ by ring,
        integral_sub (f := fun x ↦ qr * (u r x) ^ (qr - 1) * uxx r x)
          (g := fun x ↦ x * (qr * (u r x) ^ (qr - 1) * ux r x)) hi_b hi_x]
      linarith
    have hi_ent : Integrable (fun x ↦ (qr' / qr) * ((u r x) ^ qr * Real.log ((u r x) ^ qr))) γ :=
      bdd_int_abs γ (measurable_const.mul (((hum r).pow_const _).mul
        (Real.measurable_log.comp ((hum r).pow_const _)))) fun x ↦ by
        have hpu : 0 < u r x := lt_of_lt_of_le hm (hub r x).1
        have hlo := Real.rpow_le_rpow hm.le (hub r x).1 hqr_p.le
        have hhi := Real.rpow_le_rpow hpu.le (hub r x).2 hqr_p.le
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < qr' / qr),
          abs_of_pos (Real.rpow_pos_of_pos hpu _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hhi
          (abs_log_le_max (Real.rpow_pos_of_pos hm _) hlo hhi) (abs_nonneg _) (by positivity))
          (by positivity)
    have hi_d2 : Integrable (fun x ↦ qr * (u r x) ^ (qr - 1) * (uxx r x - x * ux r x)) γ :=
      (((integrable_const C₂).add
        (integrable_abs_std_gauss.mul_const C₁)).const_mul (qr * B2)).mono'
        ((measurable_const.mul ((hum r).pow_const _)).mul
          ((huxxm r).sub (measurable_id.mul (huxm r)))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hqr_p,
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub r x).1) _)]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hrb1 r hr x) hqr_p.le)
            ((abs_sub _ _).trans (add_le_add (huxxb r hr.1.le x) ?_))
            (abs_nonneg _) (by positivity)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxb r hr.1.le x) (abs_nonneg x))
    exact ⟨_, hd_Mf, by rw [integral_add
      (f := fun x ↦ (qr' / qr) * ((u r x) ^ qr * Real.log ((u r x) ^ qr)))
      (g := fun x ↦ qr * (u r x) ^ (qr - 1) * (uxx r x - x * ux r x)) hi_ent hi_d2,
      integral_const_mul, hibp]; dsimp only [Df, qr', qr]; linarith⟩
  have hhc := gross_hypercontractivity_of_lsi (c := 1) (p := p) (T := t) zero_lt_one hp ht
    hM_cont hMp_f hM_d hlsi
  rw [show Mf 0 = ∫ x, (f x) ^ p ∂γ by dsimp only [Mf, u, qt, ouSemigroup]; simp] at hhc
  exact (lp_norm_mono γ (hum t) hm (hub t) (by linarith) hq_le_qt).trans hhc

/-- **`d`-dimensional Ornstein–Uhlenbeck Mehler semigroup** on `(Fin d → ℝ) → ℝ`. -/
def ouSemigroupPi (d : ℕ) (t : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ z, f (fun i ↦ Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i)
    ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)

/-- **Nelson (1973) `d`-D Ornstein–Uhlenbeck hypercontractivity** on
`Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)` (ALL `d : ℕ`, `1 < p ≤ q < ∞`,
`e^{-2 t} ≤ (p - 1) / (q - 1)`), tensorized via `minkowski_lintegral_le`.
Adapted from [nelson1973]; differs from the cited statement in formalization scope. -/
@[main_result, cite nelson1973
  "Theorem 3 (d-dimensional Ornstein–Uhlenbeck hypercontractivity)"
  (relation := adapted)]
theorem nelson_ou_hypercontractivity_pi : ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}
    {f' f'' : Fin d → (Fin d → ℝ) → ℝ}, Measurable f →
    (∀ i x, HasDerivAt (fun y ↦ f (Function.update x i y)) (f' i x) (x i)) →
    (∀ i x, HasDerivAt (fun y ↦ f' i (Function.update x i y)) (f'' i x) (x i)) →
    (∀ i, Measurable (f' i)) → (∀ i, Measurable (f'' i)) →
    ∀ {m M C₁ C₂ p q t : ℝ}, 0 < m → (∀ x, m ≤ f x ∧ f x ≤ M) →
    (∀ i x, |f' i x| ≤ C₁) → (∀ i x, |f'' i x| ≤ C₂) →
    1 < p → p ≤ q → 0 ≤ t → Real.exp (-2 * t) ≤ (p - 1) / (q - 1) →
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    (∫ x, (ouSemigroupPi d t f x) ^ q ∂γ) ^ (1 / q) ≤ (∫ x, (f x) ^ p ∂γ) ^ (1 / p)
  | 0, f, _, _, _, _, _, _, _, _, _, _, _, p, q, t, hm, hf_bd, _, _, hp, hpq, _, _ => by
    intro γ; let x₀ : Fin 0 → ℝ := fun i ↦ i.elim0
    have hc : ∀ h : (Fin 0 → ℝ) → ℝ, ∫ x, h x ∂γ = h x₀ := fun h ↦ by
      rw [show h = fun _ ↦ h x₀ from funext fun x ↦ congrArg h (funext fun i ↦ i.elim0),
        integral_const]; simp
    have hT : ouSemigroupPi 0 t f x₀ = f x₀ := by
      unfold ouSemigroupPi
      rw [show (fun z : Fin 0 → ℝ ↦ f fun i ↦ Real.exp (-t) * x₀ i +
          Real.sqrt (1 - Real.exp (-2 * t)) * z i) = fun _ ↦ f x₀ from
            funext fun _ ↦ congrArg f (funext fun i ↦ i.elim0), integral_const]; simp
    have hfp : 0 ≤ f x₀ := (lt_of_lt_of_le hm (hf_bd x₀).1).le
    rw [hc (fun x ↦ (ouSemigroupPi 0 t f x) ^ q), hc (fun x ↦ (f x) ^ p), hT, ← Real.rpow_mul hfp,
      ← Real.rpow_mul hfp, mul_one_div_cancel (by linarith), mul_one_div_cancel (by linarith)]
  | k + 1, f, f', f'', hf_m, hf_d, hf'_d, hf'_m, hf''_m, m, M, C₁, C₂, p, q, t,
      hm, hf_bd, hf'_bd, hf''_bd, hp, hpq, ht, hsharp => by
    intro γ; have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hMp := lt_of_lt_of_le hm ((hf_bd 0).1.trans (hf_bd 0).2)
    have hfa (x) : |f x| ≤ M := (abs_of_pos (lt_of_lt_of_le hm (hf_bd x).1)).trans_le (hf_bd x).2
    let γ1 := gaussianReal 0 (1 : ℝ≥0)
    let γk := Measure.pi fun _ : Fin k ↦ gaussianReal 0 (1 : ℝ≥0)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
    let c := Real.exp (-t); let s := Real.sqrt (1 - Real.exp (-2 * t))
    let g : ℝ → (Fin k → ℝ) → ℝ := fun a w ↦ ouSemigroupPi k t (fun y ↦ f (e.symm (a, y))) w
    have hslice_m : ∀ (φ : (Fin (k + 1) → ℝ) → ℝ) (w : Fin k → ℝ), Measurable φ →
        Measurable fun p : ℝ × (Fin k → ℝ) ↦ φ (e.symm (p.1, fun i ↦ c * w i + s * p.2 i)) :=
      fun _ _ hφ ↦ hφ.comp (e.symm.measurable.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_const.add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))))
    have hgb : ∀ a w, m ≤ g a w ∧ g a w ≤ M := fun a w ↦ by
      have hi := bdd_int_abs γk ((hslice_m f w hf_m).comp
        ((measurable_const (a := a)).prodMk measurable_id)) fun _ ↦ hfa _
      dsimp only [g, ouSemigroupPi]; exact avg_Icc_of_bd γk hi fun _ ↦ hf_bd _
    have hgm : Measurable (Function.uncurry g) := by
      have hc0 : Measurable (Function.uncurry fun (q : ℝ × (Fin k → ℝ)) (z : Fin k → ℝ) ↦
          f (e.symm (q.1, fun i ↦ c * q.2 i + s * z i))) :=
        hf_m.comp (e.symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun i ↦
            (measurable_const.mul ((measurable_pi_apply i).comp
              (measurable_snd.comp measurable_fst))).add
            (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))))
      exact hc0.stronglyMeasurable.integral_prod_right.measurable
    have hu0 : ∀ (q0 : ℝ × (Fin k → ℝ)) (y : ℝ),
        Function.update (e.symm q0) 0 y = e.symm (y, q0.2) := fun q0 y ↦ by
      apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
      · change Function.update (e.symm q0) 0 y 0 = y; simp
      · funext r
        change Function.update (e.symm q0) 0 y r.succ = q0.2 r
        rw [Function.update_of_ne (Fin.succ_ne_zero r)]; exact e_symm_succ q0.1 q0.2 r
    have hus : ∀ (q0 : ℝ × (Fin k → ℝ)) (i : Fin k) (y : ℝ),
        Function.update (e.symm q0) i.succ y = e.symm (q0.1, Function.update q0.2 i y) :=
      fun q0 i y ↦ by
        apply e.injective; rw [e.apply_symm_apply]; apply Prod.ext
        · change Function.update (e.symm q0) i.succ y 0 = q0.1
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; exact e_symm_zero q0.1 q0.2
        · funext r
          change Function.update (e.symm q0) i.succ y r.succ = Function.update q0.2 i y r
          by_cases hr : r = i
          · subst hr; simp
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hr), Function.update_of_ne hr]
            exact e_symm_succ q0.1 q0.2 r
    have hfact : ∀ a w, ouSemigroupPi (k + 1) t f (e.symm (a, w)) =
        ouSemigroup t (fun b ↦ g b w) a := fun a w ↦ by
      unfold ouSemigroupPi ouSemigroup
      have hrew : (fun z : Fin (k + 1) → ℝ ↦ f (fun i ↦ c * e.symm (a, w) i + s * z i)) =
          fun z ↦ f (e.symm (c * a + s * z 0, fun i ↦ c * w i + s * z i.succ)) := funext fun z ↦
        congrArg f (e.injective (Prod.ext
          (by change c * e.symm (a, w) 0 + s * z 0 = e.symm _ 0; rw [e_symm_zero, e_symm_zero])
          (funext fun i ↦ by
            change c * e.symm (a, w) i.succ + s * z i.succ = e.symm _ i.succ
            rw [e_symm_succ, e_symm_succ])))
      have hci := bdd_int_abs γ (hf_m.comp (e.symm.measurable.comp
        (((measurable_const (a := c * a)).add
            ((measurable_const (a := s)).mul (measurable_pi_apply 0))).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_const (a := c * w i)).add
            ((measurable_const (a := s)).mul (measurable_pi_apply i.succ)))))) fun _ ↦ hfa _
      have hpull : ∫ z, f (e.symm (c * a + s * z 0, fun i ↦ c * w i + s * z i.succ)) ∂γ =
          ∫ q : ℝ × (Fin k → ℝ), f (e.symm (c * a + s * q.1, fun i ↦ c * w i + s * q.2 i))
            ∂(γ1.prod γk) := by
        rw [← hmp.integral_comp' (fun z ↦
          f (e.symm (c * a + s * z 0, fun i ↦ c * w i + s * z i.succ)))]
        refine integral_congr_ae (ae_of_all _ fun ⟨q1, q2⟩ ↦ by
          dsimp only [Function.comp_def, e]; simp_rw [e_symm_zero, e_symm_succ])
      change ∫ z, f (fun i ↦ c * e.symm (a, w) i + s * z i) ∂γ = ∫ z, g (c * a + s * z) w ∂γ1
      rw [hrew, hpull, integral_prod _ ((hmp.integrable_comp_of_integrable hci).congr
        (ae_of_all _ fun ⟨q1, q2⟩ ↦ by
          simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, e, e_symm_zero, e_symm_succ]))]
      simp only [g, ouSemigroupPi, c, s, γ1]
    have hPm : Measurable (ouSemigroupPi (k + 1) t f) := by
      have hc0 : Measurable (Function.uncurry fun (x z : Fin (k + 1) → ℝ) ↦
          f (fun i ↦ c * x i + s * z i)) :=
        hf_m.comp (measurable_pi_iff.mpr fun i ↦
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
      exact hc0.stronglyMeasurable.integral_prod_right.measurable
    have hPb : ∀ x, m ≤ ouSemigroupPi (k + 1) t f x ∧ ouSemigroupPi (k + 1) t f x ≤ M := fun x ↦ by
      have hi := bdd_int_abs γ (hf_m.comp (measurable_pi_iff.mpr fun i ↦
        (measurable_const (a := c * x i)).add
          ((measurable_const (a := s)).mul (measurable_pi_apply i)))) fun _ ↦ hfa _
      dsimp only [ouSemigroupPi]; exact avg_Icc_of_bd γ hi fun _ ↦ hf_bd _
    have hstep1 : ∀ w, ∫ a, (ouSemigroupPi (k + 1) t f (e.symm (a, w))) ^ q ∂γ1 ≤
        (∫ a, (g a w) ^ p ∂γ1) ^ (q / p) := fun w ↦ by
      have hg_d1 : ∀ (φ φ' : (Fin (k + 1) → ℝ) → ℝ) (B B' : ℝ),
          Measurable φ → Measurable φ' → (∀ x, |φ x| ≤ B) → (∀ x, |φ' x| ≤ B') →
          (∀ x, HasDerivAt (fun y ↦ φ (Function.update x 0 y)) (φ' x) (x 0)) →
          ∀ a, HasDerivAt (fun b ↦ ouSemigroupPi k t (fun y ↦ φ (e.symm (b, y))) w)
            (ouSemigroupPi k t (fun y ↦ φ' (e.symm (a, y))) w) a :=
        fun φ φ' B B' hφm hφ'm hB hB' hφd a ↦ by
          unfold ouSemigroupPi
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γk)
            (F := fun b z ↦ φ (e.symm (b, fun i ↦ c * w i + s * z i)))
            (F' := fun b z ↦ φ' (e.symm (b, fun i ↦ c * w i + s * z i)))
            (bound := fun _ ↦ B') (Metric.ball_mem_nhds a one_pos)
            (Eventually.of_forall fun b ↦ ((hslice_m φ w hφm).comp
              ((measurable_const (a := b)).prodMk measurable_id)).aestronglyMeasurable)
            (bdd_int_abs γk ((hslice_m φ w hφm).comp
              ((measurable_const (a := a)).prodMk measurable_id)) fun _ ↦ hB _)
            ((hslice_m φ' w hφ'm).comp
              ((measurable_const (a := a)).prodMk measurable_id)).aestronglyMeasurable
            (ae_of_all _ fun _ _ _ ↦ by rw [Real.norm_eq_abs]; exact hB' _) (integrable_const _)
            (ae_of_all _ fun z b _ ↦ by
              have h := hφd (e.symm (b, fun i ↦ c * w i + s * z i)); rw [e_symm_zero] at h
              exact h.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦
                congrArg φ (hu0 (b, fun i ↦ c * w i + s * z i) b').symm))).2
      have hb_ou : ∀ (φ : (Fin (k + 1) → ℝ) → ℝ) (B : ℝ), Measurable φ → (∀ x, |φ x| ≤ B) →
          ∀ a, |ouSemigroupPi k t (fun y ↦ φ (e.symm (a, y))) w| ≤ max B 0 := fun φ B hφm hB a ↦
        abs_integral_le_integral_abs.trans
          ((integral_mono (bdd_int_abs γk (C := max B 0) (continuous_abs.measurable.comp
              ((hslice_m φ w hφm).comp ((measurable_const (a := a)).prodMk measurable_id)))
              fun _ ↦ by
                dsimp only [Function.comp_def, id_eq]; rw [abs_abs]
                exact (hB _).trans (le_max_left B 0))
            (integrable_const (max B 0)) fun _ ↦ (hB _).trans (le_max_left _ _)).trans_eq (by simp))
      have h1d := nelson_ou_hypercontractivity_1d (f := fun b ↦ g b w)
        (f' := fun b ↦ ouSemigroupPi k t (fun y ↦ f' 0 (e.symm (b, y))) w)
        (f'' := fun b ↦ ouSemigroupPi k t (fun y ↦ f'' 0 (e.symm (b, y))) w)
        (hg_d1 f (f' 0) M C₁ hf_m (hf'_m 0) hfa (hf'_bd 0) (hf_d 0))
        (hg_d1 (f' 0) (f'' 0) C₁ C₂ (hf'_m 0) (hf''_m 0) (hf'_bd 0) (hf''_bd 0) (hf'_d 0))
        (hslice_m (f'' 0) w (hf''_m 0)).stronglyMeasurable.integral_prod_right.measurable
        hm (fun a ↦ hgb a w) (hb_ou (f' 0) C₁ (hf'_m 0) (hf'_bd 0))
        (hb_ou (f'' 0) C₂ (hf''_m 0) (hf''_bd 0)) hp hpq ht hsharp
      have hnn_lhs : 0 ≤ ∫ a, (ouSemigroup t (fun b ↦ g b w) a) ^ q ∂γ1 :=
        integral_nonneg fun a ↦ Real.rpow_nonneg (hfact a w ▸ (lt_of_lt_of_le hm (hPb _).1).le) q
      have hnn_rhs : 0 ≤ ∫ a, (g a w) ^ p ∂γ1 :=
        integral_nonneg fun a ↦ Real.rpow_nonneg (lt_of_lt_of_le hm (hgb a w).1).le p
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn_lhs _) h1d hq0.le
      rw [← Real.rpow_mul hnn_lhs, one_div_mul_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul hnn_rhs, one_div_mul_eq_div] at hr
      exact hr.trans_eq' (integral_congr_ae (ae_of_all _ fun a ↦ by dsimp only; rw [hfact a w]))
    have hPqi := bdd_rpow_int (γ1.prod γk) (hPm.comp e.symm.measurable) hm hq0.le fun _ ↦ hPb _
    have hfpi := bdd_rpow_int (γ1.prod γk) (hf_m.comp e.symm.measurable) hm hp0.le fun _ ↦ hf_bd _
    have hg_nn : ∀ a w, 0 ≤ g a w := fun a w ↦ (lt_of_lt_of_le hm (hgb a w).1).le
    have ⟨hgp_i, hRHS_i, hmink_r⟩ :=
      minkowski_real_rpow γk γ1 hgm hp0 hpq hMp.le hg_nn fun a w ↦ (hgb a w).2
    have hih : ∀ a, (∫ w, (g a w) ^ q ∂γk) ^ (p / q) ≤
        ∫ w, (f (e.symm (a, w))) ^ p ∂γk := fun a ↦ by
      let hsm := e.symm.measurable.comp ((measurable_const (a := a)).prodMk measurable_id)
      have h1 := nelson_ou_hypercontractivity_pi k (f := fun y ↦ f (e.symm (a, y)))
        (f' := fun i y ↦ f' i.succ (e.symm (a, y))) (f'' := fun i y ↦ f'' i.succ (e.symm (a, y)))
        (hf_m.comp hsm)
        (fun i y ↦ by
          have h := hf_d i.succ (e.symm (a, y)); rw [e_symm_succ] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
            congrArg f (hus (a, y) i z).symm))
        (fun i y ↦ by
          have h := hf'_d i.succ (e.symm (a, y)); rw [e_symm_succ] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
            congrArg (f' i.succ) (hus (a, y) i z).symm))
        (fun i ↦ (hf'_m i.succ).comp hsm) (fun i ↦ (hf''_m i.succ).comp hsm)
        hm (fun _ ↦ hf_bd _) (fun i _ ↦ hf'_bd i.succ _) (fun i _ ↦ hf''_bd i.succ _)
        hp hpq ht hsharp
      have hnn1 : 0 ≤ ∫ w, (g a w) ^ q ∂γk := integral_nonneg fun w ↦ Real.rpow_nonneg (hg_nn a w) q
      have hnn2 : 0 ≤ ∫ w, (f (e.symm (a, w))) ^ p ∂γk :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (lt_of_lt_of_le hm (hf_bd _).1).le p
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) h1 hp0.le
      rw [← Real.rpow_mul hnn1, one_div_mul_eq_div, ← Real.rpow_mul hnn2,
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hr; exact hr
    have hnn_P : 0 ≤ ∫ w, ∫ a, (ouSemigroupPi (k + 1) t f (e.symm (a, w))) ^ q ∂γ1 ∂γk :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (lt_of_lt_of_le hm (hPb _).1).le q
    have hl_le : (∫ x, (ouSemigroupPi (k + 1) t f x) ^ q ∂γ) ^ (p / q) ≤ ∫ x, (f x) ^ p ∂γ := by
      have hPqi' : Integrable (fun q0 : ℝ × (Fin k → ℝ) ↦
          (ouSemigroupPi (k + 1) t f (e.symm q0)) ^ q) (γ1.prod γk) := hPqi
      have hfpi' : Integrable (fun q0 : ℝ × (Fin k → ℝ) ↦ (f (e.symm q0)) ^ p) (γ1.prod γk) := hfpi
      rw [← hmp.integral_comp' (fun x ↦ (ouSemigroupPi (k + 1) t f x) ^ q),
        integral_prod_symm _ hPqi', ← hmp.integral_comp' (fun x ↦ (f x) ^ p), integral_prod _ hfpi']
      exact (Real.rpow_le_rpow hnn_P (integral_mono hPqi'.integral_prod_right hgp_i hstep1)
        (by positivity)).trans (hmink_r.trans (integral_mono hRHS_i hfpi'.integral_prod_left hih))
    have hPx : 0 ≤ ∫ x, (ouSemigroupPi (k + 1) t f x) ^ q ∂γ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (lt_of_lt_of_le hm (hPb _).1).le q
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hPx _) hl_le (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hPx, show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']] at hfin
    exact hfin

/-! ### 4. Endpoint `p = 1` Bonami–Beckner Hypercontractivity -/

private instance instIsProbUniformBool : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩

private lemma boolNoiseOp_one : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
    boolNoiseOp n 1 f x = f x
  | 0, f, x => by
    unfold boolNoiseOp
    have : ∀ i : Fin 0, IsProbabilityMeasure (berBias (x i) 1) := fun i ↦ i.elim0
    rw [show f = fun _ ↦ f x from funext fun y ↦ congrArg f (funext fun i ↦ i.elim0),
      integral_const]; simp
  | k + 1, f, x => by
    have : ∀ b : Bool, IsProbabilityMeasure (berBias b 1) := fun b ↦
      isProbBerBias b ⟨by norm_num, le_rfl⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ berBias (x i) 1) 0).symm e
    unfold boolNoiseOp
    rw [← hmp.integral_comp' f, integral_prod _ Integrable.of_finite]
    have h0 : berBias (x 0) 1 =
        ENNReal.ofReal ((1 + 1) / 2) • Measure.dirac (x 0) +
        ENNReal.ofReal ((1 - 1) / 2) • Measure.dirac (!(x 0)) := rfl
    change ∫ a : Bool, ∫ y : Fin k → Bool, f (e.symm (a, y))
        ∂(Measure.pi fun i : Fin k ↦ berBias (x i.succ) 1) ∂(berBias (x 0) 1) = f x
    rw [h0, integral_berBias (x 0) (by norm_num : (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1)]
    have hih := boolNoiseOp_one k (fun y ↦ f (e.symm (x 0, y))) (fun i ↦ x i.succ)
    unfold boolNoiseOp at hih
    have hx : e.symm (x 0, fun i ↦ x i.succ) = x := by
      have : (x 0, fun i : Fin k ↦ x i.succ) = e x := Prod.ext rfl rfl
      rw [this, e.symm_apply_apply]
    have hfx : f (e.symm (x 0, fun i ↦ x i.succ)) = f x := congrArg f hx
    have hmid : (1 + (1 : ℝ)) / 2 * (∫ y, f (e.symm (x 0, y))
          ∂(Measure.pi fun i : Fin k ↦ berBias (x i.succ) 1)) +
        (1 - 1) / 2 * (∫ y, f (e.symm (!(x 0), y))
          ∂(Measure.pi fun i : Fin k ↦ berBias (x i.succ) 1)) = f x := by
      rw [hih, hfx]; ring
    exact hmid

/-- `boolNoiseOp n 0 f` is the constant expectation `∫ y, f y ∂(uniformBoolPi n)`. -/
lemma boolNoiseOp_zero (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    boolNoiseOp n 0 f x = ∫ y, f y ∂(Measure.pi fun _ : Fin n ↦ uniformBool) := by
  unfold boolNoiseOp
  have hber : ∀ b : Bool, berBias b 0 = uniformBool := fun b ↦ by
    unfold berBias uniformBool
    have h1 : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) = (1 : ℝ≥0∞) / 2 := by
      rw [add_zero, ENNReal.ofReal_div_of_pos two_pos]; norm_num
    have h2 : ENNReal.ofReal ((1 - (0 : ℝ)) / 2) = (1 : ℝ≥0∞) / 2 := by
      rw [sub_zero, ENNReal.ofReal_div_of_pos two_pos]; norm_num
    rw [h1, h2]; cases b <;> simp [add_comm]
  simp_rw [hber]

/-- **`L¹`-contraction of the Bonami–Beckner noise operator** for all `n : ℕ` and
`-1 ≤ ρ ≤ 1`. -/
theorem bonami_beckner_l1_contraction : ∀ (n : ℕ) {ρ : ℝ}, -1 ≤ ρ ∧ ρ ≤ 1 →
    ∀ (f : (Fin n → Bool) → ℝ),
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    ∫ x, |boolNoiseOp n ρ f x| ∂γ ≤ ∫ x, |f x| ∂γ
  | 0, ρ, _, f => by
    intro γ; let x₀ : Fin 0 → Bool := fun i ↦ i.elim0
    have hconst : ∀ g : (Fin 0 → Bool) → ℝ, ∫ x, g x ∂γ = g x₀ := fun g ↦ by
      rw [show g = fun _ ↦ g x₀ from funext fun x ↦ congrArg g (funext fun i ↦ i.elim0),
        integral_const]; simp
    have hT : boolNoiseOp 0 ρ f x₀ = f x₀ := by
      unfold boolNoiseOp
      have : ∀ i : Fin 0, IsProbabilityMeasure (berBias (x₀ i) ρ) := fun i ↦ i.elim0
      rw [show f = fun _ ↦ f x₀ from funext fun x ↦ congrArg f (funext fun i ↦ i.elim0),
        integral_const]; simp
    rw [hconst (fun x ↦ |boolNoiseOp 0 ρ f x|), hconst (fun x ↦ |f x|), hT]
  | k + 1, ρ, hρ, f => by
    intro γ
    have : IsProbabilityMeasure uniformBool := ⟨by
      simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
        show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
    have : ∀ b : Bool, IsProbabilityMeasure (berBias b ρ) := fun b ↦ isProbBerBias b hρ
    let γk := Measure.pi fun _ : Fin k ↦ uniformBool
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ uniformBool) 0).symm e
    let f₀ : (Fin k → Bool) → ℝ := fun y ↦ f (e.symm (false, y))
    let f₁ : (Fin k → Bool) → ℝ := fun y ↦ f (e.symm (true, y))
    have hT_split : ∀ (b : Bool) (y : Fin k → Bool),
        boolNoiseOp (k + 1) ρ f (e.symm (b, y)) =
          (1 + ρ) / 2 * boolNoiseOp k ρ (fun z ↦ f (e.symm (b, z))) y +
          (1 - ρ) / 2 * boolNoiseOp k ρ (fun z ↦ f (e.symm (!b, z))) y := fun b y ↦ by
      unfold boolNoiseOp
      have hmp' := (measurePreserving_piFinSuccAbove
        (fun i : Fin (k + 1) ↦ berBias (e.symm (b, y) i) ρ) 0).symm e
      have hb0 : e.symm (b, y) 0 = b := congrArg Prod.fst (e.apply_symm_apply (b, y))
      have hbs : ∀ i : Fin k, e.symm (b, y) i.succ = y i := fun i ↦
        congrFun (congrArg Prod.snd (e.apply_symm_apply (b, y))) i
      rw [← hmp'.integral_comp' f, integral_prod _ Integrable.of_finite]
      have h0 : berBias (e.symm (b, y) 0) ρ = berBias b ρ := by rw [hb0]
      change ∫ a : Bool, ∫ z : Fin k → Bool, f (e.symm (a, z))
          ∂(Measure.pi fun i : Fin k ↦ berBias (e.symm (b, y) i.succ) ρ)
          ∂(berBias (e.symm (b, y) 0) ρ) = _
      rw [h0, berBias, integral_berBias b hρ]
      simp_rw [hbs]
    have hp1 : 0 ≤ (1 + ρ) / 2 := by linarith [hρ.1]
    have hp2 : 0 ≤ (1 - ρ) / 2 := by linarith [hρ.2]
    rw [← hmp.integral_comp' (fun x ↦ |boolNoiseOp (k + 1) ρ f x|),
      integral_prod _ Integrable.of_finite, integral_uniformBool_eq,
      ← hmp.integral_comp' (fun x ↦ |f x|),
      integral_prod _ Integrable.of_finite, integral_uniformBool_eq]
    have hstep : ∀ b : Bool,
        ∫ y, |boolNoiseOp (k + 1) ρ f (e.symm (b, y))| ∂γk ≤
          (1 + ρ) / 2 * ∫ y, |boolNoiseOp k ρ (fun z ↦ f (e.symm (b, z))) y| ∂γk +
          (1 - ρ) / 2 * ∫ y, |boolNoiseOp k ρ (fun z ↦ f (e.symm (!b, z))) y| ∂γk := fun b ↦ by
      have hint_rhs : Integrable (fun y ↦
          (1 + ρ) / 2 * |boolNoiseOp k ρ (fun z ↦ f (e.symm (b, z))) y| +
          (1 - ρ) / 2 * |boolNoiseOp k ρ (fun z ↦ f (e.symm (!b, z))) y|) γk :=
        Integrable.of_finite
      refine (integral_mono Integrable.of_finite hint_rhs fun y ↦ ?_).trans_eq ?_
      · rw [hT_split b y]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hp1]
        · rw [abs_mul, abs_of_nonneg hp2]
      · rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const_mul]
    have hih0 := bonami_beckner_l1_contraction k hρ f₀
    have hih1 := bonami_beckner_l1_contraction k hρ f₁
    have hs0 := hstep false; have hs1 := hstep true
    have hsum0 : ∫ y, |boolNoiseOp (k + 1) ρ f (e.symm (false, y))| ∂γk ≤
        (1 + ρ) / 2 * ∫ y, |f₀ y| ∂γk + (1 - ρ) / 2 * ∫ y, |f₁ y| ∂γk :=
      hs0.trans (add_le_add (mul_le_mul_of_nonneg_left hih0 hp1)
        (mul_le_mul_of_nonneg_left hih1 hp2))
    have hsum1 : ∫ y, |boolNoiseOp (k + 1) ρ f (e.symm (true, y))| ∂γk ≤
        (1 + ρ) / 2 * ∫ y, |f₁ y| ∂γk + (1 - ρ) / 2 * ∫ y, |f₀ y| ∂γk :=
      hs1.trans (add_le_add (mul_le_mul_of_nonneg_left hih1 hp1)
        (mul_le_mul_of_nonneg_left hih0 hp2))
    change (∫ y, |boolNoiseOp (k + 1) ρ f (e.symm (true, y))| ∂γk +
        ∫ y, |boolNoiseOp (k + 1) ρ f (e.symm (false, y))| ∂γk) / 2 ≤
        (∫ y, |f₁ y| ∂γk + ∫ y, |f₀ y| ∂γk) / 2
    linarith

/-- **Bonami–Beckner Hypercontractivity Theorem including `p = 1`** on `Fin n → Bool`:
for all `n : ℕ`, `1 ≤ p ≤ q < ∞`, `0 ≤ ρ`, with `ρ ≤ 1` if `p = q = 1` and
`ρ ≤ √((p - 1) / (q - 1))` otherwise, and arbitrary `f : (Fin n → Bool) → ℝ`. -/
theorem bonami_beckner_hypercontractivity_ge_one (n : ℕ) {p q ρ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hρ0 : 0 ≤ ρ)
    (hρ : if p = 1 ∧ q = 1 then ρ ≤ 1 else ρ ≤ Real.sqrt ((p - 1) / (q - 1)))
    (f : (Fin n → Bool) → ℝ) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    (∫ x, |boolNoiseOp n ρ f x| ^ q ∂γ) ^ (1 / q) ≤ (∫ x, |f x| ^ p ∂γ) ^ (1 / p) := by
  intro γ
  have : IsProbabilityMeasure uniformBool := ⟨by
    simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  by_cases hp1 : p = 1
  · subst hp1
    by_cases hq1 : q = 1
    · subst hq1
      simp only [and_self, ↓reduceIte] at hρ
      simpa [Real.rpow_one] using bonami_beckner_l1_contraction n ⟨by linarith, hρ⟩ f
    · rw [ite_eq_right (by simp [hq1])] at hρ
      have hρz : ρ = 0 := le_antisymm (by simpa using hρ) hρ0
      subst hρz
      have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hpq
      simp_rw [boolNoiseOp_zero]
      rw [integral_const, probReal_univ, one_smul,
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        div_one, Real.rpow_one]
      simpa [Real.rpow_one] using (abs_integral_le_integral_abs (μ := γ) (f := f))
  · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    rw [ite_eq_right (by tauto)] at hρ
    exact bonami_beckner_hypercontractivity n hp_gt hpq hρ0 hρ f

/-! ### 5. Gross (1975) Equivalence on the Discrete Hypercube Markov Semigroup -/

/-- Infinitesimal generator of the Bonami–Beckner Markov semigroup `P_t = boolNoiseOp n (e^{-t})`:
`L f(x) = ∑_i (f(x^{i ↦ !x_i}) - f(x)) / 2`. -/
def cubeGen (n : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (f (Function.update x i (!x i)) - f x) / 2

/-- Dirichlet form associated to the discrete hypercube generator `cubeGen n`:
`ℰ(f, g) = (1 / 4) * ∑_i ∫ (f(x) - f(x^{i ↦ !x_i})) * (g(x) - g(x^{i ↦ !x_i})) ∂γ`. -/
def cubeDirichletForm (n : ℕ) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  let γ := Measure.pi fun _ : Fin n ↦ uniformBool
  (1 / 4) * ∑ i : Fin n,
    ∫ x, (f x - f (Function.update x i (!x i))) * (g x - g (Function.update x i (!x i))) ∂γ

/-- Smooth polynomial extension of `boolNoiseOp n ρ f x` valid for all `ρ : ℝ`. -/
def cubeNoisePoly (n : ℕ) (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, (∏ i : Fin n, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * f y

lemma cubeNoisePoly_eq_boolNoiseOp : ∀ (n : ℕ) {ρ : ℝ}, -1 ≤ ρ ∧ ρ ≤ 1 →
    ∀ (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
    cubeNoisePoly n ρ f x = boolNoiseOp n ρ f x
  | 0, ρ, _, f, x => by
    unfold cubeNoisePoly boolNoiseOp
    have : ∀ i : Fin 0, IsProbabilityMeasure (berBias (x i) ρ) := fun i ↦ i.elim0
    rw [show f = fun _ ↦ f x from funext fun y ↦ congrArg f (funext fun i ↦ i.elim0),
      integral_const]
    simp [show (Measure.pi fun i : Fin 0 ↦ berBias (x i) ρ).real Set.univ = 1 by simp]
  | k + 1, ρ, hρ, f, x => by
    have : ∀ b : Bool, IsProbabilityMeasure (berBias b ρ) := fun b ↦ isProbBerBias b hρ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ berBias (x i) ρ) 0).symm e
    have hR : boolNoiseOp (k + 1) ρ f x =
        (1 + ρ) / 2 * boolNoiseOp k ρ (fun w ↦ f (e.symm (x 0, w))) (fun j ↦ x j.succ) +
        (1 - ρ) / 2 * boolNoiseOp k ρ (fun w ↦ f (e.symm (!x 0, w))) (fun j ↦ x j.succ) := by
      unfold boolNoiseOp
      rw [← hmp.integral_comp' f, integral_prod _ Integrable.of_finite]
      exact integral_berBias (x 0) hρ _
    rw [hR, ← cubeNoisePoly_eq_boolNoiseOp k hρ, ← cubeNoisePoly_eq_boolNoiseOp k hρ]
    unfold cubeNoisePoly
    rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
    have hbool : ∀ h : Bool → ℝ, ∑ b : Bool, h b = h (x 0) + h (!(x 0)) := fun h ↦ by
      cases x 0 <;> simp [add_comm]
    rw [hbool, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
    · change ((∏ i : Fin (k + 1),
          if x i = e.symm (x 0, w) i then (1 + ρ) / 2 else (1 - ρ) / 2) * f (e.symm (x 0, w))) = _
      rw [Fin.prod_univ_succ]
      have h0 : e.symm (x 0, w) 0 = x 0 := congrArg Prod.fst (e.apply_symm_apply _)
      have hs : ∀ j : Fin k, e.symm (x 0, w) j.succ = w j := fun j ↦
        congrFun (congrArg Prod.snd (e.apply_symm_apply _)) j
      simp only [h0, hs, ↓reduceIte]; ring
    · change ((∏ i : Fin (k + 1),
          if x i = e.symm (!(x 0), w) i then (1 + ρ) / 2 else (1 - ρ) / 2) *
          f (e.symm (!(x 0), w))) = _
      rw [Fin.prod_univ_succ]
      have h0 : e.symm (!(x 0), w) 0 = !(x 0) := congrArg Prod.fst (e.apply_symm_apply _)
      have hs : ∀ j : Fin k, e.symm (!(x 0), w) j.succ = w j := fun j ↦
        congrFun (congrArg Prod.snd (e.apply_symm_apply _)) j
      have hne : x 0 ≠ !(x 0) := by cases hx : x 0 <;> decide
      simp only [h0, hs, hne, ↓reduceIte]; ring

/-- Exact integration by parts: `∫ f * (-L g) ∂γ = ℰ(f, g)`. -/
theorem cube_dirichletForm_eq_neg_gen (n : ℕ) (f g : (Fin n → Bool) → ℝ) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    ∫ x, f x * (-cubeGen n g x) ∂γ = cubeDirichletForm n f g := by
  intro γ
  have : IsProbabilityMeasure uniformBool := ⟨by
    simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hflip_mp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → Bool ↦
      Function.update x i (!x i)) γ γ := fun i ↦ by
    cases n with
    | zero => exact i.elim0
    | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) i
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ uniformBool) i).symm e
      have hnot : MeasurePreserving Bool.not uniformBool uniformBool :=
        ⟨measurable_of_countable _, Measure.ext fun S _ ↦ by
          rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
          simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
            Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
          by_cases h1 : true ∈ S <;> by_cases h2 : false ∈ S <;> simp [h1, h2, add_comm]⟩
      have hprod_mp : MeasurePreserving (fun q : Bool × (Fin k → Bool) ↦ (!q.1, q.2))
          (uniformBool.prod (Measure.pi fun _ : Fin k ↦ uniformBool))
          (uniformBool.prod (Measure.pi fun _ : Fin k ↦ uniformBool)) :=
        hnot.prod (MeasurePreserving.id _)
      have hconj : (fun x : Fin (k + 1) → Bool ↦ Function.update x i (!x i)) =
          e.symm ∘ (fun q ↦ (!q.1, q.2)) ∘ e := funext fun x ↦ by
        apply e.injective; rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
        apply Prod.ext
        · change Function.update x i (!x i) i = !x i; simp
        · funext j
          change Function.update x i (!x i) (i.succAbove j) = x (i.succAbove j)
          rw [Function.update_of_ne (Fin.succAbove_ne i j)]
      have hgoal : MeasurePreserving (e.symm ∘ (fun q : Bool × (Fin k → Bool) ↦ (!q.1, q.2)) ∘ e)
          (Measure.pi fun _ : Fin (k + 1) ↦ uniformBool)
          (Measure.pi fun _ : Fin (k + 1) ↦ uniformBool) :=
        hmp.comp (hprod_mp.comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ uniformBool) i))
      rw [hconj]; exact hgoal
  have hsum : ∫ x, f x * (-cubeGen n g x) ∂γ =
      ∑ i : Fin n, ∫ x, f x * ((g x - g (Function.update x i (!x i))) / 2) ∂γ := by
    have hrew : (fun x ↦ f x * (-cubeGen n g x)) =
        fun x ↦ ∑ i : Fin n, f x * ((g x - g (Function.update x i (!x i))) / 2) :=
      funext fun x ↦ by
        unfold cubeGen; rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  rw [hsum, cubeDirichletForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap : ∫ x, f x * ((g x - g (Function.update x i (!x i))) / 2) ∂γ =
      ∫ x, f (Function.update x i (!x i)) *
        ((g (Function.update x i (!x i)) - g x) / 2) ∂γ := by
    let flipEquiv : (Fin n → Bool) ≃ᵐ (Fin n → Bool) :=
      MeasurableEquiv.mk
        { toFun := fun x ↦ Function.update x i (!x i)
          invFun := fun x ↦ Function.update x i (!x i)
          left_inv := fun x ↦ by simp [Function.update_idem, Function.update_eq_self]
          right_inv := fun x ↦ by simp [Function.update_idem, Function.update_eq_self] }
        (measurable_of_countable _) (measurable_of_countable _)
    have hmp_f : MeasurePreserving flipEquiv γ γ := hflip_mp i
    have h := hmp_f.integral_comp'
      (fun x ↦ f x * ((g x - g (Function.update x i (!x i))) / 2))
    dsimp only [Function.comp_def, flipEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at h
    rw [← h]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinv : Function.update (Function.update x i (!x i)) i
        (!(Function.update x i (!x i) i)) = x := by
      simp [Function.update_idem, Function.update_eq_self]
    simp
  have hadd : 2 * ∫ x, f x * ((g x - g (Function.update x i (!x i))) / 2) ∂γ =
      (1 / 2) * ∫ x, (f x - f (Function.update x i (!x i))) *
        (g x - g (Function.update x i (!x i))) ∂γ := by
    calc 2 * ∫ x, f x * ((g x - g (Function.update x i (!x i))) / 2) ∂γ
        = ∫ x, f x * ((g x - g (Function.update x i (!x i))) / 2) ∂γ +
          ∫ x, f (Function.update x i (!x i)) *
            ((g (Function.update x i (!x i)) - g x) / 2) ∂γ := by rw [← hswap]; ring
      _ = ∫ x, (f x * ((g x - g (Function.update x i (!x i))) / 2) +
            f (Function.update x i (!x i)) *
              ((g (Function.update x i (!x i)) - g x) / 2)) ∂γ :=
          (integral_add Integrable.of_finite Integrable.of_finite).symm
      _ = (1 / 2) * ∫ x, (f x - f (Function.update x i (!x i))) *
            (g x - g (Function.update x i (!x i))) ∂γ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  linarith

/-- **Exact Kolmogorov forward equation** for `cubeNoisePoly n (e^{-t}) f` (all `t : ℝ`). -/
theorem hasDerivAt_cubeNoisePoly_exp : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (t : ℝ),
    HasDerivAt (fun s ↦ cubeNoisePoly n (Real.exp (-s)) f x)
      (cubeGen n (cubeNoisePoly n (Real.exp (-t)) f) x) t
  | 0, f, x, t => by
    have hconst : (fun s : ℝ ↦ cubeNoisePoly 0 (Real.exp (-s)) f x) = fun _ ↦ f x :=
      funext fun s ↦ by
        unfold cubeNoisePoly
        have hsing : (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
          ext y; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun i ↦ i.elim0),
            fun _ ↦ Finset.mem_univ _⟩
        rw [hsing]; simp
    rw [hconst]; unfold cubeGen
    exact (hasDerivAt_const t (f x)).congr_deriv Finset.sum_empty.symm
  | k + 1, f, x, t => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Bool) 0
    let b := x 0; let y : Fin k → Bool := fun j ↦ x j.succ
    let f₀ : (Fin k → Bool) → ℝ := fun w ↦ f (e.symm (b, w))
    let f₁ : (Fin k → Bool) → ℝ := fun w ↦ f (e.symm (!b, w))
    have hsplit : ∀ (ρ : ℝ) (z : Fin (k + 1) → Bool),
        cubeNoisePoly (k + 1) ρ f z =
          (1 + ρ) / 2 * cubeNoisePoly k ρ (fun w ↦ f (e.symm (z 0, w))) (fun j ↦ z j.succ) +
          (1 - ρ) / 2 * cubeNoisePoly k ρ (fun w ↦ f (e.symm (!z 0, w))) (fun j ↦ z j.succ) :=
      fun ρ z ↦ by
        unfold cubeNoisePoly
        rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
        have hbool : ∀ h : Bool → ℝ, ∑ c : Bool, h c = h (z 0) + h (!(z 0)) := fun h ↦ by
          cases z 0 <;> simp [add_comm]
        rw [hbool, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
        · change ((∏ i : Fin (k + 1),
              if z i = e.symm (z 0, w) i then (1 + ρ) / 2 else (1 - ρ) / 2) *
              f (e.symm (z 0, w))) = _
          rw [Fin.prod_univ_succ]
          have h0 : e.symm (z 0, w) 0 = z 0 := congrArg Prod.fst (e.apply_symm_apply _)
          have hs : ∀ j : Fin k, e.symm (z 0, w) j.succ = w j := fun j ↦
            congrFun (congrArg Prod.snd (e.apply_symm_apply _)) j
          simp only [h0, hs, ↓reduceIte]; ring
        · change ((∏ i : Fin (k + 1),
              if z i = e.symm (!(z 0), w) i then (1 + ρ) / 2 else (1 - ρ) / 2) *
              f (e.symm (!(z 0), w))) = _
          rw [Fin.prod_univ_succ]
          have h0 : e.symm (!(z 0), w) 0 = !(z 0) := congrArg Prod.fst (e.apply_symm_apply _)
          have hs : ∀ j : Fin k, e.symm (!(z 0), w) j.succ = w j := fun j ↦
            congrFun (congrArg Prod.snd (e.apply_symm_apply _)) j
          have hne : z 0 ≠ !(z 0) := by cases hz : z 0 <;> decide
          simp only [h0, hs, hne, ↓reduceIte]; ring
    have hd0 := hasDerivAt_cubeNoisePoly_exp k f₀ y t
    have hd1 := hasDerivAt_cubeNoisePoly_exp k f₁ y t
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).neg.exp).congr_deriv
        (by change Real.exp (-t) * -1 = -Real.exp (-t); ring)
    have hmul := (((he.const_add 1).div_const 2).mul hd0).add
      ((((hasDerivAt_const t 1).sub he).div_const 2).mul hd1)
    have hfun : (fun s ↦ cubeNoisePoly (k + 1) (Real.exp (-s)) f x) =
        fun s ↦ (1 + Real.exp (-s)) / 2 * cubeNoisePoly k (Real.exp (-s)) f₀ y +
          (1 - Real.exp (-s)) / 2 * cubeNoisePoly k (Real.exp (-s)) f₁ y :=
      funext fun s ↦ hsplit (Real.exp (-s)) x
    rw [hfun]; refine hmul.congr_deriv ?_
    have hgen_eq : cubeGen (k + 1) (cubeNoisePoly (k + 1) (Real.exp (-t)) f) x =
        (cubeNoisePoly (k + 1) (Real.exp (-t)) f (Function.update x 0 (!x 0)) -
          cubeNoisePoly (k + 1) (Real.exp (-t)) f x) / 2 +
        (1 + Real.exp (-t)) / 2 * cubeGen k (cubeNoisePoly k (Real.exp (-t)) f₀) y +
        (1 - Real.exp (-t)) / 2 * cubeGen k (cubeNoisePoly k (Real.exp (-t)) f₁) y := by
      unfold cubeGen; rw [Fin.sum_univ_succ]
      have hsum_tail : ∑ j : Fin k,
          (cubeNoisePoly (k + 1) (Real.exp (-t)) f (Function.update x j.succ (!x j.succ)) -
            cubeNoisePoly (k + 1) (Real.exp (-t)) f x) / 2 =
          (1 + Real.exp (-t)) / 2 * ∑ j : Fin k,
            (cubeNoisePoly k (Real.exp (-t)) f₀ (Function.update y j (!y j)) -
              cubeNoisePoly k (Real.exp (-t)) f₀ y) / 2 +
          (1 - Real.exp (-t)) / 2 * ∑ j : Fin k,
            (cubeNoisePoly k (Real.exp (-t)) f₁ (Function.update y j (!y j)) -
              cubeNoisePoly k (Real.exp (-t)) f₁ y) / 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsplit _ (Function.update x j.succ (!x j.succ)), hsplit _ x]
        have h0 : Function.update x j.succ (!x j.succ) 0 = b :=
          Function.update_of_ne (Fin.succ_ne_zero j).symm (!x j.succ) x
        have ht' : (fun m : Fin k ↦ Function.update x j.succ (!x j.succ) m.succ) =
            Function.update y j (!y j) := funext fun m ↦ by
          by_cases hm : m = j
          · subst hm; simp [y]
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hm), Function.update_of_ne hm]
        rw [h0, ht']; dsimp only [f₀, f₁]; ring
      rw [hsum_tail]; ring
    rw [hgen_eq, hsplit _ (Function.update x 0 (!x 0)), hsplit _ x]
    have h0 : Function.update x 0 (!x 0) 0 = !b := by simp [b]
    have ht' : (fun m : Fin k ↦ Function.update x 0 (!x 0) m.succ) = y := funext fun m ↦ by
      rw [Function.update_of_ne (Fin.succ_ne_zero m)]
    rw [h0, ht', Bool.not_not]; dsimp only [Pi.sub_apply, f₀, f₁]; ring

/-- **Exact Kolmogorov forward equation** for `boolNoiseOp n (e^{-t}) f` on `t > 0`. -/
theorem hasDerivAt_boolNoiseOp_exp (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ boolNoiseOp n (Real.exp (-s)) f x)
      (cubeGen n (boolNoiseOp n (Real.exp (-t)) f) x) t := by
  have heq : (fun s ↦ boolNoiseOp n (Real.exp (-s)) f x) =ᶠ[𝓝 t]
      fun s ↦ cubeNoisePoly n (Real.exp (-s)) f x := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact (cubeNoisePoly_eq_boolNoiseOp n
      ⟨by linarith [Real.exp_pos (-s)], Real.exp_le_one_iff.mpr (by linarith)⟩ f x).symm
  have hgen : cubeGen n (cubeNoisePoly n (Real.exp (-t)) f) x =
      cubeGen n (boolNoiseOp n (Real.exp (-t)) f) x := by
    unfold cubeGen
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cubeNoisePoly_eq_boolNoiseOp n
          ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩,
        cubeNoisePoly_eq_boolNoiseOp n
          ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩]
  rw [← hgen]
  exact (hasDerivAt_cubeNoisePoly_exp n f x t).congr_of_eventuallyEq heq

/-- **Forward Gross (1975) theorem on the hypercube Markov semigroup:**
`LSI(c)` for `cubeDirichletForm n` implies hypercontractivity of `boolNoiseOp n (e^{-t})`
along `e^{-2t/c} ≤ (p - 1) / (q - 1)` for all `1 < p ≤ q < ∞` and `t ≥ 0`. -/
theorem gross_hypercube_hc_of_lsi (n : ℕ) {c : ℝ} (hc : 0 < c)
    (hlsi : ∀ g : (Fin n → Bool) → ℝ,
      let γ := Measure.pi fun _ : Fin n ↦ uniformBool
      ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
        (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ) ≤
        2 * c * cubeDirichletForm n g g)
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hsharp : Real.exp (-2 * t / c) ≤ (p - 1) / (q - 1))
    (f : (Fin n → Bool) → ℝ) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    (∫ x, |boolNoiseOp n (Real.exp (-t)) f x| ^ q ∂γ) ^ (1 / q) ≤
      (∫ x, |f x| ^ p ∂γ) ^ (1 / p) := by
  intro γ
  have : IsProbabilityMeasure uniformBool := ⟨by
    simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpos_case : ∀ g : (Fin n → Bool) → ℝ, (∀ x, 0 < g x) →
      (∫ x, (boolNoiseOp n (Real.exp (-t)) g x) ^ q ∂γ) ^ (1 / q) ≤
        (∫ x, (g x) ^ p ∂γ) ^ (1 / p) := fun g hg ↦ by
    let qt : ℝ → ℝ := fun s ↦ 1 + (p - 1) * Real.exp (2 * s / c)
    let qt' : ℝ → ℝ := fun s ↦ (2 / c) * (p - 1) * Real.exp (2 * s / c)
    let u : ℝ → (Fin n → Bool) → ℝ := fun s x ↦ cubeNoisePoly n (Real.exp (-s)) g x
    let M : ℝ → ℝ := fun s ↦ ∫ x, (u s x) ^ qt s ∂γ
    let D : ℝ → ℝ := fun s ↦
      ∫ x, (u s x) ^ qt s * Real.log ((u s x) ^ qt s) ∂γ - M s * Real.log (M s)
    let E : ℝ → ℝ := fun s ↦
      cubeDirichletForm n (fun x ↦ (u s x) ^ (qt s / 2)) (fun x ↦ (u s x) ^ (qt s / 2))
    have hu_eq : ∀ s, 0 ≤ s → ∀ x, u s x = boolNoiseOp n (Real.exp (-s)) g x := fun s hs x ↦
      cubeNoisePoly_eq_boolNoiseOp n
        ⟨by linarith [Real.exp_pos (-s)], Real.exp_le_one_iff.mpr (by linarith)⟩ g x
    have hu_pos : ∀ s, 0 ≤ s → ∀ x, 0 < u s x := fun s hs x ↦ by
      rw [hu_eq s hs x]
      have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) (Real.exp (-s))) := fun i ↦
        isProbBerBias (x i) ⟨by linarith [Real.exp_pos (-s)],
          Real.exp_le_one_iff.mpr (by linarith)⟩
      obtain ⟨m, _, hm_le⟩ := Finset.exists_min_image Finset.univ g ⟨x, Finset.mem_univ x⟩
      calc 0 < g m := hg m
        _ = ∫ _y, g m ∂(Measure.pi fun i : Fin n ↦ berBias (x i) (Real.exp (-s))) := by simp
        _ ≤ boolNoiseOp n (Real.exp (-s)) g x :=
            integral_mono Integrable.of_finite Integrable.of_finite fun y ↦
              hm_le y (Finset.mem_univ y)
    have hM_pos : ∀ s ∈ Set.Icc 0 t, 0 < M s := fun s hs ↦ by
      obtain ⟨m, _, hm_le⟩ := Finset.exists_min_image Finset.univ (fun x ↦ (u s x) ^ qt s)
        ⟨fun _ ↦ false, Finset.mem_univ _⟩
      calc 0 < (u s m) ^ qt s := Real.rpow_pos_of_pos (hu_pos s hs.1 m) _
        _ = ∫ _x, (u s m) ^ qt s ∂γ := by simp
        _ ≤ M s := integral_mono Integrable.of_finite Integrable.of_finite fun y ↦
            hm_le y (Finset.mem_univ y)
    have hq_d : ∀ s, HasDerivAt qt (qt' s) s := fun s ↦
      ((hasDerivAt_const s (1 : ℝ)).add
        (((((hasDerivAt_id s).const_mul 2).div_const c).exp).const_mul (p - 1))).congr_deriv
        (by dsimp only [qt', id_eq]; ring)
    have hM_cont : ContinuousOn M (Set.Icc 0 t) := fun s hs ↦ by
      have hsum : M = fun r ↦ ∑ x : Fin n → Bool, γ.real {x} * (u r x) ^ qt r :=
        funext fun r ↦ by dsimp only [M]; rw [integral_fintype Integrable.of_finite]; rfl
      rw [hsum]
      have hca : ContinuousAt (fun r ↦ ∑ x : Fin n → Bool, γ.real {x} * (u r x) ^ qt r) s :=
        tendsto_finsetSum _ fun x _ ↦
          ((hasDerivAt_cubeNoisePoly_exp n g x s).continuousAt.tendsto.rpow
            (hq_d s).continuousAt.tendsto (Or.inl (hu_pos s hs.1 x).ne')).const_mul (γ.real {x})
      exact hca.continuousWithinAt
    have hM_d : ∀ s ∈ Set.Ioo 0 t, ∃ m' : ℝ, HasDerivAt M m' s ∧
        m' ≤ (qt' s / qt s) * (D s + M s * Real.log (M s)) -
          (4 * (qt s - 1) / qt s) * E s := fun s hs ↦ by
      have hqs_gt : 1 < qt s := by
        dsimp only [qt]; linarith [mul_pos (sub_pos.mpr hp) (Real.exp_pos (2 * s / c))]
      have hqs_pos : 0 < qt s := by linarith
      have hd_pt : ∀ x, HasDerivAt (fun r ↦ (u r x) ^ qt r)
          ((qt' s / qt s) * ((u s x) ^ qt s * Real.log ((u s x) ^ qt s)) +
            qt s * (u s x) ^ (qt s - 1) * cubeGen n (u s) x) s := fun x ↦ by
        have hux_p := hu_pos s hs.1.le x
        have h := (hasDerivAt_cubeNoisePoly_exp n g x s).rpow (hq_d s) hux_p
        exact h.congr_deriv (by
          rw [Real.log_rpow hux_p, ← (by rw [← Real.rpow_sub_one hux_p.ne'] :
            u s x ^ qt s / u s x = u s x ^ (qt s - 1))]
          field_simp [hqs_pos.ne', hux_p.ne']; ring)
      have hMd : HasDerivAt M (∫ x,
          ((qt' s / qt s) * ((u s x) ^ qt s * Real.log ((u s x) ^ qt s)) +
            qt s * (u s x) ^ (qt s - 1) * cubeGen n (u s) x) ∂γ) s := by
        have hsum : M = fun r ↦ ∑ x : Fin n → Bool, γ.real {x} * (u r x) ^ qt r :=
          funext fun r ↦ by dsimp only [M]; rw [integral_fintype Integrable.of_finite]; rfl
        rw [hsum]
        exact (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
          (hd_pt x).const_mul (γ.real {x})).congr_deriv
          (by rw [integral_fintype Integrable.of_finite]; rfl)
      refine ⟨_, hMd, ?_⟩
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
      have hibp : ∫ x, qt s * (u s x) ^ (qt s - 1) * cubeGen n (u s) x ∂γ =
          -qt s * cubeDirichletForm n (fun x ↦ (u s x) ^ (qt s - 1)) (u s) := by
        have h := cube_dirichletForm_eq_neg_gen n (fun x ↦ (u s x) ^ (qt s - 1)) (u s)
        have hrew : (fun x ↦ qt s * (u s x) ^ (qt s - 1) * cubeGen n (u s) x) =
            fun x ↦ (-qt s) * ((u s x) ^ (qt s - 1) * (-cubeGen n (u s) x)) :=
          funext fun _ ↦ by ring
        rw [hrew, integral_const_mul, h]
      rw [hibp]
      have hgross : E s ≤ (qt s ^ 2 / (4 * (qt s - 1))) *
          cubeDirichletForm n (fun x ↦ (u s x) ^ (qt s - 1)) (u s) := by
        dsimp only [E, cubeDirichletForm]
        rw [← mul_assoc, mul_comm (qt s ^ 2 / (4 * (qt s - 1))) (1 / 4), mul_assoc]
        conv_rhs => rw [Finset.mul_sum]
        have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) h4
        rw [← integral_const_mul]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
        have hgl := two_point_gross_lemma hqs_gt (hu_pos s hs.1.le x).le
          (hu_pos s hs.1.le (Function.update x i (!x i))).le
        have hsq : ∀ a : ℝ, 0 ≤ a → (a ^ (qt s / 2)) ^ 2 = a ^ qt s := fun a ha ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring
        have : (u s x ^ (qt s / 2) - u s (Function.update x i (!x i)) ^ (qt s / 2)) *
            (u s x ^ (qt s / 2) - u s (Function.update x i (!x i)) ^ (qt s / 2)) =
            (u s x ^ (qt s / 2) - u s (Function.update x i (!x i)) ^ (qt s / 2)) ^ 2 := by ring
        rw [this]; exact hgl.trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left hgross
        (by positivity : 0 ≤ 4 * (qt s - 1) / qt s)
      have hcoef : 4 * (qt s - 1) / qt s * (qt s ^ 2 / (4 * (qt s - 1))) = qt s := by
        field_simp [hqs_pos.ne', (sub_pos.mpr hqs_gt).ne']
      rw [← mul_assoc, hcoef] at hmul
      dsimp only [D]; linarith
    have hlsi_s : ∀ s ∈ Set.Ioo 0 t, D s ≤ 2 * c * E s := fun s hs ↦ by
      have h := hlsi (fun x ↦ (u s x) ^ (qt s / 2))
      have hsq : ∀ x, ((u s x) ^ (qt s / 2)) ^ 2 = (u s x) ^ qt s := fun x ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos s hs.1.le x).le]
        congr 1; push_cast; ring
      simpa only [hsq] using h
    have hhc := gross_hypercontractivity_of_lsi hc hp ht hM_cont hM_pos hM_d hlsi_s
    have hq_le_qt : q ≤ qt t := by
      have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr hq)).mp hsharp)
        (Real.exp_pos (2 * t / c)).le
      rw [mul_right_comm (Real.exp (-2 * t / c)), ← Real.exp_add,
        show -2 * t / c + 2 * t / c = 0 by ring, Real.exp_zero, one_mul] at h2
      dsimp only [qt]; linarith
    have hM0 : M 0 = ∫ x, (g x) ^ p ∂γ := by
      dsimp only [M]
      have hu0 : ∀ x, u 0 x = g x := fun x ↦ by
        rw [hu_eq 0 le_rfl x, neg_zero, Real.exp_zero]; exact boolNoiseOp_one n g x
      simp_rw [hu0, show qt 0 = p by dsimp only [qt]; norm_num]
    rw [hM0] at hhc
    have hMt : M t = ∫ x, (boolNoiseOp n (Real.exp (-t)) g x) ^ qt t ∂γ := by
      dsimp only [M]; simp_rw [hu_eq t ht]
    rw [hMt] at hhc
    obtain ⟨a, _, ha_le⟩ := Finset.exists_min_image Finset.univ (u t)
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
    obtain ⟨b, _, hb_ge⟩ := Finset.exists_max_image Finset.univ (u t)
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
    have hmono := lp_norm_mono γ (measurable_of_countable (boolNoiseOp n (Real.exp (-t)) g))
      (hu_pos t ht a) (fun x ↦ by
        rw [← hu_eq t ht x]
        exact ⟨ha_le x (Finset.mem_univ x), hb_ge x (Finset.mem_univ x)⟩) hq0 hq_le_qt
    exact hmono.trans hhc
  have htri : ∀ x, |boolNoiseOp n (Real.exp (-t)) f x| ≤
      boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x := fun x ↦ abs_integral_le_integral_abs
  have hadd : ∀ ε : ℝ, ∀ x,
      boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y| + ε) x =
        boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x + ε := fun ε x ↦ by
    have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) (Real.exp (-t))) := fun i ↦
      isProbBerBias (x i) ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩
    unfold boolNoiseOp
    rw [integral_add Integrable.of_finite (integrable_const ε), integral_const]; simp
  have h1 : Tendsto (fun ε : ℝ ↦
      (∫ x, (boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y| + ε) x) ^ q ∂γ) ^ (1 / q))
      (𝓝[>] 0) (𝓝 ((∫ x, (boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x) ^ q ∂γ) ^ (1 / q))) := by
    simp_rw [hadd]
    have hcont : Continuous (fun ε : ℝ ↦
        (∑ x : Fin n → Bool, γ.real {x} *
          (boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x + ε) ^ q) ^ (1 / q)) :=
      (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have heq : ∀ ε : ℝ,
        (∫ x, (boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x + ε) ^ q ∂γ) ^ (1 / q) =
        (∑ x : Fin n → Bool, γ.real {x} *
          (boolNoiseOp n (Real.exp (-t)) (fun y ↦ |f y|) x + ε) ^ q) ^ (1 / q) := fun ε ↦ by
      rw [integral_fintype Integrable.of_finite]; rfl
    simp_rw [heq]
    have h := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [integral_fintype Integrable.of_finite]
    simpa [Function.comp_def, add_zero, one_div, smul_eq_mul] using h
  have h2 : Tendsto (fun ε : ℝ ↦ (∫ x, (|f x| + ε) ^ p ∂γ) ^ (1 / p))
      (𝓝[>] 0) (𝓝 ((∫ x, |f x| ^ p ∂γ) ^ (1 / p))) := by
    have hcont : Continuous (fun ε : ℝ ↦
        (∑ x : Fin n → Bool, γ.real {x} * (|f x| + ε) ^ p) ^ (1 / p)) :=
      (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have heq : ∀ ε : ℝ, (∫ x, (|f x| + ε) ^ p ∂γ) ^ (1 / p) =
        (∑ x : Fin n → Bool, γ.real {x} * (|f x| + ε) ^ p) ^ (1 / p) := fun ε ↦ by
      rw [integral_fintype Integrable.of_finite]; rfl
    simp_rw [heq]
    have h := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [integral_fintype Integrable.of_finite]
    simpa [Function.comp_def, add_zero, one_div, smul_eq_mul] using h
  have hle_abs := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hpos_case (fun y ↦ |f y| + ε) fun y ↦ by linarith [abs_nonneg (f y)])
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integral_mono Integrable.of_finite Integrable.of_finite fun x ↦
      Real.rpow_le_rpow (abs_nonneg _) (htri x) hq0.le) (by positivity)).trans hle_abs

/-- **Gross (1975) converse on the hypercube Markov semigroup:**
hypercontractivity `‖P_t g‖_{1 + e^{2t/c}} ≤ ‖g‖₂` implies `LSI(c)` for `cubeDirichletForm n`. -/
theorem gross_hypercube_lsi_of_hc (n : ℕ) {c : ℝ} (hc : 0 < c)
    (hhc : ∀ (t : ℝ), 0 ≤ t → ∀ g : (Fin n → Bool) → ℝ,
      let γ := Measure.pi fun _ : Fin n ↦ uniformBool
      (∫ x, |boolNoiseOp n (Real.exp (-t)) g x| ^ (1 + Real.exp (2 * t / c)) ∂γ) ^
        (1 / (1 + Real.exp (2 * t / c))) ≤
        (∫ x, |g x| ^ (2 : ℝ) ∂γ) ^ (1 / (2 : ℝ)))
    (g : (Fin n → Bool) → ℝ) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
      (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ) ≤
      2 * c * cubeDirichletForm n g g := by
  intro γ
  have : IsProbabilityMeasure uniformBool := ⟨by
    simp only [uniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [show (1 : ℝ≥0∞) / 2 + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hpos_case : ∀ h : (Fin n → Bool) → ℝ, (∀ x, 0 < h x) →
      ∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂γ -
        (∫ x, h x ^ 2 ∂γ) * Real.log (∫ x, h x ^ 2 ∂γ) ≤
        2 * c * cubeDirichletForm n h h := fun h hh ↦ by
    let qt : ℝ → ℝ := fun t ↦ 1 + Real.exp (2 * t / c)
    let u : ℝ → (Fin n → Bool) → ℝ := fun t x ↦ cubeNoisePoly n (Real.exp (-t)) h x
    let M : ℝ → ℝ := fun t ↦ ∫ x, (u t x) ^ qt t ∂γ
    have hu_eq : ∀ t, 0 ≤ t → ∀ x, u t x = boolNoiseOp n (Real.exp (-t)) h x := fun t ht x ↦
      cubeNoisePoly_eq_boolNoiseOp n
        ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith)⟩ h x
    have hu0 : ∀ x, u 0 x = h x := fun x ↦ by
      rw [hu_eq 0 le_rfl x, neg_zero, Real.exp_zero]; exact boolNoiseOp_one n h x
    have hq0 : qt 0 = 2 := by dsimp only [qt]; norm_num
    have hM0_eq : M 0 = ∫ x, h x ^ 2 ∂γ := by
      dsimp only [M]; simp_rw [hu0, hq0]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by norm_cast)
    have hM0_pos : 0 < M 0 := by
      rw [hM0_eq]
      obtain ⟨m, _, hm_le⟩ := Finset.exists_min_image Finset.univ (fun x ↦ h x ^ 2)
        ⟨fun _ ↦ false, Finset.mem_univ _⟩
      calc 0 < h m ^ 2 := sq_pos_of_pos (hh m)
        _ = ∫ _x, h m ^ 2 ∂γ := by simp
        _ ≤ ∫ x, h x ^ 2 ∂γ := integral_mono Integrable.of_finite Integrable.of_finite fun y ↦
            hm_le y (Finset.mem_univ y)
    have hq_d0 : HasDerivAt qt (2 / c) 0 := ((hasDerivAt_const 0 (1 : ℝ)).add
      ((((hasDerivAt_id 0).const_mul 2).div_const c).exp)).congr_deriv (by simp)
    have hd_pt : ∀ x, HasDerivAt (fun t ↦ (u t x) ^ qt t)
        ((1 / c) * (h x ^ 2 * Real.log (h x ^ 2)) + 2 * h x * cubeGen n h x) 0 := fun x ↦ by
      have hgen0 : cubeGen n (u 0) x = cubeGen n h x := by
        unfold cubeGen; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hu0, hu0]
      have hux_d : HasDerivAt (fun t ↦ u t x) (cubeGen n h x) 0 :=
        hgen0 ▸ hasDerivAt_cubeNoisePoly_exp n h x 0
      refine (hux_d.rpow hq_d0 (by rw [hu0]; exact hh x)).congr_deriv ?_
      rw [hu0, hq0, Real.log_pow]; norm_num; ring
    have hM_d0 : HasDerivAt M
        ((1 / c) * ((∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂γ - M 0 * Real.log (M 0)) +
          M 0 * Real.log (M 0)) - 2 * cubeDirichletForm n h h) 0 := by
      have hsum : M = fun t ↦ ∑ x : Fin n → Bool, γ.real {x} * (u t x) ^ qt t :=
        funext fun t ↦ by dsimp only [M]; rw [integral_fintype Integrable.of_finite]; rfl
      rw [hsum]
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
        (hd_pt x).const_mul (γ.real {x})).congr_deriv ?_
      have hi : ∑ x : Fin n → Bool, γ.real {x} *
          ((1 / c) * (h x ^ 2 * Real.log (h x ^ 2)) + 2 * h x * cubeGen n h x) =
          ∫ x, ((1 / c) * (h x ^ 2 * Real.log (h x ^ 2)) + 2 * h x * cubeGen n h x) ∂γ :=
        (integral_fintype Integrable.of_finite).symm
      rw [hi, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
      have hibp : ∫ x, 2 * h x * cubeGen n h x ∂γ = -2 * cubeDirichletForm n h h := by
        have hrew : (fun x ↦ 2 * h x * cubeGen n h x) =
            fun x ↦ (-2) * (h x * (-cubeGen n h x)) := funext fun _ ↦ by ring
        rw [hrew, integral_const_mul, cube_dirichletForm_eq_neg_gen]
      rw [hibp]; ring
    have hhc_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (M t) ^ (1 / (1 + Real.exp (2 * t / c))) ≤ (M 0) ^ (1 / (2 : ℝ)) := fun t ht ↦ by
      have hbound := hhc t ht.1 h
      have hnn : ∀ x, 0 ≤ boolNoiseOp n (Real.exp (-t)) h x := fun x ↦ by
        have : ∀ i : Fin n, IsProbabilityMeasure (berBias (x i) (Real.exp (-t))) := fun i ↦
          isProbBerBias (x i) ⟨by linarith [Real.exp_pos (-t)],
            Real.exp_le_one_iff.mpr (by linarith [ht.1])⟩
        exact integral_nonneg fun y ↦ (hh y).le
      dsimp only [γ] at hbound
      have hL : (∫ x, |boolNoiseOp n (Real.exp (-t)) h x| ^ (1 + Real.exp (2 * t / c)) ∂γ) ^
            (1 / (1 + Real.exp (2 * t / c))) =
          (M t) ^ (1 / (1 + Real.exp (2 * t / c))) := by
        dsimp only [M, qt]; congr 1
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [abs_of_nonneg (hnn x), hu_eq t ht.1 x])
      have hR : (∫ x, |h x| ^ (2 : ℝ) ∂γ) ^ (1 / (2 : ℝ)) = (M 0) ^ (1 / (2 : ℝ)) := by
        rw [hM0_eq]; congr 1
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [abs_of_pos (hh x)]; norm_cast)
      exact hL ▸ hR ▸ hbound
    have hres := gross_lsi_of_hypercontractivity hc one_pos hM0_pos hM_d0 hhc_t
    rwa [hM0_eq] at hres
  have h1 : Tendsto (fun ε : ℝ ↦
      ∫ x, (|g x| + ε) ^ 2 * Real.log ((|g x| + ε) ^ 2) ∂γ -
        (∫ x, (|g x| + ε) ^ 2 ∂γ) * Real.log (∫ x, (|g x| + ε) ^ 2 ∂γ))
      (𝓝[>] 0) (𝓝 (∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
        (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ))) := by
    have hterm : ∀ x, Tendsto (fun ε : ℝ ↦ (|g x| + ε) ^ 2 * Real.log ((|g x| + ε) ^ 2))
        (𝓝[>] 0) (𝓝 (g x ^ 2 * Real.log (g x ^ 2))) := fun x ↦ by
      have hc1 : Continuous (fun ε : ℝ ↦ (|g x| + ε) ^ 2 * Real.log ((|g x| + ε) ^ 2)) :=
        Real.continuous_mul_log.comp ((continuous_const.add continuous_id).pow 2)
      simpa [add_zero, sq_abs] using
        (hc1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsum1 : Tendsto (fun ε : ℝ ↦ ∫ x, (|g x| + ε) ^ 2 * Real.log ((|g x| + ε) ^ 2) ∂γ)
        (𝓝[>] 0) (𝓝 (∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ)) := by
      simp_rw [integral_fintype Integrable.of_finite]
      exact tendsto_finsetSum _ fun x _ ↦ (hterm x).const_mul _
    have hsum2 : Tendsto (fun ε : ℝ ↦ ∫ x, (|g x| + ε) ^ 2 ∂γ)
        (𝓝[>] 0) (𝓝 (∫ x, g x ^ 2 ∂γ)) := by
      simp_rw [integral_fintype Integrable.of_finite]
      refine tendsto_finsetSum _ fun x _ ↦ ?_
      have hc2 : Continuous (fun ε : ℝ ↦ (|g x| + ε) ^ 2) :=
        (continuous_const.add continuous_id).pow 2
      simpa [add_zero, sq_abs] using
        ((hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul (γ.real {x})
    exact hsum1.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hsum2)
  have hE_le : ∀ ε : ℝ,
      cubeDirichletForm n (fun x ↦ |g x| + ε) (fun x ↦ |g x| + ε) ≤
        cubeDirichletForm n g g := fun ε ↦ by
    unfold cubeDirichletForm
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
    have hd : (|g x| + ε) - (|g (Function.update x i (!x i))| + ε) =
        |g x| - |g (Function.update x i (!x i))| := by ring
    rw [hd, ← sq, ← sq, ← sq_abs (|g x| - _), ← sq_abs (g x - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
  exact le_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hpos_case (fun x ↦ |g x| + ε) fun x ↦ by linarith [abs_nonneg (g x)]).trans
      (mul_le_mul_of_nonneg_left (hE_le ε) (by positivity)))

/-- **Gross (1975) Equivalence Theorem for the Discrete Hypercube Markov Semigroup:**
for all `n : ℕ` and `c > 0`, `LSI(c)` for `cubeDirichletForm n` is equivalent to
hypercontractivity of `boolNoiseOp n (e^{-t})` along `e^{-2t/c} ≤ (p - 1) / (q - 1)`. -/
theorem gross_hypercube_lsi_iff_hypercontractivity (n : ℕ) {c : ℝ} (hc : 0 < c) :
    let γ := Measure.pi fun _ : Fin n ↦ uniformBool
    (∀ g : (Fin n → Bool) → ℝ,
      ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
        (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ) ≤
        2 * c * cubeDirichletForm n g g) ↔
    (∀ (p q t : ℝ), 1 < p → p ≤ q → 0 ≤ t → Real.exp (-2 * t / c) ≤ (p - 1) / (q - 1) →
      ∀ f : (Fin n → Bool) → ℝ,
        (∫ x, |boolNoiseOp n (Real.exp (-t)) f x| ^ q ∂γ) ^ (1 / q) ≤
          (∫ x, |f x| ^ p ∂γ) ^ (1 / p)) :=
  ⟨fun hlsi _ _ _ hp hpq ht hsharp f ↦ gross_hypercube_hc_of_lsi n hc hlsi hp hpq ht hsharp f,
   fun hhc g ↦ gross_hypercube_lsi_of_hc n hc
     (fun t ht f ↦ hhc 2 (1 + Real.exp (2 * t / c)) t (by norm_num)
       (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * t / c)]) ht
       (by
         rw [show (2 : ℝ) - 1 = 1 by norm_num,
           show 1 + Real.exp (2 * t / c) - 1 = Real.exp (2 * t / c) by ring,
           one_div, ← Real.exp_neg, show -2 * t / c = -(2 * t / c) by ring]) f) g⟩

/-! ### 6. Full `L^p(γ_d)` Nelson (1973) Ornstein–Uhlenbeck Hypercontractivity -/

/-- **Invariance of the standard Gaussian product measure under the Mehler map**:
`(x, z) ↦ e^{-t} x + √(1 - e^{-2t}) z` pushes `γ_d ⊗ γ_d` to `γ_d`. -/
lemma gaussianRealPi_map_ou (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (1 : ℝ≥0)
    let c := Real.exp (-t)
    let s := Real.sqrt (1 - Real.exp (-2 * t))
    Measure.map (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ c * p.1 i + s * p.2 i)
      (γ.prod γ) = γ := by
  intro γ c s
  have h1d : Measure.map (fun p : ℝ × ℝ ↦ c * p.1 + s * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) = gaussianReal 0 1 := by
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      have hnn : 0 ≤ 1 - Real.exp (-2 * t) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
      rw [Real.sq_sqrt hnn, sq, ← Real.exp_add, show -t + -t = -2 * t by ring]; ring
    have hconv : Measure.map (fun p : ℝ × ℝ ↦ c * p.1 + s * p.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ((gaussianReal 0 1).map (c * ·)) ∗ ((gaussianReal 0 1).map (s * ·)) := by
      rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hconv, gaussianReal_map_const_mul c, gaussianReal_map_const_mul s,
      gaussianReal_conv_gaussianReal]
    congr 1
    · ring
    · ext; push_cast; simp [hcs]
  induction d with
  | zero =>
    refine Measure.ext fun S _ ↦ ?_
    have : IsProbabilityMeasure
        (Measure.map (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦ fun i ↦ c * p.1 i + s * p.2 i)
          ((Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1).prod
           (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    by_cases hne : S.Nonempty
    · have huniv : S = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hne
        rwa [show x = y from funext fun i ↦ i.elim0]
      simp [huniv]
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  | succ k ih =>
    let γ1 := gaussianReal 0 (1 : ℝ≥0)
    let γk := Measure.pi fun _ : Fin k ↦ gaussianReal 0 (1 : ℝ≥0)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
    let Φ : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
      fun p i ↦ c * p.1 i + s * p.2 i
    let Φ1 : ℝ × ℝ → ℝ := fun q ↦ c * q.1 + s * q.2
    let Φk : (Fin k → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) := fun q i ↦ c * q.1 i + s * q.2 i
    let shuf : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) →
        (ℝ × ℝ) × ((Fin k → ℝ) × (Fin k → ℝ)) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hshuf_mp : MeasurePreserving shuf ((γ1.prod γk).prod (γ1.prod γk))
        ((γ1.prod γ1).prod (γk.prod γk)) := by
      let e1 := MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k → ℝ) (γ := ℝ × (Fin k → ℝ))
      let e2 := (MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.prodAssoc (α := Fin k → ℝ) (β := ℝ) (γ := Fin k → ℝ)).symm
      let e3 := (MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.prodComm (α := Fin k → ℝ) (β := ℝ)).prodCongr
          (MeasurableEquiv.refl (Fin k → ℝ)))
      let e4 := (MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k → ℝ) (γ := Fin k → ℝ))
      let e5 := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ)
        (γ := (Fin k → ℝ) × (Fin k → ℝ))).symm
      have h1 := MeasureTheory.measurePreserving_prodAssoc γ1 γk (γ1.prod γk)
      have h2 := (MeasurePreserving.id γ1).prod
        (MeasureTheory.measurePreserving_prodAssoc γk γ1 γk).symm
      have h3 := (MeasurePreserving.id γ1).prod
        ((Measure.measurePreserving_swap (μ := γk) (ν := γ1)).prod (MeasurePreserving.id γk))
      have h4 := (MeasurePreserving.id γ1).prod
        (MeasureTheory.measurePreserving_prodAssoc γ1 γk γk)
      have h5 := (MeasureTheory.measurePreserving_prodAssoc γ1 γ1 (γk.prod γk)).symm
      have heq : shuf = e5 ∘ e4 ∘ e3 ∘ e2 ∘ e1 := funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      rw [heq]; exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hfactor : Φ ∘ (Prod.map e.symm e.symm) = e.symm ∘ (Prod.map Φ1 Φk) ∘ shuf :=
      funext fun ⟨⟨a1, w1⟩, ⟨a2, w2⟩⟩ ↦ by
        apply e.injective; simp only [Function.comp_apply, Prod.map_apply, e.apply_symm_apply]
        apply Prod.ext
        · change c * e.symm (a1, w1) 0 + s * e.symm (a2, w2) 0 = c * a1 + s * a2
          rw [e_symm_zero, e_symm_zero]
        · funext i
          change c * e.symm (a1, w1) i.succ + s * e.symm (a2, w2) i.succ = c * w1 i + s * w2 i
          rw [e_symm_succ, e_symm_succ]
    change Measure.map Φ ((Measure.pi fun _ : Fin (k + 1) ↦ γ1).prod
      (Measure.pi fun _ : Fin (k + 1) ↦ γ1)) = Measure.pi fun _ : Fin (k + 1) ↦ γ1
    rw [← (hmp.prod hmp).map_eq, Measure.map_map (by fun_prop) (by fun_prop), hfactor,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      hshuf_mp.map_eq, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      h1d, ih, hmp.map_eq]

private lemma integrable_std_gauss_sq_add_one :
    Integrable (fun z : ℝ ↦ z ^ 2 + 1) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.add (integrable_const 1)

private lemma integral_std_gauss_abs_le_one :
    ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤ 1 := by
  have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa [integral_id_gaussianReal] using h
  have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (ae_of_all _ fun z ↦ abs_nonneg z) integrable_abs_std_gauss
    ((memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq.congr
      (ae_of_all _ fun z ↦ (sq_abs z).symm))
  have hle : (∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ^ 2 ≤ 1 := by
    refine hj.trans_eq ?_; simp [hsq]
  nlinarith [integral_nonneg (μ := gaussianReal 0 1) fun z : ℝ ↦ abs_nonneg z]

private lemma integral_std_gauss_sq_add_one :
    ∫ z : ℝ, (z ^ 2 + 1) ∂(gaussianReal 0 1) = 2 := by
  have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simpa [integral_id_gaussianReal] using h
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2 (μ := 0) (v := 1)).integrable_sq
  rw [integral_add hi2 (integrable_const 1), hsq, integral_const]; norm_num

private def stdGpdf (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

private lemma stdGpdf_eq (z : ℝ) :
    stdGpdf z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  unfold stdGpdf; rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

private lemma measurable_stdGpdf : Measurable stdGpdf := by
  have : stdGpdf = fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
    funext stdGpdf_eq
  rw [this]; fun_prop

private lemma ou_hasDerivAt_space_bdd {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {B : ℝ}
    (hφm : Measurable φ) (hB_nn : 0 ≤ B) (hB : ∀ y, |φ y| ≤ B) (x : ℝ) :
    let c := Real.exp (-r)
    let s := Real.sqrt (1 - Real.exp (-2 * r))
    HasDerivAt (fun y ↦ ∫ z, φ (c * y + s * z) ∂(gaussianReal 0 1))
      ((c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)) x ∧
    |(c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)| ≤ (c / s) * B := by
  intro c s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)])
  have hc_pos : 0 < c := Real.exp_pos _
  let pdf : ℝ → ℝ := stdGpdf
  have hpdf_eq : ∀ z, pdf z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := stdGpdf_eq
  have hpdf_pos : ∀ z, 0 < pdf z := fun z ↦ by rw [hpdf_eq]; positivity
  have hpdf_d : ∀ z, HasDerivAt pdf (-z * pdf z) z := fun z ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-z) z :=
      ((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        (-z * pdf z) z :=
      (hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by rw [hpdf_eq]; ring)
    exact hd2.congr_of_eventuallyEq (Eventually.of_forall hpdf_eq)
  have hchg : ∀ (ψ : ℝ → ℝ) (y : ℝ), ∫ z, φ (c * y + s * z) * ψ z ∂(gaussianReal 0 1) =
      s⁻¹ * ∫ w : ℝ, φ w * (ψ ((w - c * y) / s) * pdf ((w - c * y) / s)) := fun ψ y ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • (φ (c * y + s * z) * ψ z)) =
        fun z ↦ φ (c * y + s * z) * (ψ z * pdf z) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change gaussianPDFReal 0 1 z * (φ (c * y + s * z) * ψ z) =
        φ (c * y + s * z) * (ψ z * gaussianPDFReal 0 1 z)
      ring
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * y + s * z) * (ψ z * pdf z) =
        s⁻¹ * ∫ w : ℝ, φ (c * y + w) * (ψ (w / s) * pdf (w / s)) := by
      have h := Measure.integral_comp_mul_left
        (fun w : ℝ ↦ φ (c * y + w) * (ψ (w / s) * pdf (w / s))) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun w : ℝ ↦ φ w * (ψ ((w - c * y) / s) * pdf ((w - c * y) / s))) (c * y)
    simp only [add_sub_cancel_left] at htr; rw [hsc, htr]
  have hpdf_int : Integrable pdf volume :=
    integrable_gaussianPDFReal 0 (1 : ℝ≥0)
  have hcore : Integrable (fun u : ℝ ↦
      (|u| + c) / s * Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
      have h0 := integrable_exp_neg_mul_sq (by positivity : 0 < (4 * s ^ 2)⁻¹)
      exact h0.congr (ae_of_all _ fun u ↦ congrArg Real.exp (by ring))
    have h2 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
      have hg := integrable_exp_neg_mul_sq (by positivity : 0 < (8 * s ^ 2)⁻¹)
      refine (hg.const_mul (4 * s)).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpoly : |u| / (4 * s) ≤ Real.exp (u ^ 2 / (8 * s ^ 2)) := by
          have h2' : (|u| / (4 * s)) ^ 2 / 2 ≤ u ^ 2 / (8 * s ^ 2) := by
            rw [div_pow, sq_abs]; field_simp [hs_pos.ne']; nlinarith [sq_nonneg u]
          have he : |u| / (4 * s) ≤ u ^ 2 / (8 * s ^ 2) + 1 := by
            by_cases hle : |u| / (4 * s) ≤ 1
            · linarith [show 0 ≤ u ^ 2 / (8 * s ^ 2) by positivity]
            · push Not at hle; nlinarith [sq_nonneg (|u| / (4 * s) - 1), h2']
          exact he.trans (Real.add_one_le_exp _)
        have hm := mul_le_mul_of_nonneg_right hpoly
          (Real.exp_pos (-(u ^ 2 / (4 * s ^ 2)))).le
        rw [← Real.exp_add, show u ^ 2 / (8 * s ^ 2) + -(u ^ 2 / (4 * s ^ 2)) =
            -(8 * s ^ 2)⁻¹ * u ^ 2 by field_simp [hs_pos.ne']; ring] at hm
        have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * s)
        field_simp [hs_pos.ne'] at this ⊢; linarith)
    exact ((h2.add (h1.const_mul c)).div_const s).congr (ae_of_all _ fun u ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w ↦ φ w * (1 * pdf ((w - c * y) / s)))
    (F' := fun y w ↦ (c / s) * (φ w * ((w - c * y) / s * pdf ((w - c * y) / s))))
    (bound := fun w ↦ (c / s) * B * (Real.sqrt (2 * Real.pi))⁻¹ *
      ((|w - c * x| + c) / s *
        Real.exp (-((w - c * x) ^ 2 / (4 * s ^ 2)) + c ^ 2 / (2 * s ^ 2))))
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y ↦
      (hφm.mul (measurable_const.mul (measurable_stdGpdf.comp
        ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable)
    (((hpdf_int.comp_div hs_pos.ne').comp_sub_right (c * x) |>.const_mul B).mono'
      (hφm.mul (measurable_const.mul (measurable_stdGpdf.comp
        ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, one_mul, abs_of_pos (hpdf_pos _)]
        exact mul_le_mul_of_nonneg_right (hB w) (hpdf_pos _).le))
    (measurable_const.mul
      (hφm.mul (((measurable_id.sub measurable_const).div_const s).mul
        (measurable_stdGpdf.comp
          ((measurable_id.sub measurable_const).div_const s))))).aestronglyMeasurable
    (ae_of_all _ fun w y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hc_pos hs_pos), abs_mul, abs_mul,
        abs_div, abs_of_pos hs_pos, abs_of_pos (hpdf_pos _), hpdf_eq]
      have hd_y : |w - c * y| ≤ |w - c * x| + c := by
        calc |w - c * y| = |(w - c * x) + c * (x - y)| := by ring_nf
          _ ≤ |w - c * x| + |c * (x - y)| := abs_add_le _ _
          _ = |w - c * x| + c * |x - y| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ |w - c * x| + c := by
              have := mul_le_mul_of_nonneg_left (show |x - y| ≤ 1 by
                rw [abs_sub_comm]; exact hy.le) hc_pos.le
              linarith
      have hexp_le : -(((w - c * y) / s) ^ 2) / 2 ≤
          -((w - c * x) ^ 2 / (4 * s ^ 2)) + c ^ 2 / (2 * s ^ 2) := by
        have hsq : (w - c * x) ^ 2 ≤ 2 * (w - c * y) ^ 2 + 2 * (c * (y - x)) ^ 2 := by
          nlinarith [sq_nonneg ((w - c * y) - c * (y - x))]
        have hcx : (c * (y - x)) ^ 2 ≤ c ^ 2 := by
          rw [mul_pow]; nlinarith [pow_le_one₀ (abs_nonneg (y - x)) hy.le (n := 2), sq_abs (y - x)]
        have : (w - c * x) ^ 2 / (4 * s ^ 2) - c ^ 2 / (2 * s ^ 2) ≤
            ((w - c * y) / s) ^ 2 / 2 := by
          rw [div_pow]; field_simp [hs_pos.ne']; linarith
        linarith
      have hsqpi : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      have hstep := mul_le_mul (hB w) (mul_le_mul (div_le_div_of_nonneg_right hd_y hs_pos.le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hsqpi)
        (by positivity) (by positivity)) (by positivity) hB_nn
      exact le_trans (mul_le_mul_of_nonneg_left hstep (div_pos hc_pos hs_pos).le)
        (le_of_eq (by ring)))
    (((hcore.comp_sub_right (c * x)).const_mul
      ((c / s) * B * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (c ^ 2 / (2 * s ^ 2)))).congr (ae_of_all _ fun w ↦ by
          dsimp only [Function.comp_def]; rw [Real.exp_add]; ring))
    (ae_of_all _ fun w y _ ↦ by
      have hinner : HasDerivAt (fun u : ℝ ↦ (w - c * u) / s) (-c / s) y :=
        (((hasDerivAt_const y w).sub ((hasDerivAt_id y).const_mul c)).div_const s).congr_deriv
          (by ring)
      exact (((hpdf_d _).comp y hinner).const_mul (φ w)).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          change φ w * (1 * pdf ((w - c * _) / s)) = φ w * pdf ((w - c * _) / s); ring))).2
  have hres := ((hd_int.const_mul s⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simpa [mul_one] using hchg (fun _ ↦ 1) y)).congr_deriv (by
      have h1 := hchg id x; dsimp only [id_eq] at h1
      rw [integral_const_mul, ← mul_assoc, mul_comm s⁻¹ (c / s), mul_assoc, ← h1])
  have hbd : |(c / s) * ∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)| ≤ (c / s) * B := by
    rw [abs_mul, abs_of_pos (div_pos hc_pos hs_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hc_pos hs_pos).le
    have hfi : Integrable (fun z : ℝ ↦ |φ (c * x + s * z) * z|) (gaussianReal 0 1) :=
      (integrable_abs_std_gauss.const_mul B).mono'
        (continuous_abs.measurable.comp
          ((hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
            measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg z))
    calc |∫ z, φ (c * x + s * z) * z ∂(gaussianReal 0 1)|
        ≤ ∫ z, |φ (c * x + s * z) * z| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
      _ ≤ ∫ z, B * |z| ∂(gaussianReal 0 1) :=
          integral_mono hfi (integrable_abs_std_gauss.const_mul B) fun z ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg z)
      _ = B * ∫ z, |z| ∂(gaussianReal 0 1) := integral_const_mul _ _
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left integral_std_gauss_abs_le_one hB_nn
      _ = B := mul_one _
  exact ⟨hres, hbd⟩

private lemma ou_hasDerivAt_space_second_bdd {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {B : ℝ}
    (hφm : Measurable φ) (hB_nn : 0 ≤ B) (hB : ∀ y, |φ y| ≤ B) (x : ℝ) :
    let c := Real.exp (-r)
    let s := Real.sqrt (1 - Real.exp (-2 * r))
    HasDerivAt (fun y ↦ (c / s) * ∫ z, φ (c * y + s * z) * z ∂(gaussianReal 0 1))
      ((c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)) x ∧
    |(c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)| ≤
      2 * (c / s) ^ 2 * B := by
  intro c s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * r < 0)])
  have hc_pos : 0 < c := Real.exp_pos _
  let pdf : ℝ → ℝ := stdGpdf
  have hpdf_eq : ∀ z, pdf z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := stdGpdf_eq
  have hpdf_pos : ∀ z, 0 < pdf z := fun z ↦ by rw [hpdf_eq]; positivity
  have hpdf_d : ∀ z, HasDerivAt pdf (-z * pdf z) z := fun z ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-z) z :=
      ((hasDerivAt_pow 2 z).neg.div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        (-z * pdf z) z :=
      (hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by rw [hpdf_eq]; ring)
    exact hd2.congr_of_eventuallyEq (Eventually.of_forall hpdf_eq)
  have hchg : ∀ (ψ : ℝ → ℝ) (y : ℝ), ∫ z, φ (c * y + s * z) * ψ z ∂(gaussianReal 0 1) =
      s⁻¹ * ∫ w : ℝ, φ w * (ψ ((w - c * y) / s) * pdf ((w - c * y) / s)) := fun ψ y ↦ by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have h1 : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • (φ (c * y + s * z) * ψ z)) =
        fun z ↦ φ (c * y + s * z) * (ψ z * pdf z) := funext fun z ↦ by
      rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      change gaussianPDFReal 0 1 z * (φ (c * y + s * z) * ψ z) =
        φ (c * y + s * z) * (ψ z * gaussianPDFReal 0 1 z)
      ring
    rw [h1]
    have hsc : ∫ z : ℝ, φ (c * y + s * z) * (ψ z * pdf z) =
        s⁻¹ * ∫ w : ℝ, φ (c * y + w) * (ψ (w / s) * pdf (w / s)) := by
      have h := Measure.integral_comp_mul_left
        (fun w : ℝ ↦ φ (c * y + w) * (ψ (w / s) * pdf (w / s))) s
      rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at h
      simpa [mul_div_cancel_left₀ _ hs_pos.ne'] using h
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun w : ℝ ↦ φ w * (ψ ((w - c * y) / s) * pdf ((w - c * y) / s))) (c * y)
    simp only [add_sub_cancel_left] at htr; rw [hsc, htr]
  have h1d_abs : Integrable (fun z : ℝ ↦ |z| * pdf z) volume := by
    have hg := integrable_exp_neg_mul_sq (by positivity : 0 < (4 : ℝ)⁻¹)
    refine (hg.const_mul (2 * (Real.sqrt (2 * Real.pi))⁻¹)).mono'
      (continuous_abs.measurable.mul measurable_stdGpdf).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hpdf_pos z), hpdf_eq]
        have hpoly : |z| / 2 ≤ Real.exp (z ^ 2 / 4) := by
          have : |z| / 2 ≤ z ^ 2 / 4 + 1 := by
            by_cases h1 : |z| ≤ 2
            · linarith [show 0 ≤ z ^ 2 / 4 by positivity]
            · push Not at h1; nlinarith [sq_nonneg (|z| - 2), sq_abs z]
          exact this.trans (Real.add_one_le_exp _)
        have hm := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-z ^ 2 / 2)).le
        rw [← Real.exp_add, show z ^ 2 / 4 + -z ^ 2 / 2 = -(4 : ℝ)⁻¹ * z ^ 2 by ring] at hm
        have h2 := mul_le_mul_of_nonneg_left hm
          (by positivity : 0 ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹)
        linarith)
  have hcore : Integrable (fun u : ℝ ↦
      ((|u| + c) / s) ^ 2 * Real.exp (-(u ^ 2 / (4 * s ^ 2))) +
        Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
      have h0 := integrable_exp_neg_mul_sq (by positivity : 0 < (4 * s ^ 2)⁻¹)
      exact h0.congr (ae_of_all _ fun u ↦ congrArg Real.exp (by ring))
    have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(u ^ 2 / (4 * s ^ 2)))) volume := by
      have hg := integrable_exp_neg_mul_sq (by positivity : 0 < (8 * s ^ 2)⁻¹)
      refine (hg.const_mul (8 * s ^ 2)).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpoly : u ^ 2 / (8 * s ^ 2) ≤ Real.exp (u ^ 2 / (8 * s ^ 2)) := by
          linarith [Real.add_one_le_exp (u ^ 2 / (8 * s ^ 2))]
        have hm := mul_le_mul_of_nonneg_right hpoly
          (Real.exp_pos (-(u ^ 2 / (4 * s ^ 2)))).le
        rw [← Real.exp_add, show u ^ 2 / (8 * s ^ 2) + -(u ^ 2 / (4 * s ^ 2)) =
            -(8 * s ^ 2)⁻¹ * u ^ 2 by field_simp [hs_pos.ne']; ring] at hm
        have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * s ^ 2)
        field_simp [hs_pos.ne'] at this ⊢; linarith)
    refine ((h2.const_mul (2 / s ^ 2)).add (h1.const_mul (2 * c ^ 2 / s ^ 2 + 1))).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq : ((|u| + c) / s) ^ 2 ≤ 2 * u ^ 2 / s ^ 2 + 2 * c ^ 2 / s ^ 2 := by
          rw [div_pow]; field_simp [hs_pos.ne']; nlinarith [sq_nonneg (|u| - c), sq_abs u]
        dsimp only [Pi.add_apply]
        have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(u ^ 2 / (4 * s ^ 2)))).le
        have hrw : (2 * u ^ 2 / s ^ 2 + 2 * c ^ 2 / s ^ 2) * Real.exp (-(u ^ 2 / (4 * s ^ 2))) =
            2 / s ^ 2 * (u ^ 2 * Real.exp (-(u ^ 2 / (4 * s ^ 2)))) +
              2 * c ^ 2 / s ^ 2 * Real.exp (-(u ^ 2 / (4 * s ^ 2))) := by ring
        have he_nn : 0 ≤ Real.exp (-(u ^ 2 / (4 * s ^ 2))) := (Real.exp_pos _).le
        linarith)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w ↦ φ w * ((w - c * y) / s * pdf ((w - c * y) / s)))
    (F' := fun y w ↦ (c / s) * (φ w * (((w - c * y) / s) ^ 2 - 1) * pdf ((w - c * y) / s)))
    (bound := fun w ↦ (c / s) * B * (Real.sqrt (2 * Real.pi))⁻¹ *
      ((((|w - c * x| + c) / s) ^ 2 + 1) *
        Real.exp (-((w - c * x) ^ 2 / (4 * s ^ 2)) + c ^ 2 / (2 * s ^ 2))))
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y ↦
      (hφm.mul (((measurable_id.sub measurable_const).div_const s).mul
        (measurable_stdGpdf.comp
          ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable)
    ((((h1d_abs.comp_div hs_pos.ne').comp_sub_right (c * x)).const_mul B).mono'
      (hφm.mul (((measurable_id.sub measurable_const).div_const s).mul
        (measurable_stdGpdf.comp
          ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpdf_pos _), abs_div,
          abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_right (hB w)
          (mul_nonneg (div_nonneg (abs_nonneg _) hs_pos.le) (hpdf_pos _).le)))
    (measurable_const.mul
      ((hφm.mul ((((measurable_id.sub measurable_const).div_const s).pow_const 2).sub
        measurable_const)).mul
        (measurable_stdGpdf.comp
          ((measurable_id.sub measurable_const).div_const s)))).aestronglyMeasurable
    (ae_of_all _ fun w y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hc_pos hs_pos), abs_mul, abs_mul,
        abs_of_pos (hpdf_pos _), hpdf_eq]
      have hd_y : |w - c * y| ≤ |w - c * x| + c := by
        calc |w - c * y| = |(w - c * x) + c * (x - y)| := by ring_nf
          _ ≤ |w - c * x| + |c * (x - y)| := abs_add_le _ _
          _ = |w - c * x| + c * |x - y| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ |w - c * x| + c := by
              have := mul_le_mul_of_nonneg_left (show |x - y| ≤ 1 by
                rw [abs_sub_comm]; exact hy.le) hc_pos.le
              linarith
      have hpoly : |((w - c * y) / s) ^ 2 - 1| ≤ ((|w - c * x| + c) / s) ^ 2 + 1 := by
        refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
        rw [abs_of_nonneg (sq_nonneg _), div_pow, div_pow, ← sq_abs (w - c * y)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd_y 2) (sq_nonneg _)
      have hexp_le : -(((w - c * y) / s) ^ 2) / 2 ≤
          -((w - c * x) ^ 2 / (4 * s ^ 2)) + c ^ 2 / (2 * s ^ 2) := by
        have hsq : (w - c * x) ^ 2 ≤ 2 * (w - c * y) ^ 2 + 2 * (c * (y - x)) ^ 2 := by
          nlinarith [sq_nonneg ((w - c * y) - c * (y - x))]
        have hcx : (c * (y - x)) ^ 2 ≤ c ^ 2 := by
          rw [mul_pow]; nlinarith [pow_le_one₀ (abs_nonneg (y - x)) hy.le (n := 2), sq_abs (y - x)]
        have : (w - c * x) ^ 2 / (4 * s ^ 2) - c ^ 2 / (2 * s ^ 2) ≤
            ((w - c * y) / s) ^ 2 / 2 := by
          rw [div_pow]; field_simp [hs_pos.ne']; linarith
        linarith
      have hsqpi : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      have hstep := mul_le_mul (mul_le_mul (hB w) hpoly (abs_nonneg _) hB_nn)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hsqpi)
        (by positivity) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left hstep (div_pos hc_pos hs_pos).le)
        (le_of_eq (by ring)))
    (((hcore.comp_sub_right (c * x)).const_mul
      ((c / s) * B * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c ^ 2 / (2 * s ^ 2)))).congr
      (ae_of_all _ fun w ↦ by dsimp only [Function.comp_def]; rw [Real.exp_add]; ring))
    (ae_of_all _ fun w y _ ↦ by
      have hinner : HasDerivAt (fun u : ℝ ↦ (w - c * u) / s) (-c / s) y :=
        (((hasDerivAt_const y w).sub ((hasDerivAt_id y).const_mul c)).div_const s).congr_deriv
          (by ring)
      exact (((hinner.mul ((hpdf_d _).comp y hinner))).const_mul (φ w)).congr_deriv
        (by change φ w * (-c / s * pdf ((w - c * y) / s) +
              (w - c * y) / s * (-((w - c * y) / s) * pdf ((w - c * y) / s) * (-c / s))) =
            c / s * (φ w * (((w - c * y) / s) ^ 2 - 1) * pdf ((w - c * y) / s)); ring))).2
  have hres : HasDerivAt (fun y ↦ (c / s) * ∫ z, φ (c * y + s * z) * z ∂(gaussianReal 0 1))
      ((c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)) x := by
    refine ((hd_int.const_mul ((c / s) * s⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        have h1 := hchg id y; dsimp only [id_eq] at h1
        change (c / s) * ∫ z, φ (c * y + s * z) * z ∂(gaussianReal 0 1) =
          (c / s) * s⁻¹ * ∫ w, φ w * ((w - c * y) / s * pdf ((w - c * y) / s))
        rw [h1, mul_assoc])).congr_deriv ?_
    have h2 := hchg (fun z ↦ z ^ 2 - 1) x
    have hassoc : (fun a ↦ φ a * (((a - c * x) / s) ^ 2 - 1) * pdf ((a - c * x) / s)) =
        fun a ↦ φ a * ((((a - c * x) / s) ^ 2 - 1) * pdf ((a - c * x) / s)) :=
      funext fun _ ↦ by ring
    rw [integral_const_mul, hassoc]
    calc (c / s) * s⁻¹ * ((c / s) *
            ∫ a, φ a * ((((a - c * x) / s) ^ 2 - 1) * pdf ((a - c * x) / s)))
        = (c / s) ^ 2 *
            (s⁻¹ * ∫ a, φ a * ((((a - c * x) / s) ^ 2 - 1) * pdf ((a - c * x) / s))) := by ring
      _ = (c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1) := by
            rw [← h2]
  have hbd : |(c / s) ^ 2 * ∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)| ≤
      2 * (c / s) ^ 2 * B := by
    have hfi : Integrable (fun z : ℝ ↦ |φ (c * x + s * z) * (z ^ 2 - 1)|) (gaussianReal 0 1) :=
      (integrable_std_gauss_sq_add_one.const_mul B).mono'
        (continuous_abs.measurable.comp
          ((hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
            ((measurable_id.pow_const 2).sub measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul (hB _) ((abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hB_nn)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (c / s) ^ 2 * |∫ z, φ (c * x + s * z) * (z ^ 2 - 1) ∂(gaussianReal 0 1)|
        ≤ (c / s) ^ 2 * ∫ z, |φ (c * x + s * z) * (z ^ 2 - 1)| ∂(gaussianReal 0 1) :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
      _ ≤ (c / s) ^ 2 * ∫ z, B * (z ^ 2 + 1) ∂(gaussianReal 0 1) :=
          mul_le_mul_of_nonneg_left (integral_mono hfi (integrable_std_gauss_sq_add_one.const_mul B)
            fun z ↦ by
              rw [abs_mul]; exact mul_le_mul (hB _) ((abs_sub _ _).trans (by
                rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hB_nn)
            (sq_nonneg _)
      _ = 2 * (c / s) ^ 2 * B := by rw [integral_const_mul, integral_std_gauss_sq_add_one]; ring
  exact ⟨hres, hbd⟩

/-- **Nelson (1973) `d`-dimensional Ornstein–Uhlenbeck Hypercontractivity for all `f ∈ L^p(γ_d)`**:
for all `d : ℕ`, `1 ≤ p ≤ q < ∞`, `t ≥ 0` (with `e^{-2t} ≤ (p - 1) / (q - 1)` when
`¬(p = 1 ∧ q = 1)`), and any `f : (Fin d → ℝ) → ℝ` with `MemLp f (ENNReal.ofReal p) γ_d`, we have
`MemLp (ouSemigroupPi d t f) (ENNReal.ofReal q) γ_d` and
`(∫ |ouSemigroupPi d t f| ^ q ∂γ_d)^{1/q} ≤ (∫ |f| ^ p ∂γ_d)^{1/p}`. -/
private lemma measurable_ou_shift {d : ℕ} (c s : ℝ) (x : Fin d → ℝ) :
    Measurable (fun z : Fin d → ℝ ↦ fun j ↦ c * x j + s * z j) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply j))

theorem nelson_ou_hypercontractivity_pi_lp (d : ℕ) {p q t : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (ht : 0 ≤ t)
    (hsharp : if p = 1 ∧ q = 1 then True else Real.exp (-2 * t) ≤ (p - 1) / (q - 1))
    {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) :
    let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (1 : ℝ≥0)
    MemLp (ouSemigroupPi d t f) (ENNReal.ofReal q) γ ∧
    (∫ x, |ouSemigroupPi d t f x| ^ q ∂γ) ^ (1 / q) ≤ (∫ x, |f x| ^ p ∂γ) ^ (1 / p) := by
  intro γ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  set c := Real.exp (-t)
  set s := Real.sqrt (1 - Real.exp (-2 * t))
  have hmap_ou := gaussianRealPi_map_ou d ht
  have hmp_ou : MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ c * p.1 i + s * p.2 i) (γ.prod γ) γ :=
    ⟨by fun_prop, hmap_ou⟩
  -- Step 1: L^r contraction for any `MemLp g r γ` (gives `p = q = 1` and a.e. integrability)
  have hlp_contract : ∀ {r : ℝ} (hr : 1 ≤ r) {g : (Fin d → ℝ) → ℝ},
      MemLp g (ENNReal.ofReal r) γ →
      (∀ᵐ x ∂γ, Integrable (fun z ↦ g (fun i ↦ c * x i + s * z i)) γ) ∧
      MemLp (ouSemigroupPi d t g) (ENNReal.ofReal r) γ ∧
      (∫ x, |ouSemigroupPi d t g x| ^ r ∂γ) ^ (1 / r) ≤
        (∫ x, |g x| ^ r ∂γ) ^ (1 / r) := fun {r} hr {g} hg ↦ by
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let g0 : (Fin d → ℝ) → ℝ := hg.aestronglyMeasurable.mk g
    have hg0_m : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg_ae : g =ᵐ[γ] g0 := hg.aestronglyMeasurable.ae_eq_mk
    have hΦ_m : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        fun i ↦ c * p.1 i + s * p.2 i) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    have hcomp_ae : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (fun i ↦ c * p.1 i + s * p.2 i))
        =ᵐ[γ.prod γ] fun p ↦ g0 (fun i ↦ c * p.1 i + s * p.2 i) :=
      ae_of_ae_map (p := fun y ↦ g y = g0 y) hΦ_m.aemeasurable (by rwa [hmap_ou])
    have hg_r_int : Integrable (fun x ↦ |g x| ^ r) γ := by
      have h := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using h
    have hg0_r_int : Integrable (fun x ↦ |g0 x| ^ r) γ :=
      hg_r_int.congr (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hg_1_int : Integrable g γ :=
      hg.integrable (by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr)
    have hprod_1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        g0 (fun i ↦ c * p.1 i + s * p.2 i)) (γ.prod γ) :=
      hmp_ou.integrable_comp_of_integrable (hg_1_int.congr hg_ae)
    have hprod_r : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        |g0 (fun i ↦ c * p.1 i + s * p.2 i)| ^ r) (γ.prod γ) :=
      hmp_ou.integrable_comp_of_integrable hg0_r_int
    have hae_int : ∀ᵐ x ∂γ, Integrable (fun z ↦ g (fun i ↦ c * x i + s * z i)) γ :=
      (hprod_1.congr hcomp_ae.symm).prod_right_ae
    have hP_ae : ouSemigroupPi d t g =ᵐ[γ] ouSemigroupPi d t g0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hcomp_ae] with x hx
      exact integral_congr_ae hx
    have hP0_m : Measurable (ouSemigroupPi d t g0) :=
      (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
        g0 (fun i ↦ c * x i + s * z i))
        (hg0_m.comp (measurable_pi_iff.mpr fun i ↦
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply i).comp measurable_snd)))).stronglyMeasurable).measurable
    have hpt_jensen : ∀ᵐ x ∂γ, |ouSemigroupPi d t g0 x| ^ r ≤
        ouSemigroupPi d t (fun y ↦ |g0 y| ^ r) x := by
      filter_upwards [hprod_1.prod_right_ae, hprod_r.prod_right_ae] with x h1 h2
      have htri : |ouSemigroupPi d t g0 x| ≤
          ∫ z, |g0 (fun i ↦ c * x i + s * z i)| ∂γ := abs_integral_le_integral_abs
      have hj := (convexOn_rpow hr).map_integral_le
        (Real.continuous_rpow_const hr0.le).continuousOn isClosed_Ici
        (ae_of_all _ fun z ↦ abs_nonneg _) h1.abs h2
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hr0.le).trans hj
    have hP0_r_int : Integrable (fun x ↦ |ouSemigroupPi d t g0 x| ^ r) γ :=
      hprod_r.integral_prod_left.mono' (hP0_m.norm.pow_const r).aestronglyMeasurable
        (hpt_jensen.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hx)
    have hP_r_int : Integrable (fun x ↦ |ouSemigroupPi d t g x| ^ r) γ :=
      hP0_r_int.congr (hP_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have hP_mem : MemLp (ouSemigroupPi d t g) (ENNReal.ofReal r) γ :=
      (integrable_norm_rpow_iff (hP0_m.aestronglyMeasurable.congr hP_ae.symm)
        (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mp
        (by simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using hP_r_int)
    have hle_int : ∫ x, |ouSemigroupPi d t g x| ^ r ∂γ ≤ ∫ x, |g x| ^ r ∂γ := by
      have heq1 : ∫ x, |ouSemigroupPi d t g x| ^ r ∂γ = ∫ x, |ouSemigroupPi d t g0 x| ^ r ∂γ :=
        integral_congr_ae (hP_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have heq2 : ∫ x, |g x| ^ r ∂γ = ∫ x, |g0 x| ^ r ∂γ :=
        integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [heq1, heq2]
      exact (integral_mono_ae hP0_r_int hprod_r.integral_prod_left hpt_jensen).trans_eq
        (by
          rw [← integral_prod _ hprod_r]
          have h := integral_map (μ := γ.prod γ) hΦ_m.aemeasurable
            ((continuous_abs.measurable.comp hg0_m).pow_const r).aestronglyMeasurable
          rw [hmap_ou] at h; exact h.symm)
    exact ⟨hae_int, hP_mem,
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hle_int
        (by positivity)⟩
  by_cases h11 : p = 1 ∧ q = 1
  · rcases h11 with ⟨rfl, rfl⟩; exact (hlp_contract le_rfl hf).2
  have hsharp' : Real.exp (-2 * t) ≤ (p - 1) / (q - 1) := by rwa [ite_eq_right h11] at hsharp
  have hq_gt : 1 < q := by
    by_contra h; push Not at h
    have hq1 : q = 1 := le_antisymm h (hp.trans hpq)
    exact h11 ⟨le_antisymm (hq1 ▸ hpq) hp, hq1⟩
  by_cases hp1 : p = 1
  · subst hp1
    exact absurd (le_antisymm (by simpa using hsharp') (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  -- Step 2: Bounded nonnegative `Continuous` functions via `ouSemigroupPi d δ g + ε`
  have hcont_bd : ∀ {g : (Fin d → ℝ) → ℝ} {M : ℝ}, Continuous g → 0 ≤ M →
      (∀ x, 0 ≤ g x ∧ g x ≤ M) →
      (∫ x, (ouSemigroupPi d t g x) ^ q ∂γ) ^ (1 / q) ≤
        (∫ x, (g x) ^ p ∂γ) ^ (1 / p) := fun {g} {M} hg_c hM_nn hg_bd ↦ by
    have hg_m : Measurable g := hg_c.measurable
    have hg_abs : ∀ x, |g x| ≤ M := fun x ↦ by rw [abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2
    have hiz_pi : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ |z i|) γ := fun i ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
        exact (integrable_abs_std_gauss.comp_fst _).congr (ae_of_all _ fun q ↦ by
          change |q.1| = |Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i|
          rw [Fin.insertNth_apply_same])
    have hiz2_pi : ∀ i : Fin d, Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2 + 1) γ := fun i ↦ by
      cases d with
      | zero => exact i.elim0
      | succ k =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
        rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
        exact (integrable_std_gauss_sq_add_one.comp_fst _).congr (ae_of_all _ fun q ↦ by
          change q.1 ^ 2 + 1 = (Fin.insertNth (α := fun _ ↦ ℝ) i q.1 q.2 i) ^ 2 + 1
          rw [Fin.insertNth_apply_same])
    have hsmooth_step : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
        (∫ x, (ouSemigroupPi d t (fun y ↦ ouSemigroupPi d δ g y + ε) x) ^ q ∂γ) ^ (1 / q) ≤
          (∫ x, (ouSemigroupPi d δ g x + ε) ^ p ∂γ) ^ (1 / p) := fun {δ ε} hδ hε ↦ by
      let cδ := Real.exp (-δ); let sδ := Real.sqrt (1 - Real.exp (-2 * δ))
      have hsδ_p : 0 < sδ := Real.sqrt_pos.mpr (by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * δ < 0)])
      have hcδ_p : 0 < cδ := Real.exp_pos _
      let h : (Fin d → ℝ) → ℝ := fun x ↦ ouSemigroupPi d δ g x + ε
      have hh_m : Measurable h :=
        ((StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
          g (fun j ↦ cδ * x j + sδ * z j))
          (hg_m.comp (measurable_pi_iff.mpr fun j ↦
            (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
            (measurable_const.mul
              ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable).add
          measurable_const
      have hh_bd : ∀ x, ε ≤ h x ∧ h x ≤ M + ε := fun x ↦ by
        have hi := bdd_int_abs γ (hg_m.comp (measurable_ou_shift cδ sδ x)) fun _ ↦ hg_abs _
        have havg := avg_Icc_of_bd γ hi fun _ ↦ hg_bd _
        dsimp only [Function.comp_def, cδ, sδ] at havg
        exact ⟨by dsimp only [h, ouSemigroupPi]; linarith [havg.1],
          by dsimp only [h, ouSemigroupPi]; linarith [havg.2]⟩
      let h1 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
        (cδ / sδ) * ∫ z, g (fun j ↦ cδ * x j + sδ * z j) * z i ∂γ
      let h2 : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
        (cδ / sδ) ^ 2 * ∫ z, g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1) ∂γ
      have hh1_d : ∀ i x, HasDerivAt (fun y ↦ h (Function.update x i y)) (h1 i x) (x i) :=
        fun i x ↦ by
          cases d with
          | zero => exact i.elim0
          | succ k =>
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
            have hmp := (measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
            let φ : (Fin k → ℝ) → ℝ → ℝ := fun w y ↦ g (e.symm (y, w))
            have hφm : ∀ w, Measurable (φ w) := fun w ↦
              hg_m.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
            have hg_ci : ∀ y : ℝ, Integrable (fun z : Fin (k + 1) → ℝ ↦
                g (fun j ↦ cδ * Function.update x i y j + sδ * z j)) γ := fun y ↦
              bdd_int_abs γ (hg_m.comp (measurable_pi_iff.mpr fun j ↦
                (measurable_const (a := cδ * Function.update x i y j)).add
                  ((measurable_const (a := sδ)).mul (measurable_pi_apply j)))) fun _ ↦ hg_abs _
            have hrew : ∀ y : ℝ, ouSemigroupPi (k + 1) δ g (Function.update x i y) =
                ∫ w, ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0)
                  ∂(gaussianReal 0 1) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
              fun y ↦ by
                dsimp only [ouSemigroupPi]
                rw [← hmp.integral_comp'
                  (fun z ↦ g (fun j ↦ cδ * Function.update x i y j + sδ * z j))]
                rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
                    g (fun j ↦ cδ * Function.update x i y j + sδ * e.symm q j))
                  (hmp.integrable_comp_of_integrable (hg_ci y))]
                refine integral_congr_ae (ae_of_all _ fun w ↦
                  integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
                dsimp only [φ]; congr 1; funext j; refine i.succAboveCases ?_ ?_ j
                · change cδ * Function.update x i y i + sδ *
                    Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i =
                    Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * y + sδ * z0) _ i
                  simp [Fin.insertNth_apply_same]
                · intro m
                  change cδ * Function.update x i y (i.succAbove m) + sδ *
                    Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m) =
                    Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * y + sδ * z0) _ (i.succAbove m)
                  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
                    Function.update_of_ne (Fin.succAbove_ne i m)]; rfl
            have hFm : ∀ y, Measurable (fun w : Fin k → ℝ ↦
                ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0)
                  ∂(gaussianReal 0 1)) := fun y ↦
              (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
                g (e.symm (cδ * y + sδ * z0, fun j ↦ cδ * (e x).2 j + sδ * w j)))
                (hg_m.comp (e.symm.measurable.comp
                  (((measurable_const (a := cδ * y)).add ((measurable_const (a := sδ)).mul
                    measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                    (measurable_const (a := cδ * (e x).2 j)).add
                    ((measurable_const (a := sδ)).mul
                      ((measurable_pi_apply j).comp measurable_fst)))))).stronglyMeasurable)
                |>.measurable
            have hF'm : Measurable (fun w : Fin k → ℝ ↦
                (cδ / sδ) * ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j)
                  (cδ * x i + sδ * z0) * z0 ∂(gaussianReal 0 1)) :=
              measurable_const.mul
                (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
                  g (e.symm (cδ * x i + sδ * z0, fun j ↦ cδ * (e x).2 j + sδ * w j)) * z0)
                  ((hg_m.comp (e.symm.measurable.comp
                    (((measurable_const (a := cδ * x i)).add ((measurable_const (a := sδ)).mul
                      measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                      (measurable_const (a := cδ * (e x).2 j)).add
                      ((measurable_const (a := sδ)).mul
                        ((measurable_pi_apply j).comp measurable_fst)))))).mul
                    measurable_snd).stronglyMeasurable).measurable
            have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
              (μ := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
              (F := fun y w ↦ ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0)
                ∂(gaussianReal 0 1))
              (F' := fun y w ↦ (cδ / sδ) * ∫ z0,
                φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0) * z0
                ∂(gaussianReal 0 1))
              (bound := fun _ ↦ (cδ / sδ) * M) (Metric.ball_mem_nhds (x i) one_pos)
              (Eventually.of_forall fun y ↦ (hFm y).aestronglyMeasurable)
              (bdd_int_abs _ (hFm (x i)) fun w ↦
                abs_integral_le_integral_abs.trans
                  ((integral_mono (bdd_int_abs _ ((hφm _).comp
                    (measurable_const.add (measurable_const.mul measurable_id)))
                    fun _ ↦ hg_abs _).abs (integrable_const M) fun _ ↦ hg_abs _).trans_eq
                    (by rw [integral_const, probReal_univ, one_smul])))
              hF'm.aestronglyMeasurable
              (ae_of_all _ fun w y _ ↦ by
                rw [Real.norm_eq_abs]
                exact (ou_hasDerivAt_space_bdd hδ (hφm _) hM_nn (fun _ ↦ hg_abs _) y).2)
              (integrable_const _)
              (ae_of_all _ fun w y _ ↦
                (ou_hasDerivAt_space_bdd hδ (hφm _) hM_nn (fun _ ↦ hg_abs _) y).1)).2
            refine ((hd.congr_of_eventuallyEq (Eventually.of_forall hrew)).add_const ε).congr_deriv
              ?_
            rw [integral_const_mul]; dsimp only [h1]; congr 1
            have hg1_i : Integrable (fun z : Fin (k + 1) → ℝ ↦
                g (fun j ↦ cδ * x j + sδ * z j) * z i) γ :=
              ((hiz_pi i).const_mul M).mono' ((hg_m.comp (measurable_ou_shift cδ sδ x)).mul
                (measurable_pi_apply i)).aestronglyMeasurable
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hg_abs _) (abs_nonneg _))
            rw [← hmp.integral_comp' (fun z ↦ g (fun j ↦ cδ * x j + sδ * z j) * z i)]
            rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
                g (fun j ↦ cδ * x j + sδ * e.symm q j) * e.symm q i)
              (hmp.integrable_comp_of_integrable hg1_i)]
            refine integral_congr_ae (ae_of_all _ fun w ↦
              integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
            dsimp only [φ]
            refine congrArg₂ (· * ·) (congrArg g (funext fun j ↦ ?_)) ?_
            · refine i.succAboveCases ?_ ?_ j
              · change Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * x i + sδ * z0) _ i =
                  cδ * x i + sδ * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
                simp [Fin.insertNth_apply_same]
              · intro m
                change Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * x i + sδ * z0) _ (i.succAbove m) =
                  cδ * x (i.succAbove m) +
                    sδ * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m)
                rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
            · change z0 = Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
              rw [Fin.insertNth_apply_same]
      have hh2_d : ∀ i x, HasDerivAt (fun y ↦ h1 i (Function.update x i y)) (h2 i x) (x i) :=
        fun i x ↦ by
          cases d with
          | zero => exact i.elim0
          | succ k =>
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
            have hmp := (measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
            let φ : (Fin k → ℝ) → ℝ → ℝ := fun w y ↦ g (e.symm (y, w))
            have hφm : ∀ w, Measurable (φ w) := fun w ↦
              hg_m.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
            have hg1_i : ∀ y : ℝ, Integrable (fun z : Fin (k + 1) → ℝ ↦
                g (fun j ↦ cδ * Function.update x i y j + sδ * z j) * z i) γ := fun y ↦
              ((hiz_pi i).const_mul M).mono' ((hg_m.comp (measurable_pi_iff.mpr fun j ↦
                (measurable_const (a := cδ * Function.update x i y j)).add
                  ((measurable_const (a := sδ)).mul (measurable_pi_apply j)))).mul
                (measurable_pi_apply i)).aestronglyMeasurable
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hg_abs _) (abs_nonneg _))
            have hrew : ∀ y : ℝ, h1 i (Function.update x i y) =
                ∫ w, (cδ / sδ) * ∫ z0,
                  φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0) * z0
                  ∂(gaussianReal 0 1) ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
              fun y ↦ by
                dsimp only [h1]
                rw [← hmp.integral_comp'
                  (fun z ↦ g (fun j ↦ cδ * Function.update x i y j + sδ * z j) * z i)]
                rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
                    g (fun j ↦ cδ * Function.update x i y j + sδ * e.symm q j) * e.symm q i)
                  (hmp.integrable_comp_of_integrable (hg1_i y)), ← integral_const_mul]
                refine integral_congr_ae (ae_of_all _ fun w ↦
                  congrArg ((cδ / sδ) * ·) (integral_congr_ae (ae_of_all _ fun z0 ↦ ?_)))
                dsimp only [φ]
                refine congrArg₂ (· * ·) (congrArg g (funext fun j ↦ ?_)) ?_
                · refine i.succAboveCases ?_ ?_ j
                  · change cδ * Function.update x i y i + sδ *
                      Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i =
                      Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * y + sδ * z0) _ i
                    simp [Fin.insertNth_apply_same]
                  · intro m
                    change cδ * Function.update x i y (i.succAbove m) + sδ *
                      Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m) =
                      Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * y + sδ * z0) _ (i.succAbove m)
                    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
                      Function.update_of_ne (Fin.succAbove_ne i m)]; rfl
                · change Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i = z0
                  rw [Fin.insertNth_apply_same]
            have hFm : ∀ y, Measurable (fun w : Fin k → ℝ ↦
                (cδ / sδ) * ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0) * z0
                  ∂(gaussianReal 0 1)) := fun y ↦
              measurable_const.mul
                (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
                  g (e.symm (cδ * y + sδ * z0, fun j ↦ cδ * (e x).2 j + sδ * w j)) * z0)
                  ((hg_m.comp (e.symm.measurable.comp
                    (((measurable_const (a := cδ * y)).add ((measurable_const (a := sδ)).mul
                      measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                      (measurable_const (a := cδ * (e x).2 j)).add
                      ((measurable_const (a := sδ)).mul
                        ((measurable_pi_apply j).comp measurable_fst)))))).mul
                    measurable_snd).stronglyMeasurable).measurable
            have hF'm : Measurable (fun w : Fin k → ℝ ↦
                (cδ / sδ) ^ 2 * ∫ z0, φ (fun j ↦ cδ * (e x).2 j + sδ * w j)
                  (cδ * x i + sδ * z0) * (z0 ^ 2 - 1) ∂(gaussianReal 0 1)) :=
              measurable_const.mul
                (StronglyMeasurable.integral_prod_right (f := fun (w : Fin k → ℝ) (z0 : ℝ) ↦
                  g (e.symm (cδ * x i + sδ * z0, fun j ↦ cδ * (e x).2 j + sδ * w j)) *
                    (z0 ^ 2 - 1))
                  ((hg_m.comp (e.symm.measurable.comp
                    (((measurable_const (a := cδ * x i)).add ((measurable_const (a := sδ)).mul
                      measurable_snd)).prodMk (measurable_pi_iff.mpr fun j ↦
                      (measurable_const (a := cδ * (e x).2 j)).add
                      ((measurable_const (a := sδ)).mul
                        ((measurable_pi_apply j).comp measurable_fst)))))).mul
                    ((measurable_snd.pow_const 2).sub
                      measurable_const)).stronglyMeasurable).measurable
            have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
              (μ := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
              (F := fun y w ↦ (cδ / sδ) * ∫ z0,
                φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0) * z0
                ∂(gaussianReal 0 1))
              (F' := fun y w ↦ (cδ / sδ) ^ 2 * ∫ z0,
                φ (fun j ↦ cδ * (e x).2 j + sδ * w j) (cδ * y + sδ * z0) * (z0 ^ 2 - 1)
                ∂(gaussianReal 0 1))
              (bound := fun _ ↦ 2 * (cδ / sδ) ^ 2 * M) (Metric.ball_mem_nhds (x i) one_pos)
              (Eventually.of_forall fun y ↦ (hFm y).aestronglyMeasurable)
              (bdd_int_abs _ (hFm (x i)) fun w ↦
                (ou_hasDerivAt_space_bdd hδ (hφm _) hM_nn (fun _ ↦ hg_abs _) (x i)).2)
              hF'm.aestronglyMeasurable
              (ae_of_all _ fun w y _ ↦ by
                rw [Real.norm_eq_abs]
                exact (ou_hasDerivAt_space_second_bdd hδ (hφm _) hM_nn (fun _ ↦ hg_abs _) y).2)
              (integrable_const _)
              (ae_of_all _ fun w y _ ↦
                (ou_hasDerivAt_space_second_bdd hδ (hφm _) hM_nn (fun _ ↦ hg_abs _) y).1)).2
            refine (hd.congr_of_eventuallyEq (Eventually.of_forall hrew)).congr_deriv ?_
            rw [integral_const_mul]; dsimp only [h2]; congr 1
            have hg2_i : Integrable (fun z : Fin (k + 1) → ℝ ↦
                g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1)) γ :=
              ((hiz2_pi i).const_mul M).mono' ((hg_m.comp (measurable_ou_shift cδ sδ x)).mul
                (((measurable_pi_apply i).pow_const 2).sub measurable_const)).aestronglyMeasurable
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hg_abs _) ((abs_sub _ _).trans (by
                    rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hM_nn)
            rw [← hmp.integral_comp' (fun z ↦ g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1))]
            rw [integral_prod_symm (f := fun q : ℝ × (Fin k → ℝ) ↦
                g (fun j ↦ cδ * x j + sδ * e.symm q j) * ((e.symm q i) ^ 2 - 1))
              (hmp.integrable_comp_of_integrable hg2_i)]
            refine integral_congr_ae (ae_of_all _ fun w ↦
              integral_congr_ae (ae_of_all _ fun z0 ↦ ?_))
            dsimp only [φ]
            refine congrArg₂ (· * ·) (congrArg g (funext fun j ↦ ?_)) ?_
            · refine i.succAboveCases ?_ ?_ j
              · change Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * x i + sδ * z0) _ i =
                  cδ * x i + sδ * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i
                simp [Fin.insertNth_apply_same]
              · intro m
                change Fin.insertNth (α := fun _ ↦ ℝ) i (cδ * x i + sδ * z0) _ (i.succAbove m) =
                  cδ * x (i.succAbove m) +
                    sδ * Fin.insertNth (α := fun _ ↦ ℝ) i z0 w (i.succAbove m)
                rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
            · change z0 ^ 2 - 1 = Fin.insertNth (α := fun _ ↦ ℝ) i z0 w i ^ 2 - 1
              rw [Fin.insertNth_apply_same]
      have hh1_m : ∀ i, Measurable (h1 i) := fun i ↦
        measurable_const.mul
          (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
            g (fun j ↦ cδ * x j + sδ * z j) * z i)
            ((hg_m.comp (measurable_pi_iff.mpr fun j ↦
              (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
              (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).mul
              ((measurable_pi_apply i).comp measurable_snd)).stronglyMeasurable).measurable
      have hh2_m : ∀ i, Measurable (h2 i) := fun i ↦
        measurable_const.mul
          (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
            g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1))
            ((hg_m.comp (measurable_pi_iff.mpr fun j ↦
              (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
              (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))).mul
              ((((measurable_pi_apply i).comp measurable_snd).pow_const 2).sub
                measurable_const)).stronglyMeasurable).measurable
      have hh1_bd : ∀ i x, |h1 i x| ≤ (cδ / sδ) * M := fun i x ↦ by
        cases d with
        | zero => exact i.elim0
        | succ k =>
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
          have hmp := (measurePreserving_piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
          have hiz1_i : ∫ z : Fin (k + 1) → ℝ, |z i| ∂γ ≤ 1 := by
            rw [← hmp.integral_comp' (fun z : Fin (k + 1) → ℝ ↦ |z i|)]
            rw [integral_prod (f := fun q : ℝ × (Fin k → ℝ) ↦ |e.symm q i|)
              (hmp.integrable_comp_of_integrable (hiz_pi i))]
            have : (fun a : ℝ ↦ ∫ w : Fin k → ℝ, |e.symm (a, w) i|
                ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) = fun a ↦ |a| :=
              funext fun a ↦ by
                have : (fun w : Fin k → ℝ ↦ |e.symm (a, w) i|) = fun _ ↦ |a| := funext fun w ↦ by
                  change |Fin.insertNth (α := fun _ ↦ ℝ) i a w i| = |a|
                  rw [Fin.insertNth_apply_same]
                rw [this, integral_const]; simp
            rw [this]; exact integral_std_gauss_abs_le_one
          have hg1_i : Integrable (fun z : Fin (k + 1) → ℝ ↦
              g (fun j ↦ cδ * x j + sδ * z j) * z i) γ :=
            ((hiz_pi i).const_mul M).mono' ((hg_m.comp (measurable_ou_shift cδ sδ x)).mul
              (measurable_pi_apply i)).aestronglyMeasurable
              (ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hg_abs _) (abs_nonneg _))
          dsimp only [h1]; rw [abs_mul, abs_of_pos (div_pos hcδ_p hsδ_p)]
          refine mul_le_mul_of_nonneg_left ?_ (div_pos hcδ_p hsδ_p).le
          calc |∫ z, g (fun j ↦ cδ * x j + sδ * z j) * z i ∂γ|
              ≤ ∫ z, |g (fun j ↦ cδ * x j + sδ * z j) * z i| ∂γ := abs_integral_le_integral_abs
            _ ≤ ∫ z, M * |z i| ∂γ := integral_mono hg1_i.abs ((hiz_pi i).const_mul M) fun z ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg_abs _) (abs_nonneg _)
            _ = M * ∫ z, |z i| ∂γ := integral_const_mul _ _
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left hiz1_i hM_nn
            _ = M := mul_one _
      have hh2_bd : ∀ i x, |h2 i x| ≤ 2 * (cδ / sδ) ^ 2 * M := fun i x ↦ by
        cases d with
        | zero => exact i.elim0
        | succ k =>
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
          have hmp := (measurePreserving_piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ gaussianReal 0 (1 : ℝ≥0)) i).symm e
          have hval : ∫ z : Fin (k + 1) → ℝ, ((z i) ^ 2 + 1) ∂γ = 2 := by
            rw [← hmp.integral_comp' (fun z : Fin (k + 1) → ℝ ↦ (z i) ^ 2 + 1)]
            rw [integral_prod (f := fun q : ℝ × (Fin k → ℝ) ↦ (e.symm q i) ^ 2 + 1)
              (hmp.integrable_comp_of_integrable (hiz2_pi i))]
            have : (fun a : ℝ ↦ ∫ w : Fin k → ℝ, (e.symm (a, w) i) ^ 2 + 1
                ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) = fun a ↦ a ^ 2 + 1 :=
              funext fun a ↦ by
                have : (fun w : Fin k → ℝ ↦ (e.symm (a, w) i) ^ 2 + 1) = fun _ ↦ a ^ 2 + 1 :=
                  funext fun w ↦ by
                    change (Fin.insertNth (α := fun _ ↦ ℝ) i a w i) ^ 2 + 1 = a ^ 2 + 1
                    rw [Fin.insertNth_apply_same]
                rw [this, integral_const]; simp
            rw [this]; exact integral_std_gauss_sq_add_one
          have hg2_i : Integrable (fun z : Fin (k + 1) → ℝ ↦
              g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1)) γ :=
            ((hiz2_pi i).const_mul M).mono' ((hg_m.comp (measurable_ou_shift cδ sδ x)).mul
              (((measurable_pi_apply i).pow_const 2).sub measurable_const)).aestronglyMeasurable
              (ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hg_abs _) ((abs_sub _ _).trans (by
                  rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hM_nn)
          dsimp only [h2]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc (cδ / sδ) ^ 2 * |∫ z, g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1) ∂γ|
              ≤ (cδ / sδ) ^ 2 * ∫ z, |g (fun j ↦ cδ * x j + sδ * z j) * ((z i) ^ 2 - 1)| ∂γ :=
                mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
            _ ≤ (cδ / sδ) ^ 2 * ∫ z, M * ((z i) ^ 2 + 1) ∂γ :=
                mul_le_mul_of_nonneg_left (integral_mono hg2_i.abs ((hiz2_pi i).const_mul M)
                  fun z ↦ by
                    rw [abs_mul]; exact mul_le_mul (hg_abs _) ((abs_sub _ _).trans (by
                      rw [abs_of_nonneg (sq_nonneg _), abs_one])) (abs_nonneg _) hM_nn)
                  (sq_nonneg _)
            _ = 2 * (cδ / sδ) ^ 2 * M := by rw [integral_const_mul, hval]; ring
      exact nelson_ou_hypercontractivity_pi d hh_m hh1_d hh2_d hh1_m hh2_m
        hε hh_bd hh1_bd hh2_bd hp_gt hpq ht hsharp'
    let gn : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦
      ouSemigroupPi d (1 / ((n : ℝ) + 1)) g x + 1 / ((n : ℝ) + 1)
    have hgn_m : ∀ n, Measurable (gn n) := fun n ↦
      ((StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
        g (fun j ↦ Real.exp (-(1 / ((n : ℝ) + 1))) * x j +
          Real.sqrt (1 - Real.exp (-2 * (1 / ((n : ℝ) + 1)))) * z j))
        (hg_m.comp (measurable_pi_iff.mpr fun j ↦
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable).add
        measurable_const
    have hgn_bd : ∀ n x, 0 ≤ gn n x ∧ gn n x ≤ M + 1 := fun n x ↦ by
      have hi := bdd_int_abs γ
        (hg_m.comp (measurable_ou_shift (Real.exp (-(1 / ((n : ℝ) + 1))))
          (Real.sqrt (1 - Real.exp (-2 * (1 / ((n : ℝ) + 1))))) x))
        fun _ ↦ hg_abs _
      have havg := avg_Icc_of_bd γ hi fun _ ↦ hg_bd _
      dsimp only [Function.comp_def] at havg
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact ⟨by
          dsimp only [gn, ouSemigroupPi]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [havg.1],
        by dsimp only [gn, ouSemigroupPi]; linarith [havg.2]⟩
    have hinv_t : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hgn_pt : ∀ x, Tendsto (fun n : ℕ ↦ gn n x) atTop (𝓝 (g x)) := fun x ↦ by
      have h0 : Tendsto (fun n : ℕ ↦ ouSemigroupPi d (1 / ((n : ℝ) + 1)) g x) atTop (𝓝 (g x)) :=
        (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
          (fun n ↦ (hg_m.comp (measurable_ou_shift (Real.exp (-(1 / ((n : ℝ) + 1))))
            (Real.sqrt (1 - Real.exp (-2 * (1 / ((n : ℝ) + 1))))) x)).aestronglyMeasurable)
          (integrable_const M)
          (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hg_abs _)
          (ae_of_all _ fun z ↦ by
            have hcont : Continuous (fun δ : ℝ ↦
                g (fun j ↦ Real.exp (-δ) * x j + Real.sqrt (1 - Real.exp (-2 * δ)) * z j)) :=
              hg_c.comp (continuous_pi fun j ↦
                ((Real.continuous_exp.comp continuous_neg).mul continuous_const).add
                ((Real.continuous_sqrt.comp (continuous_const.sub
                  (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
                  continuous_const))
            have h := hcont.continuousAt (x := 0) |>.tendsto.comp hinv_t
            simpa [Function.comp_def] using h)).trans_eq (by simp)
      simpa [gn, add_zero, one_div] using h0.add hinv_t
    have hPgn_pt : ∀ x, Tendsto (fun n : ℕ ↦ ouSemigroupPi d t (gn n) x) atTop
        (𝓝 (ouSemigroupPi d t g x)) := fun x ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ M + 1)
        (fun n ↦ ((hgn_m n).comp (measurable_ou_shift c s x)).aestronglyMeasurable)
        (integrable_const (M + 1))
        (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgn_bd n _).1]; exact (hgn_bd n _).2)
        (ae_of_all _ fun _ ↦ hgn_pt _)
    have hPgn_m : ∀ n, Measurable (ouSemigroupPi d t (gn n)) := fun n ↦
      (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
        gn n (fun j ↦ c * x j + s * z j))
        ((hgn_m n).comp (measurable_pi_iff.mpr fun j ↦
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable
    have hL_lim : Tendsto (fun n : ℕ ↦
        (∫ x, (ouSemigroupPi d t (gn n) x) ^ q ∂γ) ^ (1 / q)) atTop
        (𝓝 ((∫ x, (ouSemigroupPi d t g x) ^ q ∂γ) ^ (1 / q))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
        (tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ q)
          (fun n ↦ ((hPgn_m n).pow_const q).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all _ fun x ↦ by
            have hi := bdd_int_abs γ ((hgn_m n).comp (measurable_ou_shift c s x))
              fun _ ↦ by
                dsimp only [Function.comp_def]
                rw [abs_of_nonneg (hgn_bd n _).1]; exact (hgn_bd n _).2
            have havg := avg_Icc_of_bd γ hi fun _ ↦ hgn_bd n _
            dsimp only [Function.comp_def, c, s] at havg
            dsimp only [ouSemigroupPi]
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg havg.1 _)]
            exact Real.rpow_le_rpow havg.1 havg.2 hq0.le)
          (ae_of_all _ fun x ↦
            (Real.continuous_rpow_const hq0.le).continuousAt.tendsto.comp (hPgn_pt x)))
    have hR_lim : Tendsto (fun n : ℕ ↦ (∫ x, (gn n x) ^ p ∂γ) ^ (1 / p)) atTop
        (𝓝 ((∫ x, (g x) ^ p ∂γ) ^ (1 / p))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
        (tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ p)
          (fun n ↦ ((hgn_m n).pow_const p).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hgn_bd n x).1 _)]
            exact Real.rpow_le_rpow (hgn_bd n x).1 (hgn_bd n x).2 hp0.le)
          (ae_of_all _ fun x ↦
            (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp (hgn_pt x)))
    exact le_of_tendsto_of_tendsto hL_lim hR_lim
      (Eventually.of_forall fun _ ↦ hsmooth_step (by positivity) (by positivity))
  -- Step 3: Bounded nonnegative `Measurable` functions via `C_c` density in `L^p(γ)`
  have hmeas_bd : ∀ {g : (Fin d → ℝ) → ℝ} {M : ℝ}, Measurable g → 0 ≤ M →
      (∀ x, 0 ≤ g x ∧ g x ≤ M) →
      (∫ x, (ouSemigroupPi d t g x) ^ q ∂γ) ^ (1 / q) ≤
        (∫ x, (g x) ^ p ∂γ) ^ (1 / p) := fun {g} {M} hg_m hM_nn hg_bd ↦ by
    have hg_mem : MemLp g (ENNReal.ofReal p) γ :=
      MemLp.of_bound hg_m.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2)
    have happrox : ∀ n : ℕ, ∃ h : (Fin d → ℝ) → ℝ, Continuous h ∧
        (∀ x, 0 ≤ h x ∧ h x ≤ M) ∧
        eLpNorm (g - h) (ENNReal.ofReal p) γ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨h0, _, hle, hh0_c, _⟩ :=
        hg_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hpos.ne'
      let h : (Fin d → ℝ) → ℝ := fun x ↦ max 0 (min M (h0 x))
      have hh_c : Continuous h := continuous_const.max (continuous_const.min hh0_c)
      have hh_bd : ∀ x, 0 ≤ h x ∧ h x ≤ M := fun x ↦
        ⟨le_max_left _ _, max_le hM_nn (min_le_left _ _)⟩
      have he_le : eLpNorm (g - h) (ENNReal.ofReal p) γ ≤ eLpNorm (g - h0) (ENNReal.ofReal p) γ :=
        eLpNorm_mono (hg_m.sub hh_c.measurable).aestronglyMeasurable fun x ↦ by
          simp only [Pi.sub_apply, Real.norm_eq_abs, h]
          have hg_cl : g x = max 0 (min M (g x)) := by
            rw [min_eq_right (hg_bd x).2, max_eq_right (hg_bd x).1]
          nth_rw 1 [hg_cl]
          refine (abs_max_sub_max_le_max 0 (min M (g x)) 0 (min M (h0 x))).trans ?_
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
          refine (abs_min_sub_min_le_max M (g x) M (h0 x)).trans ?_
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact ⟨h, hh_c, hh_bd, he_le.trans hle⟩
    choose h hh_c hh_bd hh_e using happrox
    have htm : TendstoInMeasure γ h atTop g :=
      tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := ENNReal.ofReal p)
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        (tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun _ : ℕ ↦ (0 : ℝ≥0∞))
          (h := fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)))
          tendsto_const_nhds
          (by
            have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
                (𝓝 (ENNReal.ofReal 0)) :=
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using h0)
          (fun _ ↦ bot_le) (fun n ↦ by
            rw [show h n - g = -(g - h n) by funext x; simp, eLpNorm_neg]
            exact hh_e n))
    obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
    have hcomp_ae : ∀ᵐ x ∂γ, ∀ᵐ z ∂γ,
        Tendsto (fun k : ℕ ↦ h (ns k) (fun i ↦ c * x i + s * z i)) atTop
          (𝓝 (g (fun i ↦ c * x i + s * z i))) :=
      Measure.ae_ae_of_ae_prod (ae_of_ae_map hmp_ou.measurable.aemeasurable (by rwa [hmap_ou]))
    have hPh_ae : ∀ᵐ x ∂γ, Tendsto (fun k : ℕ ↦ ouSemigroupPi d t (h (ns k)) x) atTop
        (𝓝 (ouSemigroupPi d t g x)) := by
      filter_upwards [hcomp_ae] with x hx
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun k ↦ ((hh_c (ns k)).measurable.comp (measurable_ou_shift c s x)).aestronglyMeasurable)
        (integrable_const M)
        (fun k ↦ ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hh_bd (ns k) _).1]; exact (hh_bd (ns k) _).2) hx
    have hPh_m : ∀ k, Measurable (ouSemigroupPi d t (h (ns k))) := fun k ↦
      (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
        h (ns k) (fun j ↦ c * x j + s * z j))
        ((hh_c (ns k)).measurable.comp (measurable_pi_iff.mpr fun j ↦
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul
            ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable
    have hL_lim : Tendsto (fun k : ℕ ↦
        (∫ x, (ouSemigroupPi d t (h (ns k)) x) ^ q ∂γ) ^ (1 / q)) atTop
        (𝓝 ((∫ x, (ouSemigroupPi d t g x) ^ q ∂γ) ^ (1 / q))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
        (tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ q)
          (fun k ↦ ((hPh_m k).pow_const q).aestronglyMeasurable) (integrable_const _)
          (fun k ↦ ae_of_all _ fun x ↦ by
            have hi := bdd_int_abs γ ((hh_c (ns k)).measurable.comp (measurable_ou_shift c s x))
              fun _ ↦ by
                dsimp only [Function.comp_def]
                rw [abs_of_nonneg (hh_bd (ns k) _).1]; exact (hh_bd (ns k) _).2
            have havg := avg_Icc_of_bd γ hi fun _ ↦ hh_bd (ns k) _
            dsimp only [Function.comp_def, c, s] at havg
            dsimp only [ouSemigroupPi]
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg havg.1 _)]
            exact Real.rpow_le_rpow havg.1 havg.2 hq0.le)
          (hPh_ae.mono fun x hx ↦
            (Real.continuous_rpow_const hq0.le).continuousAt.tendsto.comp hx))
    have hR_lim : Tendsto (fun k : ℕ ↦ (∫ x, (h (ns k) x) ^ p ∂γ) ^ (1 / p)) atTop
        (𝓝 ((∫ x, (g x) ^ p ∂γ) ^ (1 / p))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
        (tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ p)
          (fun k ↦ ((hh_c (ns k)).measurable.pow_const p).aestronglyMeasurable) (integrable_const _)
          (fun k ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hh_bd (ns k) x).1 _)]
            exact Real.rpow_le_rpow (hh_bd (ns k) x).1 (hh_bd (ns k) x).2 hp0.le)
          (hns_ae.mono fun x hx ↦
            (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hx))
    exact le_of_tendsto_of_tendsto hL_lim hR_lim
      (Eventually.of_forall fun k ↦ hcont_bd (hh_c (ns k)) hM_nn (hh_bd (ns k)))
  -- Step 4: Arbitrary `f ∈ L^p(γ)` via truncation `f_n = min n |f₀|` and Fatou
  let f0 : (Fin d → ℝ) → ℝ := hf.aestronglyMeasurable.mk f
  have hf0_m : Measurable f0 := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[γ] f0 := hf.aestronglyMeasurable.ae_eq_mk
  have hf_p_int : Integrable (fun x ↦ |f x| ^ p) γ := by
    have h := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using h
  have hf0_p_int : Integrable (fun x ↦ |f0 x| ^ p) γ :=
    hf_p_int.congr (hf_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hf_abs_mem : MemLp (fun x ↦ |f0 x|) (ENNReal.ofReal p) γ :=
    (integrable_norm_rpow_iff (continuous_abs.measurable.comp hf0_m).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
      (by simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hf0_p_int)
  have hcomp_ae := ae_of_ae_map (p := fun y ↦ f y = f0 y)
    hmp_ou.measurable.aemeasurable (by rwa [hmap_ou])
  have hPf0_ae : ouSemigroupPi d t f =ᵐ[γ] ouSemigroupPi d t f0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hcomp_ae] with x hx
    exact integral_congr_ae hx
  have hP_ae_abs : ∀ᵐ x ∂γ, |ouSemigroupPi d t f x| ≤ ouSemigroupPi d t (fun y ↦ |f0 y|) x :=
    hPf0_ae.mono fun x hx ↦ by rw [hx]; exact abs_integral_le_integral_abs
  have hPf0_m : Measurable (ouSemigroupPi d t f0) :=
    (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
      f0 (fun j ↦ c * x j + s * z j))
      (hf0_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (measurable_const.mul
          ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable
  let fn : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ min (n : ℝ) |f0 x|
  have hfn_m : ∀ n, Measurable (fn n) := fun n ↦
    measurable_const.min (continuous_abs.measurable.comp hf0_m)
  have hfn_bd : ∀ n x, 0 ≤ fn n x ∧ fn n x ≤ (n : ℝ) := fun n x ↦
    ⟨le_min (Nat.cast_nonneg n) (abs_nonneg _), min_le_left _ _⟩
  have hfn_tend : ∀ x, Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 |f0 x|) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |f0 x|
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
      min_eq_right (hN.trans (Nat.cast_le.mpr hn))
  have hPfn_tend : ∀ᵐ x ∂γ, Tendsto (fun n : ℕ ↦ ouSemigroupPi d t (fn n) x) atTop
      (𝓝 (ouSemigroupPi d t (fun y ↦ |f0 y|) x)) := by
    filter_upwards [(hlp_contract hp hf_abs_mem).1] with x hx
    exact tendsto_integral_of_dominated_convergence (fun z ↦ |f0 (fun j ↦ c * x j + s * z j)|)
      (fun n ↦ ((hfn_m n).comp (measurable_ou_shift c s x)).aestronglyMeasurable)
      hx (fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn_bd n _).1]; exact min_le_right _ _)
      (ae_of_all _ fun _ ↦ hfn_tend _)
  have hPfn_m : ∀ n, Measurable (ouSemigroupPi d t (fn n)) := fun n ↦
    (StronglyMeasurable.integral_prod_right (f := fun x z : Fin d → ℝ ↦
      fn n (fun j ↦ c * x j + s * z j))
      ((hfn_m n).comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        (measurable_const.mul
          ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable).measurable
  have hlint_step : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((ouSemigroupPi d t (fn n) x) ^ q) ∂γ ≤
        ENNReal.ofReal ((∫ x, |f0 x| ^ p ∂γ) ^ (q / p)) := fun n ↦ by
    have hbd_n := hmeas_bd (hfn_m n) (Nat.cast_nonneg n) (hfn_bd n)
    have hmono_r : (∫ x, (fn n x) ^ p ∂γ) ^ (1 / p) ≤ (∫ x, |f0 x| ^ p ∂γ) ^ (1 / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hfn_bd n _).1 _)
        (integral_mono (bdd_int_abs γ ((hfn_m n).pow_const p) fun x ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (hfn_bd n x).1 _)]
            exact Real.rpow_le_rpow (hfn_bd n x).1 (hfn_bd n x).2 hp0.le)
          hf0_p_int fun x ↦ Real.rpow_le_rpow (hfn_bd n x).1 (min_le_right _ _) hp0.le)
        (by positivity)
    have hcomb := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
        (hfn_bd n _).1) _) _) (hbd_n.trans hmono_r) hq0.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦
          (hfn_bd n _).1) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_eq_div] at hcomb
    have hPfn_q_int : Integrable (fun x ↦ (ouSemigroupPi d t (fn n) x) ^ q) γ :=
      bdd_int_abs γ ((hPfn_m n).pow_const q) fun x ↦ by
        have hi := bdd_int_abs γ ((hfn_m n).comp (measurable_ou_shift c s x))
          fun _ ↦ by
            dsimp only [Function.comp_def]
            rw [abs_of_nonneg (hfn_bd n _).1]; exact (hfn_bd n _).2
        have havg := avg_Icc_of_bd γ hi fun _ ↦ hfn_bd n _
        dsimp only [Function.comp_def, c, s] at havg
        dsimp only [ouSemigroupPi]
        change |(∫ z, fn n (fun j ↦ Real.exp (-t) * x j +
            Real.sqrt (1 - Real.exp (-2 * t)) * z j) ∂γ) ^ q| ≤ (n : ℝ) ^ q
        rw [abs_of_nonneg (Real.rpow_nonneg havg.1 _)]
        exact Real.rpow_le_rpow havg.1 havg.2 hq0.le
    rw [← ofReal_integral_eq_lintegral_ofReal hPfn_q_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ (hfn_bd n _).1) _)]
    exact ENNReal.ofReal_le_ofReal hcomb
  have hlint_lim : ∫⁻ x, ENNReal.ofReal ((ouSemigroupPi d t (fun y ↦ |f0 y|) x) ^ q) ∂γ ≤
      ENNReal.ofReal ((∫ x, |f0 x| ^ p ∂γ) ^ (q / p)) := by
    have hfatou : ∫⁻ x, Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((ouSemigroupPi d t (fn n) x) ^ q)) atTop ∂γ ≤
        Filter.liminf (fun n : ℕ ↦
          ∫⁻ x, ENNReal.ofReal ((ouSemigroupPi d t (fn n) x) ^ q) ∂γ) atTop :=
      lintegral_liminf_le' (fun n ↦ (((hPfn_m n).pow_const q).ennreal_ofReal).aemeasurable)
    have hlim_ae : (fun x ↦ ENNReal.ofReal ((ouSemigroupPi d t (fun y ↦ |f0 y|) x) ^ q)) =ᵐ[γ]
        fun x ↦ Filter.liminf (fun n ↦ ENNReal.ofReal ((ouSemigroupPi d t (fn n) x) ^ q)) atTop :=
      hPfn_tend.mono fun x hx ↦ by
        have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ouSemigroupPi d t (fn n) x) ^ q))
            atTop (𝓝 (ENNReal.ofReal ((ouSemigroupPi d t (fun y ↦ |f0 y|) x) ^ q))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuous_rpow_const hq0.le).continuousAt.tendsto.comp hx)
        exact htend.liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    exact hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hlint_step).frequently)
  have hlint_f : ∫⁻ x, ENNReal.ofReal (|ouSemigroupPi d t f x| ^ q) ∂γ ≤
      ENNReal.ofReal ((∫ x, |f0 x| ^ p ∂γ) ^ (q / p)) :=
    (lintegral_mono_ae (hP_ae_abs.mono fun _ hx ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hx hq0.le))).trans hlint_lim
  have hf_q_int : Integrable (fun x ↦ |ouSemigroupPi d t f x| ^ q) γ :=
    ⟨((hPf0_m.norm.pow_const q).aestronglyMeasurable.congr
        (hPf0_ae.symm.mono fun x hx ↦ by
          dsimp only; rw [hx, Real.norm_eq_abs])), by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lt_of_le_of_lt hlint_f ENNReal.ofReal_lt_top⟩
  have hmem_q : MemLp (ouSemigroupPi d t f) (ENNReal.ofReal q) γ :=
    (integrable_norm_rpow_iff (hPf0_m.aestronglyMeasurable.congr hPf0_ae.symm)
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
      (by simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using hf_q_int)
  have hreal_q : ∫ x, |ouSemigroupPi d t f x| ^ q ∂γ ≤ (∫ x, |f0 x| ^ p ∂γ) ^ (q / p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_q_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hlint_f
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_f
    have hnn_l : 0 ≤ ∫ x, |ouSemigroupPi d t f x| ^ q ∂γ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hnn_r : 0 ≤ (∫ x, |f0 x| ^ p ∂γ) ^ (q / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    rw [ENNReal.toReal_ofReal hnn_l, ENNReal.toReal_ofReal hnn_r] at h
    exact h
  refine ⟨hmem_q, ?_⟩
  have hf_eq : ∫ x, |f x| ^ p ∂γ = ∫ x, |f0 x| ^ p ∂γ :=
    integral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hf_eq]
  have h := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hreal_q (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    show q / p * (1 / q) = 1 / p by field_simp [hp0.ne', hq0.ne']] at h

/-- **Nelson (1973) 1D Ornstein–Uhlenbeck Hypercontractivity for all
`f ∈ L^p(gaussianReal 0 1)`** (immediate `d = 1` corollary of
`nelson_ou_hypercontractivity_pi_lp`). -/
theorem nelson_ou_hypercontractivity_1d_lp {p q t : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hsharp : if p = 1 ∧ q = 1 then True else Real.exp (-2 * t) ≤ (p - 1) / (q - 1))
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) (gaussianReal 0 1)) :
    MemLp (ouSemigroup t f) (ENNReal.ofReal q) (gaussianReal 0 1) ∧
    (∫ x, |ouSemigroup t f x| ^ q ∂(gaussianReal 0 1)) ^ (1 / q) ≤
      (∫ x, |f x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 (1 : ℝ≥0))
      (gaussianReal 0 (1 : ℝ≥0)) :=
    measurePreserving_funUnique (gaussianReal 0 (1 : ℝ≥0)) (Fin 1)
  have hfg : MemLp (f ∘ e) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 (1 : ℝ≥0)) := hf.comp_measurePreserving hmp
  obtain ⟨hm, hle⟩ := nelson_ou_hypercontractivity_pi_lp 1 hp hpq ht hsharp hfg
  have hP_eq : ∀ x : Fin 1 → ℝ, ouSemigroupPi 1 t (f ∘ e) x = ouSemigroup t f (e x) := fun x ↦ by
    unfold ouSemigroupPi ouSemigroup
    rw [← hmp.integral_comp' (fun z ↦ f (Real.exp (-t) * e x +
      Real.sqrt (1 - Real.exp (-2 * t)) * z))]
    rfl
  have hm' : MemLp (ouSemigroup t f) (ENNReal.ofReal q) (gaussianReal 0 (1 : ℝ≥0)) := by
    refine (hm.comp_measurePreserving (hmp.symm e)).ae_eq (ae_of_all _ fun y ↦ ?_)
    change ouSemigroupPi 1 t (f ∘ e) (e.symm y) = ouSemigroup t f y
    rw [hP_eq, e.apply_symm_apply]
  refine ⟨hm', ?_⟩
  rw [← hmp.integral_comp' (fun y ↦ |ouSemigroup t f y| ^ q),
    ← hmp.integral_comp' (fun y ↦ |f y| ^ p)]
  have heq_l : ∫ x, |ouSemigroupPi 1 t (f ∘ e) x| ^ q
      ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 (1 : ℝ≥0)) =
      ∫ x, |ouSemigroup t f (e x)| ^ q
      ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 (1 : ℝ≥0)) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hP_eq])
  rw [← heq_l]; exact hle

/-- **Gross (1975) converse for the 1D Ornstein–Uhlenbeck Markov semigroup:**
recovers the classical 1D Gaussian LSI `Ent_{γ}(f²) ≤ 2 ∫ (f')² ∂γ` directly from
`nelson_ou_hypercontractivity_1d` by differentiating along `q(t) = 1 + e^{2t}` at `t = 0⁺`
(using Gaussian Stein integration by parts to eliminate `f''`). -/
theorem ou_gaussian_lsi_of_hypercontractivity_1d {f f' f'' : ℝ → ℝ}
    (hf_d : ∀ x, HasDerivAt f (f' x) x) (hf'_d : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_m : Measurable f'') {m M C₁ C₂ : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M) (hf'_bd : ∀ x, |f' x| ≤ C₁) (hf''_bd : ∀ x, |f'' x| ≤ C₂) :
    let γ := gaussianReal 0 (1 : ℝ≥0)
    ∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂γ -
      (∫ x, (f x) ^ 2 ∂γ) * Real.log (∫ x, (f x) ^ 2 ∂γ) ≤
      2 * ∫ x, (f' x) ^ 2 ∂γ := by
  intro γ
  have hMp : 0 < M := lt_of_lt_of_le hm ((hf_bd 0).1.trans (hf_bd 0).2)
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf_d x).continuousAt).measurable
  have hf'm : Measurable f' :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_d x).continuousAt).measurable
  have hf_abs : ∀ y, |f y| ≤ M := fun y ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd y).1)]; exact (hf_bd y).2
  have hC1_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hf'_bd 0)
  have hC2_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hf''_bd 0)
  let q : ℝ → ℝ := fun t ↦ 1 + Real.exp (2 * t)
  let u : ℝ → ℝ → ℝ := fun t x ↦ ouSemigroup t f x
  let ux : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * ouSemigroup t f' x
  let uxx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-2 * t) * ouSemigroup t f'' x
  let G : ℝ → ℝ := fun t ↦ ∫ x, (u t x) ^ q t ∂γ
  have hu0 : ∀ x, u 0 x = f x := fun x ↦ by dsimp only [u, ouSemigroup]; simp
  have hq0 : q 0 = 2 := by dsimp only [q]; norm_num
  have hub : ∀ t x, m ≤ u t x ∧ u t x ≤ M := fun t x ↦
    avg_Icc_of_bd γ (bdd_int_abs γ (hfm.comp (by fun_prop)) fun _ ↦ hf_abs _) fun _ ↦ hf_bd _
  have huxb : ∀ t, 0 ≤ t → ∀ x, |ux t x| ≤ C₁ := fun t ht x ↦ by
    dsimp only [ux]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans
      (ou_abs_le t hf'm hf'_bd x)
  have huxxb : ∀ t, 0 ≤ t → ∀ x, |uxx t x| ≤ C₂ := fun t ht x ↦ by
    dsimp only [uxx]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans
      (ou_abs_le t hf''_m hf''_bd x)
  have hG0_eq : G 0 = ∫ x, (f x) ^ 2 ∂γ := by
    dsimp only [G]; simp_rw [hu0, hq0]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by norm_cast)
  have hG0_pos : 0 < G 0 := by
    rw [hG0_eq]
    calc 0 < m ^ 2 := sq_pos_of_pos hm
      _ = ∫ _x, m ^ 2 ∂γ := by simp
      _ ≤ ∫ x, (f x) ^ 2 ∂γ := integral_mono (integrable_const _)
          (bdd_int_abs γ (hfm.pow_const 2) fun x ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (lt_of_lt_of_le hm (hf_bd x).1).le (hf_bd x).2 2)
          fun x ↦ pow_le_pow_left₀ hm.le (hf_bd x).1 2
  have hG_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (G t) ^ (1 / q t) ≤ (G 0) ^ (1 / (2 : ℝ)) := fun t ht ↦ by
    have h := nelson_ou_hypercontractivity_1d hf_d hf'_d hf''_m hm hf_bd hf'_bd hf''_bd
      (p := 2) (q := q t) (t := t) (by norm_num)
      (by dsimp only [q]; linarith [Real.one_le_exp (by linarith [ht.1] : 0 ≤ 2 * t)]) ht.1
      (by
        dsimp only [q]
        rw [show (2 : ℝ) - 1 = 1 by norm_num,
          show 1 + Real.exp (2 * t) - 1 = Real.exp (2 * t) by ring,
          one_div, ← Real.exp_neg, show -2 * t = -(2 * t) by ring])
    simpa [G, u, hG0_eq] using h
  have h_ut : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      HasDerivAt (fun r ↦ u r x) (uxx t x - x * ux t x) t := fun t ht x ↦ by
    let c : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let s : ℝ → ℝ := fun r ↦ Real.sqrt (1 - Real.exp (-2 * r))
    have hs_p : 0 < s t := Real.sqrt_pos.mpr (by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)])
    have hdt := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
      (F := fun w z ↦ f (c w * x + s w * z))
      (F' := fun w z ↦ f' (c w * x + s w * z) * (-c w * x + Real.exp (-2 * w) / s w * z))
      (bound := fun z ↦ C₁ * (|x| + Real.exp (-t) / s (t / 2) * |z|))
      (Metric.ball_mem_nhds t (by linarith : 0 < t / 2))
      (Eventually.of_forall fun w ↦ (hfm.comp (by fun_prop)).aestronglyMeasurable)
      (bdd_int_abs γ (hfm.comp (by fun_prop)) fun _ ↦ hf_abs _)
      ((hf'm.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z w hw ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hw
        have hw_lo : t / 2 < w := by linarith [(abs_lt.mp hw).1]
        have hsw_p : 0 < s w := Real.sqrt_pos.mpr (by
          linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)])
        have hs_mono : s (t / 2) ≤ s w := Real.sqrt_le_sqrt (by
          linarith [Real.exp_le_exp.mpr (by linarith : -2 * w ≤ -2 * (t / 2))])
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hf'_bd _) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (abs_nonneg _) hC1_nn
        · rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (abs_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
        · rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hsw_p]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
              (Real.sqrt_pos.mpr (by
                linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (t / 2) < 0)]))
              hs_mono) (abs_nonneg z))
      (((integrable_const |x|).add (integrable_abs_std_gauss.const_mul _)).const_mul _)
      (ae_of_all _ fun z w hw ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hw
        have hw_p : 0 < w := by linarith [(abs_lt.mp hw).1]
        have hsw_p : 0 < 1 - Real.exp (-2 * w) := by
          linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * w < 0)]
        have hc_d : HasDerivAt c (-c w) w :=
          ((hasDerivAt_id w).neg.exp).congr_deriv
            (by change Real.exp (-w) * -1 = -Real.exp (-w); ring)
        have hs_d : HasDerivAt s (Real.exp (-2 * w) / s w) w := by
          have h1 : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-2 * r)) (2 * Real.exp (-2 * w)) w := by
            have := (((hasDerivAt_id w).const_mul (-2)).exp).const_sub 1
            exact this.congr_deriv (by dsimp only [id_eq]; ring)
          exact (h1.sqrt hsw_p.ne').congr_deriv (by
            dsimp only [s]; field_simp [(Real.sqrt_pos.mpr hsw_p).ne'])
        exact (hf_d _).comp w ((hc_d.mul_const x).add (hs_d.mul_const z)))
    have hibp := gaussian_stein_ibp (h := fun z ↦ f' (c t * x + s t * z))
      (h' := fun z ↦ s t * f'' (c t * x + s t * z)) (C := C₁) (C' := s t * C₂)
      (fun z ↦ ((hf'_d _).comp z (((hasDerivAt_id z).const_mul (s t)).const_add (c t * x)))
        |>.congr_deriv (by dsimp only [id_eq]; ring))
      (measurable_const.mul (hf''_m.comp (by fun_prop))) (fun _ ↦ hf'_bd _)
      (fun _ ↦ by
        rw [abs_mul, abs_of_pos hs_p]; exact mul_le_mul_of_nonneg_left (hf''_bd _) hs_p.le)
    have hzi : Integrable (fun z : ℝ ↦ z * f' (c t * x + s t * z)) γ :=
      (integrable_abs_std_gauss.const_mul C₁).mono'
        (measurable_id.mul (hf'm.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf'_bd _) (abs_nonneg z))
    refine hdt.2.congr_deriv ?_
    have hfm_sh : Measurable (fun z : ℝ ↦ f' (c t * x + s t * z)) :=
      hf'm.comp (measurable_const.add (measurable_const.mul measurable_id))
    have hrew := integral_add
      ((bdd_int_abs γ hfm_sh (fun _ ↦ hf'_bd _)).const_mul (-c t * x))
      (hzi.const_mul (Real.exp (-2 * t) / s t))
    rw [show (fun z ↦ f' (c t * x + s t * z) * (-c t * x + Real.exp (-2 * t) / s t * z)) =
        fun z ↦ (-c t * x) * f' (c t * x + s t * z) +
          (Real.exp (-2 * t) / s t) * (z * f' (c t * x + s t * z)) from funext fun _ ↦ by ring,
      hrew, integral_const_mul, integral_const_mul, hibp, integral_const_mul]
    dsimp only [uxx, ux, ouSemigroup, c, s, γ] at hs_p ⊢
    have h2t : -2 * t = -(t * 2) := by ring
    rw [h2t] at hs_p ⊢; field_simp [hs_p.ne']; ring
  have hu_m : ∀ w, Measurable (u w) := fun w ↦
    (StronglyMeasurable.integral_prod_right (f := fun x z : ℝ ↦
      f (Real.exp (-w) * x + Real.sqrt (1 - Real.exp (-2 * w)) * z))
      (hfm.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable).measurable
  have hux_m : ∀ w, Measurable (ux w) := fun w ↦
    measurable_const.mul (StronglyMeasurable.integral_prod_right (f := fun x z : ℝ ↦
      f' (Real.exp (-w) * x + Real.sqrt (1 - Real.exp (-2 * w)) * z))
      (hf'm.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable).measurable
  have huxx_m : ∀ w, Measurable (uxx w) := fun w ↦
    measurable_const.mul (StronglyMeasurable.integral_prod_right (f := fun x z : ℝ ↦
      f'' (Real.exp (-w) * x + Real.sqrt (1 - Real.exp (-2 * w)) * z))
      (hf''_m.comp ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))).stronglyMeasurable).measurable
  let B0 : ℝ := max 1 (M ^ (1 + Real.exp 2))
  let BL : ℝ := max |Real.log m| |Real.log M| * (1 + Real.exp 2)
  let B1 : ℝ := max 1 (M ^ Real.exp 2)
  have hpow_B0 : ∀ {w x : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 → (u w x) ^ q w ≤ B0 := fun {w x} hw ↦ by
    have hqw_gt : 1 < q w := by dsimp only [q]; linarith [Real.exp_pos (2 * w)]
    have hqw_le : q w ≤ 1 + Real.exp 2 := by
      dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [hw.2] : 2 * w ≤ 2)]
    refine (rpow_le_max_endpoints (α := q w) hm (hub w x).1 (hub w x).2).trans (max_le ?_ ?_)
    · by_cases hm1 : 1 ≤ m
      · exact (Real.rpow_le_rpow_of_exponent_le hm1 hqw_le).trans
          ((Real.rpow_le_rpow hm.le ((hub w x).1.trans (hub w x).2) (by positivity)).trans
            (le_max_right _ _))
      · push Not at hm1
        exact (Real.rpow_le_one hm.le hm1.le (by linarith)).trans (le_max_left _ _)
    · by_cases hM1 : 1 ≤ M
      · exact (Real.rpow_le_rpow_of_exponent_le hM1 hqw_le).trans (le_max_right _ _)
      · push Not at hM1
        exact (Real.rpow_le_one hMp.le hM1.le (by linarith)).trans (le_max_left _ _)
  have hpow_B1 : ∀ {w x : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 → (u w x) ^ (q w - 1) ≤ B1 := fun {w x} hw ↦ by
    have hqw_gt : 1 < q w := by dsimp only [q]; linarith [Real.exp_pos (2 * w)]
    have hqw_le : q w - 1 ≤ Real.exp 2 := by
      dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [hw.2] : 2 * w ≤ 2)]
    refine (rpow_le_max_endpoints (α := q w - 1) hm (hub w x).1 (hub w x).2).trans (max_le ?_ ?_)
    · by_cases hm1 : 1 ≤ m
      · exact (Real.rpow_le_rpow_of_exponent_le hm1 hqw_le).trans
          ((Real.rpow_le_rpow hm.le ((hub w x).1.trans (hub w x).2) (Real.exp_pos 2).le).trans
            (le_max_right _ _))
      · push Not at hm1
        exact (Real.rpow_le_one hm.le hm1.le (by linarith)).trans (le_max_left _ _)
    · by_cases hM1 : 1 ≤ M
      · exact (Real.rpow_le_rpow_of_exponent_le hM1 hqw_le).trans (le_max_right _ _)
      · push Not at hM1
        exact (Real.rpow_le_one hMp.le hM1.le (by linarith)).trans (le_max_left _ _)
  -- Integrate by parts on `t ∈ (0, 1)` to eliminate `f''` completely!
  have hG_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G (2 * Real.exp (2 * t) / q t *
          ∫ x, (u t x) ^ q t * Real.log ((u t x) ^ q t) ∂γ -
        q t * (q t - 1) * ∫ x, (u t x) ^ (q t - 2) * (ux t x) ^ 2 ∂γ) t := fun t ht ↦ by
    have hqt_gt : 1 < q t := by dsimp only [q]; linarith [Real.exp_pos (2 * t)]
    have hqt_p : 0 < q t := by linarith
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ)
      (F := fun w x ↦ (u w x) ^ q w)
      (F' := fun w x ↦ 2 * Real.exp (2 * w) / q w * ((u w x) ^ q w * Real.log ((u w x) ^ q w)) +
        q w * (u w x) ^ (q w - 1) * (uxx w x - x * ux w x))
      (bound := fun x ↦ 2 * Real.exp 2 * (B0 * BL) + (1 + Real.exp 2) * B1 * (C₂ + |x| * C₁))
      (Ioo_mem_nhds ht.1 ht.2)
      (Eventually.of_forall fun w ↦ ((hu_m w).pow_const (q w)).aestronglyMeasurable)
      (bdd_rpow_int γ (hu_m t) hm hqt_p.le (hub t))
      (((measurable_const.mul (((hu_m t).pow_const (q t)).mul
          (Real.measurable_log.comp ((hu_m t).pow_const (q t))))).add
        ((measurable_const.mul ((hu_m t).pow_const (q t - 1))).mul
          ((huxx_m t).sub (measurable_id.mul (hux_m t)))))).aestronglyMeasurable
      (ae_of_all _ fun x w hw ↦ by
        have hqw_gt : 1 < q w := by dsimp only [q]; linarith [Real.exp_pos (2 * w)]
        have hqw_p : 0 < q w := by linarith
        have hqw_le : q w ≤ 1 + Real.exp 2 := by
          dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [hw.2] : 2 * w ≤ 2)]
        have hux_p : 0 < u w x := lt_of_lt_of_le hm (hub w x).1
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * w) / q w),
            abs_mul, abs_of_pos (Real.rpow_pos_of_pos hux_p _)]
          have hlog : |Real.log ((u w x) ^ q w)| ≤ BL := by
            rw [Real.log_rpow hux_p, abs_mul, abs_of_pos hqw_p]
            exact (mul_le_mul hqw_le (abs_log_le_max hm (hub w x).1 (hub w x).2)
              (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [BL]; ring)
          exact mul_le_mul ((div_le_self (by positivity) hqw_gt.le).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hw.2])) (by norm_num)))
            (mul_le_mul (hpow_B0 (Set.Ioo_subset_Icc_self hw)) hlog (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
        · rw [abs_mul, abs_mul, abs_of_pos hqw_p, abs_of_pos (Real.rpow_pos_of_pos hux_p _)]
          have hlhs_d : |uxx w x - x * ux w x| ≤ C₂ + |x| * C₁ :=
            (abs_sub _ _).trans (add_le_add (huxxb w hw.1.le x) (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huxb w hw.1.le x) (abs_nonneg x)))
          exact mul_le_mul (mul_le_mul hqw_le (hpow_B1 (Set.Ioo_subset_Icc_self hw))
            (by positivity) (by positivity)) hlhs_d (abs_nonneg _) (by positivity))
      ((integrable_const _).add (((integrable_const _).add
        (integrable_abs_std_gauss.mul_const _)).const_mul _))
      (ae_of_all _ fun x w hw ↦ by
        have hqw_d : HasDerivAt q (2 * Real.exp (2 * w)) w :=
          ((hasDerivAt_const w (1 : ℝ)).add (((hasDerivAt_id w).const_mul 2).exp)).congr_deriv
            (by dsimp only [id_eq]; ring)
        have hqw_p : 0 < q w := by dsimp only [q]; linarith [Real.exp_pos (2 * w)]
        have hux_p : 0 < u w x := lt_of_lt_of_le hm (hub w x).1
        exact ((h_ut w hw.1 x).rpow hqw_d hux_p).congr_deriv (by
          rw [Real.log_rpow hux_p, ← (by rw [← Real.rpow_sub_one hux_p.ne'] :
            u w x ^ q w / u w x = u w x ^ (q w - 1))]
          field_simp [hqw_p.ne', hux_p.ne']; ring))).2
    refine hd.congr_deriv ?_
    have hi_ent : Integrable (fun x ↦ (u t x) ^ q t * Real.log ((u t x) ^ q t)) γ :=
      bdd_int_abs γ (((hu_m t).pow_const (q t)).mul
        (Real.measurable_log.comp ((hu_m t).pow_const (q t)))) fun x ↦ by
          have hux_p : 0 < u t x := lt_of_lt_of_le hm (hub t x).1
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hux_p _)]
          have hlog : |Real.log ((u t x) ^ q t)| ≤ BL := by
            rw [Real.log_rpow hux_p, abs_mul, abs_of_pos hqt_p]
            have hle : q t ≤ 1 + Real.exp 2 := by
              dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [ht.2] : 2 * t ≤ 2)]
            exact (mul_le_mul hle (abs_log_le_max hm (hub t x).1 (hub t x).2)
              (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [BL]; ring)
          exact mul_le_mul (hpow_B0 (Set.Ioo_subset_Icc_self ht))
            hlog (abs_nonneg _) (by positivity)
    have hi_1 : Integrable (fun x ↦ (u t x) ^ (q t - 1) * uxx t x) γ :=
      bdd_int_abs γ (((hu_m t).pow_const (q t - 1)).mul (huxx_m t)) fun x ↦ by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _)]
        exact mul_le_mul (hpow_B1 (Set.Ioo_subset_Icc_self ht)) (huxxb t ht.1.le x)
          (abs_nonneg _) (by positivity)
    have hi_2 : Integrable (fun x ↦ (u t x) ^ (q t - 2) * (ux t x) ^ 2) γ :=
      bdd_int_abs γ (((hu_m t).pow_const (q t - 2)).mul ((hux_m t).pow_const 2)) fun x ↦ by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _),
          abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact mul_le_mul (rpow_le_max_endpoints hm (hub t x).1 (hub t x).2)
          (pow_le_pow_left₀ (abs_nonneg _) (huxb t ht.1.le x) 2) (sq_nonneg _) (by positivity)
    have hi_3 : Integrable (fun x ↦ x * ((u t x) ^ (q t - 1) * ux t x)) γ :=
      (integrable_abs_std_gauss.const_mul (B1 * C₁)).mono'
        (measurable_id.mul (((hu_m t).pow_const (q t - 1)).mul (hux_m t))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |x|,
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hpow_B1 (Set.Ioo_subset_Icc_self ht))
            (huxb t ht.1.le x) (abs_nonneg _) (by positivity)) (abs_nonneg _))
    have hstein := gaussian_stein_ibp
      (h := fun x ↦ (u t x) ^ (q t - 1) * ux t x)
      (h' := fun x ↦ (q t - 1) * (u t x) ^ (q t - 2) * (ux t x) ^ 2 +
        (u t x) ^ (q t - 1) * uxx t x)
      (C := B1 * C₁)
      (C' := (q t - 1) * max (m ^ (q t - 2)) (M ^ (q t - 2)) * C₁ ^ 2 + B1 * C₂)
      (fun x ↦ by
        have hdu : HasDerivAt (u t) (ux t x) x :=
          ou_hasDerivAt_space t hf_d hf'm hf_abs hf'_bd x
        have hdux : HasDerivAt (ux t) (uxx t x) x := by
          have := (ou_hasDerivAt_space t hf'_d hf''_m hf'_bd hf''_bd x).const_mul (Real.exp (-t))
          exact this.congr_deriv (by
            dsimp only [uxx]; rw [← mul_assoc, ← Real.exp_add, show -t + -t = -2 * t by ring])
        exact ((hdu.rpow_const (Or.inl (lt_of_lt_of_le hm (hub t x).1).ne')).mul hdux).congr_deriv
          (by rw [show q t - 1 - 1 = q t - 2 by ring]; ring))
      (((measurable_const.mul ((hu_m t).pow_const (q t - 2))).mul ((hux_m t).pow_const 2)).add
        (((hu_m t).pow_const (q t - 1)).mul (huxx_m t)))
      (fun x ↦ by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _)]
        exact mul_le_mul (hpow_B1 (Set.Ioo_subset_Icc_self ht)) (huxb t ht.1.le x)
          (abs_nonneg _) (by positivity))
      (fun x ↦ (abs_add_le _ _).trans (add_le_add
        (by
          rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hqt_gt),
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _),
            abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
              (rpow_le_max_endpoints hm (hub t x).1 (hub t x).2) (sub_pos.mpr hqt_gt).le)
            (pow_le_pow_left₀ (abs_nonneg _) (huxb t ht.1.le x) 2) (sq_nonneg _) (by positivity))
        (by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub t x).1) _)]
          exact mul_le_mul (hpow_B1 (Set.Ioo_subset_Icc_self ht)) (huxxb t ht.1.le x)
            (abs_nonneg _) (by positivity))))
    have hst_add := integral_add (hi_2.const_mul (q t - 1)) hi_1
    have hst_rew : ∫ x, ((q t - 1) * (u t x) ^ (q t - 2) * (ux t x) ^ 2 +
          (u t x) ^ (q t - 1) * uxx t x) ∂γ =
        (q t - 1) * ∫ x, (u t x) ^ (q t - 2) * (ux t x) ^ 2 ∂γ +
          ∫ x, (u t x) ^ (q t - 1) * uxx t x ∂γ := by
      have : (fun x ↦ (q t - 1) * (u t x) ^ (q t - 2) * (ux t x) ^ 2 +
            (u t x) ^ (q t - 1) * uxx t x) =
          fun x ↦ (q t - 1) * ((u t x) ^ (q t - 2) * (ux t x) ^ 2) +
            (u t x) ^ (q t - 1) * uxx t x := funext fun _ ↦ by ring
      rw [this, hst_add, integral_const_mul]
    rw [hst_rew] at hstein
    have hsub_i := integral_sub hi_1 hi_3
    have htot_i := integral_add (hi_ent.const_mul (2 * Real.exp (2 * t) / q t))
      ((hi_1.sub hi_3).const_mul (q t))
    dsimp only [Pi.add_apply, Pi.sub_apply] at htot_i
    have hrew_tot : (fun a ↦ 2 * Real.exp (2 * t) / q t *
          ((u t a) ^ q t * Real.log ((u t a) ^ q t)) +
        q t * (u t a) ^ (q t - 1) * (uxx t a - a * ux t a)) =
        fun a ↦ 2 * Real.exp (2 * t) / q t * ((u t a) ^ q t * Real.log ((u t a) ^ q t)) +
          q t * ((u t a) ^ (q t - 1) * uxx t a - a * ((u t a) ^ (q t - 1) * ux t a)) :=
      funext fun _ ↦ by ring
    rw [hrew_tot, htot_i, integral_const_mul, integral_const_mul, hsub_i, hstein]
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := fun t ht ↦
    continuousWithinAt_of_dominated (bound := fun _ ↦ B0)
      (Eventually.of_forall fun w ↦ ((hu_m w).pow_const (q w)).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
            (lt_of_lt_of_le hm (hub w x).1).le _)]
          exact hpow_B0 hw)
      (integrable_const _)
      (ae_of_all _ fun x ↦ by
        have huc : ContinuousOn (fun w ↦ u w x) (Set.Icc 0 1) := fun w hw ↦
          continuousWithinAt_of_dominated (bound := fun _ ↦ M)
            (Eventually.of_forall fun _ ↦ (hfm.comp (by fun_prop)).aestronglyMeasurable)
            (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs]; exact hf_abs _)
            (integrable_const M)
            (ae_of_all _ fun _ ↦ by
              have hcf : Continuous f :=
                continuous_iff_continuousAt.mpr fun y ↦ (hf_d y).continuousAt
              exact (hcf.comp ((Real.continuous_exp.comp continuous_neg |>.mul continuous_const).add
                ((Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_exp.comp
                  (continuous_const.mul continuous_id)))).mul
                    continuous_const))).continuousWithinAt)
        have hqc : Continuous q := continuous_const.add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        exact (huc t ht).rpow hqc.continuousAt.continuousWithinAt
          (Or.inl (lt_of_lt_of_le hm (hub t x).1).ne'))
  have hG_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < G t := fun t _ ↦ by
    have hqt_p : 0 < q t := by dsimp only [q]; linarith [Real.exp_pos (2 * t)]
    calc 0 < m ^ q t := Real.rpow_pos_of_pos hm _
      _ = ∫ _x, m ^ q t ∂γ := by simp
      _ ≤ G t := integral_mono (integrable_const _) (bdd_rpow_int γ (hu_m t) hm hqt_p.le (hub t))
          fun x ↦ Real.rpow_le_rpow hm.le (hub t x).1 hqt_p.le
  let F : ℝ → ℝ := fun t ↦ (1 / q t) * Real.log (G t)
  have hF_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 / ((q t) ^ 2 * G t)) *
        (2 * Real.exp (2 * t) * (∫ x, (u t x) ^ q t * Real.log ((u t x) ^ q t) ∂γ -
          G t * Real.log (G t)) -
          (q t) ^ 2 * (q t - 1) * ∫ x, (u t x) ^ (q t - 2) * (ux t x) ^ 2 ∂γ)) t := fun t ht ↦ by
    have hqt_p : 0 < q t := by dsimp only [q]; linarith [Real.exp_pos (2 * t)]
    have hqd : HasDerivAt q (2 * Real.exp (2 * t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).const_mul 2).exp)).congr_deriv
        (by dsimp only [id_eq]; ring)
    have h1 := (hasDerivAt_const t (1 : ℝ)).div hqd hqt_p.ne'
    exact (h1.mul ((hG_d t ht).log (hG_pos t (Set.Ioo_subset_Icc_self ht)).ne')).congr_deriv
      (by
        dsimp only [Pi.div_apply]
        field_simp [hqt_p.ne', (hG_pos t (Set.Ioo_subset_Icc_self ht)).ne']; ring)
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      2 * Real.exp (2 * ξ) * (∫ x, (u ξ x) ^ q ξ * Real.log ((u ξ x) ^ q ξ) ∂γ -
        G ξ * Real.log (G ξ)) -
        (q ξ) ^ 2 * (q ξ - 1) * ∫ x, (u ξ x) ^ (q ξ - 2) * (ux ξ x) ^ 2 ∂γ ≤ 0 := fun n ↦ by
    set δ := 1 / ((n : ℝ) + 1)
    have hδ_p : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hF_c : ContinuousOn F (Set.Icc 0 δ) := by
      have hqc : Continuous q := continuous_const.add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have h1 : ContinuousOn (fun t ↦ 1 / q t) (Set.Icc 0 1) :=
        continuousOn_const.div hqc.continuousOn fun s _ ↦
          (by dsimp only [q]; linarith [Real.exp_pos (2 * s)] : q s ≠ 0)
      have h2 : ContinuousOn (fun t ↦ Real.log (G t)) (Set.Icc 0 1) :=
        fun t ht ↦ (Real.continuousAt_log (hG_pos t ht).ne').comp_continuousWithinAt (hG_cont t ht)
      exact (h1.mul h2).mono (Set.Icc_subset_Icc_right hδ_le1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F _ hδ_p hF_c
      (fun t ht ↦ hF_d t ⟨ht.1, lt_of_lt_of_le ht.2 hδ_le1⟩)
    refine ⟨ξ, hξ, ?_⟩
    have hF_le : F δ ≤ F 0 := by
      have h := hG_le δ ⟨hδ_p.le, hδ_le1⟩
      rw [Real.rpow_def_of_pos (hG_pos δ ⟨hδ_p.le, hδ_le1⟩), Real.rpow_def_of_pos hG0_pos] at h
      have hl := Real.exp_le_exp.mp h
      dsimp only [F]; rw [hq0]; linarith
    have hqξ_p : 0 < q ξ := by dsimp only [q]; linarith [Real.exp_pos (2 * ξ)]
    have hnp : (1 / ((q ξ) ^ 2 * G ξ)) *
        (2 * Real.exp (2 * ξ) * (∫ x, (u ξ x) ^ q ξ * Real.log ((u ξ x) ^ q ξ) ∂γ -
          G ξ * Real.log (G ξ)) -
          (q ξ) ^ 2 * (q ξ - 1) * ∫ x, (u ξ x) ^ (q ξ - 2) * (ux ξ x) ^ 2 ∂γ) ≤ 0 := by
      rw [hslope]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hc_p : 0 < 1 / ((q ξ) ^ 2 * G ξ) :=
      div_pos one_pos (mul_pos (sq_pos_of_pos hqξ_p)
        (hG_pos ξ ⟨hξ.1.le, hξ.2.le.trans hδ_le1⟩))
    exact nonpos_of_mul_nonpos_right hnp hc_p
  choose ξ hξ_mem hξ_le using hseq
  have hξ_t : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le)
  have hξ_icc : ∀ n, ξ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(hξ_mem n).1.le, (hξ_mem n).2.le.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hu_t : ∀ x, Tendsto (fun n : ℕ ↦ u (ξ n) x) atTop (𝓝 (f x)) := fun x ↦
    (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hfm.comp (measurable_const.add
        (measurable_const.mul measurable_id))).aestronglyMeasurable) (integrable_const M)
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_abs _)
      (ae_of_all _ fun z ↦ by
        have hcf : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf_d y).continuousAt
        have hct : Continuous (fun r : ℝ ↦
            f (Real.exp (-r) * x + Real.sqrt (1 - Real.exp (-2 * r)) * z)) :=
          hcf.comp ((Real.continuous_exp.comp continuous_neg |>.mul continuous_const).add
            ((Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)))).mul continuous_const))
        simpa [Function.comp_def] using hct.continuousAt (x := 0) |>.tendsto.comp hξ_t)).trans_eq
      (by simp)
  have hux_t : ∀ x, Tendsto (fun n : ℕ ↦ ux (ξ n) x) atTop (𝓝 (f' x)) := fun x ↦ by
    have ho : Tendsto (fun n : ℕ ↦ ouSemigroup (ξ n) f' x) atTop (𝓝 (f' x)) :=
      (tendsto_integral_of_dominated_convergence (fun _ ↦ C₁)
        (fun n ↦ (hf'm.comp (measurable_const.add
          (measurable_const.mul measurable_id))).aestronglyMeasurable) (integrable_const C₁)
        (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf'_bd _)
        (ae_of_all _ fun z ↦ by
          have hcf : Continuous f' := continuous_iff_continuousAt.mpr fun y ↦ (hf'_d y).continuousAt
          have hct : Continuous (fun r : ℝ ↦
              f' (Real.exp (-r) * x + Real.sqrt (1 - Real.exp (-2 * r)) * z)) :=
            hcf.comp ((Real.continuous_exp.comp continuous_neg |>.mul continuous_const).add
              ((Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)))).mul continuous_const))
          simpa [Function.comp_def] using
            hct.continuousAt (x := 0) |>.tendsto.comp hξ_t)).trans_eq (by simp)
    simpa [ux] using ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hξ_t).mul
      ho
  have hq_t : Tendsto (fun n : ℕ ↦ q (ξ n)) atTop (𝓝 2) := by
    have hc : Continuous q := continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h := hc.continuousAt (x := 0) |>.tendsto.comp hξ_t
    simpa [Function.comp_def, q, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hG_t : Tendsto (fun n : ℕ ↦ G (ξ n)) atTop (𝓝 (∫ x, (f x) ^ 2 ∂γ)) := by
    rw [← hG0_eq]
    exact (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ hξ_t
        (Eventually.of_forall hξ_icc))
  have hEnt_t : Tendsto (fun n : ℕ ↦ ∫ x, (u (ξ n) x) ^ q (ξ n) *
      Real.log ((u (ξ n) x) ^ q (ξ n)) ∂γ) atTop
      (𝓝 (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B0 * BL)
      (fun n ↦ (((hu_m (ξ n)).pow_const (q (ξ n))).mul
        (Real.measurable_log.comp ((hu_m (ξ n)).pow_const (q (ξ n))))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        have hux_p : 0 < u (ξ n) x := lt_of_lt_of_le hm (hub (ξ n) x).1
        have hq_le : q (ξ n) ≤ 1 + Real.exp 2 := by
          dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [(hξ_icc n).2] : 2 * ξ n ≤ 2)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hux_p _)]
        have hlog : |Real.log ((u (ξ n) x) ^ q (ξ n))| ≤ BL := by
          rw [Real.log_rpow hux_p, abs_mul,
            abs_of_pos (by dsimp only [q]; linarith [Real.exp_pos (2 * ξ n)])]
          exact (mul_le_mul hq_le (abs_log_le_max hm (hub (ξ n) x).1 (hub (ξ n) x).2)
            (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [BL]; ring)
        exact mul_le_mul (hpow_B0 (hξ_icc n)) hlog (abs_nonneg _) (by positivity))
      (ae_of_all _ fun x ↦ by
        have hpow_t : Tendsto (fun n ↦ (u (ξ n) x) ^ q (ξ n)) atTop (𝓝 ((f x) ^ 2)) := by
          simpa [Real.rpow_natCast] using
            (hu_t x).rpow hq_t (Or.inl (lt_of_lt_of_le hm (hf_bd x).1).ne')
        exact hpow_t.mul ((Real.continuousAt_log
          (sq_pos_of_pos (lt_of_lt_of_le hm (hf_bd x).1)).ne').tendsto.comp hpow_t))
  have hDir_t : Tendsto (fun n : ℕ ↦ ∫ x, (u (ξ n) x) ^ (q (ξ n) - 2) * (ux (ξ n) x) ^ 2 ∂γ)
      atTop (𝓝 (∫ x, (f' x) ^ 2 ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ max 1 (M ^ Real.exp 2) * C₁ ^ 2)
      (fun n ↦ (((hu_m (ξ n)).pow_const (q (ξ n) - 2)).mul
        ((hux_m (ξ n)).pow_const 2)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        have hq_nn : 0 ≤ q (ξ n) - 2 := by
          dsimp only [q]; linarith [Real.one_le_exp (by linarith [(hξ_icc n).1] : 0 ≤ 2 * ξ n)]
        have hq_le : q (ξ n) - 2 ≤ Real.exp 2 := by
          dsimp only [q]; linarith [Real.exp_le_exp.mpr (by linarith [(hξ_icc n).2] : 2 * ξ n ≤ 2)]
        have hup : (u (ξ n) x) ^ (q (ξ n) - 2) ≤ max 1 (M ^ Real.exp 2) :=
          (rpow_le_max_endpoints (α := q (ξ n) - 2) hm (hub (ξ n) x).1 (hub (ξ n) x).2).trans
            (max_le (by
              by_cases hm1 : 1 ≤ m
              · exact (Real.rpow_le_rpow_of_exponent_le hm1 hq_le).trans
                  ((Real.rpow_le_rpow hm.le ((hub (ξ n) x).1.trans (hub (ξ n) x).2)
                    (Real.exp_pos 2).le).trans (le_max_right _ _))
              · push Not at hm1
                exact (Real.rpow_le_one hm.le hm1.le hq_nn).trans (le_max_left _ _))
            (by
              by_cases hM1 : 1 ≤ M
              · exact (Real.rpow_le_rpow_of_exponent_le hM1 hq_le).trans (le_max_right _ _)
              · push Not at hM1
                exact (Real.rpow_le_one hMp.le hM1.le hq_nn).trans (le_max_left _ _)))
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm (hub (ξ n) x).1) _),
          abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact mul_le_mul hup (pow_le_pow_left₀ (abs_nonneg _) (huxb (ξ n) (hξ_icc n).1 x) 2)
          (sq_nonneg _) (by positivity))
      (ae_of_all _ fun x ↦ by
        have hpow_t : Tendsto (fun n ↦ (u (ξ n) x) ^ (q (ξ n) - 2)) atTop (𝓝 1) := by
          simpa using (hu_t x).rpow (hq_t.sub (tendsto_const_nhds (x := (2 : ℝ))))
            (Or.inl (lt_of_lt_of_le hm (hf_bd x).1).ne')
        simpa [one_mul] using hpow_t.mul ((hux_t x).pow 2))
  have h2e_t : Tendsto (fun n : ℕ ↦ 2 * Real.exp (2 * ξ n)) atTop (𝓝 2) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * Real.exp (2 * r)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    simpa [Function.comp_def] using hc.continuousAt (x := 0) |>.tendsto.comp hξ_t
  have hlogG_t : Tendsto (fun n : ℕ ↦ Real.log (G (ξ n))) atTop
      (𝓝 (Real.log (∫ x, (f x) ^ 2 ∂γ))) :=
    (Real.continuousAt_log (by rw [← hG0_eq]; exact hG0_pos.ne')).tendsto.comp hG_t
  have hlim_tot : Tendsto (fun n : ℕ ↦
      2 * Real.exp (2 * ξ n) * (∫ x, (u (ξ n) x) ^ q (ξ n) *
          Real.log ((u (ξ n) x) ^ q (ξ n)) ∂γ - G (ξ n) * Real.log (G (ξ n))) -
        (q (ξ n)) ^ 2 * (q (ξ n) - 1) * ∫ x, (u (ξ n) x) ^ (q (ξ n) - 2) * (ux (ξ n) x) ^ 2 ∂γ)
      atTop (𝓝 (2 * (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂γ -
        (∫ x, (f x) ^ 2 ∂γ) * Real.log (∫ x, (f x) ^ 2 ∂γ)) -
        4 * ∫ x, (f' x) ^ 2 ∂γ)) := by
    have hL := h2e_t.mul (hEnt_t.sub (hG_t.mul hlogG_t))
    have hR := ((hq_t.pow 2).mul (hq_t.sub (tendsto_const_nhds (x := (1 : ℝ))))).mul hDir_t
    have hsub := hL.sub hR
    simpa only [show (2 : ℝ) ^ 2 * (2 - 1) = 4 by norm_num] using hsub
  have hnp : 2 * (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂γ -
      (∫ x, (f x) ^ 2 ∂γ) * Real.log (∫ x, (f x) ^ 2 ∂γ)) - 4 * ∫ x, (f' x) ^ 2 ∂γ ≤ 0 :=
    le_of_tendsto hlim_tot (Eventually.of_forall hξ_le)
  linarith

end OptimizationDynamics.Probability.GrossHypercontractivity
