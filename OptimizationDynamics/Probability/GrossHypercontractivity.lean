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
`(M T)^{1/q(T)} ≤ (M 0)^{1/p}`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gross equivalence theorem: LSI implies hypercontractivity)" (relation := adapted)]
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

/-- **Gross (1975) converse: hypercontractivity implies LSI** (differentiating at `t = 0⁺`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gross equivalence theorem: hypercontractivity implies LSI)" (relation := adapted)]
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
`(a^{q/2} - b^{q/2})² ≤ (q² / (4 (q - 1))) * (a - b) * (a^{q-1} - b^{q-1})`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Gross Lemma 2.2 two-point power inequality)" (relation := adapted)]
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
`0 ≤ ρ ≤ √((p - 1) / (q - 1))`, arbitrary `f`). -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Bonami–Beckner hypercontractivity on the discrete hypercube)" (relation := adapted)]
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

/-- **Bonami–Beckner `L⁴–L²` inequality for degree-`≤ k` Walsh polynomials**. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Bonami–Beckner L⁴–L² inequality for degree-k Boolean functions)"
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
bounded `f', f''`, `1 < p ≤ q`, and `e^{-2 t} ≤ (p - 1) / (q - 1)`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Nelson 1D Ornstein–Uhlenbeck hypercontractivity)" (relation := adapted)]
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
`e^{-2 t} ≤ (p - 1) / (q - 1)`), tensorized via `minkowski_lintegral_le`. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Nelson d-dimensional Ornstein–Uhlenbeck hypercontractivity)"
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

end OptimizationDynamics.Probability.GrossHypercontractivity
