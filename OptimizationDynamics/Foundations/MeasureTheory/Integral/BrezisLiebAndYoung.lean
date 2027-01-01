/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Brezis–Lieb Lemma, Minkowski's Integral Inequality & Young's Convolution on Groups

Three cornerstone real-analysis and harmonic-analysis inequalities at maximal Mathlib generality:

1. **Brezis–Lieb Lemma (1983) & Generalized Radon–Riesz / Scheffé**
   (arbitrary `[MeasurableSpace α]`, arbitrary `μ : Measure α`, arbitrary `[NormedAddCommGroup E]`,
   **all `0 < p < ∞`**, including non-Banach `0 < p < 1`):
   - `brezis_lieb_elem_ineq`: for all `p > 0` and `ε > 0`, there exists `C ≥ 0` such that
     `|‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p` for all `a, b : E`.
   - `brezis_lieb_diff_tendsto_zero`: for any a.e.-convergent `L^p`-bounded sequence `f n → g`,
     `∫⁻ x, ENNReal.ofReal |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ → 0`.
   - `brezis_lieb`: `∫ x, ‖f n x‖ ^ p ∂μ - ∫ x, ‖f n x - g x‖ ^ p ∂μ → ∫ x, ‖g x‖ ^ p ∂μ`
     (and `ENNReal` counterpart `brezis_lieb_lintegral`).
   - `radon_riesz_lp_of_ae_tendsto`: `f n → g` a.e. and `∫⁻ ‖f n‖ₑ ^ p → ∫⁻ ‖g‖ₑ ^ p < ⊤`
     implies `∫⁻ ‖f n - g‖ₑ ^ p → 0` for all `0 < p < ∞`!

2. **Minkowski's Integral Inequality**
   (arbitrary `[SFinite μ]`, `[SFinite ν]`, **all `1 ≤ p < ∞`**, arbitrary
   `AEMeasurable (Function.uncurry F) (μ.prod ν)`):
   - `minkowski_lintegral_le`:
     `(∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν`.

3. **Young's Convolution Inequality on Arbitrary Unimodular Measurable Groups `G`**
   (arbitrary `[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]` — NO
   commutativity, NO finite-dimensionality! — arbitrary `[SFinite μ] [IsMulLeftInvariant μ]
   [IsInvInvariant μ]`, **all `p, q, r : ℝ≥0∞`** with `1 ≤ p, 1 ≤ q, 1 ≤ r, p⁻¹ + q⁻¹ = 1 + r⁻¹`,
   with `@[to_additive]` additive-group counterparts!):
   - `young_convolution_lintegral_le`:
     `eLpNorm (fun x ↦ ∫⁻ y, f (x * y⁻¹) * g y ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ`.
   - `young_convolution_norm_le`: Bochner-norm corollary for `f : G → E` (any
     `[NormedAddCommGroup E] [NormedSpace ℝ E]`) and `g : G → ℝ`!

## References
* Existing key in `docs/references.bib`: `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Foundations.MeasureTheory.BrezisLiebAndYoung

/-! ### Part 1: Brezis–Lieb Lemma (1983) & Generalized Radon–Riesz / Scheffé -/

/-- Sharp elementary `p`-power perturbation inequality for ALL `0 < p < ∞` and any normed
additive commutative group `E`:
`∀ ε > 0, ∃ C ≥ 0, ∀ a b : E, |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Brezis–Lieb elementary inequality)"]
theorem brezis_lieb_elem_ineq {E : Type*} [NormedAddCommGroup E]
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p := by
  by_cases hp1 : p ≤ 1
  · refine ⟨1, zero_le_one, fun a b ↦ ?_⟩
    have hsub : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p := fun x y hx hy ↦
      Real.rpow_add_le_add_rpow hx hy hp.le hp1
    have h1 : ‖a + b‖ ^ p ≤ ‖a‖ ^ p + ‖b‖ ^ p :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hp.le).trans
        (hsub _ _ (norm_nonneg a) (norm_nonneg b))
    have h2 : ‖a‖ ^ p ≤ ‖a + b‖ ^ p + ‖b‖ ^ p := by
      have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
        simpa [add_sub_cancel_right, norm_neg] using norm_add_le (a + b) (-b)
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
        (hsub _ _ (norm_nonneg _) (norm_nonneg _))
    have habs : |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ‖b‖ ^ p := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ ε * ‖a‖ ^ p := mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg a) p)
    linarith
  · push Not at hp1
    set η : ℝ := min (ε / 2) 1
    have hη_pos : 0 < η := lt_min (half_pos hε) one_pos
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hη_leε2 : η ≤ ε / 2 := min_le_left _ _
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ (1 - p)) 1 :=
      Real.continuousAt_rpow_const 1 (1 - p) (Or.inl one_ne_zero)
    have hlim : Tendsto (fun s : ℝ ↦ s ^ (1 - p)) (𝓝 1) (𝓝 1) := by
      simpa [Real.one_rpow] using hcont.tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim η hη_pos
    set t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    set K : ℝ := (1 - t) ^ (1 - p)
    set C : ℝ := (1 + η) * t ^ (1 - p)
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t_pos (by linarith) (by linarith)
    have hK_le : K ≤ 1 + η := by
      have hdist : dist (1 - t) 1 < δ := by
        rw [Real.dist_eq, show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have h := hδ hdist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have ht_rpow_nn : 0 ≤ t ^ (1 - p) := Real.rpow_nonneg ht_pos.le _
    have hconv : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        (x + y) ^ p ≤ K * x ^ p + t ^ (1 - p) * y ^ p := by
      intro x y hx hy
      have hc := convexOn_rpow hp1.le
      have hmem1 : x / (1 - t) ∈ Ici (0 : ℝ) := div_nonneg hx h1t_pos.le
      have hmem2 : y / t ∈ Ici (0 : ℝ) := div_nonneg hy ht_pos.le
      have hineq := hc.2 hmem1 hmem2 h1t_pos.le ht_pos.le (by ring : (1 - t) + t = 1)
      have hcomb : (1 - t) * (x / (1 - t)) + t * (y / t) = x + y := by
        rw [mul_div_cancel₀ _ h1t_pos.ne', mul_div_cancel₀ _ ht_pos.ne']
      simp only [smul_eq_mul, hcomb] at hineq
      have ht1 : (1 - t) * (x / (1 - t)) ^ p = K * x ^ p := by
        rw [Real.div_rpow hx h1t_pos.le, div_eq_mul_inv, ← Real.rpow_neg h1t_pos.le,
            show (1 - t) * (x ^ p * (1 - t) ^ (-p)) = ((1 - t) ^ (1 : ℝ) * (1 - t) ^ (-p)) * x ^ p
              by rw [Real.rpow_one]; ring,
            ← Real.rpow_add h1t_pos, show (1 : ℝ) + (-p) = 1 - p by ring]
      have ht2 : t * (y / t) ^ p = t ^ (1 - p) * y ^ p := by
        rw [Real.div_rpow hy ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
            show t * (y ^ p * t ^ (-p)) = (t ^ (1 : ℝ) * t ^ (-p)) * y ^ p
              by rw [Real.rpow_one]; ring,
            ← Real.rpow_add ht_pos, show (1 : ℝ) + (-p) = 1 - p by ring]
      linarith
    refine ⟨C, mul_nonneg (by linarith) ht_rpow_nn, fun a b ↦ ?_⟩
    have hup : ‖a + b‖ ^ p ≤ K * ‖a‖ ^ p + t ^ (1 - p) * ‖b‖ ^ p :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hp.le).trans
        (hconv _ _ (norm_nonneg a) (norm_nonneg b))
    have hlo : ‖a‖ ^ p ≤ K * ‖a + b‖ ^ p + t ^ (1 - p) * ‖b‖ ^ p := by
      have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
        simpa [add_sub_cancel_right, norm_neg] using norm_add_le (a + b) (-b)
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
        (hconv _ _ (norm_nonneg _) (norm_nonneg _))
    have ha_nn : 0 ≤ ‖a‖ ^ p := Real.rpow_nonneg (norm_nonneg a) p
    have hb_nn : 0 ≤ ‖b‖ ^ p := Real.rpow_nonneg (norm_nonneg b) p
    refine abs_le.mpr ⟨?_, ?_⟩
    · -- Lower bound: `‖a‖ ^ p - ‖a + b‖ ^ p ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p`
      have hsub : ‖a‖ ^ p - ‖a + b‖ ^ p ≤ (K - 1) * ‖a + b‖ ^ p + t ^ (1 - p) * ‖b‖ ^ p := by
        linarith
      have hstep : (K - 1) * ‖a + b‖ ^ p ≤
          (K - 1) * (K * ‖a‖ ^ p + t ^ (1 - p) * ‖b‖ ^ p) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
      have hcoeffA : (K - 1) * K ≤ ε := by nlinarith
      have hcoeffB : (K - 1) * t ^ (1 - p) + t ^ (1 - p) ≤ C := by
        dsimp [C]; nlinarith
      have hA := mul_le_mul_of_nonneg_right hcoeffA ha_nn
      have hB := mul_le_mul_of_nonneg_right hcoeffB hb_nn
      linarith
    · -- Upper bound: `‖a + b‖ ^ p - ‖a‖ ^ p ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p`
      have hcoeffA : K - 1 ≤ ε := by linarith
      have hcoeffB : t ^ (1 - p) ≤ C := by dsimp [C]; nlinarith
      have hA := mul_le_mul_of_nonneg_right hcoeffA ha_nn
      have hB := mul_le_mul_of_nonneg_right hcoeffB hb_nn
      linarith

private lemma rpow_add_le_const_mul {p : ℝ} (hp : 0 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h2 : (x + y) ^ p ≤ (2 * max x y) ^ p :=
    Real.rpow_le_rpow (add_nonneg hx hy) h1 hp.le
  rw [Real.mul_rpow (by norm_num) (le_trans hx (le_max_left x y))] at h2
  have hmax : max x y ^ p ≤ x ^ p + y ^ p := by
    rcases max_choice x y with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hy p)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg hx p)
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p))

private lemma enorm_rpow_eq_ofReal {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (x : E) :
    ‖x‖ₑ ^ p = ENNReal.ofReal (‖x‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp.le]

/-- **Brezis–Lieb Lemma (1983), strong residual form**:
for any measure space `(α, μ)`, any normed additive commutative group `E`, any `0 < p < ∞`,
and any sequence `f : ℕ → α → E` converging a.e. to `g` with `⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ < ⊤`:
`∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ → 0`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Brezis–Lieb lemma, residual form)"]
theorem brezis_lieb_diff_tendsto_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (hbound : ⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ < ⊤)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto
      (fun n ↦ ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ)
      atTop (𝓝 0) := by
  set M_enn : ℝ≥0∞ := ⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ
  have hM_lt : M_enn < ⊤ := hbound
  have hfn_le : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ ≤ M_enn := fun n ↦
    le_iSup (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) n
  have hfn_lt : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ < ⊤ := fun n ↦ lt_of_le_of_lt (hfn_le n) hM_lt
  have hg_lint : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ M_enn := by
    have hliminf : ∀ᵐ x ∂μ,
        ‖g x‖ₑ ^ p = Filter.liminf (fun n ↦ ‖f n x‖ₑ ^ p) atTop := by
      filter_upwards [hae] with x hx
      have ht : Tendsto (fun n ↦ ‖f n x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
          (continuous_enorm.continuousAt.tendsto.comp hx)
      exact ht.liminf_eq.symm
    calc ∫⁻ x, ‖g x‖ₑ ^ p ∂μ
        = ∫⁻ x, Filter.liminf (fun n ↦ ‖f n x‖ₑ ^ p) atTop ∂μ := lintegral_congr_ae hliminf
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hf n).enorm.pow_const p
      _ ≤ M_enn := liminf_le_of_frequently_le' (Frequently.of_forall hfn_le)
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) μ := by
    refine ⟨(hg.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [← enorm_rpow_eq_ofReal hp]
    exact lt_of_le_of_lt hg_lint hM_lt
  have hfn_int : ∀ n, Integrable (fun x ↦ ‖f n x‖ ^ p) μ := fun n ↦ by
    refine ⟨((hf n).norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [← enorm_rpow_eq_ofReal hp]
    exact hfn_lt n
  have hdiff_int : ∀ n, Integrable (fun x ↦ ‖f n x - g x‖ ^ p) μ := fun n ↦ by
    refine (((hfn_int n).add hg_int).const_mul (2 ^ p)).mono'
      (((hf n).sub hg).norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp.le).trans
      (rpow_add_le_const_mul hp (norm_nonneg _) (norm_nonneg _))
  set B : ℝ := 2 ^ p * (M_enn.toReal + ∫ x, ‖g x‖ ^ p ∂μ)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) p)
      (add_nonneg ENNReal.toReal_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
  have hdiff_bound : ∀ n, ∫ x, ‖f n x - g x‖ ^ p ∂μ ≤ B := fun n ↦ by
    have hpt : ∀ x, ‖f n x - g x‖ ^ p ≤ 2 ^ p * (‖f n x‖ ^ p + ‖g x‖ ^ p) := fun x ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp.le).trans
        (rpow_add_le_const_mul hp (norm_nonneg _) (norm_nonneg _))
    have h1 : ∫ x, ‖f n x - g x‖ ^ p ∂μ ≤ ∫ x, 2 ^ p * (‖f n x‖ ^ p + ‖g x‖ ^ p) ∂μ :=
      integral_mono (hdiff_int n) (((hfn_int n).add hg_int).const_mul (2 ^ p)) hpt
    rw [integral_const_mul, integral_add (hfn_int n) hg_int] at h1
    have hfn_le_M : ∫ x, ‖f n x‖ ^ p ∂μ ≤ M_enn.toReal := by
      have h_eq : ∫ x, ‖f n x‖ ^ p ∂μ = (∫⁻ x, ‖f n x‖ₑ ^ p ∂μ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          ((hf n).norm.aemeasurable.pow_const p).aestronglyMeasurable]
        simp_rw [← enorm_rpow_eq_ofReal hp]
      rw [h_eq]
      exact ENNReal.toReal_mono hM_lt.ne (hfn_le n)
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left hfn_le_M _)
      (Real.rpow_nonneg (by norm_num) p))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := δ / (2 * (B + 1))
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨C, hC_nn, helem⟩ := brezis_lieb_elem_ineq (E := E) hp hε_pos
  let W : ℕ → α → ℝ := fun n x ↦
    max 0 (|‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| - ε * ‖f n x - g x‖ ^ p)
  have hW_meas : ∀ n, AEStronglyMeasurable (W n) μ := fun n ↦
    (aemeasurable_const.sup
      ((((((hf n).norm.aemeasurable.pow_const p).sub
        (((hf n).sub hg).norm.aemeasurable.pow_const p)).sub
        (hg.norm.aemeasurable.pow_const p)).norm.sub
        ((((hf n).sub hg).norm.aemeasurable.pow_const p).const_mul ε)))).aestronglyMeasurable
  have hW_bound : ∀ n, ∀ᵐ x ∂μ, ‖W n x‖ ≤ (C + 1) * ‖g x‖ ^ p := fun n ↦ by
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    refine max_le (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) p)) ?_
    have h := helem (f n x - g x) (g x)
    rw [sub_add_cancel] at h
    have htri : |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ≤
        |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p| + ‖g x‖ ^ p := by
      have := abs_sub (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p) (‖g x‖ ^ p)
      rwa [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) p)] at this
    linarith
  have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have h1 : Tendsto (fun n ↦ ‖f n x‖ ^ p) atTop (𝓝 (‖g x‖ ^ p)) :=
      (Real.continuousAt_rpow_const _ p (Or.inr hp.le)).tendsto.comp hx.norm
    have h2 : Tendsto (fun n ↦ ‖f n x - g x‖ ^ p) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ ‖f n x - g x‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hx.sub_const (g x)).norm
      have hc := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hsub
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hc
    have h3 : Tendsto (fun n ↦ |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| -
        ε * ‖f n x - g x‖ ^ p) atTop (𝓝 0) := by
      simpa [sub_self] using (((h1.sub h2).sub_const (‖g x‖ ^ p)).abs).sub (h2.const_mul ε)
    simpa [W] using (tendsto_const_nhds (x := (0 : ℝ))).max h3
  have hW_lim : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (fun x ↦ (C + 1) * ‖g x‖ ^ p) hW_meas (hg_int.const_mul (C + 1)) hW_bound hW_ae
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hW_lim) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hres_int : Integrable (fun x ↦ |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p|) μ :=
    ((((hfn_int n).sub (hdiff_int n)).sub hg_int).abs)
  have hW_int : Integrable (W n) μ :=
    (hg_int.const_mul (C + 1)).mono' (hW_meas n) (hW_bound n)
  have hle_pt : ∀ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ≤
      W n x + ε * ‖f n x - g x‖ ^ p := fun x ↦ by
    have := le_max_right (0 : ℝ)
      (|‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| - ε * ‖f n x - g x‖ ^ p)
    linarith
  have hint_le : ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ ≤
      ∫ x, W n x ∂μ + ε * B := by
    have h1 : ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ ≤
        ∫ x, (W n x + ε * ‖f n x - g x‖ ^ p) ∂μ :=
      integral_mono hres_int (hW_int.add ((hdiff_int n).const_mul ε)) hle_pt
    rw [integral_add hW_int ((hdiff_int n).const_mul ε), integral_const_mul] at h1
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hdiff_bound n) hε_pos.le) _)
  have hWn_lt : ∫ x, W n x ∂μ < δ / 2 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_left _ _)] at h
    exact h
  have hεB_lt : ε * B < δ / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- **Brezis–Lieb Lemma (1983)**: for any measure space `(α, μ)`, any normed additive
commutative group `E`, any `0 < p < ∞`, and any `L^p`-bounded sequence `f n → g` a.e.:
`∫ x, ‖f n x‖ ^ p ∂μ - ∫ x, ‖f n x - g x‖ ^ p ∂μ → ∫ x, ‖g x‖ ^ p ∂μ`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Brezis–Lieb lemma)"]
theorem brezis_lieb {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (hbound : ⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ < ⊤)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto
      (fun n ↦ ∫ x, ‖f n x‖ ^ p ∂μ - ∫ x, ‖f n x - g x‖ ^ p ∂μ)
      atTop (𝓝 (∫ x, ‖g x‖ ^ p ∂μ)) := by
  have hres := brezis_lieb_diff_tendsto_zero hp hf hg hbound hae
  have hM_lt := hbound
  have hg_lint : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ ⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ := by
    have hliminf : ∀ᵐ x ∂μ,
        ‖g x‖ₑ ^ p = Filter.liminf (fun n ↦ ‖f n x‖ₑ ^ p) atTop := by
      filter_upwards [hae] with x hx
      have ht : Tendsto (fun n ↦ ‖f n x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
          (continuous_enorm.continuousAt.tendsto.comp hx)
      exact ht.liminf_eq.symm
    calc ∫⁻ x, ‖g x‖ₑ ^ p ∂μ
        = ∫⁻ x, Filter.liminf (fun n ↦ ‖f n x‖ₑ ^ p) atTop ∂μ := lintegral_congr_ae hliminf
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hf n).enorm.pow_const p
      _ ≤ ⨆ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ :=
          liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
            le_iSup (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) n)
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) μ := by
    refine ⟨(hg.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [← enorm_rpow_eq_ofReal hp]
    exact lt_of_le_of_lt hg_lint hM_lt
  have hfn_int : ∀ n, Integrable (fun x ↦ ‖f n x‖ ^ p) μ := fun n ↦ by
    refine ⟨((hf n).norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [← enorm_rpow_eq_ofReal hp]
    exact lt_of_le_of_lt (le_iSup (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) n) hM_lt
  have hdiff_int : ∀ n, Integrable (fun x ↦ ‖f n x - g x‖ ^ p) μ := fun n ↦ by
    refine (((hfn_int n).add hg_int).const_mul (2 ^ p)).mono'
      (((hf n).sub hg).norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp.le).trans
      (rpow_add_le_const_mul hp (norm_nonneg _) (norm_nonneg _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hres) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : (∫ x, ‖f n x‖ ^ p ∂μ - ∫ x, ‖f n x - g x‖ ^ p ∂μ) - ∫ x, ‖g x‖ ^ p ∂μ =
      ∫ x, (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p) ∂μ := by
    have h1 : ∫ x, ‖f n x‖ ^ p ∂μ - ∫ x, ‖f n x - g x‖ ^ p ∂μ =
        ∫ x, (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p) ∂μ := (integral_sub (hfn_int n) (hdiff_int n)).symm
    have h2 : ∫ x, (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p) ∂μ - ∫ x, ‖g x‖ ^ p ∂μ =
        ∫ x, (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p) ∂μ :=
      (integral_sub ((hfn_int n).sub (hdiff_int n)) hg_int).symm
    rw [h1, h2]
  rw [Real.dist_eq, hsub]
  calc |∫ x, (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p) ∂μ|
      ≤ ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ :=
        abs_integral_le_integral_abs
    _ < ε := by
        have h := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h

/-- **Generalized Radon–Riesz / Scheffé Theorem in `L^p` for ALL `0 < p < ∞`** (including
non-Banach `0 < p < 1` and arbitrary normed additive commutative groups `E`):
if `f n → g` a.e. and `∫⁻ x, ‖f n x‖ₑ ^ p ∂μ → ∫⁻ x, ‖g x‖ₑ ^ p ∂μ < ⊤`, then
`∫⁻ x, ‖f n x - g x‖ₑ ^ p ∂μ → 0`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Generalized Radon–Riesz / Scheffe theorem)"]
theorem radon_riesz_lp_of_ae_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (hg_fin : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ < ⊤)
    (hnorm : Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ^ p ∂μ)))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f n x - g x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ < ∫⁻ x, ‖g x‖ₑ ^ p ∂μ + 1 :=
    hnorm.eventually (gt_mem_nhds (ENNReal.lt_add_right hg_fin.ne one_ne_zero))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hbound_shift : ⨆ k, ∫⁻ x, ‖f (k + N) x‖ₑ ^ p ∂μ < ⊤ :=
    lt_of_le_of_lt (iSup_le fun k ↦ (hN (k + N) (Nat.le_add_left N k)).le)
      (ENNReal.add_lt_top.mpr ⟨hg_fin, ENNReal.one_lt_top⟩)
  have hbl := brezis_lieb hp (fun k ↦ hf (k + N)) hg hbound_shift
    (by filter_upwards [hae] with x hx; exact hx.comp (tendsto_add_atTop_nat N))
  have hreal_norm : Tendsto (fun k ↦ ∫ x, ‖f (k + N) x‖ ^ p ∂μ) atTop
      (𝓝 (∫ x, ‖g x‖ ^ p ∂μ)) := by
    have ht : Tendsto (fun k ↦ (∫⁻ x, ‖f (k + N) x‖ₑ ^ p ∂μ).toReal) atTop
        (𝓝 (∫⁻ x, ‖g x‖ₑ ^ p ∂μ).toReal) :=
      (ENNReal.continuousAt_toReal hg_fin.ne).tendsto.comp
        (hnorm.comp (tendsto_add_atTop_nat N))
    have hge : ∫ x, ‖g x‖ ^ p ∂μ = (∫⁻ x, ‖g x‖ₑ ^ p ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (hg.norm.aemeasurable.pow_const p).aestronglyMeasurable]
      simp_rw [← enorm_rpow_eq_ofReal hp]
    rw [hge]
    refine ht.congr fun k ↦ ?_
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      ((hf (k + N)).norm.aemeasurable.pow_const p).aestronglyMeasurable]
    simp_rw [← enorm_rpow_eq_ofReal hp]
  have hreal_diff : Tendsto (fun k ↦ ∫ x, ‖f (k + N) x - g x‖ ^ p ∂μ) atTop (𝓝 0) := by
    simpa [sub_self] using hreal_norm.sub hbl
  have heq_shift : ∀ k, ∫⁻ x, ‖f (k + N) x - g x‖ₑ ^ p ∂μ =
      ENNReal.ofReal (∫ x, ‖f (k + N) x - g x‖ ^ p ∂μ) := fun k ↦ by
    have hfin : ∫⁻ x, ‖f (k + N) x - g x‖ₑ ^ p ∂μ < ⊤ := by
      have hfn_fin : ∫⁻ x, ‖f (k + N) x‖ₑ ^ p ∂μ < ⊤ :=
        lt_of_le_of_lt (le_iSup (fun j ↦ ∫⁻ x, ‖f (j + N) x‖ₑ ^ p ∂μ) k) hbound_shift
      have hpt : ∀ x, ‖f (k + N) x - g x‖ₑ ^ p ≤
          ENNReal.ofReal (2 ^ p) * (‖f (k + N) x‖ₑ ^ p + ‖g x‖ₑ ^ p) := fun x ↦ by
        simp_rw [enorm_rpow_eq_ofReal hp]
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
              (Real.rpow_nonneg (norm_nonneg _) p),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p)]
        exact ENNReal.ofReal_le_ofReal
          ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp.le).trans
            (rpow_add_le_const_mul hp (norm_nonneg _) (norm_nonneg _)))
      have hmul : ∫⁻ x, ENNReal.ofReal (2 ^ p) * (‖f (k + N) x‖ₑ ^ p + ‖g x‖ₑ ^ p) ∂μ =
          ENNReal.ofReal (2 ^ p) * (∫⁻ x, ‖f (k + N) x‖ₑ ^ p ∂μ + ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' ((hf (k + N)).enorm.pow_const p)]
      refine lt_of_le_of_lt (lintegral_mono hpt) (hmul.symm ▸ ?_)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hfn_fin, hg_fin⟩)
    have hsm : AEStronglyMeasurable (fun x ↦ ‖f (k + N) x - g x‖ ^ p) μ :=
      (((hf (k + N)).sub hg).norm.aemeasurable.pow_const p).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hsm]
    simp_rw [← enorm_rpow_eq_ofReal hp]
    exact (ENNReal.ofReal_toReal hfin.ne).symm
  have ht_shift : Tendsto (fun k ↦ ∫⁻ x, ‖f (k + N) x - g x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
    simp_rw [heq_shift]
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal_diff
  exact (tendsto_add_atTop_iff_nat N).mp ht_shift

/-! ### Part 2: Minkowski's Integral Inequality (`SFinite μ, SFinite ν, 1 ≤ p < ∞`) -/

private lemma minkowski_lintegral_le_of_isFinite_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [SFinite ν] {p : ℝ} (hp : 1 < p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp [q]; field_simp [(sub_pos.mpr hp).ne', hp0.ne']; ring⟩
  have hq0 : 0 < q := hpq.symm.pos
  have hpm1 : (p - 1) * q = p := by dsimp [q]; field_simp [(sub_pos.mpr hp).ne']
  set I : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, F x y ∂ν
  have hI_meas : Measurable I := hF.lintegral_prod_right'
  have htrunc : ∀ N : ℕ,
      (∫⁻ x, min (I x) (N : ℝ≥0∞) ^ p ∂μ) ^ (1 / p) ≤
        ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := fun N ↦ by
    set J : α → ℝ≥0∞ := fun x ↦ min (I x) (N : ℝ≥0∞)
    have hJ_meas : Measurable J := hI_meas.min measurable_const
    set L : ℝ≥0∞ := ∫⁻ x, J x ^ p ∂μ
    have hL_fin : L ≠ ⊤ := by
      have hle : L ≤ ∫⁻ _x, (N : ℝ≥0∞) ^ p ∂μ :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      rw [lintegral_const] at hle
      exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
        (measure_lt_top μ univ))).ne
    by_cases hL0 : L = 0
    · rw [hL0, ENNReal.zero_rpow_of_pos (div_pos one_pos hp0)]; exact bot_le
    · have hstep : L ≤ (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) * L ^ (1 / q) := by
        calc L
            = ∫⁻ x, J x * J x ^ (p - 1) ∂μ := lintegral_congr fun x ↦ by
              calc J x ^ p = J x ^ ((1 : ℝ) + (p - 1)) := by rw [add_sub_cancel]
                _ = J x ^ (1 : ℝ) * J x ^ (p - 1) :=
                    ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)
                _ = J x * J x ^ (p - 1) := by rw [ENNReal.rpow_one]
          _ ≤ ∫⁻ x, I x * J x ^ (p - 1) ∂μ :=
              lintegral_mono fun x ↦ mul_le_mul_left (min_le_left _ _) _
          _ = ∫⁻ x, ∫⁻ y, F x y * J x ^ (p - 1) ∂ν ∂μ := lintegral_congr fun x ↦ by
              have hFx : Measurable (fun y ↦ F x y) :=
                hF.comp (measurable_const.prodMk measurable_id)
              exact (lintegral_mul_const (J x ^ (p - 1)) hFx).symm
          _ = ∫⁻ y, ∫⁻ x, F x y * J x ^ (p - 1) ∂μ ∂ν :=
              lintegral_lintegral_swap
                (hF.mul ((hJ_meas.pow_const (p - 1)).comp measurable_fst)).aemeasurable
          _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) *
                (∫⁻ x, (J x ^ (p - 1)) ^ q ∂μ) ^ (1 / q) ∂ν :=
              lintegral_mono fun y ↦ by
                have hFy : Measurable (fun x ↦ F x y) :=
                  hF.comp (measurable_id.prodMk measurable_const)
                exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
                  hFy.aemeasurable (hJ_meas.pow_const (p - 1)).aemeasurable
          _ = ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) * L ^ (1 / q) ∂ν :=
              lintegral_congr fun y ↦ by
                congr 2; exact lintegral_congr fun x ↦ by
                  rw [← ENNReal.rpow_mul, hpm1]
          _ = (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) * L ^ (1 / q) :=
              lintegral_mul_const _ ((hF.pow_const p).lintegral_prod_left'.pow_const _)
      have hLq_ne0 : L ^ (1 / q) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, hL0, hL_fin]
      have hLq_fin : L ^ (1 / q) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hq0.le) hL_fin).ne
      have hsplit : L = L ^ (1 / p) * L ^ (1 / q) := by
        rw [← ENNReal.rpow_add _ _ hL0 hL_fin, one_div, one_div, hpq.inv_add_inv_eq_one,
            ENNReal.rpow_one]
      nth_rw 1 [hsplit] at hstep
      exact (ENNReal.mul_le_mul_iff_left hLq_ne0 hLq_fin).mp hstep
  have hsup : ∫⁻ x, I x ^ p ∂μ = ⨆ N : ℕ, ∫⁻ x, min (I x) (N : ℝ≥0∞) ^ p ∂μ := by
    have hmono : Monotone (fun N : ℕ ↦ fun x ↦ min (I x) (N : ℝ≥0∞) ^ p) :=
      fun m n hmn x ↦ ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hmn)) hp0.le
    rw [← lintegral_iSup (fun N ↦ (hI_meas.min measurable_const).pow_const p) hmono]
    refine lintegral_congr fun x ↦ ?_
    refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hp0.le)
    by_cases hIx : I x = ⊤
    · rw [hIx, ENNReal.top_rpow_of_pos hp0]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      have hcp : c ^ (1 / p) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hp0.le) hc.ne
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hcp.ne
      refine le_iSup_of_le N ?_
      rw [min_eq_right le_top]
      have h := ENNReal.rpow_le_rpow hN.le hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
    · refine le_iSup_of_le (Nat.ceil (I x).toReal) ?_
      have hle : I x ≤ (Nat.ceil (I x).toReal : ℝ≥0∞) := by
        calc I x = ENNReal.ofReal (I x).toReal := (ENNReal.ofReal_toReal hIx).symm
          _ ≤ ENNReal.ofReal (Nat.ceil (I x).toReal : ℝ) :=
              ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
          _ = (Nat.ceil (I x).toReal : ℝ≥0∞) := ENNReal.ofReal_natCast _
      rw [min_eq_left hle]
  rw [hsup, ← ENNReal.rpow_le_rpow_iff hp0,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine iSup_le fun N ↦ ?_
  have h := ENNReal.rpow_le_rpow (htrunc N) hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h

/-- **Minkowski's Integral Inequality** for arbitrary `SFinite` measures `μ`, `ν` and ALL
`1 ≤ p < ∞`:
`(∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Minkowski integral inequality)"]
theorem minkowski_lintegral_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases eq_or_lt_of_le hp with rfl | hplt
  · simp only [ENNReal.rpow_one, one_div_one]
    exact (lintegral_lintegral_swap hF).le
  · have hp0 : 0 < p := by linarith
    let G : α → β → ℝ≥0∞ := Function.curry (hF.mk (Function.uncurry F))
    have hG_meas : Measurable (Function.uncurry G) := hF.measurable_mk
    have hFG : Function.uncurry F =ᵐ[μ.prod ν] Function.uncurry G := hF.ae_eq_mk
    have hL : ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ = ∫⁻ x, (∫⁻ y, G x y ∂ν) ^ p ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hFG] with x hx
      exact congrArg (· ^ p) (lintegral_congr_ae hx)
    have hR : ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν =
        ∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂ν := by
      refine lintegral_congr_ae ?_
      have hswap : (Function.uncurry F ∘ Prod.swap) =ᵐ[ν.prod μ]
          (Function.uncurry G ∘ Prod.swap) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hFG
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
      exact congrArg (· ^ (1 / p))
        (lintegral_congr_ae (by filter_upwards [hy] with x hx; exact congrArg (· ^ p) hx))
    rw [hL, hR]
    let μN : ℕ → Measure α := fun N ↦ ∑ k ∈ Finset.range N, MeasureTheory.sfiniteSeq μ k
    have hμN_le : ∀ N, μN N ≤ μ := fun N ↦ by
      rw [← MeasureTheory.sum_sfiniteSeq μ]
      exact Measure.le_intro fun s hs _ ↦ by
        dsimp [μN]
        rw [Measure.finsetSum_apply _ _ s, Measure.sum_apply _ hs]
        exact ENNReal.sum_le_tsum (Finset.range N)
    have hμN_fin : ∀ N, IsFiniteMeasure (μN N) := fun N ↦ by
      constructor
      dsimp [μN]
      rw [Measure.finsetSum_apply _ _ univ]
      exact ENNReal.sum_lt_top.mpr fun k _ ↦ measure_lt_top (MeasureTheory.sfiniteSeq μ k) univ
    have hsup : ∀ (f : α → ℝ≥0∞), ∫⁻ x, f x ∂μ = ⨆ N : ℕ, ∫⁻ x, f x ∂(μN N) := fun f ↦ by
      conv_lhs => rw [← MeasureTheory.sum_sfiniteSeq μ]
      rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
      congr 1; ext N
      dsimp [μN]
      rw [lintegral_finsetSum_measure]
    have hstep : ∀ N : ℕ,
        (∫⁻ x, (∫⁻ y, G x y ∂ν) ^ p ∂(μN N)) ^ (1 / p) ≤
          ∫⁻ y, (∫⁻ x, G x y ^ p ∂μ) ^ (1 / p) ∂ν := fun N ↦ by
      have := hμN_fin N
      refine (minkowski_lintegral_le_of_isFinite_measurable hplt hG_meas).trans ?_
      exact lintegral_mono fun y ↦ ENNReal.rpow_le_rpow
        (lintegral_mono' (hμN_le N) le_rfl) (div_nonneg zero_le_one hp0.le)
    rw [hsup (fun x ↦ (∫⁻ y, G x y ∂ν) ^ p), ← ENNReal.rpow_le_rpow_iff hp0,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine iSup_le fun N ↦ ?_
    have h := ENNReal.rpow_le_rpow (hstep N) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h

/-! ### Part 3: Young's Convolution Inequality on Arbitrary Unimodular Measurable Groups -/

@[to_additive]
private lemma lintegral_mul_right_eq_self_of_left_inv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (f : G → ℝ≥0∞) (g : G) :
    ∫⁻ x, f (x * g) ∂μ = ∫⁻ x, f x ∂μ := by
  calc ∫⁻ x, f (x * g) ∂μ
      = ∫⁻ x, f (x⁻¹ * g) ∂μ := (lintegral_inv_eq_self (fun x ↦ f (x * g))).symm
    _ = ∫⁻ x, f ((g⁻¹ * x)⁻¹) ∂μ := by
        congr 1; ext x; simp [mul_inv_rev]
    _ = ∫⁻ x, f x⁻¹ ∂μ := by
        simpa using lintegral_mul_left_eq_self (fun z ↦ f z⁻¹) g⁻¹
    _ = ∫⁻ x, f x ∂μ := lintegral_inv_eq_self f

@[to_additive]
private lemma lintegral_mul_inv_eq_self {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (f : G → ℝ≥0∞) (x : G) :
    ∫⁻ y, f (x * y⁻¹) ∂μ = ∫⁻ y, f y ∂μ := by
  calc ∫⁻ y, f (x * y⁻¹) ∂μ
      = ∫⁻ y, f (x * y) ∂μ := lintegral_inv_eq_self (fun y ↦ f (x * y))
    _ = ∫⁻ y, f y ∂μ := lintegral_mul_left_eq_self f x

private lemma lintegral_three_factor_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p₁ p₂ p₃ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hp₃ : 1 < p₃)
    (hsum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1)
    {u v w : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ) :
    ∫⁻ x, u x * v x * w x ∂μ ≤
      (∫⁻ x, u x ^ p₁ ∂μ) ^ (1 / p₁) *
      (∫⁻ x, v x ^ p₂ ∂μ) ^ (1 / p₂) *
      (∫⁻ x, w x ^ p₃ ∂μ) ^ (1 / p₃) := by
  have h1p : 0 < 1 - p₁⁻¹ := by
    have : p₂⁻¹ > 0 := inv_pos.mpr (by linarith)
    have : p₃⁻¹ > 0 := inv_pos.mpr (by linarith)
    linarith
  set q : ℝ := (1 - p₁⁻¹)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr h1p
  have h1q : q⁻¹ = 1 - p₁⁻¹ := inv_inv _
  have hq_gt1 : 1 < q := by
    rw [one_lt_inv₀ h1p]
    have : 0 < p₁⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hp₁q : p₁.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp₁, by linarith⟩
  have hr₂_gt1 : 1 < p₂ / q := by
    rw [one_lt_div hq_pos]
    have : p₃⁻¹ > 0 := inv_pos.mpr (by linarith)
    have : p₂⁻¹ < q⁻¹ := by linarith
    exact (inv_lt_inv₀ (by linarith) hq_pos).mp this
  have hr₃_gt1 : 1 < p₃ / q := by
    rw [one_lt_div hq_pos]
    have : p₂⁻¹ > 0 := inv_pos.mpr (by linarith)
    have : p₃⁻¹ < q⁻¹ := by linarith
    exact (inv_lt_inv₀ (by linarith) hq_pos).mp this
  have hr₂₃ : (p₂ / q).HolderConjugate (p₃ / q) :=
    Real.holderConjugate_iff.mpr ⟨hr₂_gt1, by
      have : (p₂ / q)⁻¹ + (p₃ / q)⁻¹ = q * (p₂⁻¹ + p₃⁻¹) := by field_simp [hq_pos.ne']
      rw [this, show p₂⁻¹ + p₃⁻¹ = q⁻¹ by linarith, mul_inv_cancel₀ hq_pos.ne']⟩
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp₁q hu (hv.mul hw)
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr₂₃ (hv.pow_const q) (hw.pow_const q)
  have h2' : (∫⁻ x, (v x * w x) ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ x, v x ^ p₂ ∂μ) ^ (1 / p₂) * (∫⁻ x, w x ^ p₃ ∂μ) ^ (1 / p₃) := by
    have heq_l : ∫⁻ x, (v x * w x) ^ q ∂μ = ∫⁻ x, v x ^ q * w x ^ q ∂μ :=
      lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
    rw [heq_l]
    refine (ENNReal.rpow_le_rpow h2 (div_nonneg zero_le_one hq_pos.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hq_pos.le),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2
    · exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne']
    · field_simp [hq_pos.ne']
    · exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne']
    · field_simp [hq_pos.ne']
  calc ∫⁻ x, u x * v x * w x ∂μ
      = ∫⁻ x, u x * (v x * w x) ∂μ := lintegral_congr fun _ ↦ mul_assoc _ _ _
    _ ≤ (∫⁻ x, u x ^ p₁ ∂μ) ^ (1 / p₁) * (∫⁻ x, (v x * w x) ^ q ∂μ) ^ (1 / q) := h1
    _ ≤ (∫⁻ x, u x ^ p₁ ∂μ) ^ (1 / p₁) *
        ((∫⁻ x, v x ^ p₂ ∂μ) ^ (1 / p₂) * (∫⁻ x, w x ^ p₃ ∂μ) ^ (1 / p₃)) :=
        mul_le_mul_right h2' _
    _ = (∫⁻ x, u x ^ p₁ ∂μ) ^ (1 / p₁) *
        (∫⁻ x, v x ^ p₂ ∂μ) ^ (1 / p₂) * (∫⁻ x, w x ^ p₃ ∂μ) ^ (1 / p₃) := by ring

/-- **Young's Convolution Inequality on Arbitrary Unimodular Measurable Groups**
(non-abelian, arbitrary `SFinite` left- and inverse-invariant measure `μ`, **all `p, q, r : ℝ≥0∞`**
with `1 ≤ p, 1 ≤ q, 1 ≤ r, p⁻¹ + q⁻¹ = 1 + r⁻¹`):
`eLpNorm (fun x ↦ ∫⁻ y, f (x * y⁻¹) * g y ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ`.
Ref: [brezis2011]. -/
@[to_additive young_convolution_lintegral_add_le
  /-- **Young's Convolution Inequality on Arbitrary Additive Unimodular Measurable Groups**
  (non-abelian, arbitrary `SFinite` left- and neg-invariant measure `μ`, **all `p, q, r : ℝ≥0∞`**
  with `1 ≤ p, 1 ≤ q, 1 ≤ r, p⁻¹ + q⁻¹ = 1 + r⁻¹`):
  `eLpNorm (fun x ↦ ∫⁻ y, f (x + (-y)) * g y ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ`.
Ref: [brezis2011]. -/,
  main_result, cite brezis2011 "Chapter 4 (Young convolution inequality on groups)"]
theorem young_convolution_lintegral_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G}
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun x ↦ ∫⁻ y, f (x * y⁻¹) * g y ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hprod_meas : Measurable (fun z : G × G ↦ f (z.1 * z.2⁻¹) * g z.2) :=
    (hf.comp (measurable_fst.mul measurable_snd.inv)).mul (hg.comp measurable_snd)
  have hconv_meas : Measurable (fun x ↦ ∫⁻ y, f (x * y⁻¹) * g y ∂μ) :=
    hprod_meas.lintegral_prod_right'
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
  have hconv_swap : ∀ x : G, ∫⁻ y, f (x * y⁻¹) * g y ∂μ = ∫⁻ z, f z * g (z⁻¹ * x) ∂μ := fun x ↦ by
    calc ∫⁻ y, f (x * y⁻¹) * g y ∂μ
        = ∫⁻ w, f (x * (w * x)⁻¹) * g (w * x) ∂μ :=
          (lintegral_mul_right_eq_self_of_left_inv (fun y ↦ f (x * y⁻¹) * g y) x).symm
      _ = ∫⁻ z, f (x * (z⁻¹ * x)⁻¹) * g (z⁻¹ * x) ∂μ :=
          (lintegral_inv_eq_self (fun w ↦ f (x * (w * x)⁻¹) * g (w * x))).symm
      _ = ∫⁻ z, f z * g (z⁻¹ * x) ∂μ :=
          lintegral_congr fun z ↦ by simp [mul_inv_rev, ← mul_assoc]
  -- Case 1: `r = ∞`
  by_cases hr_top : r = ⊤
  · subst hr_top
    simp only [ENNReal.inv_top, add_zero] at hpqr
    have hpt : ∀ x : G, ∫⁻ y, f (x * y⁻¹) * g y ∂μ ≤ eLpNorm f p μ * eLpNorm g q μ := fun x ↦ by
      by_cases hp_top : p = ⊤
      · subst hp_top
        simp only [ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] at hpqr
        subst hpqr
        rw [eLpNorm_exponent_top hf.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
        simp only [enorm_eq_self]
        have hae_f : ∀ᵐ y ∂μ, f (x * y⁻¹) ≤ eLpNormEssSup f μ := by
          have hmap : Measure.map (fun y : G ↦ x * y⁻¹) μ = μ := by
            have h1 : Measure.map (fun y : G ↦ y⁻¹) μ = μ := Measure.map_inv_eq_self μ
            have h2 : Measure.map (fun y : G ↦ x * y) μ = μ := map_mul_left_eq_self μ x
            rw [show (fun y : G ↦ x * y⁻¹) = (fun y ↦ x * y) ∘ (fun y ↦ y⁻¹) from rfl,
                ← Measure.map_map (measurable_const_mul x) measurable_inv, h1, h2]
          have h : ∀ᵐ z ∂μ, f z ≤ eLpNormEssSup f μ := by
            simpa only [enorm_eq_self] using ae_le_eLpNormEssSup (f := f) (μ := μ)
          have h' : ∀ᵐ z ∂(Measure.map (fun y : G ↦ x * y⁻¹) μ), f z ≤ eLpNormEssSup f μ :=
            hmap.symm ▸ h
          have h'' := ae_of_ae_map ((measurable_const_mul x).comp measurable_inv).aemeasurable h'
          simpa only [Function.comp_apply, hmap] using h''
        calc ∫⁻ y, f (x * y⁻¹) * g y ∂μ
            ≤ ∫⁻ y, eLpNormEssSup f μ * g y ∂μ :=
              lintegral_mono_ae (by filter_upwards [hae_f] with y hy; exact mul_le_mul_left hy _)
          _ = eLpNormEssSup f μ * ∫⁻ y, g y ∂μ := lintegral_const_mul _ hg
      · by_cases hq_top : q = ⊤
        · subst hq_top
          simp only [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpqr
          subst hpqr
          rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
              eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
          simp only [enorm_eq_self]
          have hae_g : ∀ᵐ y ∂μ, g y ≤ eLpNormEssSup g μ := by
            simpa only [enorm_eq_self] using ae_le_eLpNormEssSup (f := g) (μ := μ)
          calc ∫⁻ y, f (x * y⁻¹) * g y ∂μ
              ≤ ∫⁻ y, f (x * y⁻¹) * eLpNormEssSup g μ ∂μ :=
                lintegral_mono_ae (by filter_upwards [hae_g] with y hy; exact mul_le_mul_right hy _)
            _ = (∫⁻ y, f (x * y⁻¹) ∂μ) * eLpNormEssSup g μ :=
                lintegral_mul_const _ (hf.comp ((measurable_const_mul x).comp measurable_inv))
            _ = (∫⁻ y, f y ∂μ) * eLpNormEssSup g μ := by rw [lintegral_mul_inv_eq_self]
        · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 (by
            rintro rfl
            rw [inv_one] at hpqr
            have hq_inv0 : q⁻¹ = 0 :=
              (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rwa [add_zero])
            exact hq_top (ENNReal.inv_eq_zero.mp hq_inv0))
          have hpq : p.toReal.HolderConjugate q.toReal := Real.holderConjugate_iff.mpr
            ⟨by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp_gt1,
             by
              have := congrArg ENNReal.toReal hpqr
              rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
                  ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
              exact this⟩
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hf.aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hg.aestronglyMeasurable]
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
            (hf.comp ((measurable_const_mul x).comp measurable_inv)).aemeasurable hg.aemeasurable
          have hshift : ∫⁻ y, (f (x * y⁻¹)) ^ p.toReal ∂μ = ∫⁻ y, f y ^ p.toReal ∂μ :=
            lintegral_mul_inv_eq_self (fun z ↦ f z ^ p.toReal) x
          simpa only [Pi.mul_apply, Function.comp_apply, enorm_eq_self, hshift] using h
    rw [eLpNorm_exponent_top hconv_meas.aestronglyMeasurable]
    exact essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ by
      simpa only [enorm_eq_self] using hpt x)
  -- Now `1 ≤ r < ∞`, so `p < ∞` and `q < ∞`!
  have hp_lt_top : p ≠ ⊤ := by
    rintro rfl; simp only [ENNReal.inv_top, zero_add] at hpqr
    have hq_inv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1
    have hr_inv_pos : 0 < r⁻¹ := ENNReal.inv_pos.mpr hr_top
    have : 1 + r⁻¹ ≤ 1 := hpqr ▸ hq_inv_le
    exact not_lt_of_ge this (ENNReal.lt_add_right ENNReal.one_ne_top hr_inv_pos.ne')
  have hq_lt_top : q ≠ ⊤ := by
    rintro rfl; simp only [ENNReal.inv_top, add_zero] at hpqr
    have hp_inv_le : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1
    have hr_inv_pos : 0 < r⁻¹ := ENNReal.inv_pos.mpr hr_top
    have : 1 + r⁻¹ ≤ 1 := hpqr ▸ hp_inv_le
    exact not_lt_of_ge this (ENNReal.lt_add_right ENNReal.one_ne_top hr_inv_pos.ne')
  set p' : ℝ := p.toReal
  set q' : ℝ := q.toReal
  set r' : ℝ := r.toReal
  have hp'_ge1 : 1 ≤ p' := by simpa [p'] using ENNReal.toReal_mono hp_lt_top hp1
  have hq'_ge1 : 1 ≤ q' := by simpa [q'] using ENNReal.toReal_mono hq_lt_top hq1
  have hr'_ge1 : 1 ≤ r' := by simpa [r'] using ENNReal.toReal_mono hr_top hr1
  have hp'_pos : 0 < p' := by linarith
  have hq'_pos : 0 < q' := by linarith
  have hr'_pos : 0 < r' := by linarith
  have hsum_real : p'⁻¹ + q'⁻¹ = 1 + r'⁻¹ := by
    have := congrArg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hr0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
    exact this
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top hconv_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_lt_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_lt_top hg.aestronglyMeasurable]
  simp only [enorm_eq_self]
  -- Case 2: `q = 1` (so `p = r`), directly by Minkowski!
  by_cases hq_eq1 : q = 1
  · have hq1_r : q' = 1 := by dsimp [q']; rw [hq_eq1]; exact ENNReal.toReal_one
    have hpr : p' = r' := by
      rw [hq1_r, inv_one] at hsum_real
      exact inv_injective (by linarith)
    rw [show p.toReal = r' from hpr, show q.toReal = 1 from hq1_r]
    simp only [ENNReal.rpow_one, one_div_one]
    refine (minkowski_lintegral_le hr'_ge1 hprod_meas.aemeasurable).trans_eq ?_
    calc ∫⁻ y, (∫⁻ x, (f (x * y⁻¹) * g y) ^ r' ∂μ) ^ (1 / r') ∂μ
        = ∫⁻ y, (∫⁻ x, f x ^ r' ∂μ) ^ (1 / r') * g y ∂μ := lintegral_congr fun y ↦ by
          have h1 : (fun x ↦ (f (x * y⁻¹) * g y) ^ r') = fun x ↦ f (x * y⁻¹) ^ r' * g y ^ r' :=
            funext fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le
          have hfm : Measurable (fun x : G ↦ f (x * y⁻¹) ^ r') :=
            (hf.comp (measurable_id.mul measurable_const)).pow_const _
          rw [h1, lintegral_mul_const _ hfm,
              lintegral_mul_right_eq_self_of_left_inv (fun z ↦ f z ^ r') y⁻¹,
              ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hr'_pos.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]
      _ = (∫⁻ x, f x ^ r' ∂μ) ^ (1 / r') * ∫⁻ y, g y ∂μ := lintegral_const_mul _ hg
  -- Case 3: `p = 1` (so `q = r`), by substitution + Minkowski!
  by_cases hp_eq1 : p = 1
  · have hp1_r : p' = 1 := by dsimp [p']; rw [hp_eq1]; exact ENNReal.toReal_one
    have hqr : q' = r' := by
      rw [hp1_r, inv_one] at hsum_real
      exact inv_injective (by linarith)
    rw [show q.toReal = r' from hqr, show p.toReal = 1 from hp1_r]
    simp only [ENNReal.rpow_one, one_div_one]
    have hswap_meas : Measurable (fun z : G × G ↦ f z.2 * g (z.2⁻¹ * z.1)) :=
      (hf.comp measurable_snd).mul (hg.comp (measurable_snd.inv.mul measurable_fst))
    simp_rw [hconv_swap]
    refine (minkowski_lintegral_le hr'_ge1 hswap_meas.aemeasurable).trans_eq ?_
    calc ∫⁻ y, (∫⁻ x, (f y * g (y⁻¹ * x)) ^ r' ∂μ) ^ (1 / r') ∂μ
        = ∫⁻ y, f y * (∫⁻ x, g x ^ r' ∂μ) ^ (1 / r') ∂μ := lintegral_congr fun y ↦ by
          have h1 : (fun x ↦ (f y * g (y⁻¹ * x)) ^ r') = fun x ↦ f y ^ r' * g (y⁻¹ * x) ^ r' :=
            funext fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le
          have hgm : Measurable (fun x : G ↦ g (y⁻¹ * x) ^ r') :=
            (hg.comp (measurable_const_mul y⁻¹)).pow_const _
          rw [h1, lintegral_const_mul _ hgm,
              lintegral_mul_left_eq_self (fun z ↦ g z ^ r') y⁻¹,
              ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hr'_pos.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]
      _ = (∫⁻ y, f y ∂μ) * (∫⁻ x, g x ^ r' ∂μ) ^ (1 / r') := lintegral_mul_const _ hf
  -- Case 4: `1 < p < ∞`, `1 < q < ∞`, `1 < r < ∞`: 3-factor Hölder + Tonelli!
  have hp'_gt1 : 1 < p' := lt_of_le_of_ne hp'_ge1 fun h ↦
    hp_eq1 (by rw [← ENNReal.ofReal_toReal hp_lt_top, show p.toReal = 1 from h.symm,
      ENNReal.ofReal_one])
  have hq'_gt1 : 1 < q' := lt_of_le_of_ne hq'_ge1 fun h ↦
    hq_eq1 (by rw [← ENNReal.ofReal_toReal hq_lt_top, show q.toReal = 1 from h.symm,
      ENNReal.ofReal_one])
  have hinv_p_gt : r'⁻¹ < p'⁻¹ := by
    have : q'⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hq'_gt1))
    linarith
  have hinv_q_gt : r'⁻¹ < q'⁻¹ := by
    have : p'⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hp'_gt1))
    linarith
  have hr'_gt1 : 1 < r' := by
    have hp_lt1 : p'⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hp'_gt1))
    have hinv_lt : r'⁻¹ < 1 := lt_trans hinv_p_gt hp_lt1
    have h := (one_lt_inv₀ (inv_pos.mpr hr'_pos)).mpr hinv_lt
    rwa [inv_inv] at h
  set b : ℝ := (p'⁻¹ - r'⁻¹)⁻¹
  set c : ℝ := (q'⁻¹ - r'⁻¹)⁻¹
  have hb_gt1 : 1 < b := by
    dsimp [b]; rw [one_lt_inv₀ (sub_pos.mpr hinv_p_gt)]
    have : p'⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hp'_gt1))
    linarith [inv_pos.mpr hr'_pos]
  have hc_gt1 : 1 < c := by
    dsimp [c]; rw [one_lt_inv₀ (sub_pos.mpr hinv_q_gt)]
    have : q'⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hq'_gt1))
    linarith [inv_pos.mpr hr'_pos]
  have hsum3 : r'⁻¹ + b⁻¹ + c⁻¹ = 1 := by
    dsimp [b, c]; rw [inv_inv, inv_inv]; linarith
  set A : ℝ≥0∞ := ∫⁻ x, f x ^ p' ∂μ
  set B : ℝ≥0∞ := ∫⁻ y, g y ^ q' ∂μ
  have hpt : ∀ x : G, (∫⁻ y, f (x * y⁻¹) * g y ∂μ) ^ r' ≤
      (∫⁻ y, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ) * A ^ (r' / b) * B ^ (r' / c) := fun x ↦ by
    have hfx : Measurable (fun y ↦ f (x * y⁻¹)) :=
      hf.comp ((measurable_const_mul x).comp measurable_inv)
    have hdecomp : ∀ y : G, f (x * y⁻¹) * g y =
        (f (x * y⁻¹) ^ (p' / r') * g y ^ (q' / r')) *
        f (x * y⁻¹) ^ (1 - p' / r') * g y ^ (1 - q' / r') := fun y ↦ by
      have hp_le_r : p' / r' ≤ 1 := by
        rw [div_le_one hr'_pos]
        exact (inv_le_inv₀ hr'_pos hp'_pos).mp hinv_p_gt.le
      have hq_le_r : q' / r' ≤ 1 := by
        rw [div_le_one hr'_pos]
        exact (inv_le_inv₀ hr'_pos hq'_pos).mp hinv_q_gt.le
      have hf_eq : f (x * y⁻¹) ^ (p' / r') * f (x * y⁻¹) ^ (1 - p' / r') = f (x * y⁻¹) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg hp'_pos.le hr'_pos.le)
              (sub_nonneg.mpr hp_le_r), add_sub_cancel, ENNReal.rpow_one]
      have hg_eq : g y ^ (q' / r') * g y ^ (1 - q' / r') = g y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg hq'_pos.le hr'_pos.le)
              (sub_nonneg.mpr hq_le_r), add_sub_cancel, ENNReal.rpow_one]
      calc f (x * y⁻¹) * g y
          = (f (x * y⁻¹) ^ (p' / r') * f (x * y⁻¹) ^ (1 - p' / r')) *
            (g y ^ (q' / r') * g y ^ (1 - q' / r')) := by rw [hf_eq, hg_eq]
        _ = _ := by ring
    have h3 : ∫⁻ y, f (x * y⁻¹) * g y ∂μ ≤
        (∫⁻ y, (f (x * y⁻¹) ^ (p' / r') * g y ^ (q' / r')) ^ r' ∂μ) ^ (1 / r') *
        (∫⁻ y, (f (x * y⁻¹) ^ (1 - p' / r')) ^ b ∂μ) ^ (1 / b) *
        (∫⁻ y, (g y ^ (1 - q' / r')) ^ c ∂μ) ^ (1 / c) :=
      (lintegral_congr hdecomp).trans_le <|
        lintegral_three_factor_holder μ hr'_gt1 hb_gt1 hc_gt1 hsum3
          ((hfx.pow_const _).mul (hg.pow_const _)).aemeasurable
          (hfx.pow_const _).aemeasurable (hg.pow_const _).aemeasurable
    have hpow_le := ENNReal.rpow_le_rpow h3 hr'_pos.le
    refine hpow_le.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr'_pos.ne', ENNReal.rpow_one,
        one_div_mul_eq_div, one_div_mul_eq_div]
    have h1 : ∫⁻ y, (f (x * y⁻¹) ^ (p' / r') * g y ^ (q' / r')) ^ r' ∂μ =
        ∫⁻ y, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ := lintegral_congr fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ hr'_pos.ne', div_mul_cancel₀ _ hr'_pos.ne']
    have h2 : ∫⁻ y, (f (x * y⁻¹) ^ (1 - p' / r')) ^ b ∂μ = A := by
      have hexp : (1 - p' / r') * b = p' := by
        dsimp [b]; field_simp [hp'_pos.ne', hr'_pos.ne', (sub_pos.mpr hinv_p_gt).ne']
        exact div_self (sub_ne_zero.mpr ((inv_lt_inv₀ hr'_pos hp'_pos).mp hinv_p_gt).ne')
      simp_rw [← ENNReal.rpow_mul, hexp]
      exact lintegral_mul_inv_eq_self (fun z ↦ f z ^ p') x
    have h3' : ∫⁻ y, (g y ^ (1 - q' / r')) ^ c ∂μ = B := by
      have hexp : (1 - q' / r') * c = q' := by
        dsimp [c]; field_simp [hq'_pos.ne', hr'_pos.ne', (sub_pos.mpr hinv_q_gt).ne']
        exact div_self (sub_ne_zero.mpr ((inv_lt_inv₀ hr'_pos hq'_pos).mp hinv_q_gt).ne')
      simp_rw [← ENNReal.rpow_mul, hexp]
      rfl
    rw [h1, h2, h3']
  have hint_le : ∫⁻ x, (∫⁻ y, f (x * y⁻¹) * g y ∂μ) ^ r' ∂μ ≤ A ^ (r' / p') * B ^ (r' / q') := by
    calc ∫⁻ x, (∫⁻ y, f (x * y⁻¹) * g y ∂μ) ^ r' ∂μ
        ≤ ∫⁻ x, (∫⁻ y, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ) * (A ^ (r' / b) * B ^ (r' / c)) ∂μ :=
          lintegral_mono fun x ↦ by simpa [mul_assoc] using hpt x
      _ = (∫⁻ x, ∫⁻ y, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ ∂μ) * (A ^ (r' / b) * B ^ (r' / c)) :=
          lintegral_mul_const _
            (((hf.comp (measurable_fst.mul measurable_snd.inv)).pow_const p').mul
              ((hg.comp measurable_snd).pow_const q')).lintegral_prod_right'
      _ = (∫⁻ y, ∫⁻ x, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ ∂μ) * (A ^ (r' / b) * B ^ (r' / c)) := by
          congr 1
          exact lintegral_lintegral_swap
            (((hf.comp (measurable_fst.mul measurable_snd.inv)).pow_const p').mul
              ((hg.comp measurable_snd).pow_const q')).aemeasurable
      _ = (A * B) * (A ^ (r' / b) * B ^ (r' / c)) := by
          congr 1
          have hinner : ∫⁻ y, ∫⁻ x, f (x * y⁻¹) ^ p' * g y ^ q' ∂μ ∂μ = ∫⁻ y, A * g y ^ q' ∂μ :=
            lintegral_congr fun y ↦ by
              have hfm : Measurable (fun x : G ↦ f (x * y⁻¹) ^ p') :=
                (hf.comp (measurable_id.mul measurable_const)).pow_const _
              rw [lintegral_mul_const _ hfm,
                  lintegral_mul_right_eq_self_of_left_inv (fun z ↦ f z ^ p') y⁻¹]
          rw [hinner, lintegral_const_mul _ (hg.pow_const q')]
      _ = (A ^ (1 : ℝ) * A ^ (r' / b)) * (B ^ (1 : ℝ) * B ^ (r' / c)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = A ^ (r' / p') * B ^ (r' / q') := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (div_nonneg hr'_pos.le (by linarith)),
              ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (div_nonneg hr'_pos.le (by linarith))]
          have heA : (1 : ℝ) + r' / b = r' / p' := by
            dsimp [b]; rw [div_inv_eq_mul]; field_simp [hp'_pos.ne', hr'_pos.ne']; ring
          have heB : (1 : ℝ) + r' / c = r' / q' := by
            dsimp [c]; rw [div_inv_eq_mul]; field_simp [hq'_pos.ne', hr'_pos.ne']; ring
          rw [heA, heB]
  refine (ENNReal.rpow_le_rpow hint_le (div_nonneg zero_le_one hr'_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hr'_pos.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  change A ^ (r' / p' * (1 / r')) * B ^ (r' / q' * (1 / r')) = A ^ (1 / p') * B ^ (1 / q')
  rw [show r' / p' * (1 / r') = 1 / p' by field_simp [hr'_pos.ne', hp'_pos.ne'],
      show r' / q' * (1 / r') = 1 / q' by field_simp [hr'_pos.ne', hq'_pos.ne']]

/-- **Bochner-norm Young's Convolution Inequality on Arbitrary Unimodular Measurable Groups**:
for any normed space `E` over `ℝ`, any strongly measurable `f : G → E`, measurable `g : G → ℝ`,
and any `1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = 1 + r⁻¹`:
`eLpNorm (fun x ↦ ∫ y, g y • f (x * y⁻¹) ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ`.
Ref: [brezis2011]. -/
@[to_additive young_convolution_norm_add_le
  /-- **Bochner-norm Young's Convolution Inequality on Arbitrary Additive Unimodular Groups**.
Ref: [brezis2011]. -/,
  main_result, cite brezis2011 "Chapter 4 (Bochner Young convolution inequality)"]
theorem young_convolution_norm_le {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G}
    [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    {f : G → E} {g : G → ℝ} (hf : StronglyMeasurable f) (hg : Measurable g) :
    eLpNorm (fun x ↦ ∫ y, g y • f (x * y⁻¹) ∂μ) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hprod_sm : StronglyMeasurable (fun z : G × G ↦ g z.2 • f (z.1 * z.2⁻¹)) :=
    (hg.comp measurable_snd).stronglyMeasurable.smul
      (hf.comp_measurable (measurable_fst.mul measurable_snd.inv))
  have hconv_sm : AEStronglyMeasurable (fun x ↦ ∫ y, g y • f (x * y⁻¹) ∂μ) μ :=
    hprod_sm.integral_prod_right'.aestronglyMeasurable
  have hpt : ∀ x : G, ‖∫ y, g y • f (x * y⁻¹) ∂μ‖ₑ ≤ ∫⁻ y, ‖f (x * y⁻¹)‖ₑ * ‖g y‖ₑ ∂μ := fun x ↦ by
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    exact lintegral_congr fun y ↦ by rw [enorm_smul, mul_comm]
  have hmono : eLpNorm (fun x ↦ ∫ y, g y • f (x * y⁻¹) ∂μ) r μ ≤
      eLpNorm (fun x ↦ ∫⁻ y, ‖f (x * y⁻¹)‖ₑ * ‖g y‖ₑ ∂μ) r μ :=
    eLpNorm_mono_enorm hconv_sm (fun x ↦ by simpa only [enorm_eq_self] using hpt x)
  refine hmono.trans ?_
  have hy := young_convolution_lintegral_le (μ := μ) hp1 hq1 hr1 hpqr hf.enorm hg.enorm
  have hf_eq : eLpNorm (fun x ↦ ‖f x‖ₑ) p μ = eLpNorm f p μ :=
    eLpNorm_enorm f hf.aestronglyMeasurable
  have hg_eq : eLpNorm (fun x ↦ ‖g x‖ₑ) q μ = eLpNorm g q μ :=
    eLpNorm_enorm g hg.aestronglyMeasurable
  rwa [hf_eq, hg_eq] at hy

end OptimizationDynamics.Foundations.MeasureTheory.BrezisLiebAndYoung
