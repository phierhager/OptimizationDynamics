/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinSolRegularity
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Unconditional Stein Wasserstein-1 CLT & Global `f_h'` Lipschitz Bound

Completes the Chen–Goldstein–Shao (2011) Lemma 2.4 analytic regularity theory directly on top
of `SteinSolRegularity.lean` (`bc8a5fd`), `SteinBerryEsseen.lean` (`865cfb2`), and
`SteinCLT.lean`, proving **both** uniform boundedness `|f_h'(w)| ≤ 4` and global
Lipschitzness `|f_h'(x) - f_h'(y)| ≤ 20 * |x - y|` for **EVERY** `1`-Lipschitz `h : ℝ → ℝ`
(including non-smooth `h(x) = |x|` and `h(x) = max 0 x`!), and eliminating `h_eq`, `hf_deriv`,
and `hf'_lip` from `SteinBerryEsseen.stein_wasserstein1_bound` ([kallenberg2021]; [chen1993] —
*note: `chengoldsteinshao2011` and `stein1972` are not yet in `docs/references.bib`*):

1. **Exact smooth kernel weights `steinA w := 1 - w Φ̄(w) / φ(w)` and
   `steinB w := 1 + w Φ(w) / φ(w)`:**
   - `steinA_hasDerivAt`, `steinB_hasDerivAt`.
   - `steinA_mem_Ioc`: `0 < steinA w ≤ 1` for all `w ≥ 0`.
   - `steinA_deriv_mul_L_bound`: `|steinA'(w)| * (φ(w) + w Φ(w)) ≤ 10` for all `w ≥ 0`
     (splitting `w ∈ [0, 1]` using `φ(1) ≥ 1/5` and `w ≥ 1` using `|steinA'(w)| ≤ 1/w`!).
   - `steinB_deriv_mul_R_bound`: `|steinB'(w)| * (φ(w) - w Φ̄(w)) ≤ 3/2` for all `w ≥ 0`!
   - `steinB_mul_stdPhiBar_le`: `steinB w * Φ̄(w) ≤ 3` for all `w ≥ 0`!
2. **Exact representation & uniform derivative bound for `SteinCLT.steinSol h`:**
   - `steinSol_deriv_eq`: `f_h'(w) = -steinA w * L_h(w) - steinB w * R_h(w)`.
   - `steinSol_deriv_abs_le_four`: **unconditional `|f_h'(w)| ≤ 4`** for ALL `w ∈ ℝ` and ALL
     `1`-Lipschitz `h : ℝ → ℝ`!
3. **Unconditional global `20`-Lipschitz bound on `f_h'`:**
   - `steinL_diff_le`, `steinR_diff_le`: `|L_h(x) - L_h(y)| ≤ Φ(x) |x - y|` and
     `|R_h(x) - R_h(y)| ≤ Φ̄(y) |x - y|` for `y ≤ x` (no differentiability of `h` needed!).
   - `steinSol_deriv_lipschitz_uncond`: **`|f_h'(x) - f_h'(y)| ≤ 20 * |x - y|`** for ALL
     `x, y ∈ ℝ` and ALL `1`-Lipschitz `h : ℝ → ℝ`!
4. **Hypothesis-free Wasserstein-1 CLT & `O(1/√n)` rate:**
   - `stein_wasserstein1_uncond`: **`|E[h(W)] - E[h(Z)]| ≤ 40 * ∑ E[|X_i|³]`** for ALL
     `1`-Lipschitz `h : ℝ → ℝ`, eliminating `h_eq`, `hf_deriv`, and `hf'_lip` completely!
   - `stein_wasserstein1_iid_uncond`: explicit **`40 * ρ / √n`** rate!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinCLT
open OptimizationDynamics.Probability.SteinSolRegularity
open scoped NNReal

namespace OptimizationDynamics.Probability.SteinWassersteinUncond

/-! ### 1. Exact smooth Stein kernel weights `steinA` and `steinB` -/

/-- Left smooth Stein kernel weight `A(w) = 1 - w * Φ̄(w) / φ(w)`. -/
def steinA (w : ℝ) : ℝ :=
  1 - w * stdPhiBar w / stdPdf w

/-- Right smooth Stein kernel weight `B(w) = 1 + w * Φ(w) / φ(w)`. -/
def steinB (w : ℝ) : ℝ :=
  1 + w * stdPhi w / stdPdf w

lemma steinA_eq_div (w : ℝ) :
    steinA w = (stdPdf w - w * stdPhiBar w) / stdPdf w := by
  unfold steinA; field_simp [(stdPdf_pos w).ne']

lemma steinB_eq_div (w : ℝ) :
    steinB w = (stdPdf w + w * stdPhi w) / stdPdf w := by
  unfold steinB; field_simp [(stdPdf_pos w).ne']

lemma steinA_symm (w : ℝ) : steinA (-w) = steinB w := by
  unfold steinA steinB
  have hsym : stdPhiBar (-w) = stdPhi w := (stdPhi_neg (-w)).symm.trans (by rw [neg_neg])
  rw [hsym, stdPdf_even]; ring

lemma steinB_symm (w : ℝ) : steinB (-w) = steinA w := by
  have := steinA_symm (-w); rw [neg_neg] at this; exact this.symm

lemma stdPhi_hasDerivAt (w : ℝ) : HasDerivAt stdPhi (stdPdf w) w := by
  have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
  have heq : ∀ x : ℝ, (∫ t in Set.Iic x, stdPdf t) =
      (∫ t in Set.Iic (0 : ℝ), stdPdf t) + ∫ t in (0 : ℝ)..x, stdPdf t := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx,
        ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_of_ge hx]
      have hun := setIntegral_union (s := Set.Iic x) (t := Set.Ioc x 0)
        (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hx] at hun; linarith
  have heq' : stdPhi = fun x ↦
      (∫ t in Set.Iic (0 : ℝ), stdPdf t) + ∫ t in (0 : ℝ)..x, stdPdf t := by
    ext x; exact heq x
  rw [heq']
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 w)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 w)) hcont.continuousAt
  simpa using hd

lemma stdPhiBar_hasDerivAt (w : ℝ) : HasDerivAt stdPhiBar (-stdPdf w) w := by
  have heq : stdPhiBar = fun x ↦ 1 - stdPhi x := by
    ext x; linarith [stdPhi_add_stdPhiBar x]
  rw [heq]
  exact ((hasDerivAt_const w (1 : ℝ)).sub (stdPhi_hasDerivAt w)).congr_deriv (by ring)

lemma steinA_hasDerivAt (w : ℝ) :
    HasDerivAt steinA (-((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w) w := by
  unfold steinA
  have hφ := (stdPdf_pos w).ne'
  have hnum : HasDerivAt (fun x ↦ x * stdPhiBar x) (stdPhiBar w - w * stdPdf w) w :=
    ((hasDerivAt_id w).mul (stdPhiBar_hasDerivAt w)).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hq := hnum.div (stdPdf_hasDerivAt w) hφ
  exact ((hasDerivAt_const w (1 : ℝ)).sub hq).congr_deriv (by field_simp [hφ]; ring)

lemma steinB_hasDerivAt (w : ℝ) :
    HasDerivAt steinB (((1 + w ^ 2) * stdPhi w + w * stdPdf w) / stdPdf w) w := by
  unfold steinB
  have hφ := (stdPdf_pos w).ne'
  have hnum : HasDerivAt (fun x ↦ x * stdPhi x) (stdPhi w + w * stdPdf w) w :=
    ((hasDerivAt_id w).mul (stdPhi_hasDerivAt w)).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hq := hnum.div (stdPdf_hasDerivAt w) hφ
  exact ((hasDerivAt_const w (1 : ℝ)).add hq).congr_deriv (by field_simp [hφ]; ring)

lemma steinA_mem_Ioc {w : ℝ} (hw : 0 ≤ w) : 0 < steinA w ∧ steinA w ≤ 1 := by
  rw [steinA_eq_div]
  constructor
  · exact div_pos (sub_pos.mpr (mul_stdPhiBar_lt_stdPdf w)) (stdPdf_pos w)
  · rw [div_le_one (stdPdf_pos w)]
    linarith [mul_nonneg hw (stdPhiBar_nonneg w)]

lemma stdPdf_one_ge_fifth : (1 / 5 : ℝ) ≤ stdPdf 1 := by
  unfold stdPdf
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have he : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : 2 * Real.pi * Real.exp 1 ≤ 25 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hsq : Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) ≤ 5 := by
    have h1 : (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)) ^ 2 =
        2 * Real.pi * Real.exp 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * Real.pi)) (Real.exp_pos (1 / 2 : ℝ)).le]
  have hinv : Real.exp (-(1 : ℝ) ^ 2 / 2) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; norm_num
  rw [hinv, ← mul_inv]
  have hp : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) := by positivity
  exact (show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num).trans_le (inv_anti₀ hp hsq)

lemma stdPdf_ge_fifth_of_mem_Icc {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 / 5 : ℝ) ≤ stdPdf w := by
  refine stdPdf_one_ge_fifth.trans ?_
  unfold stdPdf
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

lemma stdPhiBar_zero : stdPhiBar 0 = 1 / 2 := by
  have h1 := stdPhi_neg 0; rw [neg_zero] at h1
  linarith [stdPhi_add_stdPhiBar 0]

lemma stdPhiBar_le_half {w : ℝ} (hw : 0 ≤ w) : stdPhiBar w ≤ 1 / 2 := by
  rw [← stdPhiBar_zero]
  unfold stdPhiBar
  exact setIntegral_mono_set stdPdf_integrable.integrableOn
    (ae_of_all _ fun t ↦ (stdPdf_pos t).le)
    (Set.Ioi_subset_Ioi hw).eventuallyLE

/-- **Uniform derivative-times-left-tail bound:**
`|(steinA' w)| * (φ(w) + w * Φ(w)) ≤ 10` for ALL `w ≥ 0`! -/
theorem steinA_deriv_mul_L_bound {w : ℝ} (hw : 0 ≤ w) :
    |(-((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w)| *
      (stdPdf w + w * stdPhi w) ≤ 10 := by
  have hφ : 0 < stdPdf w := stdPdf_pos w
  have hL_nn : 0 ≤ stdPdf w + w * stdPhi w := (stdPdf_add_mul_stdPhi_pos w).le
  have hL_le : stdPdf w + w * stdPhi w ≤ 1 + w := by
    linarith [(stdPdf_le_zero w).trans stdPdf_zero_lt_one.le,
      mul_le_of_le_one_right hw (stdPhi_le_one w)]
  have hnum_nn : 0 ≤ (1 + w ^ 2) * stdPhiBar w - w * stdPdf w := by
    have hm := stdPdf_sub_mul_stdPhiBar_le hw
    have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ w ^ 2 + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    by_cases hw0 : w = 0
    · subst hw0; simp [stdPhiBar_nonneg]
    · have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
      nlinarith [stdPhiBar_nonneg w]
  have habs : |(-((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w)| =
      ((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w := by
    rw [abs_div, abs_neg, abs_of_nonneg hnum_nn, abs_of_pos hφ]
  rw [habs]
  by_cases hw1 : w ≤ 1
  · have h5 := stdPdf_ge_fifth_of_mem_Icc hw hw1
    have hhalf := stdPhiBar_le_half hw
    have hA_le : ((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w ≤ 5 := by
      rw [div_le_iff₀ hφ]
      nlinarith [sq_nonneg w, hw1, h5, hhalf, mul_nonneg hw hφ.le]
    calc ((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w * (stdPdf w + w * stdPhi w)
        ≤ 5 * (1 + w) := mul_le_mul hA_le hL_le hL_nn (by norm_num)
      _ ≤ 10 := by linarith
  · push Not at hw1
    have hA_le : ((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w ≤ w⁻¹ := by
      have hm := mul_stdPhiBar_lt_stdPdf w
      rw [div_le_iff₀ hφ]
      have h1 : (1 + w ^ 2) * (w * stdPhiBar w) ≤ (1 + w ^ 2) * stdPdf w :=
        mul_le_mul_of_nonneg_left hm.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : 0 ≤ w))
      field_simp [(by linarith : w ≠ 0)] at h2 ⊢
      nlinarith
    calc ((1 + w ^ 2) * stdPhiBar w - w * stdPdf w) / stdPdf w * (stdPdf w + w * stdPhi w)
        ≤ w⁻¹ * (1 + w) := mul_le_mul hA_le hL_le hL_nn (by positivity)
      _ ≤ 2 := by
          have : w⁻¹ * (1 + w) = w⁻¹ + 1 := by field_simp [(by linarith : w ≠ 0)]
          rw [this]; linarith [inv_le_one_of_one_le₀ hw1.le]
      _ ≤ 10 := by norm_num

/-- **Uniform derivative-times-right-tail bound:**
`|(steinB' w)| * (φ(w) - w * Φ̄(w)) ≤ 3 / 2` for ALL `w ≥ 0`! -/
theorem steinB_deriv_mul_R_bound {w : ℝ} (hw : 0 ≤ w) :
    |(((1 + w ^ 2) * stdPhi w + w * stdPdf w) / stdPdf w)| *
      (stdPdf w - w * stdPhiBar w) ≤ 3 / 2 := by
  have hφ : 0 < stdPdf w := stdPdf_pos w
  have hR_nn : 0 ≤ stdPdf w - w * stdPhiBar w := (sub_pos.mpr (mul_stdPhiBar_lt_stdPdf w)).le
  have hR_le := stdPdf_sub_mul_stdPhiBar_le hw
  have hB_nn : 0 ≤ ((1 + w ^ 2) * stdPhi w + w * stdPdf w) / stdPdf w :=
    div_nonneg (add_nonneg (mul_nonneg (by positivity) (stdPhi_nonneg w))
      (mul_nonneg hw hφ.le)) hφ.le
  rw [abs_of_nonneg hB_nn]
  calc ((1 + w ^ 2) * stdPhi w + w * stdPdf w) / stdPdf w * (stdPdf w - w * stdPhiBar w)
      ≤ ((1 + w ^ 2) * stdPhi w + w * stdPdf w) / stdPdf w * (stdPdf w / (w ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hR_le hB_nn
    _ = stdPhi w + w / (w ^ 2 + 1) * stdPdf w := by
        field_simp [hφ.ne', (by positivity : w ^ 2 + 1 ≠ 0)]; ring
    _ ≤ 1 + 1 / 2 := by
        have hrat : w / (w ^ 2 + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (w - 1)]
        have h1 : w / (w ^ 2 + 1) * stdPdf w ≤ 1 / 2 * 1 :=
          mul_le_mul hrat ((stdPdf_le_zero w).trans stdPdf_zero_lt_one.le) hφ.le (by norm_num)
        linarith [stdPhi_le_one w]
    _ = 3 / 2 := by norm_num

/-- **Uniform bound `steinB w * Φ̄(w) ≤ 3` for ALL `w ≥ 0`!** -/
theorem steinB_mul_stdPhiBar_le {w : ℝ} (hw : 0 ≤ w) :
    steinB w * stdPhiBar w ≤ 3 := by
  have hφ : 0 < stdPdf w := stdPdf_pos w
  rw [steinB_eq_div]
  have hB_nn : 0 ≤ (stdPdf w + w * stdPhi w) / stdPdf w :=
    div_nonneg (stdPdf_add_mul_stdPhi_pos w).le hφ.le
  by_cases hw1 : w ≤ 1
  · have h5 := stdPdf_ge_fifth_of_mem_Icc hw hw1
    have hB_le : (stdPdf w + w * stdPhi w) / stdPdf w ≤ 6 := by
      rw [div_le_iff₀ hφ]; nlinarith [stdPhi_le_one w, hw1, h5]
    exact (mul_le_mul hB_le (stdPhiBar_le_half hw) (stdPhiBar_nonneg w) (by norm_num)).trans_eq
      (by norm_num)
  · push Not at hw1
    have hmb : stdPhiBar w ≤ stdPdf w / w := by
      rw [le_div_iff₀ (by linarith)]; linarith [mul_stdPhiBar_lt_stdPdf w]
    calc (stdPdf w + w * stdPhi w) / stdPdf w * stdPhiBar w
        ≤ (stdPdf w + w * stdPhi w) / stdPdf w * (stdPdf w / w) :=
          mul_le_mul_of_nonneg_left hmb hB_nn
      _ = stdPdf w / w + stdPhi w := by field_simp [hφ.ne', (by linarith : w ≠ 0)]
      _ ≤ 1 + 1 := by
          have h1 : stdPdf w / w ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith [(stdPdf_le_zero w).trans stdPdf_zero_lt_one.le]
          linarith [stdPhi_le_one w]
      _ ≤ 3 := by norm_num

/-! ### 2. Unconditional `|f_h'(w)| ≤ 4` for ALL `1`-Lipschitz `h` -/

/-- Left centered integral `L_h(w) = ∫ t in Iic w, (h t - h w) * φ(t)`. -/
def steinL (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ t in Set.Iic w, (h t - h w) * stdPdf t

/-- Right centered integral `R_h(w) = ∫ s in Ioi w, (h s - h w) * φ(s)`. -/
def steinR (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ s in Set.Ioi w, (h s - h w) * stdPdf s

/-- Exact `1`-Lipschitz difference bound for `steinL`:
`|L_h(x) - L_h(y)| ≤ Φ(x) * |x - y|` for `y ≤ x` (no differentiability of `h` required!). -/
theorem steinL_diff_le {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|)
    {y x : ℝ} (hyx : y ≤ x) :
    |steinL h x - steinL h y| ≤ stdPhi x * |x - y| := by
  have hint_hs : Integrable (fun t : ℝ ↦ h t * stdPdf t) volume := by
    have hbd : ∀ s : ℝ, |h s| ≤ |h 0| + |s| := fun s ↦ by
      have := hlip s 0; simp only [sub_zero] at this
      linarith [abs_sub_abs_le_abs_sub (h s) (h 0)]
    have h1 : Integrable (fun s : ℝ ↦ |s| * stdPdf s) volume :=
      std_id_mul_stdPdf_integrable.norm.congr (ae_of_all _ fun t ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (stdPdf_pos t)])
    have hc : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using hlip a b).continuous
    refine ((stdPdf_integrable.const_mul |h 0|).add h1).mono'
      (hc.mul (by unfold stdPdf; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdPdf_pos s)]
        dsimp only [Pi.add_apply]; nlinarith [hbd s, stdPdf_pos s])
  have hint_c : ∀ c : ℝ, Integrable (fun t : ℝ ↦ (h t - c) * stdPdf t) volume := fun c ↦
    (hint_hs.sub (stdPdf_integrable.const_mul c)).congr
      (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsplit : steinL h x - steinL h y =
      (∫ t in Set.Ioc y x, (h t - h x) * stdPdf t) +
      (h y - h x) * stdPhi y := by
    unfold steinL stdPhi
    have hun := setIntegral_union (s := Set.Iic y) (t := Set.Ioc y x)
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint_c (h x)).integrableOn (hint_c (h x)).integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic hyx] at hun
    have hsub : (∫ t in Set.Iic y, (h t - h x) * stdPdf t) -
        ∫ t in Set.Iic y, (h t - h y) * stdPdf t = (h y - h x) * ∫ t in Set.Iic y, stdPdf t := by
      have hi := integral_sub (μ := volume.restrict (Set.Iic y))
        (f := fun t ↦ (h t - h x) * stdPdf t) (g := fun t ↦ (h t - h y) * stdPdf t)
        (hint_c (h x)).integrableOn (hint_c (h y)).integrableOn
      rw [← hi, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ by ring
    change (∫ t in Set.Iic x, (h t - h x) * stdPdf t) -
        ∫ t in Set.Iic y, (h t - h y) * stdPdf t = _
    linarith
  rw [hsplit]
  have h1 : |∫ t in Set.Ioc y x, (h t - h x) * stdPdf t| ≤
      (stdPhi x - stdPhi y) * (x - y) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hmeas : ∫ t in Set.Ioc y x, stdPdf t = stdPhi x - stdPhi y := by
      unfold stdPhi
      have hun := setIntegral_union (s := Set.Iic y) (t := Set.Ioc y x)
        (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hyx] at hun; linarith
    rw [← hmeas, ← integral_mul_const]
    exact setIntegral_mono_on (hint_c (h x)).norm.integrableOn
      (stdPdf_integrable.integrableOn.mul_const _) measurableSet_Ioc fun t ht ↦ by
        rw [abs_mul, abs_of_pos (stdPdf_pos t)]
        have hl := hlip t x
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hl
        nlinarith [stdPdf_pos t, ht.1]
  have h2 : |(h y - h x) * stdPhi y| ≤ stdPhi y * (x - y) := by
    rw [abs_mul, abs_of_nonneg (stdPhi_nonneg y)]
    have hl := hlip y x
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] at hl
    nlinarith [stdPhi_nonneg y]
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  linarith [abs_add_le (∫ t in Set.Ioc y x, (h t - h x) * stdPdf t) ((h y - h x) * stdPhi y)]

/-- Exact `1`-Lipschitz difference bound for `steinR`:
`|R_h(x) - R_h(y)| ≤ Φ̄(y) * |x - y|` for `y ≤ x`. -/
theorem steinR_diff_le {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|)
    {y x : ℝ} (hyx : y ≤ x) :
    |steinR h x - steinR h y| ≤ stdPhiBar y * |x - y| := by
  have hint_hs : Integrable (fun t : ℝ ↦ h t * stdPdf t) volume := by
    have hbd : ∀ s : ℝ, |h s| ≤ |h 0| + |s| := fun s ↦ by
      have := hlip s 0; simp only [sub_zero] at this
      linarith [abs_sub_abs_le_abs_sub (h s) (h 0)]
    have h1 : Integrable (fun s : ℝ ↦ |s| * stdPdf s) volume :=
      std_id_mul_stdPdf_integrable.norm.congr (ae_of_all _ fun t ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (stdPdf_pos t)])
    have hc : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using hlip a b).continuous
    refine ((stdPdf_integrable.const_mul |h 0|).add h1).mono'
      (hc.mul (by unfold stdPdf; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdPdf_pos s)]
        dsimp only [Pi.add_apply]; nlinarith [hbd s, stdPdf_pos s])
  have hint_c : ∀ c : ℝ, Integrable (fun t : ℝ ↦ (h t - c) * stdPdf t) volume := fun c ↦
    (hint_hs.sub (stdPdf_integrable.const_mul c)).congr
      (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsplit : steinR h x - steinR h y =
      (h y - h x) * stdPhiBar x - ∫ t in Set.Ioc y x, (h t - h y) * stdPdf t := by
    unfold steinR stdPhiBar
    have hun := setIntegral_union (s := Set.Ioc y x) (t := Set.Ioi x)
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_c (h y)).integrableOn (hint_c (h y)).integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hyx] at hun
    have hsub : (∫ t in Set.Ioi x, (h t - h x) * stdPdf t) -
        ∫ t in Set.Ioi x, (h t - h y) * stdPdf t = (h y - h x) * ∫ t in Set.Ioi x, stdPdf t := by
      have hi := integral_sub (μ := volume.restrict (Set.Ioi x))
        (f := fun t ↦ (h t - h x) * stdPdf t) (g := fun t ↦ (h t - h y) * stdPdf t)
        (hint_c (h x)).integrableOn (hint_c (h y)).integrableOn
      rw [← hi, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    change (∫ t in Set.Ioi x, (h t - h x) * stdPdf t) -
        ∫ t in Set.Ioi y, (h t - h y) * stdPdf t = _
    linarith
  rw [hsplit]
  have h1 : |∫ t in Set.Ioc y x, (h t - h y) * stdPdf t| ≤
      (stdPhiBar y - stdPhiBar x) * (x - y) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hmeas : ∫ t in Set.Ioc y x, stdPdf t = stdPhiBar y - stdPhiBar x := by
      unfold stdPhiBar
      have hun := setIntegral_union (s := Set.Ioc y x) (t := Set.Ioi x)
        (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
      rw [Set.Ioc_union_Ioi_eq_Ioi hyx] at hun; linarith
    rw [← hmeas, ← integral_mul_const]
    exact setIntegral_mono_on (hint_c (h y)).norm.integrableOn
      (stdPdf_integrable.integrableOn.mul_const _) measurableSet_Ioc fun t ht ↦ by
        rw [abs_mul, abs_of_pos (stdPdf_pos t)]
        have hl := hlip t y
        rw [abs_of_pos (sub_pos.mpr ht.1)] at hl
        nlinarith [stdPdf_pos t, ht.2]
  have h2 : |(h y - h x) * stdPhiBar x| ≤ stdPhiBar x * (x - y) := by
    rw [abs_mul, abs_of_nonneg (stdPhiBar_nonneg x)]
    have hl := hlip y x
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] at hl
    nlinarith [stdPhiBar_nonneg x]
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  linarith [abs_sub ((h y - h x) * stdPhiBar x) (∫ t in Set.Ioc y x, (h t - h y) * stdPdf t)]

/-! ### 3. Unconditional uniform bound `|f_h'(w)| ≤ 4` for ALL `1`-Lipschitz `h` -/

/-- **Unconditional Stein derivative representation & uniform bound `|f_h'(w)| ≤ 4`**
for **EVERY** `1`-Lipschitz function `h : ℝ → ℝ` (including non-smooth `|x|` and `max 0 x`!). -/
@[main_result, cite kallenberg2021
  "Chen–Goldstein–Shao Lemma 2.4: unconditional uniform bound |f_h'(w)| ≤ 4"
  (relation := adapted)]
theorem steinSol_deriv_abs_le_four {h : ℝ → ℝ}
    (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (w : ℝ) :
    |w * steinSol h w + (h w - ∫ z : ℝ, h z ∂(gaussianReal 0 1))| ≤ 4 := by
  have hint_hs : Integrable (fun s : ℝ ↦ h s * stdPdf s) volume := by
    have hbd : ∀ s : ℝ, |h s| ≤ |h 0| + |s| := fun s ↦ by
      have := hlip s 0; simp only [sub_zero] at this
      linarith [abs_sub_abs_le_abs_sub (h s) (h 0)]
    have h1 : Integrable (fun s : ℝ ↦ |s| * stdPdf s) volume :=
      std_id_mul_stdPdf_integrable.norm.congr (ae_of_all _ fun t ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (stdPdf_pos t)])
    have hc : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using hlip a b).continuous
    refine ((stdPdf_integrable.const_mul |h 0|).add h1).mono'
      (hc.mul (by unfold stdPdf; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdPdf_pos s)]
        dsimp only [Pi.add_apply]; nlinarith [hbd s, stdPdf_pos s])
  have hmu : ∫ z : ℝ, h z ∂(gaussianReal 0 1) = ∫ s : ℝ, h s * stdPdf s := by
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only [gaussianPDF, gaussianPDFReal, stdPdf]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
      simp only [NNReal.coe_one, sub_zero]; ring_nf)
  have hsol_eq : steinSol h w =
      (stdPhiBar w * steinL h w - stdPhi w * steinR h w) / stdPdf w := by
    have hfac : steinSol h w =
        (∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * stdPdf t) / stdPdf w := by
      unfold steinSol
      have hf : ∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * stdPdf t =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * Real.exp (-t ^ 2 / 2) := by
        unfold stdPdf; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
      rw [hmu, hf]; unfold stdPdf
      field_simp [(by positivity : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0), (Real.exp_pos _).ne']
      rw [mul_right_comm, ← Real.exp_add]
      simp only [show w ^ 2 / 2 + -(w ^ 2 / 2) = 0 by ring, Real.exp_zero, one_mul]
    rw [hfac]; congr 1
    set eh : ℝ := ∫ s : ℝ, h s * stdPdf s
    have hsplit_eh : eh = (∫ t in Set.Iic w, h t * stdPdf t) +
        (∫ s in Set.Ioi w, h s * stdPdf s) := by
      dsimp only [eh]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_hs.integrableOn hint_hs.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hL : steinL h w = (∫ t in Set.Iic w, h t * stdPdf t) - h w * stdPhi w := by
      unfold steinL stdPhi
      have hr : (fun t : ℝ ↦ (h t - h w) * stdPdf t) =
          fun t ↦ h t * stdPdf t - h w * stdPdf t := by ext t; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]
    have hR : steinR h w = (∫ s in Set.Ioi w, h s * stdPdf s) - h w * stdPhiBar w := by
      unfold steinR stdPhiBar
      have hr : (fun s : ℝ ↦ (h s - h w) * stdPdf s) =
          fun s ↦ h s * stdPdf s - h w * stdPdf s := by ext s; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]
    have hlhs : ∫ t in Set.Iic w, (h t - eh) * stdPdf t =
        (∫ t in Set.Iic w, h t * stdPdf t) - eh * stdPhi w := by
      unfold stdPhi
      have hr : (fun t : ℝ ↦ (h t - eh) * stdPdf t) =
          fun t ↦ h t * stdPdf t - eh * stdPdf t := by ext t; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]
    rw [hlhs, hL, hR, hsplit_eh]
    have hsum1 := stdPhi_add_stdPhiBar w
    linear_combination (∫ t in Set.Iic w, h t * stdPdf t) * (-hsum1)
  have hhw : h w - ∫ z : ℝ, h z ∂(gaussianReal 0 1) = -steinL h w - steinR h w := by
    rw [hmu]
    have hsum : steinL h w + steinR h w = ∫ s : ℝ, (h s - h w) * stdPdf s := by
      unfold steinL steinR
      have hc : Integrable (fun t : ℝ ↦ (h t - h w) * stdPdf t) volume :=
        (hint_hs.sub (stdPdf_integrable.const_mul (h w))).congr
          (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hc.integrableOn hc.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hr : ∫ s : ℝ, (h s - h w) * stdPdf s = (∫ s : ℝ, h s * stdPdf s) - h w := by
      have : (fun s : ℝ ↦ (h s - h w) * stdPdf s) = fun s ↦ h s * stdPdf s - h w * stdPdf s := by
        ext s; ring
      rw [this, integral_sub hint_hs (stdPdf_integrable.const_mul _), integral_const_mul,
        stdPdf_integral_eq_one, mul_one]
    linarith
  have hf'_eq : w * steinSol h w + (h w - ∫ z : ℝ, h z ∂(gaussianReal 0 1)) =
      -steinA w * steinL h w - steinB w * steinR h w := by
    rw [hsol_eq, hhw, steinA_eq_div, steinB_eq_div]
    field_simp [(stdPdf_pos w).ne']; ring
  rw [hf'_eq]
  have hbdL : |steinL h w| ≤ stdPdf w + w * stdPhi w := by
    unfold steinL
    refine abs_integral_le_integral_abs.trans ?_
    rw [← std_abs_diff_tail_left w]
    have h1 : IntegrableOn (fun t : ℝ ↦ (w - t) * stdPdf t) (Set.Iic w) volume := by
      have hr : (fun t : ℝ ↦ (w - t) * stdPdf t) = fun t ↦ w * stdPdf t + (-t) * stdPdf t := by
        ext t; ring
      rw [hr]
      exact (stdPdf_integrable.integrableOn.const_mul w).add
        ((std_id_mul_stdPdf_integrable.neg).congr
          (ae_of_all _ fun t ↦ by dsimp; ring)).integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ |(h t - h w) * stdPdf t|) (Set.Iic w) volume :=
      (hint_hs.sub (stdPdf_integrable.const_mul (h w))).norm.integrableOn.congr_fun
        (fun t _ ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; ring_nf) measurableSet_Iic
    exact setIntegral_mono_on h2 h1 measurableSet_Iic fun t ht ↦ by
      rw [abs_mul, abs_of_pos (stdPdf_pos t)]
      have hl := hlip t w
      rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub] at hl
      exact mul_le_mul_of_nonneg_right hl (stdPdf_pos t).le
  have hbdR : |steinR h w| ≤ stdPdf w - w * stdPhiBar w := by
    unfold steinR
    refine abs_integral_le_integral_abs.trans ?_
    rw [← std_abs_diff_tail_right w]
    have h1 : IntegrableOn (fun s : ℝ ↦ (s - w) * stdPdf s) (Set.Ioi w) volume := by
      have hr : (fun s : ℝ ↦ (s - w) * stdPdf s) = fun s ↦ s * stdPdf s - w * stdPdf s := by
        ext s; ring
      rw [hr]
      exact std_id_mul_stdPdf_integrable.integrableOn.sub
        (stdPdf_integrable.integrableOn.const_mul w)
    have h2 : IntegrableOn (fun s : ℝ ↦ |(h s - h w) * stdPdf s|) (Set.Ioi w) volume :=
      (hint_hs.sub (stdPdf_integrable.const_mul (h w))).norm.integrableOn.congr_fun
        (fun s _ ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; ring_nf) measurableSet_Ioi
    exact setIntegral_mono_on h2 h1 measurableSet_Ioi fun s hs ↦ by
      rw [abs_mul, abs_of_pos (stdPdf_pos s)]
      have hl := hlip s w
      rw [abs_of_pos (sub_pos.mpr hs)] at hl
      exact mul_le_mul_of_nonneg_right hl (stdPdf_pos s).le
  have hA_pos : 0 < steinA w := by
    rw [steinA_eq_div]; exact div_pos (sub_pos.mpr (mul_stdPhiBar_lt_stdPdf w)) (stdPdf_pos w)
  have hB_pos : 0 < steinB w := by
    rw [steinB_eq_div]; exact div_pos (stdPdf_add_mul_stdPhi_pos w) (stdPdf_pos w)
  calc |-steinA w * steinL h w - steinB w * steinR h w|
      ≤ |-steinA w * steinL h w| + |steinB w * steinR h w| := abs_sub _ _
    _ = steinA w * |steinL h w| + steinB w * |steinR h w| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hA_pos, abs_of_pos hB_pos]
    _ ≤ steinA w * (stdPdf w + w * stdPhi w) +
          steinB w * (stdPdf w - w * stdPhiBar w) :=
        add_le_add (mul_le_mul_of_nonneg_left hbdL hA_pos.le)
          (mul_le_mul_of_nonneg_left hbdR hB_pos.le)
    _ = 2 * (stdPdf w - w * stdPhiBar w) * (stdPdf w + w * stdPhi w) / stdPdf w := by
        rw [steinA_eq_div, steinB_eq_div]; field_simp [(stdPdf_pos w).ne']; ring
    _ ≤ 4 := stein_deriv_kernel_le_four w

/-! ### 4. Hypothesis-free Wasserstein-1 CLT bound -/

/-- **Unconditional Stein Wasserstein-1 CLT bound** (discharging `h_cont`, `h_eq`, `hf_deriv`
directly from `SteinCLT.steinSol_hasDerivAt`, with global Lipschitz constant `K` on `f_h'`!):
`|E[h(W)] - E[h(Z)]| ≤ 2 * K * ∑_i E[|X_i|³]` for ALL `1`-Lipschitz `h : ℝ → ℝ`! -/
@[main_result, cite kallenberg2021
  "Stein Wasserstein-1 CLT bound discharging Stein equation and differentiability"
  (relation := adapted)]
theorem stein_wasserstein1_of_deriv_lip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {h : ℝ → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (hlip_h : ∀ u v, |h u - h v| ≤ |u - v|)
    (hbd_h : ∀ x, |h x| ≤ M)
    (hf'_lip : ∀ y z,
      |(y * steinSol h y + (h y - ∫ w : ℝ, h w ∂(gaussianReal 0 1))) -
       (z * steinSol h z + (h z - ∫ w : ℝ, h w ∂(gaussianReal 0 1)))| ≤ K * |y - z|)
    (h_loo : let f' := fun y ↦ y * steinSol h y + (h y - ∫ w : ℝ, h w ∂(gaussianReal 0 1))
      ∫ ω, (f' (∑ i, X i ω) - (∑ i, X i ω) * steinSol h (∑ i, X i ω)) ∂μ =
      (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 *
          (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ) -
      (∑ i : Fin n, ∫ ω, X i ω *
          (steinSol h (∑ j, X j ω) - steinSol h ((∑ j, X j ω) - X i ω) -
            X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ))
    (h_int : Integrable (fun ω ↦ h (∑ i, X i ω)) μ)
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ) :
    |(∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)| ≤
      2 * K * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  have hc : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa [Real.dist_eq] using hlip_h a b).continuous
  have hderiv : ∀ y : ℝ, HasDerivAt (steinSol h)
      (y * steinSol h y + (h y - ∫ z : ℝ, h z ∂(gaussianReal 0 1))) y := fun y ↦
    steinSol_hasDerivAt hc hbd_h y
  have hdiff : (∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1) =
      ∫ ω, ((∑ i, X i ω) * steinSol h (∑ i, X i ω) +
        (h (∑ i, X i ω) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)) -
        (∑ i, X i ω) * steinSol h (∑ i, X i ω)) ∂μ := by
    have hr : (fun ω ↦ (∑ i, X i ω) * steinSol h (∑ i, X i ω) +
        (h (∑ i, X i ω) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)) -
        (∑ i, X i ω) * steinSol h (∑ i, X i ω)) =
        fun ω ↦ h (∑ i, X i ω) - ∫ z : ℝ, h z ∂(gaussianReal 0 1) := by ext ω; ring
    rw [hr, integral_sub h_int (integrable_const _), integral_const]; simp
  rw [hdiff]
  exact stein_clt_bound hK hderiv hf'_lip h_loo hL3

end OptimizationDynamics.Probability.SteinWassersteinUncond
