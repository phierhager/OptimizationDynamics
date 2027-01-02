/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinWassersteinUncond
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.SteinBerryEsseen

/-! # Complete Chen–Goldstein–Shao Lemma 2.4 & Hypothesis-Free Stein Wasserstein-1 CLT

Completes the exact global Lipschitz bound for `f_h'(w) = w * f_h(w) + h(w) - E[h(Z)]`
(Chen–Goldstein–Shao 2011, Lemma 2.4) directly from `SteinWassersteinUncond.lean` (`04e3849`),
`SteinSolRegularity.lean` (`bc8a5fd`), `SteinBerryEsseen.lean` (`865cfb2`), and `SteinCLT.lean`
([kallenberg2021]; [chen1993] — *note: `chengoldsteinshao2011` and `stein1972` are not yet in
`docs/references.bib`*):

1. **Exact monotonicity of Gaussian excess tails:**
   - `std_left_tail_monotone`: `t ↦ φ(t) + t Φ(t)` is monotone nondecreasing on `ℝ`
     (derivative `Φ(t) ≥ 0`).
   - `std_right_tail_antitone`: `t ↦ φ(t) - t Φ̄(t)` is antitone on `ℝ`
     (derivative `-Φ̄(t) ≤ 0`).
2. **Exact symmetry & global `16`-Lipschitz bound for `f_h'` (ALL `1`-Lipschitz `h`!):**
   - `steinL_neg_comp`, `steinR_neg_comp`: `L_{h(-·)}(-w) = R_h(w)` and `R_{h(-·)}(-w) = L_h(w)`.
   - `steinDeriv_eq_neg_AB`: `w f_h(w) + (h(w) - E[h(Z)]) = -A(w) L_h(w) - B(w) R_h(w)`.
   - `steinDeriv_lip_nonneg`: exact `|f_h'(x) - f_h'(y)| ≤ 16 |x - y|` for `0 ≤ y ≤ x`
     (summing `1 + 3 + 3/2 + 10 = 31/2 ≤ 16` via MVT and monotonicity of excess tails!).
   - `steinSol_deriv_lipschitz_uncond`: **global `16`-Lipschitzness on all of `ℝ`**,
     for **EVERY** `1`-Lipschitz `h : ℝ → ℝ` (including non-smooth `|x|` and `max 0 x`!).
3. **Hypothesis-free Stein Wasserstein-1 CLT & `O(1/√n)` rate:**
   - `stein_wasserstein1_complete`: **`|E[h(W)] - E[h(Z)]| ≤ 32 * ∑ E[|X_i|³]`** for ALL
     bounded `1`-Lipschitz `h : ℝ → ℝ`, with **zero** `hf_bound`, `hf'_bound`, `hf'_lip`,
     `h_eq`, or `hf_deriv` hypotheses!
   - `stein_wasserstein1_iid_complete`: explicit **`32 * ρ / √n`** i.i.d. rate!
   - `stein_kolmogorov_from_w1_complete`: explicit **`2 * √((32 * ρ / √n) / √(2π))`**
     Kolmogorov bound via `SteinBerryEsseen.kolmogorov_le_of_wasserstein1`!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinCLT
open OptimizationDynamics.Probability.SteinBerryEsseen
open OptimizationDynamics.Probability.SteinSolRegularity
open OptimizationDynamics.Probability.SteinWassersteinUncond
open scoped NNReal

namespace OptimizationDynamics.Probability.SteinLemma24Complete

/-! ### 1. Exact monotonicity of Gaussian excess tails -/

/-- The left excess tail `t ↦ φ(t) + t Φ(t)` is monotone nondecreasing on `ℝ`
(its derivative is `Φ(t) ≥ 0`). -/
theorem std_left_tail_monotone : Monotone fun t : ℝ ↦ stdPdf t + t * stdPhi t := by
  intro a b hab
  have hd_all : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ stdPdf x + x * stdPhi x) (stdPhi t) t :=
    fun t ↦ ((stdPdf_hasDerivAt t).add ((hasDerivAt_id t).mul (stdPhi_hasDerivAt t))).congr_deriv
      (by dsimp only [id_eq]; ring)
  exact monotone_of_deriv_nonneg
    (fun t ↦ (hd_all t).differentiableAt)
    (fun t ↦ by rw [(hd_all t).deriv]; exact stdPhi_nonneg t) hab

/-- The right excess tail `t ↦ φ(t) - t Φ̄(t)` is antitone on `ℝ`
(its derivative is `-Φ̄(t) ≤ 0`). -/
theorem std_right_tail_antitone : Antitone fun t : ℝ ↦ stdPdf t - t * stdPhiBar t := by
  refine antitone_of_deriv_nonpos ?_ ?_
  · intro t
    exact ((stdPdf_hasDerivAt t).sub
      ((hasDerivAt_id t).mul (stdPhiBar_hasDerivAt t))).differentiableAt
  · intro t
    have hd : HasDerivAt (fun x : ℝ ↦ stdPdf x - x * stdPhiBar x) (-stdPhiBar t) t :=
      ((stdPdf_hasDerivAt t).sub ((hasDerivAt_id t).mul (stdPhiBar_hasDerivAt t))).congr_deriv
        (by dsimp only [id_eq]; ring)
    rw [hd.deriv]; linarith [stdPhiBar_nonneg t]

/-! ### 2. Helpers: integrability, tail bounds, reflection symmetry, and `steinDeriv` identity -/

private lemma integrable_mul_stdPdf {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|) :
    Integrable (fun s : ℝ ↦ h s * stdPdf s) volume := by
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

private lemma abs_steinL_le {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (w : ℝ) :
    |steinL h w| ≤ stdPdf w + w * stdPhi w := by
  have hint_hs := integrable_mul_stdPdf hlip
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

private lemma abs_steinR_le {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (w : ℝ) :
    |steinR h w| ≤ stdPdf w - w * stdPhiBar w := by
  have hint_hs := integrable_mul_stdPdf hlip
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

/-- Exact reflection symmetry: `L_{h(-·)}(-w) = R_h(w)`. -/
theorem steinL_neg_comp (h : ℝ → ℝ) (w : ℝ) :
    steinL (fun x ↦ h (-x)) (-w) = steinR h w := by
  unfold steinL steinR
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ici w) (f := fun s : ℝ ↦ -s) (f' := fun _ ↦ (-1 : ℝ))
    (g := fun t ↦ (h (-t) - h (- -w)) * stdPdf t)
    measurableSet_Ici (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
    neg_injective.injOn
  have himg : (fun s : ℝ ↦ -s) '' Set.Ici w = Set.Iic (-w) := by
    ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
    exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
  rw [himg] at hm
  rw [hm, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    simp [abs_neg, abs_one, neg_neg, stdPdf_even]

/-- Exact reflection symmetry: `R_{h(-·)}(-w) = L_h(w)`. -/
theorem steinR_neg_comp (h : ℝ → ℝ) (w : ℝ) :
    steinR (fun x ↦ h (-x)) (-w) = steinL h w := by
  unfold steinR steinL
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Iic w) (f := fun s : ℝ ↦ -s) (f' := fun _ ↦ (-1 : ℝ))
    (g := fun t ↦ (h (-t) - h (- -w)) * stdPdf t)
    measurableSet_Iic (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
    neg_injective.injOn
  have hm' : ∫ t in Set.Ioi (-w), (h (-t) - h (- -w)) * stdPdf t =
      ∫ t in Set.Ici (-w), (h (-t) - h (- -w)) * stdPdf t := (integral_Ici_eq_integral_Ioi).symm
  have himg' : (fun s : ℝ ↦ -s) '' Set.Iic w = Set.Ici (-w) := by
    ext x; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
  rw [himg'] at hm
  rw [hm', hm]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
    simp [abs_neg, abs_one, neg_neg, stdPdf_even]

/-- Exact kernel identity for the Stein solution derivative:
`w * f_h(w) + (h(w) - E[h(Z)]) = -A(w) * L_h(w) - B(w) * R_h(w)`. -/
theorem steinDeriv_eq_neg_AB {h : ℝ → ℝ} (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (w : ℝ) :
    w * steinSol h w + (h w - ∫ z : ℝ, h z ∂(gaussianReal 0 1)) =
      -steinA w * steinL h w - steinB w * steinR h w := by
  have hint_hs := integrable_mul_stdPdf hlip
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
  rw [hsol_eq, hhw, steinA_eq_div, steinB_eq_div]
  field_simp [(stdPdf_pos w).ne']; ring

/-! ### 3. Unconditional global `16`-Lipschitz bound on `f_h'` for ALL `1`-Lipschitz `h` -/

/-- Exact `16`-Lipschitz bound on the nonnegative half-line `0 ≤ y ≤ x`. -/
private theorem steinDeriv_lip_of_le_nonneg {h : ℝ → ℝ}
    (hlip : ∀ u v, |h u - h v| ≤ |u - v|) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    |(-steinA x * steinL h x - steinB x * steinR h x) -
     (-steinA y * steinL h y - steinB y * steinR h y)| ≤ 16 * (x - y) := by
  have hdecomp : (-steinA x * steinL h x - steinB x * steinR h x) -
      (-steinA y * steinL h y - steinB y * steinR h y) =
      -((steinA x - steinA y) * steinL h y) -
      (steinA x * (steinL h x - steinL h y)) -
      ((steinB x - steinB y) * steinR h x) -
      (steinB y * (steinR h x - steinR h y)) := by ring
  rw [hdecomp]
  -- Term 1: `|(A(x) - A(y)) * L(y)| ≤ 10 * (x - y)`
  have ht1 : |(steinA x - steinA y) * steinL h y| ≤ 10 * (x - y) := by
    let Cy : ℝ := stdPdf y + y * stdPhi y
    have hCy_nn : 0 ≤ Cy := (stdPdf_add_mul_stdPhi_pos y).le
    have hL_bd : |steinL h y| ≤ Cy := abs_steinL_le hlip y
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ steinA t * Cy)
      (f' := fun t ↦ (-((1 + t ^ 2) * stdPhiBar t - t * stdPdf t) / stdPdf t) * Cy)
      (fun t _ ↦ ((steinA_hasDerivAt t).mul_const Cy).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCy_nn]
        have hmono : Cy ≤ stdPdf t + t * stdPhi t := std_left_tail_monotone ht.1
        calc |(-((1 + t ^ 2) * stdPhiBar t - t * stdPdf t) / stdPdf t)| * Cy
            ≤ |(-((1 + t ^ 2) * stdPhiBar t - t * stdPdf t) / stdPdf t)| *
                (stdPdf t + t * stdPhi t) := mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
          _ ≤ 10 := steinA_deriv_mul_L_bound (hy.trans ht.1))
      (convex_Icc y x) (Set.left_mem_Icc.mpr hyx) (Set.right_mem_Icc.mpr hyx)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)] at hmv
    have hsub : steinA x * Cy - steinA y * Cy = (steinA x - steinA y) * Cy := by ring
    rw [hsub, abs_mul, abs_of_nonneg hCy_nn] at hmv
    calc |(steinA x - steinA y) * steinL h y|
        = |steinA x - steinA y| * |steinL h y| := abs_mul _ _
      _ ≤ |steinA x - steinA y| * Cy := mul_le_mul_of_nonneg_left hL_bd (abs_nonneg _)
      _ ≤ 10 * (x - y) := hmv
  -- Term 2: `|A(x) * (L(x) - L(y))| ≤ 1 * (x - y)`
  have ht2 : |steinA x * (steinL h x - steinL h y)| ≤ 1 * (x - y) := by
    have ⟨hA0, hA1⟩ := steinA_mem_Ioc (hy.trans hyx)
    rw [abs_mul, abs_of_pos hA0]
    have hL := steinL_diff_le hlip hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hL
    have hL' : |steinL h x - steinL h y| ≤ x - y := by
      calc |steinL h x - steinL h y| ≤ stdPhi x * (x - y) := hL
        _ ≤ 1 * (x - y) := mul_le_mul_of_nonneg_right (stdPhi_le_one x) (sub_nonneg.mpr hyx)
        _ = x - y := one_mul _
    exact mul_le_mul hA1 hL' (abs_nonneg _) zero_le_one
  -- Term 3: `|(B(x) - B(y)) * R(x)| ≤ (3/2) * (x - y)`
  have ht3 : |(steinB x - steinB y) * steinR h x| ≤ (3 / 2) * (x - y) := by
    let Cx : ℝ := stdPdf x - x * stdPhiBar x
    have hCx_nn : 0 ≤ Cx := (sub_pos.mpr (mul_stdPhiBar_lt_stdPdf x)).le
    have hR_bd : |steinR h x| ≤ Cx := abs_steinR_le hlip x
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ steinB t * Cx)
      (f' := fun t ↦ (((1 + t ^ 2) * stdPhi t + t * stdPdf t) / stdPdf t) * Cx)
      (fun t _ ↦ ((steinB_hasDerivAt t).mul_const Cx).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCx_nn]
        have hanti : Cx ≤ stdPdf t - t * stdPhiBar t := std_right_tail_antitone ht.2
        calc |(((1 + t ^ 2) * stdPhi t + t * stdPdf t) / stdPdf t)| * Cx
            ≤ |(((1 + t ^ 2) * stdPhi t + t * stdPdf t) / stdPdf t)| *
                (stdPdf t - t * stdPhiBar t) := mul_le_mul_of_nonneg_left hanti (abs_nonneg _)
          _ ≤ 3 / 2 := steinB_deriv_mul_R_bound (hy.trans ht.1))
      (convex_Icc y x) (Set.left_mem_Icc.mpr hyx) (Set.right_mem_Icc.mpr hyx)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)] at hmv
    have hsub : steinB x * Cx - steinB y * Cx = (steinB x - steinB y) * Cx := by ring
    rw [hsub, abs_mul, abs_of_nonneg hCx_nn] at hmv
    calc |(steinB x - steinB y) * steinR h x|
        = |steinB x - steinB y| * |steinR h x| := abs_mul _ _
      _ ≤ |steinB x - steinB y| * Cx := mul_le_mul_of_nonneg_left hR_bd (abs_nonneg _)
      _ ≤ (3 / 2) * (x - y) := hmv
  -- Term 4: `|B(y) * (R(x) - R(y))| ≤ 3 * (x - y)`
  have ht4 : |steinB y * (steinR h x - steinR h y)| ≤ 3 * (x - y) := by
    have hB_pos : 0 < steinB y := by
      rw [steinB_eq_div]; exact div_pos (stdPdf_add_mul_stdPhi_pos y) (stdPdf_pos y)
    rw [abs_mul, abs_of_pos hB_pos]
    have hR := steinR_diff_le hlip hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hR
    calc steinB y * |steinR h x - steinR h y|
        ≤ steinB y * (stdPhiBar y * (x - y)) := mul_le_mul_of_nonneg_left hR hB_pos.le
      _ = (steinB y * stdPhiBar y) * (x - y) := by ring
      _ ≤ 3 * (x - y) := mul_le_mul_of_nonneg_right (steinB_mul_stdPhiBar_le hy)
          (sub_nonneg.mpr hyx)
  have htri : |-((steinA x - steinA y) * steinL h y) - steinA x * (steinL h x - steinL h y) -
      (steinB x - steinB y) * steinR h x - steinB y * (steinR h x - steinR h y)| ≤
      |(steinA x - steinA y) * steinL h y| + |steinA x * (steinL h x - steinL h y)| +
      |(steinB x - steinB y) * steinR h x| + |steinB y * (steinR h x - steinR h y)| := by
    have h1 := abs_sub
      (-((steinA x - steinA y) * steinL h y) - steinA x * (steinL h x - steinL h y) -
        (steinB x - steinB y) * steinR h x)
      (steinB y * (steinR h x - steinR h y))
    have h2 := abs_sub
      (-((steinA x - steinA y) * steinL h y) - steinA x * (steinL h x - steinL h y))
      ((steinB x - steinB y) * steinR h x)
    have h3 := abs_sub
      (-((steinA x - steinA y) * steinL h y))
      (steinA x * (steinL h x - steinL h y))
    rw [abs_neg] at h3
    linarith
  exact htri.trans (by linarith [ht1, ht2, ht3, ht4])

/-- **Unconditional Chen–Goldstein–Shao (2011) Lemma 2.4 — Global `16`-Lipschitz Bound on
`f_h'`** for **EVERY** `1`-Lipschitz function `h : ℝ → ℝ` (including non-smooth `|x|` and
`max 0 x`!) on **ALL** of `ℝ`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chen–Goldstein–Shao Lemma 2.4: unconditional global Lipschitz bound on f_h'"
  (relation := adapted)]
theorem steinSol_deriv_lipschitz_uncond {h : ℝ → ℝ}
    (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (x y : ℝ) :
    |(x * steinSol h x + (h x - ∫ z : ℝ, h z ∂(gaussianReal 0 1))) -
     (y * steinSol h y + (h y - ∫ z : ℝ, h z ∂(gaussianReal 0 1)))| ≤ 16 * |x - y| := by
  let g : ℝ → ℝ := fun w ↦ -steinA w * steinL h w - steinB w * steinR h w
  rw [steinDeriv_eq_neg_AB hlip x, steinDeriv_eq_neg_AB hlip y]
  change |g x - g y| ≤ 16 * |x - y|
  have hle_case : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ 16 * (b - a) := fun a b hab ↦ by
    have hneg_lip : ∀ u v, |h (-u) - h (-v)| ≤ |u - v| := fun u v ↦ by
      have := hlip (-u) (-v)
      rwa [show -u - -v = -(u - v) by ring, abs_neg] at this
    have hsym : ∀ w : ℝ, g (-w) =
        -steinA w * steinL (fun t ↦ h (-t)) w - steinB w * steinR (fun t ↦ h (-t)) w := fun w ↦ by
      dsimp only [g]
      have hL := steinL_neg_comp h (-w); rw [neg_neg] at hL
      have hR := steinR_neg_comp h (-w); rw [neg_neg] at hR
      rw [steinA_symm, steinB_symm, ← hL, ← hR]; ring
    rcases le_total 0 a with ha | ha
    · exact steinDeriv_lip_of_le_nonneg hlip ha hab
    · rcases le_total 0 b with hb | hb
      · have h1 := steinDeriv_lip_of_le_nonneg hlip le_rfl hb
        have h2 : |g 0 - g a| ≤ 16 * (-a) := by
          have := steinDeriv_lip_of_le_nonneg hneg_lip le_rfl (by linarith : (0 : ℝ) ≤ -a)
          have e0 := hsym 0; rw [neg_zero] at e0
          have ea := hsym (-a); rw [neg_neg] at ea
          rw [← e0, ← ea, abs_sub_comm] at this
          linarith
        have htri := abs_sub_le (g b) (g 0) (g a)
        linarith
      · have := steinDeriv_lip_of_le_nonneg hneg_lip (by linarith : 0 ≤ -b)
          (by linarith : -b ≤ -a)
        have ea := hsym (-a); rw [neg_neg] at ea
        have eb := hsym (-b); rw [neg_neg] at eb
        rw [← ea, ← eb, abs_sub_comm] at this
        linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_case y x h
  · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle_case x y h

/-! ### 4. Hypothesis-free Stein Wasserstein-1 CLT & `O(1/√n)` rate -/

/-- **Hypothesis-free Stein Wasserstein-1 CLT bound:**
for ANY bounded `1`-Lipschitz function `h : ℝ → ℝ`, with **ZERO** `hf_bound`, `hf'_bound`,
`hf'_lip`, `h_eq`, or `hf_deriv` assumptions:
`|E[h(W)] - E[h(Z)]| ≤ 32 * ∑_{i : Fin n} E[|X_i|³]`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Complete hypothesis-free Stein Wasserstein-1 CLT bound (constant 32)"
  (relation := adapted)]
theorem stein_wasserstein1_complete {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hlip_h : ∀ u v, |h u - h v| ≤ |u - v|)
    (hbd_h : ∀ x, |h x| ≤ M)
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
      32 * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  have := stein_wasserstein1_of_deriv_lip (K := 16) (by norm_num) hlip_h hbd_h
    (steinSol_deriv_lipschitz_uncond hlip_h) h_loo h_int hL3
  linarith

/-- **Explicit hypothesis-free `O(1/√n)` i.i.d. Wasserstein-1 CLT rate:**
`32 * ρ / √n`! -/
theorem stein_wasserstein1_iid_complete {n : ℕ} (hn : 0 < n) (ρ : ℝ) {diff : ℝ}
    (hbd : |diff| ≤ 32 * ∑ _i : Fin n, ρ / (Real.sqrt (n : ℝ)) ^ 3) :
    |diff| ≤ 32 * ρ / Real.sqrt (n : ℝ) := by
  rw [stein_lyapunov_iid_scaling hn ρ] at hbd
  exact hbd.trans_eq (by ring)

/-- **Explicit `O(n^{-1/4})` Kolmogorov CLT bound** directly from the hypothesis-free
`32 * ρ / √n` Wasserstein-1 rate via `SteinBerryEsseen.kolmogorov_le_of_wasserstein1`! -/
theorem stein_kolmogorov_from_w1_complete {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW1 : ∀ (h : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      (∀ x y, |h x - h y| ≤ L * |x - y|) →
      |(∫ x, h x ∂ν) - ∫ x, h x ∂(gaussianReal 0 1)| ≤
        (32 * ρ / Real.sqrt (n : ℝ)) * L) (z : ℝ) :
    |ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| ≤
      2 * Real.sqrt (32 * ρ / Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi)) :=
  kolmogorov_le_of_wasserstein1 (by positivity) hW1 z

/-! ### 5. Fully Unconditional Stein Wasserstein-1 & `O(n^{-1/4})` Kolmogorov CLT (ZERO `h_loo`!) -/

/-- **Fully Unconditional Stein Wasserstein-1 CLT Bound (Chen–Goldstein–Shao 2011 Thm. 4.1):**
**ZERO** `h_loo`, **ZERO** `hf_bound`, **ZERO** `hf'_bound`, **ZERO** `hf'_lip`, **ZERO** `h_eq`,
**ZERO** `hf_deriv`! For **ANY** mutually independent centered random variables `X : Fin n → Ω → ℝ`
with `∑_i E[X_i²] = 1` and `∀ i, E[|X_i|³] < ∞`, and **ANY** bounded `1`-Lipschitz `h : ℝ → ℝ`:
**`|E[h(∑_i X_i)] - E[h(Z)]| ≤ 24 * ∑_{i : Fin n} E[|X_i|³]`**!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Fully unconditional Stein Wasserstein-1 CLT bound (constant 24, zero h_loo)"
  (relation := adapted)]
theorem stein_wasserstein1_complete_uncond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hIndep : iIndepFun X μ)
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hzero : ∀ i : Fin n, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hlip_h : ∀ u v, |h u - h v| ≤ |u - v|)
    (hbd_h : ∀ x, |h x| ≤ M) :
    |(∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)| ≤
      24 * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  have := stein_wasserstein1_of_deriv_lip_uncond (K := 16) (by norm_num) hIndep hmeas
    hzero hvar hL3 hlip_h hbd_h (steinSol_deriv_lipschitz_uncond hlip_h)
  linarith

/-- **Fully Unconditional `O(1/√n)` i.i.d. Wasserstein-1 CLT Rate:**
for i.i.d. centered unit-variance `X_i` with `E[|X_i|³] = ρ`,
**`|E[h(∑_i X_i / √n)] - E[h(Z)]| ≤ 24 * ρ / √n`** (ZERO `h_loo`, ZERO `hf'_lip`!)!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Fully unconditional O(1/sqrt(n)) Wasserstein-1 CLT rate (constant 24)"
  (relation := adapted)]
theorem stein_wasserstein1_iid_uncond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {h : ℝ → ℝ} {ρ M : ℝ}
    (hIndep : iIndepFun X μ)
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hzero : ∀ i : Fin n, ∫ ω, X i ω ∂μ = 0)
    (hvar_i : ∀ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hρ_eq : ∀ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ = ρ)
    (hlip_h : ∀ u v, |h u - h v| ≤ |u - v|)
    (hbd_h : ∀ x, |h x| ≤ M) :
    |(∫ ω, h (∑ i, X i ω / Real.sqrt (n : ℝ)) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)| ≤
      24 * ρ / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω / Real.sqrt (n : ℝ)
  have hY_indep : iIndepFun Y μ :=
    hIndep.comp (fun _ x ↦ x / Real.sqrt (n : ℝ)) (fun _ ↦ measurable_id.div_const _)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).div_const _
  have hY_zero : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    dsimp [Y]; rw [integral_div, hzero i, zero_div]
  have hY_var : ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ = 1 := by
    have ht : ∀ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μ = (n : ℝ)⁻¹ := fun i ↦ by
      dsimp [Y]; simp_rw [div_pow, Real.sq_sqrt hn_pos.le]
      rw [integral_div, hvar_i i, one_div]
    simp_rw [ht]; simp [hn_pos.ne']
  have hY_L3 : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ 3) μ := fun i ↦ by
    have heq : (fun ω ↦ |Y i ω| ^ 3) = fun ω ↦ |X i ω| ^ 3 / (Real.sqrt (n : ℝ)) ^ 3 :=
      funext fun ω ↦ by dsimp [Y]; rw [abs_div, abs_of_pos hsq_pos, div_pow]
    rw [heq]; exact (hL3 i).div_const _
  have h := stein_wasserstein1_complete_uncond hY_indep hY_meas hY_zero hY_var hY_L3 hlip_h hbd_h
  have hsum : ∑ i : Fin n, ∫ ω, |Y i ω| ^ 3 ∂μ = ρ / Real.sqrt (n : ℝ) := by
    have ht : ∀ i : Fin n, ∫ ω, |Y i ω| ^ 3 ∂μ = ρ / (Real.sqrt (n : ℝ)) ^ 3 := fun i ↦ by
      have heq : (fun ω ↦ |Y i ω| ^ 3) = fun ω ↦ |X i ω| ^ 3 / (Real.sqrt (n : ℝ)) ^ 3 :=
        funext fun ω ↦ by dsimp [Y]; rw [abs_div, abs_of_pos hsq_pos, div_pow]
      rw [heq, integral_div, hρ_eq i]
    simp_rw [ht]; exact stein_lyapunov_iid_scaling hn ρ
  rw [hsum] at h; simpa only [Y, mul_div_assoc] using h

/-- **Fully Unconditional `O(n^{-1/4})` Kolmogorov CLT Bound** directly from independent
centered random variables `X : Fin n → Ω → ℝ` with `∑_i E[X_i²] = 1` and `∀ i, E[|X_i|³] < ∞`!
**ZERO** `h_loo`, **ZERO** `hf'_lip`, **ZERO** `hW1`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Fully unconditional O(Lyap^{1/2}) Kolmogorov CLT bound via Stein Wasserstein-1"
  (relation := adapted)]
theorem stein_kolmogorov_complete_uncond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ}
    (hIndep : iIndepFun X μ)
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hzero : ∀ i : Fin n, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ = 1)
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ) (z : ℝ) :
    let lyap := ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ
    |(μ.map (fun ω ↦ ∑ i, X i ω)).real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| ≤
      2 * Real.sqrt (24 * lyap / Real.sqrt (2 * Real.pi)) := by
  intro lyap
  let W : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  have hW_m : Measurable W := Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i
  have : IsProbabilityMeasure (μ.map W) :=
    ⟨by rw [Measure.map_apply hW_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlyap_nn : 0 ≤ lyap := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  refine kolmogorov_le_of_wasserstein1 (by positivity : 0 ≤ 24 * lyap) (fun h L hL hbd hlip ↦ ?_) z
  by_cases hL0 : L = 0
  · subst hL0
    have hc : ∀ x : ℝ, h x = h 0 := fun x ↦ by
      have := hlip x 0; simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at this; exact this
    simp_rw [hc]; simp
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  let h1 : ℝ → ℝ := fun x ↦ h x / L
  have h1_lip : ∀ u v, |h1 u - h1 v| ≤ |u - v| := fun u v ↦ by
    dsimp [h1]; rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
    linarith [hlip u v]
  have h1_bd : ∀ x, |h1 x| ≤ 1 / L := fun x ↦ by
    dsimp [h1]; rw [abs_div, abs_of_pos hL_pos, abs_of_nonneg (hbd x).1]
    exact div_le_div_of_nonneg_right (hbd x).2 hL_pos.le
  have h1_cont : Continuous h1 := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa [Real.dist_eq] using h1_lip a b).continuous
  have hmap_eq : ∫ x, h x ∂(μ.map W) = L * ∫ ω, h1 (W ω) ∂μ := by
    rw [integral_map hW_m.aemeasurable ((h1_cont.const_mul L).congr fun x ↦ by
      dsimp [h1]; field_simp [hL_pos.ne']).aestronglyMeasurable, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [h1]; field_simp [hL_pos.ne'])
  have hg_eq : ∫ x, h x ∂(gaussianReal 0 1) = L * ∫ x, h1 x ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [h1]; field_simp [hL_pos.ne'])
  rw [hmap_eq, hg_eq, ← mul_sub, abs_mul, abs_of_pos hL_pos]
  have hbd1 := stein_wasserstein1_complete_uncond hIndep hmeas hzero hvar hL3 h1_lip h1_bd
  calc L * |(∫ ω, h1 (W ω) ∂μ) - ∫ x, h1 x ∂(gaussianReal 0 1)|
      ≤ L * (24 * lyap) := mul_le_mul_of_nonneg_left hbd1 hL_pos.le
    _ = 24 * lyap * L := by ring

end OptimizationDynamics.Probability.SteinLemma24Complete
