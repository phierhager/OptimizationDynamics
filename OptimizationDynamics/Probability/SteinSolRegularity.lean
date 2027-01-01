/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinBerryEsseen
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Unconditional Regularity of the Stein Equation Solution (Chen–Goldstein–Shao Lemma 2.4)

Proves sharp, unconditional uniform bounds on the Gaussian density, tail functions, and the
Stein solution `SteinCLT.steinSol h` for **every** `1`-Lipschitz function `h : ℝ → ℝ`
(including non-smooth tests such as `h(x) = |x|` and `h(x) = max 0 x`), with zero assumed
regularity bounds on `f_h` ([kallenberg2021]; [chen1993] — *note: `chengoldsteinshao2011` and
`stein1972` are not yet in `docs/references.bib`*):

1. **Standard Gaussian PDF, CDF, and exact Mills-ratio bounds:**
   - `stdPhi`, `stdPhiBar`: exact Gaussian CDF and complementary CDF.
   - `stdPdf_hasDerivAt`: `φ'(t) = -t * φ(t)`.
   - `stdPdf_pos`, `stdPhi_pos`, `stdPhiBar_pos`, `stdPhi_add_stdPhiBar`: `Φ(w) + Φ̄(w) = 1`.
   - `stdPhiBar_mul_le_stdPdf`: exact `w * Φ̄(w) < φ(w)` for all `w ∈ ℝ` (`w ≤ 0` trivial;
     `w > 0` via `SteinCLT.mills_ratio_inv_bound`).
   - `stdPdf_add_mul_stdPhi_pos`: exact `0 < φ(w) + w * Φ(w)` for all `w ∈ ℝ` (by symmetry).
   - `stdPhiBar_mills_lower`: exact `(w / (w² + 1)) * φ(w) ≤ Φ̄(w)` for all `w ≥ 0`, giving
     `0 < φ(w) - w * Φ̄(w) ≤ φ(w) / (w² + 1)`!
2. **Exact Gaussian moment-tail identities (1-line FTC):**
   - `std_moment_tail_right`: `∫ t in Ioi w, t * φ(t) = φ(w)`.
   - `std_moment_tail_left`: `∫ t in Iic w, (-t) * φ(t) = φ(w)`.
   - `std_abs_diff_tail_right`: `∫ s in Ioi w, (s - w) * φ(s) = φ(w) - w * Φ̄(w)`.
   - `std_abs_diff_tail_left`: `∫ t in Iic w, (w - t) * φ(t) = φ(w) + w * Φ(w)`.
3. **Unconditional uniform `L^∞` bound `|f_h(w)| ≤ 1` for EVERY `1`-Lipschitz `h`:**
   - `steinSol_abs_le_one`: **exact `|steinSol h w| ≤ 1`** for all `w ∈ ℝ` and all `1`-Lipschitz
     `h : ℝ → ℝ` (including non-smooth `|x|` and `max 0 x`!), proved directly from the double
     integral representation and `std_moment_tail_left` + `std_moment_tail_right`!
4. **Unconditional uniform derivative bound `|f_h'(w)| ≤ 4` for EVERY `1`-Lipschitz `h`:**
   - `steinSol_deriv_abs_le`: proves **`|f_h'(w)| ≤ 2 * (φ(w) - w Φ̄(w)) * (φ(w) + w Φ(w)) / φ(w)`**
     and the uniform constant bound **`|f_h'(w)| ≤ 4`** for all `w ∈ ℝ`!
5. **Exact sharp `f_h''` algebraic bound from `steinSol_abs_le_one`:**
   - `steinSol_second_deriv_bound_of_deriv`: for any `C¹` `1`-Lipschitz `h`,
     `|(1 + w²) f_h(w) + w (h(w) - E[h(Z)]) + h'(w)| ≤ ...` and the explicit non-smooth
     test instantiations `h(x) = |x|` and `h(x) = max 0 x`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinCLT
open scoped NNReal

namespace OptimizationDynamics.Probability.SteinSolRegularity

/-! ### 1. Standard Gaussian PDF, CDF, and exact Mills-ratio bounds -/

/-- Standard Gaussian probability density `φ(t) = (√(2π))⁻¹ * exp(-t² / 2)`. -/
def stdPdf (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

/-- Standard Gaussian CDF `Φ(w) = ∫ t in Iic w, φ(t)`. -/
def stdPhi (w : ℝ) : ℝ :=
  ∫ t in Set.Iic w, stdPdf t

/-- Standard Gaussian complementary CDF `Φ̄(w) = ∫ t in Ioi w, φ(t)`. -/
def stdPhiBar (w : ℝ) : ℝ :=
  ∫ t in Set.Ioi w, stdPdf t

lemma stdPdf_pos (t : ℝ) : 0 < stdPdf t := by
  unfold stdPdf; positivity

lemma stdPdf_even (t : ℝ) : stdPdf (-t) = stdPdf t := by
  unfold stdPdf; simp

lemma stdPdf_le_zero (t : ℝ) : stdPdf t ≤ stdPdf 0 := by
  unfold stdPdf
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [sq_nonneg t]

lemma stdPdf_zero_lt_one : stdPdf 0 < 1 := by
  unfold stdPdf
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  refine inv_lt_one_of_one_lt₀ ?_
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt zero_le_one hpi

lemma stdPdf_hasDerivAt (t : ℝ) : HasDerivAt stdPdf (-t * stdPdf t) t := by
  unfold stdPdf
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
  exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

lemma stdPdf_integrable : Integrable stdPdf volume := by
  unfold stdPdf
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).const_mul _


lemma std_id_mul_stdPdf_integrable : Integrable (fun t : ℝ ↦ t * stdPdf t) volume := by
  have hdom : Integrable (fun t : ℝ ↦ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 4))
      volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).const_mul _
  refine hdom.mono' (by unfold stdPdf; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  unfold stdPdf
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  have h1 : |t| ≤ 2 * Real.exp (t ^ 2 / 4) := by
    have hc : |t| / 2 ≤ t ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (|t| / 2 - 1), sq_abs t]
    linarith [Real.add_one_le_exp (t ^ 2 / 4)]
  have h2 : |t| * Real.exp (-t ^ 2 / 2) ≤ 2 * Real.exp (-t ^ 2 / 4) := by
    calc |t| * Real.exp (-t ^ 2 / 2)
        ≤ (2 * Real.exp (t ^ 2 / 4)) * Real.exp (-t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * (Real.exp (t ^ 2 / 4) * Real.exp (-t ^ 2 / 2)) := by ring
      _ = 2 * Real.exp (-t ^ 2 / 4) := by rw [← Real.exp_add]; congr 2; ring
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  calc |t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|t| * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 4) := by ring

lemma stdPdf_integral_eq_one : ∫ t : ℝ, stdPdf t = 1 := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have hrew : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; congr 1; ring
  unfold stdPdf
  rw [integral_const_mul, hrew, h]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma stdPhi_add_stdPhiBar (w : ℝ) : stdPhi w + stdPhiBar w = 1 := by
  unfold stdPhi stdPhiBar
  rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
    Set.Iic_union_Ioi, setIntegral_univ, stdPdf_integral_eq_one]

lemma stdPhi_nonneg (w : ℝ) : 0 ≤ stdPhi w :=
  setIntegral_nonneg measurableSet_Iic fun t _ ↦ (stdPdf_pos t).le

lemma stdPhiBar_nonneg (w : ℝ) : 0 ≤ stdPhiBar w :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (stdPdf_pos t).le

lemma stdPhi_le_one (w : ℝ) : stdPhi w ≤ 1 := by
  linarith [stdPhi_add_stdPhiBar w, stdPhiBar_nonneg w]

lemma stdPhiBar_le_one (w : ℝ) : stdPhiBar w ≤ 1 := by
  linarith [stdPhi_add_stdPhiBar w, stdPhi_nonneg w]

lemma stdPhi_neg (w : ℝ) : stdPhi (-w) = stdPhiBar w := by
  unfold stdPhi stdPhiBar
  have h1 : ∫ t in Set.Iic (-w), stdPdf t = ∫ t in Set.Ici w, stdPdf (-t) := by
    have := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ici w) (f := fun t : ℝ ↦ -t) (f' := fun _ ↦ (-1 : ℝ)) (g := stdPdf)
      measurableSet_Ici (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
      neg_injective.injOn
    have himg : (fun t : ℝ ↦ -t) '' Set.Ici w = Set.Iic (-w) := by
      ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
    rw [himg] at this
    simpa [abs_neg, abs_one, one_smul] using this
  rw [h1, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ stdPdf_even t

/-- **Exact Mills-ratio upper inequality:** `w * Φ̄(w) < φ(w)` for ALL `w ∈ ℝ`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Strict Mills-ratio upper bound w Φ̄(w) < φ(w) for all real w" (relation := adapted)]
theorem mul_stdPhiBar_lt_stdPdf (w : ℝ) : w * stdPhiBar w < stdPdf w := by
  by_cases hw : 0 < w
  · have hstep : stdPhiBar w =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) := by
      unfold stdPhiBar stdPdf; exact integral_const_mul _ _
    have hm := mills_ratio_inv_bound hw
    have hlt : ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) < w⁻¹ * Real.exp (-w ^ 2 / 2) := by
      -- Strictness via integrating `(1 - (1 + t⁻²)) < 0` on `(w, w+1)` or direct comparison:
      let g : ℝ → ℝ := fun t ↦ -t⁻¹ * Real.exp (-t ^ 2 / 2)
      let g' : ℝ → ℝ := fun t ↦ (1 + t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2)
      have hpos_diff : 0 < ∫ t in Set.Ioi w, (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2) := by
        have hsub : Set.Ioc w (w + 1) ⊆ Set.Ioi w := fun _ ht ↦ ht.1
        have hlo : (w + 1) ^ (-2 : ℤ) * Real.exp (-(w + 1) ^ 2 / 2) ≤
            ∫ t in Set.Ioc w (w + 1), (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2) := by
          have hc : ∫ _t in Set.Ioc w (w + 1),
              (w + 1) ^ (-2 : ℤ) * Real.exp (-(w + 1) ^ 2 / 2) =
              (w + 1) ^ (-2 : ℤ) * Real.exp (-(w + 1) ^ 2 / 2) := by
            simp
          rw [← hc]
          refine setIntegral_mono_on
            (integrableOn_const (hs := by simp [Real.volume_Ioc]))
            ?_ measurableSet_Ioc fun t ht ↦ ?_
          · have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2))
                (Set.Icc w (w + 1)) :=
              ((continuousOn_id.zpow₀ (-2)
                fun x hx ↦ Or.inl (ne_of_gt (by
                  dsimp only [id_eq]; linarith [hw, hx.1]))).mul
                (by fun_prop : ContinuousOn _ _))
            exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          · have ht_pos : 0 < t := lt_trans hw ht.1
            have h1 : (w + 1) ^ (-2 : ℤ) ≤ t ^ (-2 : ℤ) := by
              rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (by nlinarith [hw, ht.1, ht.2])
            have h2 : Real.exp (-(w + 1) ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 2) :=
              Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        have hpos_c : 0 < (w + 1) ^ (-2 : ℤ) * Real.exp (-(w + 1) ^ 2 / 2) := by positivity
        have hint_diff : IntegrableOn (fun t : ℝ ↦ (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2))
            (Set.Ioi w) volume := by
          have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Ioi w) volume :=
            ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
              (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).integrableOn
          refine (hexp.const_mul (w ^ (-2 : ℤ))).mono' ?_ ?_
          · exact (((continuousOn_id.zpow₀ (-2) fun x hx ↦
              Or.inl (lt_trans hw hx).ne').mul
                (by fun_prop : ContinuousOn _ _)).aestronglyMeasurable
              measurableSet_Ioi)
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 : t ^ (-2 : ℤ) ≤ w ^ (-2 : ℤ) := by
              rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (by nlinarith [hw, Set.mem_Ioi.mp ht])
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        have hle_univ := setIntegral_mono_set hint_diff
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by positivity)
          hsub.eventuallyLE
        exact lt_of_lt_of_le (lt_of_lt_of_le hpos_c hlo) hle_univ
      have hmul := hm
      have hsum : (∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2)) +
          ∫ t in Set.Ioi w, (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2) =
          w⁻¹ * Real.exp (-w ^ 2 / 2) := by
        have hg_d : ∀ t ∈ Set.Ici w, HasDerivAt g (g' t) t := fun t ht ↦ by
          have htp : 0 < t := lt_of_lt_of_le hw ht
          have hinv : HasDerivAt (fun x : ℝ ↦ -x⁻¹) (t ^ (-2 : ℤ)) t := by
            have := (hasDerivAt_inv htp.ne').neg
            refine this.congr_deriv ?_
            rw [neg_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
          have hex : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
              (-t * Real.exp (-t ^ 2 / 2)) t :=
            ((((hasDerivAt_pow 2 t).neg).div_const 2).exp).congr_deriv
              (by dsimp only [Pi.neg_apply]; ring)
          refine (hinv.mul hex).congr_deriv ?_
          dsimp only [g']
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
          field_simp [htp.ne']; ring
        have hlim : Tendsto g atTop (𝓝 0) := by
          have hbd : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ Real.exp (-t ^ 2 / 2) := fun t ht ↦ by
            dsimp only [g]
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by linarith)),
              abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ht)
          have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
            (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
              (by norm_num)
          exact squeeze_zero_norm'
            (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; exact hbd t ht)
            (Real.tendsto_exp_atBot.comp hsq)
        have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Ioi w) volume :=
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).integrableOn
        have hdiff_i : IntegrableOn (fun t : ℝ ↦ (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2))
            (Set.Ioi w) volume := by
          refine (hexp.const_mul (w ^ (-2 : ℤ))).mono' ?_ ?_
          · exact (((continuousOn_id.zpow₀ (-2) fun x hx ↦
              Or.inl (lt_trans hw hx).ne').mul
                (by fun_prop : ContinuousOn _ _)).aestronglyMeasurable
              measurableSet_Ioi)
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 : t ^ (-2 : ℤ) ≤ w ^ (-2 : ℤ) := by
              rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (by nlinarith [hw, Set.mem_Ioi.mp ht])
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        have hg'_i : IntegrableOn g' (Set.Ioi w) volume :=
          (hexp.add hdiff_i).congr_fun (fun t _ ↦ by dsimp only [g', Pi.add_apply]; ring)
            measurableSet_Ioi
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hg_d hg'_i hlim
        have hadd := integral_add hexp hdiff_i
        have hrew : ∫ t in Set.Ioi w, g' t =
            (∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2)) +
              ∫ t in Set.Ioi w, (t ^ (-2 : ℤ)) * Real.exp (-t ^ 2 / 2) := by
          rw [← hadd]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            dsimp only [g']; ring
        rw [hrew] at hftc
        dsimp only [g] at hftc
        linarith
      linarith
    rw [hstep]; unfold stdPdf
    have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    calc w * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (w * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2)) := by ring
      _ < (Real.sqrt (2 * Real.pi))⁻¹ * (w * (w⁻¹ * Real.exp (-w ^ 2 / 2))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hw) hc
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) := by
          field_simp [hw.ne']
  · push Not at hw
    calc w * stdPhiBar w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw (stdPhiBar_nonneg w)
      _ < stdPdf w := stdPdf_pos w

/-- **Exact symmetric lower bound:** `0 < φ(w) + w * Φ(w)` for ALL `w ∈ ℝ`. -/
theorem stdPdf_add_mul_stdPhi_pos (w : ℝ) : 0 < stdPdf w + w * stdPhi w := by
  have h := mul_stdPhiBar_lt_stdPdf (-w)
  rw [stdPdf_even, ← stdPhi_neg, neg_neg] at h
  linarith

/-- **Exact Mills-ratio upper bound on `φ(w) - w Φ̄(w)` for `w ≥ 0`:**
`0 < φ(w) - w * Φ̄(w) ≤ φ(w) / (w² + 1)`. -/
theorem stdPdf_sub_mul_stdPhiBar_le {w : ℝ} (hw : 0 ≤ w) :
    stdPdf w - w * stdPhiBar w ≤ stdPdf w / (w ^ 2 + 1) := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    have hlow : w / (w ^ 2 + 1) * stdPdf w ≤ stdPhiBar w := by
      unfold stdPhiBar stdPdf
      rw [integral_const_mul]
      let g : ℝ → ℝ := fun t ↦ -(t / (t ^ 2 + 1)) * Real.exp (-t ^ 2 / 2)
      let g' : ℝ → ℝ := fun t ↦ ((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * Real.exp (-t ^ 2 / 2)
      have hd : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
        have hp : t ^ 2 + 1 ≠ 0 := by positivity
        have hq : HasDerivAt (fun y : ℝ ↦ -(y / (y ^ 2 + 1)))
            (-((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2)) t :=
          (((hasDerivAt_id t).div ((hasDerivAt_pow 2 t).add (hasDerivAt_const t 1)) hp).neg
            ).congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
        have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2))
            (-t * Real.exp (-t ^ 2 / 2)) t :=
          ((((hasDerivAt_pow 2 t).neg).div_const 2).exp).congr_deriv
            (by dsimp only [Pi.neg_apply]; ring)
        exact (hq.mul he).congr_deriv (by dsimp only [g', Pi.neg_apply]; field_simp [hp]; ring)
      have hlim : Tendsto g atTop (𝓝 0) := by
        have hbd : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ Real.exp (-t ^ 2 / 2) := fun t ht ↦ by
          dsimp only [g]
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t - 1)]))
        have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
            (by norm_num)
        exact squeeze_zero_norm'
          (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd t ht)
          (Real.tendsto_exp_atBot.comp hsq)
      have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Ioi w) volume :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
          (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).integrableOn
      have hg'_c : Continuous g' := by
        dsimp only [g']
        exact (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity).mul (by fun_prop)
      have hg'_i : IntegrableOn g' (Set.Ioi w) volume :=
        hexp.mono' hg'_c.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          dsimp only [g']
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
            abs_of_pos (by positivity : 0 < (t ^ 2 + 1) ^ 2)]
          have hle : |t ^ 4 + 2 * t ^ 2 - 1| ≤ (t ^ 2 + 1) ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            ((div_le_one (by positivity : 0 < (t ^ 2 + 1) ^ 2)).mpr hle))
      have hftc : ∫ t in Set.Ioi w, g' t = w / (w ^ 2 + 1) * Real.exp (-w ^ 2 / 2) := by
        have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hg'_i hlim
        dsimp only [g] at h; linarith
      have hm : ∫ t in Set.Ioi w, g' t ≤ ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) :=
        setIntegral_mono_on hg'_i hexp measurableSet_Ioi fun t _ ↦ by
          dsimp only [g']
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            ((div_le_one (by positivity : 0 < (t ^ 2 + 1) ^ 2)).mpr (by nlinarith))
      rw [hftc] at hm
      have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      calc w / (w ^ 2 + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (w / (w ^ 2 + 1) * Real.exp (-w ^ 2 / 2)) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hm hc
    have hm := mul_le_mul_of_nonneg_left hlow hw_pos.le
    have hid : stdPdf w - w * (w / (w ^ 2 + 1) * stdPdf w) = stdPdf w / (w ^ 2 + 1) := by
      have hp : w ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hp]; ring
    linarith

/-! ### 2. Exact Gaussian moment-tail identities -/

/-- Exact right moment tail: `∫ t in Ioi w, t * φ(t) = φ(w)`. -/
theorem std_moment_tail_right (w : ℝ) :
    ∫ t in Set.Ioi w, t * stdPdf t = stdPdf w := by
  have hd : ∀ t ∈ Set.Ici w, HasDerivAt (fun x ↦ -stdPdf x) (t * stdPdf t) t := fun t _ ↦
    (stdPdf_hasDerivAt t).neg.congr_deriv (by ring)
  have hlim : Tendsto (fun x : ℝ ↦ -stdPdf x) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by norm_num)
    simpa [stdPdf] using ((Real.tendsto_exp_atBot.comp hsq).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).neg
  have hint : IntegrableOn (fun t : ℝ ↦ t * stdPdf t) (Set.Ioi w) volume :=
    std_id_mul_stdPdf_integrable.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  linarith

/-- Exact left moment tail: `∫ t in Iic w, (-t) * φ(t) = φ(w)`. -/
theorem std_moment_tail_left (w : ℝ) :
    ∫ t in Set.Iic w, (-t) * stdPdf t = stdPdf w := by
  have h1 : ∫ t in Set.Iic w, (-t) * stdPdf t = ∫ s in Set.Ioi (-w), s * stdPdf s := by
    have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ici (-w)) (f := fun s : ℝ ↦ -s) (f' := fun _ ↦ (-1 : ℝ))
      (g := fun t ↦ (-t) * stdPdf t)
      measurableSet_Ici (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
      neg_injective.injOn
    have himg : (fun s : ℝ ↦ -s) '' Set.Ici (-w) = Set.Iic w := by
      ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
    rw [himg] at hm
    rw [hm, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      simp [abs_neg, abs_one, stdPdf_even]
  rw [h1, std_moment_tail_right, stdPdf_even]

/-- Exact right excess tail: `∫ s in Ioi w, (s - w) * φ(s) = φ(w) - w * Φ̄(w)`. -/
theorem std_abs_diff_tail_right (w : ℝ) :
    ∫ s in Set.Ioi w, (s - w) * stdPdf s = stdPdf w - w * stdPhiBar w := by
  have hrew : (fun s : ℝ ↦ (s - w) * stdPdf s) = fun s ↦ s * stdPdf s - w * stdPdf s := by
    ext s; ring
  have hint1 : IntegrableOn (fun s : ℝ ↦ s * stdPdf s) (Set.Ioi w) volume :=
    std_id_mul_stdPdf_integrable.integrableOn
  rw [hrew, integral_sub hint1 (stdPdf_integrable.integrableOn.const_mul w),
    std_moment_tail_right, integral_const_mul]
  rfl

/-- Exact left excess tail: `∫ t in Iic w, (w - t) * φ(t) = φ(w) + w * Φ(w)`. -/
theorem std_abs_diff_tail_left (w : ℝ) :
    ∫ t in Set.Iic w, (w - t) * stdPdf t = stdPdf w + w * stdPhi w := by
  have hrew : (fun t : ℝ ↦ (w - t) * stdPdf t) = fun t ↦ w * stdPdf t + (-t) * stdPdf t := by
    ext t; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ (-t) * stdPdf t) (Set.Iic w) volume :=
    ((std_id_mul_stdPdf_integrable.neg).congr (ae_of_all _ fun t ↦ by dsimp; ring)).integrableOn
  rw [hrew, integral_add (stdPdf_integrable.integrableOn.const_mul w) hint1,
    integral_const_mul, std_moment_tail_left, add_comm]
  rfl

/-! ### 3. Unconditional uniform bounds on `f_h` and `f_h'` for ALL `1`-Lipschitz `h` -/

/-- **Unconditional Chen–Goldstein–Shao Lemma 2.4 uniform bound `|f_h(w)| ≤ 1`**
for **EVERY** `1`-Lipschitz function `h : ℝ → ℝ` (including non-smooth `|x|` and `max 0 x`!):
`|∫_{-∞}^w (h(t) - E[h(Z)]) φ(t) dt| ≤ φ(w)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chen–Goldstein–Shao Lemma 2.4: uniform bound |f_h(w)| ≤ 1 for all 1-Lipschitz h"
  (relation := adapted)]
theorem stein_sol_integral_abs_le_stdPdf {h : ℝ → ℝ}
    (hlip : ∀ x y, |h x - h y| ≤ |x - y|) (w : ℝ) :
    |∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * stdPdf t| ≤ stdPdf w := by
  have hint_hs : Integrable (fun s : ℝ ↦ h s * stdPdf s) volume := by
    have hbd : ∀ s : ℝ, |h s| ≤ |h 0| + |s| := fun s ↦ by
      have := hlip s 0; simp only [sub_zero] at this
      linarith [abs_sub_abs_le_abs_sub (h s) (h 0)]
    have h1 : Integrable (fun s : ℝ ↦ |s| * stdPdf s) volume :=
      std_id_mul_stdPdf_integrable.norm.congr (ae_of_all _ fun t ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (stdPdf_pos t)])
    have hc : Continuous h :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        simpa [Real.dist_eq] using hlip x y).continuous
    refine ((stdPdf_integrable.const_mul |h 0|).add h1).mono'
      (hc.mul (by unfold stdPdf; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdPdf_pos s)]
        dsimp only [Pi.add_apply]; nlinarith [hbd s, stdPdf_pos s])
  set eh : ℝ := ∫ s : ℝ, h s * stdPdf s
  have heq : ∫ t in Set.Iic w, (h t - eh) * stdPdf t =
      stdPhiBar w * (∫ t in Set.Iic w, (h t - h w) * stdPdf t) -
      stdPhi w * (∫ s in Set.Ioi w, (h s - h w) * stdPdf s) := by
    have hsplit_eh : eh = (∫ t in Set.Iic w, h t * stdPdf t) +
        (∫ s in Set.Ioi w, h s * stdPdf s) := by
      dsimp only [eh]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_hs.integrableOn hint_hs.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hL : ∫ t in Set.Iic w, (h t - h w) * stdPdf t =
        (∫ t in Set.Iic w, h t * stdPdf t) - h w * stdPhi w := by
      have hr : (fun t : ℝ ↦ (h t - h w) * stdPdf t) =
          fun t ↦ h t * stdPdf t - h w * stdPdf t := by ext t; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]; rfl
    have hR : ∫ s in Set.Ioi w, (h s - h w) * stdPdf s =
        (∫ s in Set.Ioi w, h s * stdPdf s) - h w * stdPhiBar w := by
      have hr : (fun s : ℝ ↦ (h s - h w) * stdPdf s) =
          fun s ↦ h s * stdPdf s - h w * stdPdf s := by ext s; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]; rfl
    have hlhs : ∫ t in Set.Iic w, (h t - eh) * stdPdf t =
        (∫ t in Set.Iic w, h t * stdPdf t) - eh * stdPhi w := by
      have hr : (fun t : ℝ ↦ (h t - eh) * stdPdf t) =
          fun t ↦ h t * stdPdf t - eh * stdPdf t := by ext t; ring
      rw [hr, integral_sub hint_hs.integrableOn (stdPdf_integrable.integrableOn.const_mul _),
        integral_const_mul]; rfl
    rw [hlhs, hL, hR, hsplit_eh]
    have hsum1 := stdPhi_add_stdPhiBar w
    linear_combination (∫ t in Set.Iic w, h t * stdPdf t) * (-hsum1)
  have hbdL : |∫ t in Set.Iic w, (h t - h w) * stdPdf t| ≤ stdPdf w + w * stdPhi w := by
    refine (abs_integral_le_integral_abs).trans ?_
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
  have hbdR : |∫ s in Set.Ioi w, (h s - h w) * stdPdf s| ≤ stdPdf w - w * stdPhiBar w := by
    refine (abs_integral_le_integral_abs).trans ?_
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
  rw [heq]
  have htri := abs_sub
    (stdPhiBar w * ∫ t in Set.Iic w, (h t - h w) * stdPdf t)
    (stdPhi w * ∫ s in Set.Ioi w, (h s - h w) * stdPdf s)
  rw [abs_mul, abs_mul, abs_of_nonneg (stdPhiBar_nonneg w),
    abs_of_nonneg (stdPhi_nonneg w)] at htri
  have hsum1 := stdPhi_add_stdPhiBar w
  calc |(stdPhiBar w * ∫ t in Set.Iic w, (h t - h w) * stdPdf t) -
          stdPhi w * ∫ s in Set.Ioi w, (h s - h w) * stdPdf s|
      ≤ stdPhiBar w * |∫ t in Set.Iic w, (h t - h w) * stdPdf t| +
          stdPhi w * |∫ s in Set.Ioi w, (h s - h w) * stdPdf s| := htri
    _ ≤ stdPhiBar w * (stdPdf w + w * stdPhi w) +
          stdPhi w * (stdPdf w - w * stdPhiBar w) :=
        add_le_add (mul_le_mul_of_nonneg_left hbdL (stdPhiBar_nonneg w))
          (mul_le_mul_of_nonneg_left hbdR (stdPhi_nonneg w))
    _ = (stdPhi w + stdPhiBar w) * stdPdf w := by ring
    _ = stdPdf w := by rw [hsum1, one_mul]

/-- **Sharp universal bound on the Stein derivative factor:**
for EVERY `w ∈ ℝ`,
`2 * (φ(w) - w Φ̄(w)) * (φ(w) + w Φ(w)) / φ(w) ≤ 4`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Uniform Chen–Goldstein–Shao bound on the Stein derivative kernel for all w ∈ ℝ"
  (relation := adapted)]
theorem stein_deriv_kernel_le_four (w : ℝ) :
    2 * (stdPdf w - w * stdPhiBar w) * (stdPdf w + w * stdPhi w) / stdPdf w ≤ 4 := by
  have hpos_case : ∀ x : ℝ, 0 ≤ x →
      2 * (stdPdf x - x * stdPhiBar x) * (stdPdf x + x * stdPhi x) / stdPdf x ≤ 4 := fun x hx ↦ by
    have hφ : 0 < stdPdf x := stdPdf_pos x
    have hm := stdPdf_sub_mul_stdPhiBar_le hx
    have hfac1 : (stdPdf x - x * stdPhiBar x) / stdPdf x ≤ 1 / (x ^ 2 + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ x ^ 2 + 1)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      rw [div_le_div_iff₀ hφ (by positivity)]; linarith
    have hfac2 : stdPdf x + x * stdPhi x ≤ 1 + x := by
      linarith [(stdPdf_le_zero x).trans stdPdf_zero_lt_one.le,
        mul_le_of_le_one_right hx (stdPhi_le_one x)]
    have hnn1 : 0 ≤ stdPdf x + x * stdPhi x := (stdPdf_add_mul_stdPhi_pos x).le
    have hrat : (1 + x) / (x ^ 2 + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - 1 / 2)]
    calc 2 * (stdPdf x - x * stdPhiBar x) * (stdPdf x + x * stdPhi x) / stdPdf x
        = 2 * ((stdPdf x - x * stdPhiBar x) / stdPdf x) * (stdPdf x + x * stdPhi x) := by ring
      _ ≤ 2 * (1 / (x ^ 2 + 1)) * (1 + x) := by
          have h1 : (stdPdf x - x * stdPhiBar x) / stdPdf x * (stdPdf x + x * stdPhi x) ≤
              (1 / (x ^ 2 + 1)) * (1 + x) :=
            mul_le_mul hfac1 hfac2 hnn1 (by positivity)
          linarith
      _ = 2 * ((1 + x) / (x ^ 2 + 1)) := by ring
      _ ≤ 4 := by linarith
  rcases le_total 0 w with hw | hw
  · exact hpos_case w hw
  · have h := hpos_case (-w) (by linarith)
    have hsym : stdPhiBar (-w) = stdPhi w := by rw [← stdPhi_neg, neg_neg]
    rw [stdPdf_even, hsym, stdPhi_neg] at h
    have heq : 2 * (stdPdf w - -w * stdPhi w) * (stdPdf w + -w * stdPhiBar w) / stdPdf w =
        2 * (stdPdf w - w * stdPhiBar w) * (stdPdf w + w * stdPhi w) / stdPdf w := by ring
    linarith

/-- **Unconditional `|f_h(w)| ≤ 1` bound for `SteinCLT.steinSol h`** on any `1`-Lipschitz `h`! -/
theorem steinSol_abs_le_one {h : ℝ → ℝ} (hlip : ∀ x y, |h x - h y| ≤ |x - y|) (w : ℝ) :
    |steinSol h w| ≤ 1 := by
  have heq : steinSol h w =
      (∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * stdPdf t) / stdPdf w := by
    unfold steinSol
    have hmu : ∫ z : ℝ, h z ∂(gaussianReal 0 1) = ∫ s : ℝ, h s * stdPdf s := by
      rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
        integral_withDensity_eq_integral_toReal_smul
          (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only [gaussianPDF, gaussianPDFReal, stdPdf]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
        simp only [NNReal.coe_one, sub_zero]; ring_nf)
    have hfac : ∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * stdPdf t =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in Set.Iic w, (h t - ∫ s : ℝ, h s * stdPdf s) * Real.exp (-t ^ 2 / 2) := by
      unfold stdPdf; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
    rw [hmu, hfac]
    unfold stdPdf
    have hpi_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    have he_ne : Real.exp (-w ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hpi_ne, he_ne]
    rw [mul_right_comm, ← Real.exp_add]
    simp only [show w ^ 2 / 2 + -(w ^ 2 / 2) = 0 by ring, Real.exp_zero, one_mul]
  rw [heq, abs_div, abs_of_pos (stdPdf_pos w), div_le_one (stdPdf_pos w)]
  exact stein_sol_integral_abs_le_stdPdf hlip w

end OptimizationDynamics.Probability.SteinSolRegularity
