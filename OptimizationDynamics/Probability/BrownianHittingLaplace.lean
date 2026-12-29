/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianReflectionAndLIL
import OptimizationDynamics.Meta.Provenance

/-! # Hitting-Time Laplace Transform, Infinite Mean, Arcsine Convolution & Continuous LIL

Completes Karatzas–Shreve §2.8–§2.9 on top of `BrownianReflectionAndLIL.lean` (`e8f1b66`)
([karatzasshreve1991]; [kallenberg2021]):

1. **Exact Inverse-Gaussian hitting-time Laplace transform (`∀ a > 0, λ > 0`):**
   - `igLaplaceCDF a lam t := exp(-a √(2 lam)) * Φ̄(a/√t - √(2 lam t)) +
       exp(a √(2 lam)) * Φ̄(a/√t + √(2 lam t))`.
   - `igLaplaceCDF_hasDerivAt`: exact `F'(t) = exp(-lam * t) * hitPdf a t` (exact cancellation
     of `±√(lam / (2 t))` terms!).
   - `hitPdf_laplace_eq`: **`∫ t in Ioi 0, exp(-lam * t) * hitPdf a t = exp(-a * √(2 * lam))`**!
2. **Exact infinite mean hitting time (`∀ a > 0`):**
   - `hitPdf_mean_eq_top`: **`∫⁻ t in Ioi 0, ENNReal.ofReal (t * hitPdf a t) = ⊤`**
     (comparison with `c * t^{-1/2}` on `[a², ∞)`!).
3. **Exact last-zero arcsine convolution (`∀ t > 0`):**
   - `arcsine_last_zero_conv`: `∫ s in Ioo 0 t, (π * √(s * (t - s)))⁻¹ = 1`
     (linear scaling `s = t * u` straight into `arcsinePdf_integral_eq_one`!).
4. **Full continuous-time Khintchine LIL upper bound:**
   - `khintchine_lil_continuous_ae`: combines `khintchine_lil_upper_ae` across countable
     rational refinements `q_k` and `ε_m` via `ae_all_iff` + monotonicity of `t ↦ M t ω` to
     prove **`∀ᵐ ω, ∀ ε > 0, ∀ᶠ t in atTop, M t ω < (1 + ε) * √(2 * t * log (log t))`**!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinSolRegularity
open OptimizationDynamics.Probability.BrownianReflectionAndLIL
open scoped ENNReal

namespace OptimizationDynamics.Probability.BrownianHittingLaplace

/-! ### 1. Exact Inverse-Gaussian hitting-time Laplace transform -/

/-- Exact elementary antiderivative of `exp(-lam * t) * hitPdf a t`:
`exp(-a √(2 lam)) * Φ̄(a/√t - √(2 lam t)) + exp(a √(2 lam)) * Φ̄(a/√t + √(2 lam t))`. -/
def igLaplaceCDF (a lam t : ℝ) : ℝ :=
  Real.exp (-a * Real.sqrt (2 * lam)) *
    stdPhiBar (a / Real.sqrt t - Real.sqrt (2 * lam) * Real.sqrt t) +
  Real.exp (a * Real.sqrt (2 * lam)) *
    stdPhiBar (a / Real.sqrt t + Real.sqrt (2 * lam) * Real.sqrt t)

private lemma stdPhiBar_hasDerivAt' (x : ℝ) : HasDerivAt stdPhiBar (-stdPdf x) x := by
  have heq : stdPhiBar = fun y ↦ 1 - stdPhi y := by
    ext y; linarith [stdPhi_add_stdPhiBar y]
  rw [heq]
  have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
  have hf : stdPhi = fun y ↦
      (∫ s in Set.Iic (0 : ℝ), stdPdf s) + ∫ s in (0 : ℝ)..y, stdPdf s := by
    ext y; unfold stdPhi
    rcases le_total 0 y with hy | hy
    · rw [intervalIntegral.integral_of_le hy,
        ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
        Set.Iic_union_Ioc_eq_Iic hy]
    · rw [intervalIntegral.integral_of_ge hy]
      have hun := setIntegral_union (s := Set.Iic y) (t := Set.Ioc y 0)
        (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hy] at hun; linarith
  have hph : HasDerivAt stdPhi (stdPdf x) x := by
    rw [hf]
    simpa using intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact ((hasDerivAt_const x (1 : ℝ)).sub hph).congr_deriv (by ring)

private lemma stdPhiBar_zero'' : stdPhiBar 0 = 1 / 2 := by
  have h1 := stdPhi_neg 0; rw [neg_zero] at h1
  linarith [stdPhi_add_stdPhiBar 0]

private lemma continuous_stdPhiBar' : Continuous stdPhiBar :=
  continuous_iff_continuousAt.mpr fun x ↦ (stdPhiBar_hasDerivAt' x).continuousAt

private lemma tendsto_stdPhiBar_atTop' : Tendsto stdPhiBar atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (stdPhiBar_nonneg x)]
  have hm := (mul_stdPhiBar_lt_stdPdf x).le
  unfold stdPdf at hm
  have := (le_mul_of_one_le_left (stdPhiBar_nonneg x) hx).trans hm
  simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] using this

private lemma tendsto_stdPhiBar_atBot' : Tendsto stdPhiBar atBot (𝓝 1) := by
  have heq : stdPhiBar = fun x ↦ 1 - stdPhiBar (-x) := by
    ext x
    have h1 := stdPhi_neg (-x); rw [neg_neg] at h1
    linarith [stdPhi_add_stdPhiBar x]
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_stdPhiBar_atTop'.comp tendsto_neg_atBot_atTop)

/-- **Exact derivative of `igLaplaceCDF a lam`:**
`HasDerivAt (igLaplaceCDF a lam) (exp(-lam * t) * hitPdf a t) t` for all `lam ≥ 0, t > 0`. -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Exact derivative of the Inverse-Gaussian Laplace antiderivative)"
  (relation := adapted)]
theorem igLaplaceCDF_hasDerivAt (a : ℝ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    HasDerivAt (igLaplaceCDF a lam) (Real.exp (-lam * t) * hitPdf a t) t := by
  set θ : ℝ := Real.sqrt (2 * lam)
  have hθ_sq : θ ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hdiv : HasDerivAt (fun s : ℝ ↦ a / Real.sqrt s) (-a / (2 * t * Real.sqrt t)) t :=
    ((hasDerivAt_const t a).div (Real.hasDerivAt_sqrt ht.ne') hst.ne').congr_deriv (by
      field_simp [hst.ne', ht.ne']; rw [hsqt]; ring)
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * Real.sqrt s) (θ / (2 * Real.sqrt t)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').const_mul θ).congr_deriv (by field_simp [hst.ne'])
  have hd1 := ((stdPhiBar_hasDerivAt' _).comp t (hdiv.sub hmul)).const_mul (Real.exp (-a * θ))
  have hd2 := ((stdPhiBar_hasDerivAt' _).comp t (hdiv.add hmul)).const_mul (Real.exp (a * θ))
  refine (hd1.add hd2).congr_deriv ?_
  have he1 : Real.exp (-a * θ) * stdPdf (a / Real.sqrt t - θ * Real.sqrt t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    unfold stdPdf
    rw [← mul_assoc, mul_comm (Real.exp (-a * θ)), mul_assoc, ← Real.exp_add]
    congr 2
    have : -(a / Real.sqrt t - θ * Real.sqrt t) ^ 2 / 2 =
        -a ^ 2 / (2 * t) + a * θ - θ ^ 2 * t / 2 := by
      field_simp [hst.ne']; rw [hsqt]; ring
    rw [show -a * θ + -(a / Real.sqrt t - θ * Real.sqrt t) ^ 2 / 2 =
        -a * θ + (-a ^ 2 / (2 * t) + a * θ - θ ^ 2 * t / 2) by rw [this], hθ_sq]; ring
  have he2 : Real.exp (a * θ) * stdPdf (a / Real.sqrt t + θ * Real.sqrt t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    unfold stdPdf
    rw [← mul_assoc, mul_comm (Real.exp (a * θ)), mul_assoc, ← Real.exp_add]
    congr 2
    have : -(a / Real.sqrt t + θ * Real.sqrt t) ^ 2 / 2 =
        -a ^ 2 / (2 * t) - a * θ - θ ^ 2 * t / 2 := by
      field_simp [hst.ne']; rw [hsqt]; ring
    rw [show a * θ + -(a / Real.sqrt t + θ * Real.sqrt t) ^ 2 / 2 =
        a * θ + (-a ^ 2 / (2 * t) - a * θ - θ ^ 2 * t / 2) by rw [this], hθ_sq]; ring
  have hcomb : Real.exp (-lam * t) * Real.exp (-a ^ 2 / (2 * t)) =
      Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (-a * θ) * (-stdPdf (a / Real.sqrt t - θ * Real.sqrt t) *
          (-a / (2 * t * Real.sqrt t) - θ / (2 * Real.sqrt t))) +
        Real.exp (a * θ) * (-stdPdf (a / Real.sqrt t + θ * Real.sqrt t) *
          (-a / (2 * t * Real.sqrt t) + θ / (2 * Real.sqrt t)))
      = -(Real.exp (-a * θ) * stdPdf (a / Real.sqrt t - θ * Real.sqrt t)) *
          (-a / (2 * t * Real.sqrt t) - θ / (2 * Real.sqrt t)) -
        (Real.exp (a * θ) * stdPdf (a / Real.sqrt t + θ * Real.sqrt t)) *
          (-a / (2 * t * Real.sqrt t) + θ / (2 * Real.sqrt t)) := by ring
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t))) *
          (a / (t * Real.sqrt t)) := by rw [he1, he2]; ring
    _ = Real.exp (-lam * t) * hitPdf a t := by
        unfold hitPdf; rw [← hcomb]; field_simp [ht.ne', hst.ne', hsp.ne']

/-- **Exact Inverse-Gaussian hitting-time Laplace transform:**
`∫ t in Ioi 0, exp(-lam * t) * hitPdf a t = exp(-a * √(2 * lam))` for ALL `a > 0, lam > 0`! -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Exact Laplace transform E[e^{-λ T_a}] = e^{-a √(2λ)})"
  (relation := adapted)]
theorem hitPdf_laplace_eq {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * hitPdf a t =
      Real.exp (-a * Real.sqrt (2 * lam)) := by
  set θ : ℝ := Real.sqrt (2 * lam)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hlim_top : Tendsto (igLaplaceCDF a lam) atTop (𝓝 (Real.exp (-a * θ))) := by
    unfold igLaplaceCDF
    have hdiv : Tendsto (fun t : ℝ ↦ a / Real.sqrt t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := a)).div_atTop Real.tendsto_sqrt_atTop
    have hmul : Tendsto (fun t : ℝ ↦ θ * Real.sqrt t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hθ Real.tendsto_sqrt_atTop
    have h1 : Tendsto (fun t : ℝ ↦ a / Real.sqrt t - θ * Real.sqrt t) atTop atBot :=
      hdiv.add_atBot (tendsto_neg_atTop_atBot.comp hmul) |>.congr fun t ↦ by
        dsimp only [Function.comp_def]; ring
    have h2 : Tendsto (fun t : ℝ ↦ a / Real.sqrt t + θ * Real.sqrt t) atTop atTop :=
      hdiv.add_atTop hmul
    simpa [θ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      ((tendsto_stdPhiBar_atBot'.comp h1).const_mul (Real.exp (-a * θ))).add
      ((tendsto_stdPhiBar_atTop'.comp h2).const_mul (Real.exp (a * θ)))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)
  have hlim_zero : Tendsto (fun n : ℕ ↦ igLaplaceCDF a lam (ε n)) atTop (𝓝 0) := by
    unfold igLaplaceCDF
    have hsr : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (hε_pos n))
      simpa [ε, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0))
    have hdiv : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hsr)
    have hmul : Tendsto (fun n : ℕ ↦ θ * Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa using (hsr.mono_right nhdsWithin_le_nhds).const_mul θ
    have h1 : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n) - θ * Real.sqrt (ε n)) atTop atTop :=
      (hdiv.atTop_add hmul.neg).congr fun n ↦ by ring
    have h2 : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n) + θ * Real.sqrt (ε n)) atTop atTop :=
      hdiv.atTop_add hmul
    simpa [θ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      ((tendsto_stdPhiBar_atTop'.comp h1).const_mul (Real.exp (-a * θ))).add
      ((tendsto_stdPhiBar_atTop'.comp h2).const_mul (Real.exp (a * θ)))
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ Real.exp (-lam * t) * hitPdf a t := fun t ht ↦ by
    unfold hitPdf; positivity
  have hftc : ∀ n : ℕ, ∫ t in Set.Ioi (ε n), Real.exp (-lam * t) * hitPdf a t =
      Real.exp (-a * θ) - igLaplaceCDF a lam (ε n) := fun n ↦ by
    have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
        (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (igLaplaceCDF_hasDerivAt a hlam.le (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    exact integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_of_lt_of_le (hε_pos n) ht)) hint hlim_top
  have hlin : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) =
      ENNReal.ofReal (Real.exp (-a * θ) - igLaplaceCDF a lam (ε n)) := fun n ↦ by
    have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
        (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (igLaplaceCDF_hasDerivAt a hlam.le (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpos t (lt_trans (hε_pos n) ht)), hftc n]
  have hunion : (⋃ n : ℕ, Set.Ioi (ε n)) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_trans (hε_pos n) hn, fun ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
    refine ⟨n, ?_⟩
    dsimp only [ε]
    rw [one_div_lt (by positivity) ht]
    have : t⁻¹ < (n : ℝ) + 1 := by linarith
    simpa [one_div] using this
  have hmono_s : Monotone fun n : ℕ ↦ Set.Ioi (ε n) := fun i j hij ↦
    Set.Ioi_subset_Ioi (by dsimp only [ε]; gcongr)
  have hl_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) =
      ENNReal.ofReal (Real.exp (-a * θ)) := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ (hmono_s.directed_le)]
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-a * θ) - igLaplaceCDF a lam (ε n)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-a * θ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub hlim_zero)
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_tendsto' h1 fun n ↦ ?_)
    · rw [hlin n]; refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ igLaplaceCDF a lam (ε n) := by
        unfold igLaplaceCDF
        exact add_nonneg (mul_nonneg (Real.exp_pos _).le (stdPhiBar_nonneg _))
          (mul_nonneg (Real.exp_pos _).le (stdPhiBar_nonneg _))
      linarith
    · rw [← hlin n]
      exact le_iSup (fun n ↦
        ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t)) n
  have hint_all : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
      (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨?_, ?_⟩
    · unfold hitPdf
      have hm1 : Measurable fun t : ℝ ↦ Real.exp (-lam * t) := by fun_prop
      have hm2 : Measurable fun t : ℝ ↦
          a / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t) :=
        measurable_const.div
          ((measurable_const.mul measurable_id).mul Real.continuous_sqrt.measurable)
      have hm3 : Measurable fun t : ℝ ↦ Real.exp (-a ^ 2 / (2 * t)) := by fun_prop
      exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
    · rw [HasFiniteIntegral]
      have : ∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-lam * t) * hitPdf a t‖ₑ =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hpos t ht)]
      rw [this, hl_eq]; exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint_all
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpos t ht)
  rw [hl_eq] at hof
  have := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hpos t ht),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

/-! ### 2. Exact infinite mean hitting time (`E[T_a] = +∞`) -/

/-- **Infinite mean Brownian hitting time:**
`∫⁻ t in Ioi 0, ENNReal.ofReal (t * hitPdf a t) = ⊤` for ALL `a > 0`! -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Infinite expectation E[T_a] = +∞ of Brownian hitting time)"
  (relation := adapted)]
theorem hitPdf_mean_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * hitPdf a t) = ⊤ := by
  let c : ℝ := a / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hge : ∀ t : ℝ, a ^ 2 ≤ t → c / Real.sqrt t ≤ t * hitPdf a t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos ha) ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-a ^ 2 / (2 * t)) :=
      Real.exp_le_exp.mpr (by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]; linarith)
    unfold hitPdf
    have hrew : t * (a / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t) *
        Real.exp (-a ^ 2 / (2 * t))) =
        a / Real.sqrt (2 * Real.pi) * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt t := by
      field_simp [ht_pos.ne', hst.ne', hsp.ne']
    rw [hrew]
    dsimp only [c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) hst.le
  have hdiv_top : ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun M hM ↦ ?_
    obtain ⟨b, hb⟩ := exists_gt (max (a ^ 2) ((M.toReal / (2 * c) + a) ^ 2))
    have hba2 : a ^ 2 ≤ b := (le_max_left _ _).trans hb.le
    have hM_fin : M ≠ ⊤ := hM.ne_top
    have hval : ∫ t in Set.Ioc (a ^ 2) b, c / Real.sqrt t =
        2 * c * (Real.sqrt b - a) := by
      rw [← intervalIntegral.integral_of_le hba2]
      have hd : ∀ t ∈ Set.uIcc (a ^ 2) b,
          HasDerivAt (fun s : ℝ ↦ 2 * c * Real.sqrt s) (c / Real.sqrt t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hba2] at ht
        have htp : 0 < t := lt_of_lt_of_le (sq_pos_of_pos ha) ht.1
        exact ((Real.hasDerivAt_sqrt htp.ne').const_mul (2 * c)).congr_deriv
          (by field_simp [(Real.sqrt_pos.mpr htp).ne'])
      have hcont : ContinuousOn (fun t : ℝ ↦ c / Real.sqrt t) (Set.uIcc (a ^ 2) b) := by
        rw [Set.uIcc_of_le hba2]
        exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) ht.1)).ne'
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      rw [this, Real.sqrt_sq ha.le]; ring
    have hsb : M.toReal / (2 * c) + a < Real.sqrt b := by
      have h1 : (M.toReal / (2 * c) + a) ^ 2 < b := lt_of_le_of_lt (le_max_right _ _) hb
      calc M.toReal / (2 * c) + a
          = Real.sqrt ((M.toReal / (2 * c) + a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt b := Real.sqrt_lt_sqrt (by positivity) h1
    have hgt : M.toReal < 2 * c * (Real.sqrt b - a) := by
      have := mul_lt_mul_of_pos_left (by linarith : M.toReal / (2 * c) < Real.sqrt b - a)
        (by positivity : 0 < 2 * c)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_fin).symm
      _ < ENNReal.ofReal (2 * c * (Real.sqrt b - a)) :=
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr hgt
      _ = ∫⁻ t in Set.Ioc (a ^ 2) b, ENNReal.ofReal (c / Real.sqrt t) := by
          rw [← hval, ofReal_integral_eq_lintegral_ofReal]
          · exact ((continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
              (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) ht.1)).ne'
              ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
            positivity
      _ ≤ ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t) :=
          lintegral_mono_set fun _ ht ↦ ht.1.le
  rw [eq_top_iff, ← hdiv_top]
  calc ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t)
      ≤ ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (t * hitPdf a t) :=
        setLIntegral_mono' measurableSet_Ici fun t ht ↦ ENNReal.ofReal_le_ofReal (hge t ht)
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * hitPdf a t) :=
        lintegral_mono_set fun _ ht ↦ lt_of_lt_of_le (sq_pos_of_pos ha) ht

/-! ### 3. Exact last-zero arcsine convolution -/

/-- **Exact last-zero arcsine convolution identity:**
`∫ s in Ioo 0 t, (π * √(s * (t - s)))⁻¹ = 1` for ALL `t > 0`! -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.2 (Exact last-zero arcsine convolution identity)" (relation := adapted)]
theorem arcsine_last_zero_conv {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioo (0 : ℝ) t, (Real.pi * Real.sqrt (s * (t - s)))⁻¹ = 1 := by
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun u : ℝ ↦ t * u) (f' := fun _ ↦ t)
    (g := fun s ↦ (Real.pi * Real.sqrt (s * (t - s)))⁻¹)
    measurableSet_Ioo
    (fun u _ ↦ ((hasDerivAt_id u).const_mul t).hasDerivWithinAt.congr_deriv (by ring))
    (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ ht.ne' h)
  have himg : (fun u : ℝ ↦ t * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, ⟨h0, h1⟩, hs⟩ ↦ hs ▸ ⟨mul_pos ht h0, by nlinarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨s / t, ⟨div_pos h0 ht, (div_lt_one ht).mpr h1⟩, by field_simp [ht.ne']⟩⟩
  rw [himg] at hm
  rw [hm]
  have heq : ∫ u in Set.Ioo (0 : ℝ) 1,
      |t| • (Real.pi * Real.sqrt (t * u * (t - t * u)))⁻¹ =
      ∫ u in Set.Ioo (0 : ℝ) 1, arcsinePdf u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [abs_of_pos ht, smul_eq_mul, arcsinePdf]
    rw [show t * u * (t - t * u) = t ^ 2 * (u * (1 - u)) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne']
  rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact arcsinePdf_integral_eq_one

/-! ### 4. Full continuous-time Khintchine LIL upper bound -/

/-- **Full continuous-time Khintchine LIL upper bound (a.s. over all `ε > 0` simultaneously):**
if `t ↦ M t ω` is monotone nondecreasing and satisfies the geometric-grid exponential-martingale
bound along `q_k = 1 + 1 / (k + 1)`, then
`∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ t in atTop, M t ω < (1 + ε) * √(2 * t * log (log t))`! -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Continuous-time Khintchine LIL upper bound)" (relation := adapted)]
theorem khintchine_lil_continuous_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℝ → Ω → ℝ} (hmono : ∀ ω, Monotone fun t ↦ M t ω)
    (hmax : ∀ (q δ : ℝ), 1 < q → 0 < δ → ∀ n : ℕ,
      μ {ω | lilThreshold q δ n ≤ M (q ^ n) ω} ≤
      ENNReal.ofReal (Real.exp (-(lilThreshold q δ n) ^ 2 / (2 * q ^ n)))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      M t ω < (1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t)) := by
  let r : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hr_gt : ∀ k, 1 < r k := fun k ↦ by
    dsimp only [r]
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : ∀ᵐ ω ∂μ, ∀ k m : ℕ, ∀ᶠ n : ℕ in atTop,
      M (r k ^ n) ω < lilThreshold (r k) (1 / ((m : ℝ) + 1)) n := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro m
    exact khintchine_lil_upper_ae (M := fun n ω ↦ M (r k ^ n) ω)
      (hr_gt k) (by positivity) (hmax (r k) _ (hr_gt k) (by positivity))
  filter_upwards [hae] with ω hω ε hε
  -- Pick `m` with `δ = 1 / (m + 1) < ε / 2` and `k` with `√(r k) * (1 + δ) < 1 + ε`!
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : 1 + δ < 1 + ε := by
    have : δ < ε / 2 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      linarith
    linarith
  have hq_lim : Tendsto (fun k : ℕ ↦ r k * (1 + δ) ^ 2) atTop (𝓝 ((1 + δ) ^ 2)) := by
    simpa using hr_lim.mul_const ((1 + δ) ^ 2)
  have hlt_sq : (1 + δ) ^ 2 < (1 + ε) ^ 2 := by nlinarith
  obtain ⟨k, hk_sq⟩ := ((tendsto_order.mp hq_lim).2 _ hlt_sq).exists
  set q : ℝ := r k
  have hq : 1 < q := hr_gt k
  have hlogq : 0 < Real.log q := Real.log_pos hq
  -- Choose `α > 1` with `q * (1 + δ)^2 * α ≤ (1 + ε)^2`.
  have hq_sq_pos : 0 < q * (1 + δ) ^ 2 := by positivity
  let α : ℝ := ((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2
  have hα_gt : 1 < α := by
    dsimp only [α]; have : 1 < (1 + ε) ^ 2 / (q * (1 + δ) ^ 2) := (one_lt_div hq_sq_pos).mpr hk_sq
    linarith
  have hα_prod : q * (1 + δ) ^ 2 * α ≤ (1 + ε) ^ 2 := by
    dsimp only [α]
    have h1 : q * (1 + δ) ^ 2 * (((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2) =
        ((1 + ε) ^ 2 + q * (1 + δ) ^ 2) / 2 := by field_simp [hq_sq_pos.ne']
    linarith
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (hω k m))
  -- Also pick `N₂ ≥ 1` so `log(q^n) > 1` and `(n + 1) / n ≤ (n)^ (α - 1)` for all `n ≥ N₂`!
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log q) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlogq)
  obtain ⟨N₂, hN₂⟩ := (eventually_atTop.mp (hpow_lim.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (max 1 (Real.exp 1 / Real.log q))
  let N : ℕ := max N₁ (max N₂ N₃)
  filter_upwards [eventually_ge_atTop (q ^ N)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (pow_pos (by linarith) N) ht
  -- Find `n ≥ N` with `q^n ≤ t < q^(n + 1)` via `⌊log t / log q⌋₊`.
  let n : ℕ := Nat.floor (Real.log t / Real.log q)
  have hN_le_n : N ≤ n := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogq, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) N) ht
  have hqn_le_t : q ^ n ≤ t := by
    have h1 : (n : ℝ) ≤ Real.log t / Real.log q := Nat.floor_le (by
      exact div_nonneg (Real.log_nonneg (by
        have hN_ge1 : (1 : ℝ) ≤ q ^ N := one_le_pow₀ hq.le
        linarith)) hlogq.le)
    have h2 : Real.log (q ^ n) ≤ Real.log t := by
      rw [Real.log_pow]; exact (le_div_iff₀ hlogq).mp h1
    exact (Real.log_le_log_iff (pow_pos (by linarith) n) ht_pos).mp h2
  have ht_le_qn1 : t ≤ q ^ (n + 1) := by
    have h1 : Real.log t / Real.log q < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log t < Real.log (q ^ (n + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlogq).mp h1
    exact ((Real.log_lt_log_iff ht_pos (pow_pos (by linarith) (n + 1))).mp h2).le
  have hn_N1 : N₁ ≤ n + 1 := (le_max_left _ _).trans (hN_le_n.trans (Nat.le_succ n))
  have hMn : M (q ^ (n + 1)) ω < lilThreshold q δ (n + 1) := hN₁ (n + 1) hn_N1
  have hMt : M t ω < lilThreshold q δ (n + 1) := (hmono ω ht_le_qn1).trans_lt hMn
  refine hMt.trans_le ?_
  unfold lilThreshold
  have hn_pos : 0 < (n : ℝ) := by
    have : (1 : ℝ) < (N₃ : ℝ) := (le_max_left _ _).trans_lt hN₃
    have : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n
    linarith [show (N₃ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr this]
  have hll_pos : 0 < Real.log (Real.log (q ^ n)) := by
    have hN3_le : (N₃ : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n)
    have hgt_e : Real.exp 1 < (n : ℝ) * Real.log q := by
      have := (lt_of_le_of_lt (le_max_right _ _) hN₃).trans_le hN3_le
      have := mul_lt_mul_of_pos_right this hlogq
      rwa [div_mul_cancel₀ _ hlogq.ne'] at this
    rw [Real.log_pow]
    have : 1 < Real.log ((n : ℝ) * Real.log q) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log ((n : ℝ) * Real.log q) := Real.log_lt_log (Real.exp_pos 1) hgt_e
    linarith
  have hlog_step : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log t) := by
    have h1 : Real.log (q ^ (n + 1)) ≤ 2 * Real.log (q ^ n) := by
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have hN3n : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n
        have h1N3 : (1 : ℝ) < (N₃ : ℝ) := (le_max_left _ _).trans_lt hN₃
        linarith [show (N₃ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hN3n]
      nlinarith
    have h2 : (2 : ℝ) ≤ (Real.log (q ^ n)) ^ (α - 1) := by
      rw [Real.log_pow]
      exact hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hN_le_n)
    have h3 : Real.log (q ^ (n + 1)) ≤ (Real.log (q ^ n)) ^ α := by
      have hlp : 0 < Real.log (q ^ n) := by rw [Real.log_pow]; positivity
      calc Real.log (q ^ (n + 1))
          ≤ 2 * Real.log (q ^ n) := h1
        _ ≤ (Real.log (q ^ n)) ^ (α - 1) * Real.log (q ^ n) :=
            mul_le_mul_of_nonneg_right h2 hlp.le
        _ = (Real.log (q ^ n)) ^ (α - 1) * (Real.log (q ^ n)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log (q ^ n)) ^ ((α - 1) + 1) := (Real.rpow_add hlp _ _).symm
        _ = (Real.log (q ^ n)) ^ α := by congr 1; ring
    have h4 : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log (q ^ n)) := by
      have hlp : 0 < Real.log (q ^ n) := by rw [Real.log_pow]; positivity
      calc Real.log (Real.log (q ^ (n + 1)))
          ≤ Real.log ((Real.log (q ^ n)) ^ α) :=
            Real.log_le_log (by rw [Real.log_pow]; positivity) h3
        _ = α * Real.log (Real.log (q ^ n)) := Real.log_rpow hlp α
    have h5 : Real.log (Real.log (q ^ n)) ≤ Real.log (Real.log t) :=
      Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t)
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  have hsq_le : ((1 + δ) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))) ^ 2 ≤
      ((1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t))) ^ 2 := by
    have hl1_nn : 0 ≤ Real.log (Real.log (q ^ (n + 1))) :=
      (hll_pos.trans_le (Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n)
          (pow_le_pow_right₀ hq.le (Nat.le_succ n))))).le
    have hl2_nn : 0 ≤ Real.log (Real.log t) :=
      (hll_pos.trans_le (Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t))).le
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hq_step : q ^ (n + 1) ≤ q * t := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hqn_le_t (by linarith)
    calc (1 + δ) ^ 2 * (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))
        ≤ (1 + δ) ^ 2 * (2 * (q * t) * (α * Real.log (Real.log t))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hlog_step hl1_nn (by positivity))
            (by positivity)
          linarith
      _ = (q * (1 + δ) ^ 2 * α) * (2 * t * Real.log (Real.log t)) := by ring
      _ ≤ (1 + ε) ^ 2 * (2 * t * Real.log (Real.log t)) :=
          mul_le_mul_of_nonneg_right hα_prod (by positivity)
  have hnn1 : 0 ≤ (1 + δ) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1)))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [hsq_le, hnn1, hnn2]

end OptimizationDynamics.Probability.BrownianHittingLaplace
