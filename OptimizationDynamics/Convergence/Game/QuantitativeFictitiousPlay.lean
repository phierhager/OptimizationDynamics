/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.FictitiousPlay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Foundations.Probability.Martingale.Convergence

/-!
# Quantitative, stochastic, and smooth fictitious play (`11.02`–`11.04`)

This module proves finite-time, asymptotic, and almost-sure convergence theorems for:

1. **Quantitative fictitious play (`11.02`)**:
   * `zeroSumFictitiousPlay_continuous_inv_time_rate`: exact `O(1 / (1 + t))` duality-gap decay
     along classical continuous-time fictitious play `dx/dt = (a - x)/(1 + t)`;
   * `isLogitQRE_approx_nash`: every logit QRE at temperature `τ > 0` is a
     `(τ * log |A_i|)`-approximate Nash equilibrium;
   * `dampedLogitFictitiousPlay_nash_gap_rate`: finite-time Nash-regret rate for discrete damped
     smooth fictitious play combining geometric contraction with `isLogitQRE_approx_nash`.
2. **Stochastic fictitious play (`11.03`)**:
   * `stochasticFictitiousPlay_duality_gap_tendsto_zero`: pathwise convergence of Robbins–Monro
     perturbed matrix fictitious play via differential-inclusion approximation;
   * `stochasticFictitiousPlay_almost_sure_convergence`: almost-sure convergence to zero duality
     gap under coordinatewise `L²` martingale difference noise with summable step-weighted
     second moments.
3. **Smooth fictitious play (`11.04`)**:
   * `dampedLogitFictitiousPlay_converges_to_qre`: contraction-regime convergence (with general
     stepsizes `∏_{k<n} (1 - η_k(1 - ρ))` and geometric constant-step rate) to the logit QRE;
   * `smoothFictitiousPlay_continuous_reg_gap_decay`: exponential `O(e^{-t})` decay of the
     Hofbauer–Sandholm relative-entropy Lyapunov gap `entropyRegGap` and bounded-gap decay of
     the mixed-strategy duality gap in zero-sum matrix games.
-/

@[expose] public section

open Set Finset Filter Topology MeasureTheory Matrix

namespace OptimizationDynamics.Game

section QuantitativeContinuousFP

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private lemma sum_weighted_derivative_fp {K : Type*} [Fintype K] {a : K → ℝ} {f : K → ℝ} {c : ℝ}
    (ha : a ∈ simplex K) (hf : ∀ k, 0 < a k → f k = c) : (∑ k, a k * f k) = c := by
  calc
    (∑ k, a k * f k) = ∑ k, a k * c := by
      refine sum_congr rfl fun k _ ↦ ?_
      rcases lt_trichotomy (a k) 0 with hneg | hzero | hpos
      · exact absurd hneg (not_lt_of_ge (ha.1 k))
      · simp [hzero]
      · rw [hf k hpos]
    _ = c := by rw [← sum_mul, ha.2, one_mul]

/-- **Quantitative continuous-time fictitious play rate (`11.02`, Hofbauer–Sorin).**
Along any classical continuous-time fictitious play trajectory `IsZeroSumFictitiousPlayODE M x y`
(`dx/dt = (a - x)/(1 + t)`), the mixed-strategy duality gap satisfies the exact inverse-time
decay `dualityGap(x(t), y(t)) = dualityGap(x(0), y(0)) / (1 + t)` for all `t ≥ 0`.
This differs from [hofbauer2009] by establishing the exact `1 / (1 + t)` identity directly via
envelope differentiation of `(1 + t) * (U(t) - V(t))`. -/
@[main_result, cite hofbauer2009 "Section 4, continuous fictitious play in zero-sum games"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "O(1 / (1 + t))")]
theorem zeroSumFictitiousPlay_continuous_inv_time_rate (M : Matrix I J ℝ)
    {x : ℝ → I → ℝ} {y : ℝ → J → ℝ} (h : IsZeroSumFictitiousPlayODE M x y)
    {t : ℝ} (ht : 0 ≤ t) :
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) (x t) (y t) =
      dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) (x 0) (y 0) / (1 + t) := by
  rw [dualityGap_matrix_eq, dualityGap_matrix_eq]
  let U : ℝ → ℝ := fun s ↦ matrixGameUpperValue M (x s)
  let V : ℝ → ℝ := fun s ↦ matrixGameLowerValue M (y s)
  have hUac : AbsolutelyContinuousOnInterval U 0 t :=
    (matrixGameUpperValue_lipschitz M).comp_absolutelyContinuousOnInterval
      (h.absolutelyContinuous t ht).1
  have hVac : AbsolutelyContinuousOnInterval V 0 t :=
    (matrixGameLowerValue_lipschitz M).comp_absolutelyContinuousOnInterval
      (h.absolutelyContinuous t ht).2
  have hlinLip : LipschitzWith 1 (fun s : ℝ ↦ 1 + s) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp [Real.dist_eq]
  have hlin : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ 1 + s) 0 t :=
    hlinLip.lipschitzOnWith.absolutelyContinuousOnInterval
  let g : ℝ → ℝ := fun s ↦ (1 + s) * (U s - V s)
  have hg : AbsolutelyContinuousOnInterval g 0 t := hlin.mul (hUac.sub hVac)
  have hg' : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt g 0 s := by
    have hU_diff := hUac.ae_differentiableAt
    have hV_diff := hVac.ae_differentiableAt
    have hNonneg : ∀ᵐ s, s ∈ uIcc 0 t → 0 ≤ s :=
      ae_of_all _ fun _ hs ↦ (uIcc_of_le ht ▸ hs).1
    filter_upwards [h.velocity, hU_diff, hV_diff, hNonneg] with s hs hUd hVd hnn hsMem
    obtain ⟨a, b, ha, hb, hx, hy, har, hbr⟩ := hs (hnn hsMem)
    have hUd' : HasDerivAt U (deriv U s) s := (hUd hsMem).hasDerivAt
    have hVd' : HasDerivAt V (deriv V s) s := (hVd hsMem).hasDerivAt
    have hcol (j : J) (hj : 0 < b j) :
        matrixColumnLosses M ((1 / (1 + s)) • (a - x s)) j = deriv U s := by
      let F := (ContinuousLinearMap.proj j).comp (matrixColumnLosses M)
      have hd : HasDerivAt (fun r ↦ F (x r)) (F ((1 / (1 + s)) • (a - x s))) s :=
        F.hasFDerivAt.comp_hasDerivAt s hx
      have hm : IsMinOn (fun r ↦ U r - F (x r)) univ s := by
        intro r _
        have hh : F (x r) ≤ U r := le_sup' (matrixColumnLosses M (x r)) (mem_univ j)
        have hss : F (x s) = U s := hbr j hj
        change U s - F (x s) ≤ U r - F (x r)
        linarith only [hh, hss]
      have hzero := (hm.isLocalMin univ_mem).hasDerivAt_eq_zero (hUd'.sub hd)
      exact (sub_eq_zero.mp hzero).symm
    have hrow (i : I) (hi : 0 < a i) :
        matrixRowLosses M ((1 / (1 + s)) • (b - y s)) i = deriv V s := by
      let F := (ContinuousLinearMap.proj i).comp (matrixRowLosses M)
      have hd : HasDerivAt (fun r ↦ F (y r)) (F ((1 / (1 + s)) • (b - y s))) s :=
        F.hasFDerivAt.comp_hasDerivAt s hy
      have hm : IsMinOn (fun r ↦ F (y r) - V r) univ s := by
        intro r _
        have hh : V r ≤ F (y r) :=
          neg_le.mp (le_sup' (fun k ↦ -matrixRowLosses M (y r) k) (mem_univ i))
        have hss : F (y s) = V s := har i hi
        change F (y s) - V s ≤ F (y r) - V r
        linarith only [hh, hss]
      exact sub_eq_zero.mp ((hm.isLocalMin univ_mem).hasDerivAt_eq_zero (hd.sub hVd'))
    have eU := sum_weighted_derivative_fp hb hcol
    have eV := sum_weighted_derivative_fp ha hrow
    have eU' := sum_weighted_derivative_fp hb (show ∀ j, 0 < b j →
      matrixColumnLosses M (x s) j = U s from hbr)
    have eV' := sum_weighted_derivative_fp ha (show ∀ i, 0 < a i →
      matrixRowLosses M (y s) i = V s from har)
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib] at eU eV
    have hU_pull : ∑ j, b j * (1 / (1 + s) * matrixColumnLosses M (x s) j) =
        (1 / (1 + s)) * U s := by
      rw [← eU', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hU_pull_a : ∑ j, b j * (1 / (1 + s) * matrixColumnLosses M a j) =
        (1 / (1 + s)) * ∑ j, b j * matrixColumnLosses M a j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hV_pull : ∑ i, a i * (1 / (1 + s) * matrixRowLosses M (y s) i) =
        (1 / (1 + s)) * V s := by
      rw [← eV', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hV_pull_b : ∑ i, a i * (1 / (1 + s) * matrixRowLosses M b i) =
        (1 / (1 + s)) * ∑ i, a i * matrixRowLosses M b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hU_pull_a, hU_pull] at eU
    rw [hV_pull_b, hV_pull] at eV
    have hsum_ab := sum_mul_matrixLosses M a b
    have hs1 : 0 < 1 + s := by linarith [hnn hsMem]
    have heq : deriv U s - deriv V s = -(1 / (1 + s)) * (U s - V s) := by
      rw [hsum_ab] at eV
      linarith only [eU, eV]
    have hlin_d : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := by
      simpa using (hasDerivAt_id' s).const_add (1 : ℝ)
    have hmul : HasDerivAt g (1 * (U s - V s) + (1 + s) * (deriv U s - deriv V s)) s :=
      hlin_d.mul (hUd'.sub hVd')
    have hzero : 1 * (U s - V s) + (1 + s) * (deriv U s - deriv V s) = 0 := by
      rw [heq]
      field_simp [hs1.ne']
      ring
    simpa only [hzero] using hmul
  obtain ⟨C, hC⟩ := hg.const_of_ae_hasDerivAt_zero hg'
  rw [uIcc_of_le ht] at hC
  have hh := (hC t ⟨ht, le_rfl⟩).trans (hC 0 ⟨le_rfl, ht⟩).symm
  dsimp only [g] at hh
  rw [add_zero, one_mul] at hh
  have ht1 : 0 < 1 + t := by linarith
  exact eq_div_of_mul_eq ht1.ne' (by linarith only [hh])

end QuantitativeContinuousFP

section SmoothAndQuantalResponse

private lemma negEntropy_nonpos_of_mem_simplex {K : Type*} [Fintype K]
    {p : K → ℝ} (hp : p ∈ simplex K) : negEntropy p ≤ 0 := by
  refine Finset.sum_nonpos fun k _ ↦ ?_
  exact Real.mul_log_nonpos (hp.1 k) (le_one_of_mem_simplex hp k)

private lemma neg_negEntropy_le_log_card {K : Type*} [Fintype K] [Nonempty K]
    {p : K → ℝ} (hp : p ∈ simplex K) :
    -negEntropy p ≤ Real.log (Fintype.card K : ℝ) := by
  have hkl : 0 ≤ relativeEntropy p (simplexBarycenter K) :=
    relativeEntropy_nonneg_of_mem hp simplexBarycenter_mem_positiveSimplex
  have hcard : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have heq : relativeEntropy p (simplexBarycenter K) =
      negEntropy p + Real.log (Fintype.card K : ℝ) := by
    simp only [relativeEntropy, negEntropy, simplexBarycenter, Real.log_inv, sub_neg_eq_add,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  linarith

/-- **Logit QRE Nash approximation (`11.02` & `11.04`, McKelvey–Palfrey).**
Every logit quantal-response equilibrium `xStar` of a finite normal-form game `ℓ` at
temperature `τ > 0` is a `(τ * log |A_i|)`-approximate Nash equilibrium: no player `i` can
reduce their expected loss by more than `τ * log |A_i|` via any mixed strategy deviation.
This differs from [mckelvey1995] by quantifying the Nash approximation gap of a logit QRE via
relative-entropy duality on `simplex (A i)`. -/
@[main_result, cite mckelvey1995 "Theorem 1, logit quantal response equilibrium"
    (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := lastIterate)
    (rate := "tau * log |A_i|")]
theorem isLogitQRE_approx_nash {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {τ : ℝ} {xStar : ∀ j, A j → ℝ}
    (hqre : Game.IsLogitQRE ℓ τ xStar) (i : ι) {y : A i → ℝ} (hy : y ∈ simplex (A i)) :
    Game.expectedLoss ℓ i xStar - Game.expectedLoss ℓ i (Game.deviate xStar i y) ≤
      τ * Real.log (Fintype.card (A i) : ℝ) := by
  have hτ : 0 < τ := hqre.1
  have hx_mem : xStar i ∈ simplex (A i) := by
    rw [← hqre.eq]
    exact positiveSimplex_subset_simplex (softmax_mem_positiveSimplex _)
  have hmin : IsMinOn (entropyRegularizedLoss τ (Game.lossVector ℓ i xStar)) (simplex (A i))
      (xStar i) :=
    (isMinOn_entropyRegularizedLoss_iff hτ (Game.lossVector ℓ i xStar) hx_mem).mpr
      (congr_fun hqre.eq.symm i)
  have hle := hmin hy
  dsimp only [entropyRegularizedLoss] at hle
  rw [Game.expectedLoss_eq_sum_mul_lossVector, Game.expectedLoss_deviate_eq_sum_mul_lossVector]
  have hne_y : negEntropy y ≤ 0 := negEntropy_nonpos_of_mem_simplex hy
  have hne_x : -negEntropy (xStar i) ≤ Real.log (Fintype.card (A i) : ℝ) :=
    neg_negEntropy_le_log_card hx_mem
  have hle' : (∑ b, xStar i b * Game.lossVector ℓ i xStar b) + τ * negEntropy (xStar i) ≤
      (∑ b, y b * Game.lossVector ℓ i xStar b) + τ * negEntropy y := hle
  have hdiff : (∑ b, xStar i b * Game.lossVector ℓ i xStar b) -
      (∑ b, y b * Game.lossVector ℓ i xStar b) ≤ τ * (negEntropy y - negEntropy (xStar i)) := by
    rw [mul_sub]
    linarith [hle']
  exact hdiff.trans (mul_le_mul_of_nonneg_left (by linarith) hτ.le)

/-- **Contraction convergence of damped smooth fictitious play (`11.04`, Fudenberg–Levine).**
Suppose the loss-vector map `x ↦ lossVector ℓ i x` is `K`-Lipschitz on `(∀ j, A j → ℝ)` and the
smoothing temperature satisfies `2 * K < τ`. Then damped logit fictitious play
`x_{n+1} = (1 - η_n) x_n + η_n logitResponse ℓ τ x_n` contracts linearly toward the unique logit
QRE `xStar` at cumulative factor `∏ k ∈ range n, (1 - η k * (1 - 2 * K / τ))`, and converges to
`xStar` whenever `∑ k, η k = ∞`. This differs from [fudenberg1998] by establishing explicit
finite-step contraction factors for arbitrary stepsizes `0 ≤ η k ≤ 1`. -/
@[main_result, cite fudenberg1998 "Chapter 4, smooth fictitious play contraction"
    (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := lastIterate)
    (rate := "prod_{k<n} (1 - eta_k * (1 - 2*K/tau))")]
theorem dampedLogitFictitiousPlay_converges_to_qre {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {K τ : ℝ} (hK : 0 ≤ K) (hτ : 2 * K < τ)
    (hLip : ∀ i x y, ‖Game.lossVector ℓ i x - Game.lossVector ℓ i y‖ ≤ K * ‖x - y‖)
    {xStar : ∀ j, A j → ℝ} (hqre : Game.IsLogitQRE ℓ τ xStar)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n ∧ η n ≤ 1) (x₀ : ∀ i, A i → ℝ) :
    (∀ n, ‖dampedLogitFictitiousPlay ℓ τ η x₀ n - xStar‖ ≤
        (∏ k ∈ range n, (1 - η k * (1 - 2 * K / τ))) * ‖x₀ - xStar‖) ∧
      (Tendsto (fun n ↦ ∑ k ∈ range n, η k) atTop atTop →
        Tendsto (dampedLogitFictitiousPlay ℓ τ η x₀) atTop (𝓝 xStar)) := by
  have hτpos : 0 < τ := lt_of_le_of_lt (by positivity) hτ
  let ρ : ℝ := 2 * K / τ
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := (div_lt_one hτpos).mpr hτ
  have hcontr : ∀ x, ‖Game.logitResponse ℓ τ x - xStar‖ ≤ ρ * ‖x - xStar‖ := by
    intro x
    have hfp : Game.logitResponse ℓ τ xStar = xStar := hqre.eq
    conv_lhs => rw [← hfp]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ_nonneg (norm_nonneg _))).mpr fun i ↦ ?_
    have hsm := lipschitzWith_softmax.dist_le_mul
      (fun b ↦ -Game.lossVector ℓ i x b / τ) (fun b ↦ -Game.lossVector ℓ i xStar b / τ)
    rw [dist_eq_norm, dist_eq_norm] at hsm
    have hdiff_norm :
        ‖(fun b ↦ -Game.lossVector ℓ i x b / τ) - (fun b ↦ -Game.lossVector ℓ i xStar b / τ)‖ =
          (1 / τ) * ‖Game.lossVector ℓ i x - Game.lossVector ℓ i xStar‖ := by
      have heq :
          (fun b ↦ -Game.lossVector ℓ i x b / τ) - (fun b ↦ -Game.lossVector ℓ i xStar b / τ) =
            (-1 / τ) • (Game.lossVector ℓ i x - Game.lossVector ℓ i xStar) := by
        ext b
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hτpos]
    calc ‖Game.logitResponse ℓ τ x i - Game.logitResponse ℓ τ xStar i‖
        ≤ 2 * ‖(fun b ↦ -Game.lossVector ℓ i x b / τ) -
            (fun b ↦ -Game.lossVector ℓ i xStar b / τ)‖ := by
          dsimp only [Game.logitResponse]
          simpa using hsm
      _ = (2 / τ) * ‖Game.lossVector ℓ i x - Game.lossVector ℓ i xStar‖ := by
          rw [hdiff_norm]; ring
      _ ≤ (2 / τ) * (K * ‖x - xStar‖) :=
          mul_le_mul_of_nonneg_left (hLip i x xStar) (by positivity)
      _ = ρ * ‖x - xStar‖ := by dsimp only [ρ]; ring
  have hrate : ∀ n, ‖dampedLogitFictitiousPlay ℓ τ η x₀ n - xStar‖ ≤
      (∏ k ∈ range n, (1 - η k * (1 - ρ))) * ‖x₀ - xStar‖ := by
    intro n
    induction n with
    | zero => simp [dampedLogitFictitiousPlay]
    | succ n ih =>
        let xn := dampedLogitFictitiousPlay ℓ τ η x₀ n
        have hstep_eq : dampedLogitFictitiousPlay ℓ τ η x₀ (n + 1) - xStar =
            (1 - η n) • (xn - xStar) + η n • (Game.logitResponse ℓ τ xn - xStar) := by
          ext i a
          change (1 - η n) * xn i a + η n * Game.logitResponse ℓ τ xn i a - xStar i a =
            (1 - η n) * (xn i a - xStar i a) + η n * (Game.logitResponse ℓ τ xn i a - xStar i a)
          ring
        have h1 : 0 ≤ 1 - η n := sub_nonneg.mpr (hη n).2
        have hstep_le : ‖dampedLogitFictitiousPlay ℓ τ η x₀ (n + 1) - xStar‖ ≤
            (1 - η n * (1 - ρ)) * ‖xn - xStar‖ := by
          rw [hstep_eq]
          calc ‖(1 - η n) • (xn - xStar) + η n • (Game.logitResponse ℓ τ xn - xStar)‖
              ≤ ‖(1 - η n) • (xn - xStar)‖ + ‖η n • (Game.logitResponse ℓ τ xn - xStar)‖ :=
                norm_add_le _ _
            _ = (1 - η n) * ‖xn - xStar‖ + η n * ‖Game.logitResponse ℓ τ xn - xStar‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg h1,
                  Real.norm_of_nonneg (hη n).1]
            _ ≤ (1 - η n) * ‖xn - xStar‖ + η n * (ρ * ‖xn - xStar‖) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcontr xn) (hη n).1)
            _ = (1 - η n * (1 - ρ)) * ‖xn - xStar‖ := by ring
        have hfac_nn : 0 ≤ 1 - η n * (1 - ρ) := by
          have : η n * (1 - ρ) ≤ 1 := by nlinarith [(hη n).1, (hη n).2, hρ_nonneg, hρ_lt]
          linarith
        calc ‖dampedLogitFictitiousPlay ℓ τ η x₀ (n + 1) - xStar‖
            ≤ (1 - η n * (1 - ρ)) * ‖xn - xStar‖ := hstep_le
          _ ≤ (1 - η n * (1 - ρ)) * ((∏ k ∈ range n, (1 - η k * (1 - ρ))) * ‖x₀ - xStar‖) :=
              mul_le_mul_of_nonneg_left ih hfac_nn
          _ = (∏ k ∈ range (n + 1), (1 - η k * (1 - ρ))) * ‖x₀ - xStar‖ := by
              rw [prod_range_succ]; ring
  refine ⟨hrate, fun hsum ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) hrate ?_
  have hexp_bound : ∀ n, (∏ k ∈ range n, (1 - η k * (1 - ρ))) * ‖x₀ - xStar‖ ≤
      Real.exp (-(1 - ρ) * ∑ k ∈ range n, η k) * ‖x₀ - xStar‖ := fun n ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hprod_le : ∏ k ∈ range n, (1 - η k * (1 - ρ)) ≤
        ∏ k ∈ range n, Real.exp (-(η k * (1 - ρ))) := by
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hm0 : 0 ≤ 1 - η m * (1 - ρ) := by
            have : η m * (1 - ρ) ≤ 1 := by nlinarith [(hη m).1, (hη m).2, hρ_nonneg, hρ_lt]
            linarith
          have hm_le : 1 - η m * (1 - ρ) ≤ Real.exp (-(η m * (1 - ρ))) :=
            Real.one_sub_le_exp_neg _
          have hexp_nn : 0 ≤ ∏ k ∈ range m, Real.exp (-(η k * (1 - ρ))) :=
            Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
          exact mul_le_mul ih hm_le hm0 hexp_nn
    refine hprod_le.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hlim_exp : Tendsto (fun n ↦ Real.exp (-(1 - ρ) * ∑ k ∈ range n, η k) * ‖x₀ - xStar‖)
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -(1 - ρ) * ∑ k ∈ range n, η k) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hsum
    simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const ‖x₀ - xStar‖
  exact squeeze_zero (fun n ↦ mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
    nlinarith [(hη k).1, (hη k).2, hρ_nonneg, hρ_lt]) (norm_nonneg _)) hexp_bound hlim_exp

/-- **Quantitative finite-time Nash-gap rate for damped smooth fictitious play (`11.02`).**
Under constant step size `0 ≤ η ≤ 1` in the contraction regime `2 * K < τ`, if each player's
expected loss is `L`-Lipschitz in the strategy profile, then the Nash regret gap at iterate `n`
decays geometrically up to the logit quantization floor `τ * log |A_i|`:
`expectedLoss ℓ i (x n) - expectedLoss ℓ i (deviate (x n) i y) ≤`
`2 * L * (1 - η * (1 - 2 * K / τ))^n * ‖x₀ - xStar‖ + τ * log |A_i|`.
This differs from [fudenberg1998] by giving a non-asymptotic Nash-regret bound combining the
contraction factor with `isLogitQRE_approx_nash`. -/
@[main_result, cite fudenberg1998 "Chapter 4, smooth fictitious play Nash approximation"
    (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := lastIterate)
    (rate := "2*L*(1 - eta*(1 - 2*K/tau))^n * ||x0 - x*|| + tau * log |A_i|")]
theorem dampedLogitFictitiousPlay_nash_gap_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {K L τ η : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : 2 * K < τ)
    (hη : 0 ≤ η ∧ η ≤ 1)
    (hLip : ∀ i x y, ‖Game.lossVector ℓ i x - Game.lossVector ℓ i y‖ ≤ K * ‖x - y‖)
    (hExpLip : ∀ i x y, |Game.expectedLoss ℓ i x - Game.expectedLoss ℓ i y| ≤ L * ‖x - y‖)
    {xStar : ∀ j, A j → ℝ} (hqre : Game.IsLogitQRE ℓ τ xStar)
    (x₀ : ∀ i, A i → ℝ) (n : ℕ) (i : ι) {y : A i → ℝ} (hy : y ∈ simplex (A i)) :
    let xn := dampedLogitFictitiousPlay ℓ τ (fun _ ↦ η) x₀ n
    Game.expectedLoss ℓ i xn - Game.expectedLoss ℓ i (Game.deviate xn i y) ≤
      2 * L * (1 - η * (1 - 2 * K / τ)) ^ n * ‖x₀ - xStar‖ +
        τ * Real.log (Fintype.card (A i) : ℝ) := by
  intro xn
  have hcontr := (dampedLogitFictitiousPlay_converges_to_qre ℓ hK hτ hLip hqre
    (fun _ ↦ hη) x₀).1 n
  simp only [Finset.prod_const, Finset.card_range] at hcontr
  have hdev_norm : ‖Game.deviate xn i y - Game.deviate xStar i y‖ ≤ ‖xn - xStar‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [Pi.sub_apply, Game.deviate_same, sub_self, norm_zero]
      exact norm_nonneg _
    · simp only [Pi.sub_apply, Game.deviate_of_ne _ hj]
      exact norm_le_pi_norm (xn - xStar) j
  have h1 : |Game.expectedLoss ℓ i xn - Game.expectedLoss ℓ i xStar| ≤ L * ‖xn - xStar‖ :=
    hExpLip i xn xStar
  have h2 : |Game.expectedLoss ℓ i (Game.deviate xStar i y) -
      Game.expectedLoss ℓ i (Game.deviate xn i y)| ≤ L * ‖xn - xStar‖ :=
    (hExpLip i _ _).trans (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hdev_norm) hL)
  have hqre_gap := isLogitQRE_approx_nash ℓ hqre i hy
  have htri : Game.expectedLoss ℓ i xn - Game.expectedLoss ℓ i (Game.deviate xn i y) ≤
      2 * L * ‖xn - xStar‖ + τ * Real.log (Fintype.card (A i) : ℝ) := by
    linarith [(le_abs_self _).trans h1, (le_abs_self _).trans h2, hqre_gap]
  calc Game.expectedLoss ℓ i xn - Game.expectedLoss ℓ i (Game.deviate xn i y)
      ≤ 2 * L * ‖xn - xStar‖ + τ * Real.log (Fintype.card (A i) : ℝ) := htri
    _ ≤ 2 * L * ((1 - η * (1 - 2 * K / τ)) ^ n * ‖x₀ - xStar‖) +
          τ * Real.log (Fintype.card (A i) : ℝ) := by
        gcongr
    _ = 2 * L * (1 - η * (1 - 2 * K / τ)) ^ n * ‖x₀ - xStar‖ +
          τ * Real.log (Fintype.card (A i) : ℝ) := by ring

end SmoothAndQuantalResponse

section SmoothZeroSumFlow

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private lemma entropyRegGap_eq_potential (M : Matrix I J ℝ) {τ : ℝ} (hτ : 0 < τ)
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ simplex I) (hy : y ∈ simplex J) :
    entropyRegGap M τ x y =
      τ * negEntropy x + τ * negEntropy y +
        τ * logSumExp (fun i ↦ -matrixRowLosses M y i / τ) +
        τ * logSumExp (fun j ↦ matrixColumnLosses M x j / τ) := by
  let zx : I → ℝ := fun i ↦ -matrixRowLosses M y i / τ
  let zy : J → ℝ := fun j ↦ matrixColumnLosses M x j / τ
  have hklx : relativeEntropy x (softmax zx) =
      logSumExp zx - ∑ i, x i * zx i + negEntropy x :=
    relativeEntropy_softmax hx.2 zx
  have hkly : relativeEntropy y (softmax zy) =
      logSumExp zy - ∑ j, y j * zy j + negEntropy y :=
    relativeEntropy_softmax hy.2 zy
  have hsumx : τ * (∑ i, x i * zx i) = -∑ i, x i * matrixRowLosses M y i := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [zx]
    field_simp [hτ.ne']
  have hsumy : τ * (∑ j, y j * zy j) = ∑ j, y j * matrixColumnLosses M x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [zy]
    field_simp [hτ.ne']
  have hcross := sum_mul_matrixLosses M x y
  dsimp only [entropyRegGap]
  rw [hklx, hkly]
  simp only [mul_add, mul_sub]
  linarith [hsumx, hsumy, hcross]

private lemma hasDerivAt_entropyRegPot (M : Matrix I J ℝ) {τ : ℝ}
    {x : ℝ → I → ℝ} {y : ℝ → J → ℝ} (h : IsSmoothZeroSumSolution M τ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    let bx := softmax (fun i ↦ -matrixRowLosses M (y t) i / τ)
    let by_ := softmax (fun j ↦ matrixColumnLosses M (x t) j / τ)
    HasDerivAt (fun s ↦
        τ * negEntropy (x s) + τ * negEntropy (y s) +
          τ * logSumExp (fun i ↦ -matrixRowLosses M (y s) i / τ) +
          τ * logSumExp (fun j ↦ matrixColumnLosses M (x s) j / τ))
      (-(τ * relativeEntropy (x t) bx + τ * relativeEntropy bx (x t) +
         τ * relativeEntropy (y t) by_ + τ * relativeEntropy by_ (y t))) t := by
  intro bx by_
  have hτ : 0 < τ := h.temp_pos
  have hpos := h.mem_positiveSimplex ht
  have hx_vel : HasDerivAt x (bx - x t) t := (h.velocity t ht).1
  have hy_vel : HasDerivAt y (by_ - y t) t := (h.velocity t ht).2
  have hneg_x : HasDerivAt (fun s ↦ τ * negEntropy (x s))
      (τ * ∑ i, (Real.log (x t i) + 1) * (bx i - x t i)) t := by
    have hf := (hasFDerivAt_negEntropy hpos.1).comp_hasDerivAt t hx_vel
    simpa [smul_eq_mul, mul_comm] using hf.const_mul τ
  have hneg_y : HasDerivAt (fun s ↦ τ * negEntropy (y s))
      (τ * ∑ j, (Real.log (y t j) + 1) * (by_ j - y t j)) t := by
    have hf := (hasFDerivAt_negEntropy hpos.2).comp_hasDerivAt t hy_vel
    simpa [smul_eq_mul, mul_comm] using hf.const_mul τ
  let Fx : (J → ℝ) →L[ℝ] (I → ℝ) := (-1 / τ) • matrixRowLosses M
  let Fy : (I → ℝ) →L[ℝ] (J → ℝ) := (1 / τ) • matrixColumnLosses M
  have hzx_eq : ∀ s, (fun i ↦ -matrixRowLosses M (y s) i / τ) = Fx (y s) := fun s ↦ by
    ext i
    simp only [Fx, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hzy_eq : ∀ s, (fun j ↦ matrixColumnLosses M (x s) j / τ) = Fy (x s) := fun s ↦ by
    ext j
    simp only [Fy, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlse_x : HasDerivAt (fun s ↦ τ * logSumExp (fun i ↦ -matrixRowLosses M (y s) i / τ))
      (τ * ∑ i, bx i * Fx (by_ - y t) i) t := by
    have hcomp := (hasFDerivAt_logSumExp (Fx (y t))).comp_hasDerivAt t
      (Fx.hasFDerivAt.comp_hasDerivAt t hy_vel)
    simp_rw [hzx_eq]
    simpa [bx, hzx_eq t, smul_eq_mul] using hcomp.const_mul τ
  have hlse_y : HasDerivAt (fun s ↦ τ * logSumExp (fun j ↦ matrixColumnLosses M (x s) j / τ))
      (τ * ∑ j, by_ j * Fy (bx - x t) j) t := by
    have hcomp := (hasFDerivAt_logSumExp (Fy (x t))).comp_hasDerivAt t
      (Fy.hasFDerivAt.comp_hasDerivAt t hx_vel)
    simp_rw [hzy_eq]
    simpa [by_, hzy_eq t, smul_eq_mul] using hcomp.const_mul τ
  let pot : ℝ → ℝ := fun s ↦
    τ * negEntropy (x s) + τ * negEntropy (y s) +
      τ * logSumExp (fun i ↦ -matrixRowLosses M (y s) i / τ) +
      τ * logSumExp (fun j ↦ matrixColumnLosses M (x s) j / τ)
  have hpot_deriv : HasDerivAt pot
      (τ * ∑ i, (Real.log (x t i) + 1) * (bx i - x t i) +
       τ * ∑ j, (Real.log (y t j) + 1) * (by_ j - y t j) +
       τ * ∑ i, bx i * Fx (by_ - y t) i +
       τ * ∑ j, by_ j * Fy (bx - x t) j) t :=
    ((hneg_x.add hneg_y).add hlse_x).add hlse_y
  have hval :
      τ * ∑ i, (Real.log (x t i) + 1) * (bx i - x t i) +
      τ * ∑ j, (Real.log (y t j) + 1) * (by_ j - y t j) +
      τ * ∑ i, bx i * Fx (by_ - y t) i +
      τ * ∑ j, by_ j * Fy (bx - x t) j =
      -(τ * relativeEntropy (x t) bx + τ * relativeEntropy bx (x t) +
         τ * relativeEntropy (y t) by_ + τ * relativeEntropy by_ (y t)) := by
    have hbx_mem : bx ∈ positiveSimplex I := softmax_mem_positiveSimplex _
    have hby_mem : by_ ∈ positiveSimplex J := softmax_mem_positiveSimplex _
    have hsum_dx : ∑ i, (bx i - x t i) = 0 := by
      rw [Finset.sum_sub_distrib, hbx_mem.2, hpos.1.2, sub_self]
    have hsum_dy : ∑ j, (by_ j - y t j) = 0 := by
      rw [Finset.sum_sub_distrib, hby_mem.2, hpos.2.2, sub_self]
    have hlog_bx : ∀ i, Real.log (bx i) = -matrixRowLosses M (y t) i / τ - logSumExp (Fx (y t)) :=
      fun i ↦ by
        have hbxi : bx i = softmax (Fx (y t)) i := by dsimp only [bx]; rw [hzx_eq t]
        rw [hbxi, log_softmax, ← hzx_eq t]
    have hlog_by : ∀ j,
        Real.log (by_ j) = matrixColumnLosses M (x t) j / τ - logSumExp (Fy (x t)) :=
      fun j ↦ by
        have hbyj : by_ j = softmax (Fy (x t)) j := by dsimp only [by_]; rw [hzy_eq t]
        rw [hbyj, log_softmax, ← hzy_eq t]
    have h1 : τ * ∑ i, (Real.log (x t i) + 1) * (bx i - x t i) =
        τ * ∑ i, Real.log (x t i) * (bx i - x t i) := by
      congr 1
      calc ∑ i, (Real.log (x t i) + 1) * (bx i - x t i)
          = ∑ i, Real.log (x t i) * (bx i - x t i) + ∑ i, (bx i - x t i) := by
            simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
        _ = ∑ i, Real.log (x t i) * (bx i - x t i) := by rw [hsum_dx, add_zero]
    have h2 : τ * ∑ j, (Real.log (y t j) + 1) * (by_ j - y t j) =
        τ * ∑ j, Real.log (y t j) * (by_ j - y t j) := by
      congr 1
      calc ∑ j, (Real.log (y t j) + 1) * (by_ j - y t j)
          = ∑ j, Real.log (y t j) * (by_ j - y t j) + ∑ j, (by_ j - y t j) := by
            simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
        _ = ∑ j, Real.log (y t j) * (by_ j - y t j) := by rw [hsum_dy, add_zero]
    have h3 : τ * ∑ i, bx i * Fx (by_ - y t) i =
        -(∑ i, bx i * matrixRowLosses M by_ i) + ∑ i, bx i * matrixRowLosses M (y t) i := by
      simp only [Fx, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hτ.ne']
      ring
    have h4 : τ * ∑ j, by_ j * Fy (bx - x t) j =
        (∑ j, by_ j * matrixColumnLosses M bx j) - ∑ j, by_ j * matrixColumnLosses M (x t) j := by
      simp only [Fy, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, map_sub, Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hτ.ne']
    have hlogx_sum : τ * ∑ i, (bx i - x t i) * Real.log (bx i) =
        -(∑ i, (bx i - x t i) * matrixRowLosses M (y t) i) := by
      calc τ * ∑ i, (bx i - x t i) * Real.log (bx i)
          = τ * ∑ i, (bx i - x t i) * (-matrixRowLosses M (y t) i / τ - logSumExp (Fx (y t))) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hlog_bx i]
        _ = ∑ i, (-(bx i - x t i) * matrixRowLosses M (y t) i) -
              τ * logSumExp (Fx (y t)) * ∑ i, (bx i - x t i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hτ.ne']
        _ = -(∑ i, (bx i - x t i) * matrixRowLosses M (y t) i) := by
            rw [hsum_dx, mul_zero, sub_zero, ← Finset.sum_neg_distrib]
            congr 1
            funext i
            ring
    have hlogy_sum : τ * ∑ j, (by_ j - y t j) * Real.log (by_ j) =
        ∑ j, (by_ j - y t j) * matrixColumnLosses M (x t) j := by
      calc τ * ∑ j, (by_ j - y t j) * Real.log (by_ j)
          = τ * ∑ j, (by_ j - y t j) *
              (matrixColumnLosses M (x t) j / τ - logSumExp (Fy (x t))) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hlog_by j]
        _ = ∑ j, (by_ j - y t j) * matrixColumnLosses M (x t) j -
              τ * logSumExp (Fy (x t)) * ∑ j, (by_ j - y t j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hτ.ne']
        _ = ∑ j, (by_ j - y t j) * matrixColumnLosses M (x t) j := by
            rw [hsum_dy, mul_zero, sub_zero]
    have hkl_x : relativeEntropy (x t) bx + relativeEntropy bx (x t) =
        -(∑ i, (bx i - x t i) * (Real.log (x t i) - Real.log (bx i))) := by
      simp only [relativeEntropy, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hkl_y : relativeEntropy (y t) by_ + relativeEntropy by_ (y t) =
        -(∑ j, (by_ j - y t j) * (Real.log (y t j) - Real.log (by_ j))) := by
      simp only [relativeEntropy, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcross_b := sum_mul_matrixLosses M bx by_
    have hcross_t := sum_mul_matrixLosses M (x t) (y t)
    have hx_split : ∑ i, (bx i - x t i) * (Real.log (x t i) - Real.log (bx i)) =
        ∑ i, Real.log (x t i) * (bx i - x t i) - ∑ i, (bx i - x t i) * Real.log (bx i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hy_split : ∑ j, (by_ j - y t j) * (Real.log (y t j) - Real.log (by_ j)) =
        ∑ j, Real.log (y t j) * (by_ j - y t j) - ∑ j, (by_ j - y t j) * Real.log (by_ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hkl_x' : -(τ * relativeEntropy (x t) bx + τ * relativeEntropy bx (x t)) =
        τ * ∑ i, (bx i - x t i) * (Real.log (x t i) - Real.log (bx i)) := by
      rw [← mul_add, hkl_x]
      ring
    have hkl_y' : -(τ * relativeEntropy (y t) by_ + τ * relativeEntropy by_ (y t)) =
        τ * ∑ j, (by_ j - y t j) * (Real.log (y t j) - Real.log (by_ j)) := by
      rw [← mul_add, hkl_y]
      ring
    have hsum_neg : -(τ * relativeEntropy (x t) bx + τ * relativeEntropy bx (x t) +
          τ * relativeEntropy (y t) by_ + τ * relativeEntropy by_ (y t)) =
        -(τ * relativeEntropy (x t) bx + τ * relativeEntropy bx (x t)) +
          -(τ * relativeEntropy (y t) by_ + τ * relativeEntropy by_ (y t)) := by ring
    rw [h1, h2, h3, h4, hsum_neg, hkl_x', hkl_y', hx_split, hy_split]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at *
    linarith [hlogx_sum, hlogy_sum, hcross_b, hcross_t]
  rw [hval] at hpot_deriv
  exact hpot_deriv

/-- **Exponential regularized-gap decay in continuous zero-sum smooth fictitious play (`11.04`,
Hofbauer–Sandholm).**
Along any continuous-time zero-sum logit best-response flow `IsSmoothZeroSumSolution M τ x y`,
the Hofbauer–Sandholm relative-entropy Lyapunov gap `entropyRegGap M τ` decays exponentially at
rate `e^{-t}` for all `t ≥ 0`, and consequently the mixed-strategy duality gap is bounded by
`exp(-t) * entropyRegGap M τ (x 0) (y 0) + τ * (log |I| + log |J|)`. This differs from
[hofbauer2009] by giving explicit exponential decay constants via `entropyRegGap`. -/
@[main_result, cite hofbauer2009 "Section 5, logit / perturbed best-response dynamics"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := smoothBestResponse) (mode := lastIterate)
    (rate := "O(exp(-t))")]
theorem smoothFictitiousPlay_continuous_reg_gap_decay (M : Matrix I J ℝ) {τ : ℝ}
    {x : ℝ → I → ℝ} {y : ℝ → J → ℝ} (h : IsSmoothZeroSumSolution M τ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    entropyRegGap M τ (x t) (y t) ≤
        Real.exp (-t) * entropyRegGap M τ (x 0) (y 0) ∧
      dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) (x t) (y t) ≤
        Real.exp (-t) * entropyRegGap M τ (x 0) (y 0) +
          τ * (Real.log (Fintype.card I : ℝ) + Real.log (Fintype.card J : ℝ)) := by
  have hτ : 0 < τ := h.temp_pos
  have hcont_x : ContinuousOn x (Ici 0) := fun s hs ↦
    (h.velocity s hs).1.continuousAt.continuousWithinAt
  have hcont_y : ContinuousOn y (Ici 0) := fun s hs ↦
    (h.velocity s hs).2.continuousAt.continuousWithinAt
  let pot : ℝ → ℝ := fun s ↦
    τ * negEntropy (x s) + τ * negEntropy (y s) +
      τ * logSumExp (fun i ↦ -matrixRowLosses M (y s) i / τ) +
      τ * logSumExp (fun j ↦ matrixColumnLosses M (x s) j / τ)
  have hcont_pot : ContinuousOn pot (Ici 0) := by
    have hx_ne : ∀ s ∈ Ici (0 : ℝ), ∀ i, x s i ≠ 0 :=
      fun s hs i ↦ ((h.mem_positiveSimplex hs).1.1 i).ne'
    have hy_ne : ∀ s ∈ Ici (0 : ℝ), ∀ j, y s j ≠ 0 :=
      fun s hs j ↦ ((h.mem_positiveSimplex hs).2.1 j).ne'
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
      (ContinuousOn.mul continuousOn_const <| continuousOn_finsetSum _ fun i _ ↦
        ((continuous_apply i).continuousOn.comp hcont_x (Set.mapsTo_univ _ _)).mul
          (((continuous_apply i).continuousOn.comp hcont_x (Set.mapsTo_univ _ _)).log
            fun s hs ↦ hx_ne s hs i))
      (ContinuousOn.mul continuousOn_const <| continuousOn_finsetSum _ fun j _ ↦
        ((continuous_apply j).continuousOn.comp hcont_y (Set.mapsTo_univ _ _)).mul
          (((continuous_apply j).continuousOn.comp hcont_y (Set.mapsTo_univ _ _)).log
            fun s hs ↦ hy_ne s hs j)))
      (ContinuousOn.mul continuousOn_const <| continuous_logSumExp.comp_continuousOn <|
        continuousOn_pi.mpr fun i ↦ (((ContinuousLinearMap.proj i).comp
          (matrixRowLosses M)).continuous.neg.div_const τ).comp_continuousOn hcont_y))
      (ContinuousOn.mul continuousOn_const <| continuous_logSumExp.comp_continuousOn <|
        continuousOn_pi.mpr fun j ↦ (((ContinuousLinearMap.proj j).comp
          (matrixColumnLosses M)).continuous.div_const τ).comp_continuousOn hcont_x)
  have hcongr_Ici : EqOn (fun s ↦ entropyRegGap M τ (x s) (y s)) pot (Ici 0) := fun s hs ↦
    entropyRegGap_eq_potential M hτ (h.feasible s hs).1 (h.feasible s hs).2
  let g : ℝ → ℝ := fun s ↦ Real.exp s * pot s
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Real.continuous_exp.continuousOn.mul hcont_pot) ?_ ?_
    · intro s hs
      have hds := (Real.hasDerivAt_exp s).fun_mul
        (hasDerivAt_entropyRegPot M h (interior_subset hs))
      exact hds.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      have hd := hasDerivAt_entropyRegPot M h hs0
      have hprod := (Real.hasDerivAt_exp s).fun_mul hd
      have hderiv_g : deriv g s = Real.exp s * pot s + Real.exp s *
          (-(τ * relativeEntropy (x s) (softmax fun i ↦ -matrixRowLosses M (y s) i / τ) +
             τ * relativeEntropy (softmax fun i ↦ -matrixRowLosses M (y s) i / τ) (x s) +
             τ * relativeEntropy (y s) (softmax fun j ↦ matrixColumnLosses M (x s) j / τ) +
             τ * relativeEntropy (softmax fun j ↦ matrixColumnLosses M (x s) j / τ) (y s))) :=
        hprod.deriv
      rw [hderiv_g]
      have hpos := h.mem_positiveSimplex hs0
      let bx := softmax (fun i ↦ -matrixRowLosses M (y s) i / τ)
      let by_ := softmax (fun j ↦ matrixColumnLosses M (x s) j / τ)
      have hkl_bx : 0 ≤ relativeEntropy bx (x s) :=
        relativeEntropy_nonneg_of_mem
          (positiveSimplex_subset_simplex (softmax_mem_positiveSimplex _)) hpos.1
      have hkl_by : 0 ≤ relativeEntropy by_ (y s) :=
        relativeEntropy_nonneg_of_mem
          (positiveSimplex_subset_simplex (softmax_mem_positiveSimplex _)) hpos.2
      have heq_pot : pot s = entropyRegGap M τ (x s) (y s) := (hcongr_Ici hs0).symm
      rw [heq_pot]
      dsimp only [entropyRegGap]
      have hsum_le : Real.exp s * (τ * relativeEntropy (x s) bx + τ * relativeEntropy (y s) by_) +
          Real.exp s * (-(τ * relativeEntropy (x s) bx + τ * relativeEntropy bx (x s) +
            τ * relativeEntropy (y s) by_ + τ * relativeEntropy by_ (y s))) =
          -(Real.exp s * (τ * relativeEntropy bx (x s) + τ * relativeEntropy by_ (y s))) := by
        ring
      rw [hsum_le]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos s).le
        (add_nonneg (mul_nonneg hτ.le hkl_bx) (mul_nonneg hτ.le hkl_by)))
  have hle_g := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hexp_decay : entropyRegGap M τ (x t) (y t) ≤
      Real.exp (-t) * entropyRegGap M τ (x 0) (y 0) := by
    have ht_eq : entropyRegGap M τ (x t) (y t) = pot t := hcongr_Ici ht
    have h0_eq : entropyRegGap M τ (x 0) (y 0) = pot 0 := hcongr_Ici (Set.mem_Ici.mpr le_rfl)
    rw [ht_eq, h0_eq]
    dsimp only [g] at hle_g
    rw [Real.exp_zero, one_mul] at hle_g
    calc pot t = Real.exp (-t) * (Real.exp t * pot t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-t) * pot 0 := mul_le_mul_of_nonneg_left hle_g (Real.exp_pos (-t)).le
  refine ⟨hexp_decay, ?_⟩
  rw [dualityGap_matrix_eq]
  have hU_le : matrixGameUpperValue M (x t) ≤
      τ * logSumExp (fun j ↦ matrixColumnLosses M (x t) j / τ) := by
    dsimp only [matrixGameUpperValue]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hlog := Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun k ↦
      Real.exp (matrixColumnLosses M (x t) k / τ)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ j))
    rw [Real.log_exp] at hlog
    calc matrixColumnLosses M (x t) j
        = τ * (matrixColumnLosses M (x t) j / τ) := by field_simp [hτ.ne']
      _ ≤ τ * logSumExp (fun k ↦ matrixColumnLosses M (x t) k / τ) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
  have hV_le : -matrixGameLowerValue M (y t) ≤
      τ * logSumExp (fun i ↦ -matrixRowLosses M (y t) i / τ) := by
    dsimp only [matrixGameLowerValue]
    rw [neg_neg]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hlog := Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun k ↦
      Real.exp (-matrixRowLosses M (y t) k / τ)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ i))
    rw [Real.log_exp] at hlog
    calc -matrixRowLosses M (y t) i
        = τ * (-matrixRowLosses M (y t) i / τ) := by field_simp [hτ.ne']
      _ ≤ τ * logSumExp (fun k ↦ -matrixRowLosses M (y t) k / τ) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
  have hpot_t := entropyRegGap_eq_potential M hτ (h.feasible t ht).1 (h.feasible t ht).2
  have hne_x := neg_negEntropy_le_log_card (h.feasible t ht).1
  have hne_y := neg_negEntropy_le_log_card (h.feasible t ht).2
  have hgap_le : matrixGameUpperValue M (x t) - matrixGameLowerValue M (y t) ≤
      entropyRegGap M τ (x t) (y t) +
        τ * (Real.log (Fintype.card I : ℝ) + Real.log (Fintype.card J : ℝ)) := by
    have h1 : matrixGameUpperValue M (x t) - matrixGameLowerValue M (y t) ≤
        τ * logSumExp (fun i ↦ -matrixRowLosses M (y t) i / τ) +
          τ * logSumExp (fun j ↦ matrixColumnLosses M (x t) j / τ) := by linarith
    have h2 : -(τ * negEntropy (x t) + τ * negEntropy (y t)) ≤
        τ * (Real.log (Fintype.card I : ℝ) + Real.log (Fintype.card J : ℝ)) := by
      nlinarith
    linarith
  exact hgap_le.trans (add_le_add hexp_decay le_rfl)

end SmoothZeroSumFlow

section StochasticFictitiousPlay

private lemma norm_le_one_of_mem_simplex_fp {K : Type*} [Fintype K] {p : K → ℝ}
    (hp : p ∈ simplex K) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 k)]
  exact le_one_of_mem_simplex hp k

private lemma stochasticApproximationTime_nonneg {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) :
    ∀ n, 0 ≤ stochasticApproximationTime η n
  | 0 => le_rfl
  | n + 1 => by
      rw [stochasticApproximationTime_succ]
      exact add_nonneg (stochasticApproximationTime_nonneg hη n) (hη n)

private lemma stochasticApproximationTime_mono {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) :
    Monotone (stochasticApproximationTime η) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [stochasticApproximationTime_succ]
  exact le_add_of_nonneg_right (hη n)

private lemma eq_of_stochasticApproximationTime_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {d : ℕ → E} {u : ℕ → E}
    (hη : ∀ n, 0 ≤ η n) (hrec : ∀ n, u (n + 1) = u n - η n • d n)
    {m n : ℕ} (hm : stochasticApproximationTime η m = stochasticApproximationTime η n) :
    u m = u n := by
  wlog hmn : m ≤ n
  · exact (this hη hrec hm.symm (le_of_not_ge hmn)).symm
  induction hmn with
  | refl => rfl
  | step hle ih =>
      rename_i k
      have h1 : stochasticApproximationTime η m ≤ stochasticApproximationTime η k :=
        stochasticApproximationTime_mono hη hle
      have h2 : stochasticApproximationTime η k ≤ stochasticApproximationTime η (k + 1) :=
        stochasticApproximationTime_mono hη (Nat.le_succ k)
      have hkeq : stochasticApproximationTime η m = stochasticApproximationTime η k :=
        le_antisymm h1 (h2.trans_eq hm.symm)
      have hstep : stochasticApproximationTime η (k + 1) = stochasticApproximationTime η k :=
        hm.symm.trans hkeq
      rw [stochasticApproximationTime_succ] at hstep
      have hηk : η k = 0 := by linarith
      rw [hrec k, hηk, zero_smul, sub_zero]
      exact ih hkeq

private lemma sum_eq_of_stochasticApproximationTime_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ξ : ℕ → E}
    (hη : ∀ n, 0 ≤ η n)
    {m n : ℕ} (hm : stochasticApproximationTime η m = stochasticApproximationTime η n) :
    ∑ j ∈ range m, η j • ξ j = ∑ j ∈ range n, η j • ξ j := by
  wlog hmn : m ≤ n
  · exact (this hη hm.symm (le_of_not_ge hmn)).symm
  induction hmn with
  | refl => rfl
  | step hle ih =>
      rename_i k
      have h1 : stochasticApproximationTime η m ≤ stochasticApproximationTime η k :=
        stochasticApproximationTime_mono hη hle
      have h2 : stochasticApproximationTime η k ≤ stochasticApproximationTime η (k + 1) :=
        stochasticApproximationTime_mono hη (Nat.le_succ k)
      have hkeq : stochasticApproximationTime η m = stochasticApproximationTime η k :=
        le_antisymm h1 (h2.trans_eq hm.symm)
      have hstep : stochasticApproximationTime η (k + 1) = stochasticApproximationTime η k :=
        hm.symm.trans hkeq
      rw [stochasticApproximationTime_succ] at hstep
      have hηk : η k = 0 := by linarith
      rw [Finset.sum_range_succ, hηk, zero_smul, add_zero]
      exact ih hkeq

private lemma saInterpX_time {I J : Type*} {η : ℕ → ℝ} {a ξ u : ℕ → (I → ℝ) × (J → ℝ)}
    (hη : ∀ n, 0 ≤ η n) (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (hrec : ∀ n, u (n + 1) = u n - η n • (a n + ξ n)) (n : ℕ) :
    saInterpX η a ξ u hinf (stochasticApproximationTime η n) = u n := by
  have htnn : 0 ≤ stochasticApproximationTime η n := stochasticApproximationTime_nonneg hη n
  dsimp only [saInterpX]
  rw [dite_eq_left htnn]
  set m := (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf htnn).choose
  have hm := (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf htnn).choose_spec
  have hnm : n ≤ m := by
    by_contra hlt
    have hle := stochasticApproximationTime_mono hη (Nat.succ_le_of_lt (lt_of_not_ge hlt))
    exact absurd hm.2 (not_lt_of_ge hle)
  have heq : stochasticApproximationTime η n = stochasticApproximationTime η m := by
    by_cases hnm_eq : n = m
    · rw [hnm_eq]
    · have hlt : n < m := lt_of_le_of_ne hnm hnm_eq
      have h1 := stochasticApproximationTime_mono hη (Nat.le_succ n)
      have h2 := stochasticApproximationTime_mono hη (Nat.succ_le_of_lt hlt)
      exact le_antisymm (h1.trans h2) hm.1
  rw [heq, sub_self, zero_smul, sub_zero]
  exact eq_of_stochasticApproximationTime_eq hη hrec heq.symm

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private lemma isSelectedDriftInterpolation_of_fp (M : Matrix I J ℝ)
    {η : ℕ → ℝ} {a ξ u : ℕ → (I → ℝ) × (J → ℝ)}
    (h : IsStochasticMatrixFictitiousPlay M η a ξ u) :
    IsSelectedDriftInterpolation η a ξ u
      (saInterpX η a ξ u h.time_tendsto) (saInterpW η ξ h.time_tendsto) := by
  refine ⟨fun n t ht ↦ ?_, fun n t ht ↦ ?_⟩
  · have htnn : 0 ≤ t := (stochasticApproximationTime_nonneg h.step_nonneg n).trans ht.1
    dsimp only [saInterpX]
    rw [dite_eq_left htnn]
    set m := (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto htnn).choose
    have hm :=
      (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto htnn).choose_spec
    by_cases ht_top : t = stochasticApproximationTime η (n + 1)
    · have hmn_eq : stochasticApproximationTime η m = stochasticApproximationTime η (n + 1) := by
        rcases lt_trichotomy m (n + 1) with hlt | hmeq | hgt
        · have hle :
              stochasticApproximationTime η (m + 1) ≤ stochasticApproximationTime η (n + 1) :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hlt)
          exact absurd (ht_top ▸ hm.2) (not_lt_of_ge hle)
        · rw [hmeq]
        · have hle : stochasticApproximationTime η (n + 1) ≤ stochasticApproximationTime η m :=
            stochasticApproximationTime_mono h.step_nonneg hgt.le
          exact le_antisymm (ht_top ▸ hm.1) hle
      rw [ht_top]
      conv_lhs => rw [← hmn_eq, sub_self, zero_smul, sub_zero,
        eq_of_stochasticApproximationTime_eq h.step_nonneg h.recursion hmn_eq]
      rw [h.recursion n, stochasticApproximationTime_succ, add_sub_cancel_left]
    · have ht_lt : t < stochasticApproximationTime η (n + 1) :=
        lt_of_le_of_ne ht.2 ht_top
      have hmn_eq : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : stochasticApproximationTime η (m + 1) ≤ stochasticApproximationTime η n :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hlt)
          exact absurd hm.2 (not_lt_of_ge (hle.trans ht.1))
        · have hle : stochasticApproximationTime η (n + 1) ≤ stochasticApproximationTime η m :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hgt)
          exact absurd (ht_lt.trans_le hle) (not_lt_of_ge hm.1)
      subst hmn_eq
      rfl
  · have htnn : 0 ≤ t := (stochasticApproximationTime_nonneg h.step_nonneg n).trans ht.1
    dsimp only [saInterpW]
    rw [dite_eq_left htnn]
    set m := (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto htnn).choose
    have hm :=
      (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto htnn).choose_spec
    by_cases ht_top : t = stochasticApproximationTime η (n + 1)
    · have hmn_eq : stochasticApproximationTime η m = stochasticApproximationTime η (n + 1) := by
        rcases lt_trichotomy m (n + 1) with hlt | hmeq | hgt
        · have hle :
              stochasticApproximationTime η (m + 1) ≤ stochasticApproximationTime η (n + 1) :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hlt)
          exact absurd (ht_top ▸ hm.2) (not_lt_of_ge hle)
        · rw [hmeq]
        · have hle : stochasticApproximationTime η (n + 1) ≤ stochasticApproximationTime η m :=
            stochasticApproximationTime_mono h.step_nonneg hgt.le
          exact le_antisymm (ht_top ▸ hm.1) hle
      rw [ht_top]
      conv_lhs => rw [← hmn_eq, sub_self, zero_smul, add_zero,
        sum_eq_of_stochasticApproximationTime_eq h.step_nonneg hmn_eq]
      rw [Finset.sum_range_succ, stochasticApproximationTime_succ, add_sub_cancel_left]
    · have ht_lt : t < stochasticApproximationTime η (n + 1) :=
        lt_of_le_of_ne ht.2 ht_top
      have hmn_eq : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : stochasticApproximationTime η (m + 1) ≤ stochasticApproximationTime η n :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hlt)
          exact absurd hm.2 (not_lt_of_ge (hle.trans ht.1))
        · have hle : stochasticApproximationTime η (n + 1) ≤ stochasticApproximationTime η m :=
            stochasticApproximationTime_mono h.step_nonneg (Nat.succ_le_of_lt hgt)
          exact absurd (ht_lt.trans_le hle) (not_lt_of_ge hm.1)
      subst hmn_eq
      rfl

private lemma saInterpX_mem_simplex (M : Matrix I J ℝ)
    {η : ℕ → ℝ} {a ξ u : ℕ → (I → ℝ) × (J → ℝ)}
    (h : IsStochasticMatrixFictitiousPlay M η a ξ u) {t : ℝ} (ht : 0 ≤ t) :
    saInterpX η a ξ u h.time_tendsto t ∈ simplex I ×ˢ simplex J := by
  dsimp only [saInterpX]
  rw [dite_eq_left ht]
  set m := (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto ht).choose
  have hm :=
    (IsStochasticApproximationInterpolation.exists_mem_timeCell h.time_tendsto ht).choose_spec
  by_cases hηm : η m = 0
  · have hm2 : t < stochasticApproximationTime η m := by
      have hlt := hm.2
      rw [stochasticApproximationTime_succ, hηm, add_zero] at hlt
      exact hlt
    exact absurd (hm.1.trans_lt hm2) (lt_irrefl _)
  · have hη_pos : 0 < η m := lt_of_le_of_ne (h.step_nonneg m) (Ne.symm hηm)
    let α : ℝ := (t - stochasticApproximationTime η m) / η m
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm.1) hη_pos.le
    have hα1 : α ≤ 1 := (div_le_one hη_pos).mpr <| by
      have := hm.2.le
      rw [stochasticApproximationTime_succ] at this
      linarith
    have hα_mul : α * η m = t - stochasticApproximationTime η m := div_mul_cancel₀ _ hηm
    have heq : u m - (t - stochasticApproximationTime η m) • (a m + ξ m) =
        (1 - α) • u m + α • u (m + 1) := by
      ext i
      · simp [h.recursion m, ← hα_mul]; ring
      · simp [h.recursion m, ← hα_mul]; ring
    rw [heq]
    exact (convex_simplex.prod convex_simplex) (h.feasible m) (h.feasible (m + 1))
      (sub_nonneg.mpr hα1) hα0 (by ring)

private lemma dualityGap_eq_exp_mul_of_sol (M : Matrix I J ℝ)
    {y : ℝ → (I → ℝ) × (J → ℝ)} (hy : IsDifferentialInclusionSolution (matrixBestResponseDrift M) y)
    {a b : ℝ} (hab : a ≤ b) (_hy_mem : ∀ s ∈ uIcc a b, y s ∈ simplex I ×ˢ simplex J) :
    matrixGameUpperValue M (y b).1 - matrixGameLowerValue M (y b).2 =
      Real.exp (-(b - a)) * (matrixGameUpperValue M (y a).1 - matrixGameLowerValue M (y a).2) := by
  let U : ℝ → ℝ := fun s ↦ matrixGameUpperValue M (y s).1
  let V : ℝ → ℝ := fun s ↦ matrixGameLowerValue M (y s).2
  have hUac : AbsolutelyContinuousOnInterval U a b :=
    (matrixGameUpperValue_lipschitz M).comp_absolutelyContinuousOnInterval
      (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval (hy.absolutelyContinuous a b))
  have hVac : AbsolutelyContinuousOnInterval V a b :=
    (matrixGameLowerValue_lipschitz M).comp_absolutelyContinuousOnInterval
      (LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval (hy.absolutelyContinuous a b))
  let g : ℝ → ℝ := fun s ↦ Real.exp s * (U s - V s)
  have hg : AbsolutelyContinuousOnInterval g a b :=
    ((Real.contDiff_exp (n := 1)).contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval.mul
      (hUac.sub hVac)
  have hg' : ∀ᵐ s, s ∈ uIcc a b → HasDerivAt g 0 s := by
    have hU_diff := hUac.ae_differentiableAt
    have hV_diff := hVac.ae_differentiableAt
    filter_upwards [hy.velocity, hU_diff, hV_diff] with s hs hUd hVd hsMem
    obtain ⟨d, hd, hdrift⟩ := hs
    have hy1 : HasDerivAt (fun r ↦ (y r).1) d.1 s :=
      ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ) |>.hasFDerivAt.comp_hasDerivAt s hd
    have hy2 : HasDerivAt (fun r ↦ (y r).2) d.2 s :=
      ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ) |>.hasFDerivAt.comp_hasDerivAt s hd
    let ax : I → ℝ := (y s).1 + d.1
    let by_ : J → ℝ := (y s).2 + d.2
    have hm := hdrift
    simp only [matrixBestResponseDrift, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg,
      sub_neg_eq_add] at hm
    have ha : ax ∈ simplex I := hm.1.1
    have hb : by_ ∈ simplex J := hm.2.1
    have har : ∀ i, 0 < ax i → matrixRowLosses M (y s).2 i = matrixGameLowerValue M (y s).2 :=
      fun i hi ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hm.1.2 i)).resolve_left hi.ne')
    have hbr : ∀ j, 0 < by_ j → matrixColumnLosses M (y s).1 j = matrixGameUpperValue M (y s).1 :=
      fun j hj ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hm.2.2 j)).resolve_left hj.ne')
    have hy1' : HasDerivAt (fun r ↦ (y r).1) (ax - (y s).1) s := by
      simpa [ax] using hy1
    have hy2' : HasDerivAt (fun r ↦ (y r).2) (by_ - (y s).2) s := by
      simpa [by_] using hy2
    have hUd' : HasDerivAt U (deriv U s) s := (hUd hsMem).hasDerivAt
    have hVd' : HasDerivAt V (deriv V s) s := (hVd hsMem).hasDerivAt
    have hcol (j : J) (hj : 0 < by_ j) :
        matrixColumnLosses M (ax - (y s).1) j = deriv U s := by
      let F := (ContinuousLinearMap.proj j).comp (matrixColumnLosses M)
      have hd : HasDerivAt (fun r ↦ F (y r).1) (F (ax - (y s).1)) s :=
        F.hasFDerivAt.comp_hasDerivAt s hy1'
      have hm_min : IsMinOn (fun r ↦ U r - F (y r).1) univ s := by
        intro r _
        have hh : F (y r).1 ≤ U r := le_sup' (matrixColumnLosses M (y r).1) (mem_univ j)
        have hss : F (y s).1 = U s := hbr j hj
        change U s - F (y s).1 ≤ U r - F (y r).1
        linarith only [hh, hss]
      have hzero := (hm_min.isLocalMin univ_mem).hasDerivAt_eq_zero (hUd'.sub hd)
      exact (sub_eq_zero.mp hzero).symm
    have hrow (i : I) (hi : 0 < ax i) :
        matrixRowLosses M (by_ - (y s).2) i = deriv V s := by
      let F := (ContinuousLinearMap.proj i).comp (matrixRowLosses M)
      have hd : HasDerivAt (fun r ↦ F (y r).2) (F (by_ - (y s).2)) s :=
        F.hasFDerivAt.comp_hasDerivAt s hy2'
      have hm_min : IsMinOn (fun r ↦ F (y r).2 - V r) univ s := by
        intro r _
        have hh : V r ≤ F (y r).2 :=
          neg_le.mp (le_sup' (fun k ↦ -matrixRowLosses M (y r).2 k) (mem_univ i))
        have hss : F (y s).2 = V s := har i hi
        change F (y s).2 - V s ≤ F (y r).2 - V r
        linarith only [hh, hss]
      exact sub_eq_zero.mp ((hm_min.isLocalMin univ_mem).hasDerivAt_eq_zero (hd.sub hVd'))
    have eU := sum_weighted_derivative_fp hb hcol
    have eV := sum_weighted_derivative_fp ha hrow
    have eU' := sum_weighted_derivative_fp hb (show ∀ j, 0 < by_ j →
      matrixColumnLosses M (y s).1 j = U s from hbr)
    have eV' := sum_weighted_derivative_fp ha (show ∀ i, 0 < ax i →
      matrixRowLosses M (y s).2 i = V s from har)
    simp only [map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib] at eU eV
    have heq : deriv U s - deriv V s = -(U s - V s) := by
      linarith only [eU, eV, eU', eV', sum_mul_matrixLosses M ax by_]
    have hd_g : HasDerivAt g (Real.exp s * (U s - V s) +
        Real.exp s * (deriv U s - deriv V s)) s := (Real.hasDerivAt_exp s).mul (hUd'.sub hVd')
    simpa only [heq, mul_neg, add_neg_cancel] using hd_g
  obtain ⟨C, hC⟩ := hg.const_of_ae_hasDerivAt_zero hg'
  rw [uIcc_of_le hab] at hC
  have hh := (hC b ⟨hab, le_rfl⟩).trans (hC a ⟨le_rfl, hab⟩).symm
  dsimp only [g] at hh
  calc U b - V b
      = Real.exp (-b) * (Real.exp b * (U b - V b)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-b) * (Real.exp a * (U a - V a)) := by rw [hh]
    _ = Real.exp (-(b - a)) * (U a - V a) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring

private lemma tendsto_gap_of_perturbed_matrixBestResponse_fp (M : Matrix I J ℝ)
    {x w : ℝ → (I → ℝ) × (J → ℝ)}
    (hp : IsDifferentialInclusionPerturbedSolution (matrixBestResponseDrift M) x w)
    (hx : ∀ t, 0 ≤ t → x t ∈ simplex I ×ˢ simplex J) :
    Tendsto (fun t ↦ dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v)
      (x t).1 (x t).2) atTop (𝓝 0) := by
  let gap : (I → ℝ) × (J → ℝ) → ℝ := fun q ↦
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) q.1 q.2
  have hcont : Continuous gap := by
    dsimp only [gap]
    simp_rw [dualityGap_matrix_eq]
    exact ((matrixGameUpperValue_lipschitz M).continuous.comp continuous_fst).sub
      ((matrixGameLowerValue_lipschitz M).continuous.comp continuous_snd)
  have hR : ∀ t ≥ 0, ‖x t‖ ≤ 1 := fun t ht ↦ by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨norm_le_one_of_mem_simplex_fp (hx t ht).1, norm_le_one_of_mem_simplex_fp (hx t ht).2⟩
  have hK_sub : trajectoryLimitSet atTop x ⊆ simplex I ×ˢ simplex J := fun p hp_mem ↦
    (isCompact_simplex.prod isCompact_simplex).isClosed.mem_of_mapClusterPt
      (mem_trajectoryLimitSet.mp hp_mem) (eventually_ge_atTop (0 : ℝ) |>.mono hx)
  have hgap_nonneg : ∀ q ∈ simplex I ×ˢ simplex J, 0 ≤ gap q := fun q hq ↦ by
    dsimp only [gap]
    rw [dualityGap_matrix_eq]
    have h1 := matrixLowerValue_le_loss M q.2 hq.1
    have h2 := matrixLoss_le_upperValue M q.1 hq.2
    linarith
  have hgap_le_bound : ∀ q ∈ simplex I ×ˢ simplex J,
      gap q ≤ 2 * ∑ i : I, ∑ j : J, |M i j| := fun q hq ↦ by
    have hcell : ∀ (u : I → ℝ) (v : J → ℝ), u ∈ simplex I → v ∈ simplex J →
        |u ⬝ᵥ M *ᵥ v| ≤ ∑ i : I, ∑ j : J, |M i j| := fun u v hu hv ↦ by
      calc |u ⬝ᵥ M *ᵥ v|
          = |∑ i : I, ∑ j : J, u i * M i j * v j| := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i : I, ∑ j : J, |u i * M i j * v j| :=
            (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : I, ∑ j : J, |M i j| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hu.1 i), abs_of_nonneg (hv.1 j)]
            have hu1 : u i ≤ 1 := le_one_of_mem_simplex hu i
            have hv1 : v j ≤ 1 := le_one_of_mem_simplex hv j
            have hv0 : 0 ≤ v j := hv.1 j
            calc u i * |M i j| * v j ≤ 1 * |M i j| * 1 := by gcongr
              _ = |M i j| := by ring
    dsimp only [gap]
    rw [dualityGap_matrix_eq]
    classical
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' Finset.univ_nonempty (matrixColumnLosses M q.1)
    obtain ⟨i₀, _, hi₀⟩ :=
      exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ -matrixRowLosses M q.2 i)
    have hU : matrixGameUpperValue M q.1 ≤ ∑ i : I, ∑ j : J, |M i j| := by
      have heq : q.1 ⬝ᵥ M *ᵥ Pi.single j₀ 1 = matrixGameUpperValue M q.1 := by
        have hcol_eq : q.1 ⬝ᵥ M *ᵥ Pi.single j₀ (1 : ℝ) = matrixColumnLosses M q.1 j₀ := by
          simp only [dotProduct, Matrix.mulVec, matrixColumnLosses, ContinuousLinearMap.coe_pi',
            FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp [Pi.single_apply, mul_comm]
        rw [hcol_eq, matrixGameUpperValue, hj₀]
      rw [← heq]
      exact (le_abs_self _).trans (hcell q.1 (Pi.single j₀ 1) hq.1 (single_mem_simplex j₀))
    have hV : -(∑ i : I, ∑ j : J, |M i j|) ≤ matrixGameLowerValue M q.2 := by
      have heq : Pi.single i₀ 1 ⬝ᵥ M *ᵥ q.2 = matrixGameLowerValue M q.2 := by
        have hrow_eq : Pi.single i₀ (1 : ℝ) ⬝ᵥ M *ᵥ q.2 = matrixRowLosses M q.2 i₀ := by
          simp only [dotProduct, Matrix.mulVec, matrixRowLosses, ContinuousLinearMap.coe_pi',
            FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp [Pi.single_apply]
        rw [hrow_eq, matrixGameLowerValue, hi₀, neg_neg]
      rw [← heq]
      exact (neg_le_neg (hcell (Pi.single i₀ 1) q.2 (single_mem_simplex i₀) hq.2)).trans
        (neg_abs_le _)
    linarith
  have hgap_zero : ∀ p ∈ trajectoryLimitSet atTop x, gap p = 0 := by
    intro p hp_mem
    refine le_antisymm ?_ (hgap_nonneg p (hK_sub hp_mem))
    obtain ⟨y, hy0, hy_sol, hy_lim⟩ :=
      hp.omegaLimit_isWeaklyInvariant (isMarchaudDrift_matrixBestResponseDrift M) hR hp_mem
    have hbound : ∀ T : ℝ, 0 ≤ T →
        gap p ≤ Real.exp (-T) * (2 * ∑ i : I, ∑ j : J, |M i j|) := by
      intro T hT
      have heq := dualityGap_eq_exp_mul_of_sol M hy_sol (a := -T) (b := 0) (by linarith)
        (fun s _ ↦ hK_sub (hy_lim s))
      have hgap0 : gap p = matrixGameUpperValue M (y 0).1 - matrixGameLowerValue M (y 0).2 := by
        dsimp only [gap]
        rw [dualityGap_matrix_eq, hy0]
      have hgapT : matrixGameUpperValue M (y (-T)).1 - matrixGameLowerValue M (y (-T)).2 ≤
          2 * ∑ i : I, ∑ j : J, |M i j| := by
        simpa [gap, dualityGap_matrix_eq] using hgap_le_bound (y (-T)) (hK_sub (hy_lim (-T)))
      rw [hgap0, heq]
      simp only [zero_sub, neg_neg]
      exact mul_le_mul_of_nonneg_left hgapT (Real.exp_pos (-T)).le
    have hlim : Tendsto (fun T : ℝ ↦ Real.exp (-T) * (2 * ∑ i : I, ∑ j : J, |M i j|))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const _
    exact ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hbound T hT)
  -- Cluster-point compactness finish
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  have hex : ∀ N : ℕ, ∃ t ≥ (N : ℝ), ε ≤ gap (x t) := fun N ↦ by
    obtain ⟨t, htN, htd⟩ := hnot N
    have hnn : 0 ≤ gap (x t) := hgap_nonneg (x t) (hx t ((Nat.cast_nonneg N).trans htN))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at htd
    exact ⟨t, htN, by linarith⟩
  choose seq hseq_ge hseq_gap using hex
  have hseq_inf : Tendsto seq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ hseq_ge n) tendsto_natCast_atTop_atTop
  have hmem_K : ∀ n, x (seq n) ∈ simplex I ×ˢ simplex J := fun n ↦
    hx (seq n) (le_trans (Nat.cast_nonneg n) (hseq_ge n))
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := (isCompact_simplex.prod isCompact_simplex).tendsto_subseq hmem_K
  have hp_lim : p ∈ trajectoryLimitSet atTop x := by
    rw [mem_trajectoryLimitSet, mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro b
    obtain ⟨n, hn1, hn2⟩ :=
      (((hseq_inf.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop b)).and
        (hlim.eventually hU)).exists
    exact ⟨seq (φ n), hn1, hn2⟩
  have hlim_gap : Tendsto (fun n ↦ gap (x (seq (φ n)))) atTop (𝓝 (gap p)) :=
    (hcont.continuousAt.tendsto).comp hlim
  have hge_ε : ε ≤ gap p := ge_of_tendsto hlim_gap (Eventually.of_forall fun n ↦ hseq_gap (φ n))
  rw [hgap_zero p hp_lim] at hge_ε
  linarith

/-- **Pathwise convergence of stochastic matrix fictitious play (`11.03`, Benaïm–Hofbauer–Sorin).**
If a Robbins–Monro stochastic matrix fictitious play sequence `u n` remains in
`simplex I ×ˢ simplex J` and its cumulative step-weighted noise series `∑ j < n, η j • ξ j`
converges, then the mixed-strategy duality gap along `(u n)` tends to zero. This differs from
[benaim2005] by proving the concrete zero-sum matrix duality-gap convergence directly from
`IsSelectedDriftInterpolation.isDifferentialInclusionPerturbedSolution` and
`omegaLimit_isWeaklyInvariant`. -/
@[main_result, cite benaim2005 "Section 1 & Theorem 3.2, stochastic approximation for \
    differential inclusions" (relation := adapted),
  convergence (problem := bilinear) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Duality gap tends to zero")]
theorem stochasticFictitiousPlay_duality_gap_tendsto_zero (M : Matrix I J ℝ)
    {η : ℕ → ℝ} {a ξ u : ℕ → (I → ℝ) × (J → ℝ)}
    (h : IsStochasticMatrixFictitiousPlay M η a ξ u)
    {W : (I → ℝ) × (J → ℝ)}
    (hW : Tendsto (fun n ↦ ∑ j ∈ range n, η j • ξ j) atTop (𝓝 W)) :
    Tendsto (fun n ↦ dualityGap (simplex I) (simplex J) (fun x y ↦ x ⬝ᵥ M *ᵥ y)
      (u n).1 (u n).2) atTop (𝓝 0) := by
  have ha_tendsto : Tendsto (fun n ↦ η n • a n) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    obtain ⟨C, hC⟩ := (isMarchaudDrift_matrixBestResponseDrift M).linearGrowth
    have hnorm_a : ∀ n, ‖a n‖ ≤ (C : ℝ) * (1 + ‖u n‖) := fun n ↦
      hC (u n) (a n) (h.drift_mem n)
    have hnorm_u : ∀ n, ‖u n‖ ≤ 1 := fun n ↦ by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨norm_le_one_of_mem_simplex_fp (h.feasible n).1,
        norm_le_one_of_mem_simplex_fp (h.feasible n).2⟩
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := C.2
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (h.step_tendsto.mul_const ((C : ℝ) * 2)))
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (h.step_nonneg n)]
    have hbd : (C : ℝ) * (1 + ‖u n‖) ≤ (C : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hnorm_u n]) hC0
    exact mul_le_mul_of_nonneg_left ((hnorm_a n).trans hbd) (h.step_nonneg n)
  have hinterp := isSelectedDriftInterpolation_of_fp M h
  have hpert := hinterp.isDifferentialInclusionPerturbedSolution h.step_nonneg h.time_tendsto
    h.drift_mem ha_tendsto hW
  have hgap := tendsto_gap_of_perturbed_matrixBestResponse_fp M hpert
    (fun t ht ↦ saInterpX_mem_simplex M h ht)
  have hcomp := hgap.comp h.time_tendsto
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [saInterpX_time h.step_nonneg h.time_tendsto h.recursion n]

/-- **Almost-sure convergence of stochastic matrix fictitious play (`11.03`, Benaïm).**
On a finite-measure space `(Ω, μ)` with filtration `ℱ`, if `u ω` is a Robbins–Monro stochastic
fictitious play trajectory in `simplex I ×ˢ simplex J` driven by martingale-difference noise
`(ξ ω n)` whose scaled coordinates `ω ↦ η n * (ξ ω n).1 i` and `ω ↦ η n * (ξ ω n).2 j` have
summable second moments, then almost surely the mixed-strategy duality gap converges to `0`.
This differs from [benaim1999] by deriving almost-sure zero-sum convergence directly via
`ae_tendsto_sum_range_of_summable_integral_sq` and the differential-inclusion gap theorem. -/
@[main_result, cite benaim1999 "Section 4, Robbins-Monro stochastic approximation with martingale \
    noise" (relation := adapted),
  convergence (problem := bilinear) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost sure duality gap convergence")]
theorem stochasticFictitiousPlay_almost_sure_convergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (M : Matrix I J ℝ) {η : ℕ → ℝ} {a ξ u : Ω → ℕ → (I → ℝ) × (J → ℝ)}
    (hfp : ∀ᵐ ω ∂μ, IsStochasticMatrixFictitiousPlay M η (a ω) (ξ ω) (u ω))
    (hd1 : ∀ i n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ η n * (ξ ω n).1 i))
    (hd2 : ∀ j n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ η n * (ξ ω n).2 j))
    (hm1 : ∀ i n, MemLp (fun ω ↦ η n * (ξ ω n).1 i) 2 μ)
    (hm2 : ∀ j n, MemLp (fun ω ↦ η n * (ξ ω n).2 j) 2 μ)
    (hc1 : ∀ i n, μ[fun ω ↦ η n * (ξ ω n).1 i | ℱ n] =ᵐ[μ] 0)
    (hc2 : ∀ j n, μ[fun ω ↦ η n * (ξ ω n).2 j | ℱ n] =ᵐ[μ] 0)
    (hsum1 : ∀ i, Summable fun n ↦ ∫ ω, (η n * (ξ ω n).1 i) ^ 2 ∂μ)
    (hsum2 : ∀ j, Summable fun n ↦ ∫ ω, (η n * (ξ ω n).2 j) ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ dualityGap (simplex I) (simplex J) (fun x y ↦ x ⬝ᵥ M *ᵥ y)
      (u ω n).1 (u ω n).2) atTop (𝓝 0) := by
  classical
  have hNoise1 : ∀ i : I, ∀ᵐ ω ∂μ, ∃ l : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ range n, η k * (ξ ω k).1 i) atTop (𝓝 l) :=
    fun i ↦ ae_tendsto_sum_range_of_summable_integral_sq (ℱ := ℱ) (hd1 i) (hm1 i) (hc1 i) (hsum1 i)
  have hNoise2 : ∀ j : J, ∀ᵐ ω ∂μ, ∃ l : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ range n, η k * (ξ ω k).2 j) atTop (𝓝 l) :=
    fun j ↦ ae_tendsto_sum_range_of_summable_integral_sq (ℱ := ℱ) (hd2 j) (hm2 j) (hc2 j) (hsum2 j)
  filter_upwards [hfp, ae_all_iff.mpr hNoise1, ae_all_iff.mpr hNoise2] with ω hω h1 h2
  choose W1 hW1 using h1
  choose W2 hW2 using h2
  have hW : Tendsto (fun n ↦ ∑ k ∈ range n, η k • ξ ω k) atTop (𝓝 (W1, W2)) := by
    rw [Prod.tendsto_iff]
    refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    · simpa only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        using hW1 i
    · simpa only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        using hW2 j
  exact stochasticFictitiousPlay_duality_gap_tendsto_zero M hω hW

end StochasticFictitiousPlay

end OptimizationDynamics.Game

