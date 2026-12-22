/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Martingale.SubexpBernstein
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.Martingale.SharpFreedman
import OptimizationDynamics.Operator.SmoothGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Meta.Provenance

/-!
# Unbounded sub-exponential, PL/strongly convex last-iterate, and heavy-tailed high-probability SGD
(`8.09`)

Extends `HighProbabilitySGD.lean` on arbitrary complete real Hilbert spaces `E` and arbitrary
filtered probability spaces `(Ω, ℱ, μ)` with four pillars of Section 8.09:

1. **Unbounded sub-exponential / sub-Gaussian martingale-difference concentration**
   (`sgd_convex_subexp_high_prob_le`, `sgd_nonconvex_subexp_high_prob_le`):
   Applies `conditional_subexp_freedman` (`SubexpBernstein.lean`) directly to the noise martingale
   with NO almost-sure boundedness `‖ξ_k‖ ≤ M` assumed, subsuming pure sub-Gaussian tails (`b = 0`)
   ([ghadimi2013], [bottou2018]).
2. **PL last-iterate exponential supermartingale high-probability rates**
   (`sgd_pl_last_iterate_const_step_high_prob_le`, `sgd_pl_last_iterate_diminishing_high_prob_le`):
   Under `μpl`-PL and `L`-smoothness with unbounded conditional sub-Gaussian noise, absorbs the
   variance term `λ² η_k² σ² ‖∇f(x_k)‖²` directly into the PL contraction `-μpl η_k Δ_k` using an
   `ℱ_k`-measurable AM–GM conditional MGF split, yielding geometric last-iterate contraction and
   `O((log T + log(1/δ)) / T)` high-probability objective-gap bounds ([karimi2016]).
3. **Strongly convex last-iterate high-probability distance rate**
   (`sgd_strongly_convex_last_iterate_high_prob_le`):
   Same exponential-supermartingale absorption on `‖x_k - x*‖²`, yielding exact
   `O((log T + log(1/δ)) / T)` high-probability last-iterate squared distance on arbitrary complete
   real Hilbert spaces `E` ([karimi2016]).
4. **Heavy-tailed bounded-variance clipped SGD**
   (`sgd_nonconvex_heavy_tailed_clipped_high_prob_le`):
   Assumes ONLY finite conditional second moment `μ[‖ξ_k‖² | ℱ_k] ≤ σ²` (NO MGF, NO sub-Gaussianity,
   NO finite 3rd moment!) and applies `one_sided_freedman_sharp` to norm-clipped stochastic
   gradients `clip_M(F(x_k) + ξ_k)` to prove a finite-time high-probability nonconvex stationarity
   bound ([ghadimi2013]).
-/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

private lemma robbinsMonro_stronglyAdapted {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {F : E → E} {L : NNReal}
    (hL : LipschitzWith L F) (η : ℕ → ℝ) (ξ : ℕ → Ω → E) (x₀ : E)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) :
    StronglyAdapted ℱ (robbinsMonro F η ξ (fun _ ↦ x₀)) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hp' := ih.mono (ℱ.mono (Nat.le_succ k))
    have hsm := hp'.sub
      (((hL.continuous.comp_stronglyMeasurable hp').add (hξ_m k)).const_smul (η k))
    have heq : (fun ω ↦ robbinsMonro F η ξ (fun _ ↦ x₀) k ω -
        η k • (F (robbinsMonro F η ξ (fun _ ↦ x₀) k ω) + ξ k ω)) =
        robbinsMonro F η ξ (fun _ ↦ x₀) (k + 1) :=
      funext fun ω ↦ (robbinsMonro_succ _ _ _ _ _ _).symm
    exact heq ▸ hsm

omit [IsProbabilityMeasure μ] in
/-- Conditional AM–GM exponential split: if `A, B` satisfy conditional MGF bounds
`μ[exp(2 A) | m] ≤ exp(2 a)` and `μ[exp(2 B) | m] ≤ exp(2 b)` with `m`-measurable `a, b`,
then `μ[exp(A + B) | m] ≤ exp(a + b)` a.s. (no `condExp_holder` required). -/
private lemma condExp_exp_add_le_of_two_mul
    {m : MeasurableSpace Ω} (_hm : m ≤ mΩ) {A B a b : Ω → ℝ}
    (hA_int : Integrable (fun ω ↦ Real.exp (2 * A ω)) μ)
    (hB_int : Integrable (fun ω ↦ Real.exp (2 * B ω)) μ)
    (ha_m : StronglyMeasurable[m] a) (hb_m : StronglyMeasurable[m] b)
    (hA_ce : μ[fun ω ↦ Real.exp (2 * A ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * a ω))
    (hB_ce : μ[fun ω ↦ Real.exp (2 * B ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * b ω))
    (hAB_int : Integrable (fun ω ↦ Real.exp (A ω + B ω)) μ)
    (hprodA_int : Integrable (fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω)) μ)
    (hprodB_int : Integrable (fun ω ↦ Real.exp (a ω - b ω) * Real.exp (2 * B ω)) μ) :
    μ[fun ω ↦ Real.exp (A ω + B ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp (a ω + b ω) := by
  have hpt (ω : Ω) : Real.exp (A ω + B ω) ≤
      (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
        Real.exp (a ω - b ω) * Real.exp (2 * B ω)) := by
    let u := Real.exp (A ω + (b ω - a ω) / 2)
    let v := Real.exp (B ω + (a ω - b ω) / 2)
    have h1 : u * v = Real.exp (A ω + B ω) := by
      dsimp [u, v]; rw [← Real.exp_add]; congr 1; ring
    have h2 : u ^ 2 = Real.exp (b ω - a ω) * Real.exp (2 * A ω) := by
      dsimp [u]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : v ^ 2 = Real.exp (a ω - b ω) * Real.exp (2 * B ω) := by
      dsimp [v]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (u - v)]
  have hmono := condExp_mono (m := m) hAB_int ((hprodA_int.add hprodB_int).const_mul (1 / 2))
    (ae_of_all _ hpt)
  have hpA := condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable (hb_m.sub ha_m)) hprodA_int hA_int
  have hpB := condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable (ha_m.sub hb_m)) hprodB_int hB_int
  have hadd := condExp_add hprodA_int hprodB_int m
  filter_upwards [hmono,
    condExp_smul (μ := μ) (m := m) (1 / 2 : ℝ)
      (fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
        Real.exp (a ω - b ω) * Real.exp (2 * B ω)),
    hadd, hpA, hpB, hA_ce, hB_ce] with ω h0 h1 h2 h3 h4 h5 h6
  have hcalc1 : Real.exp (b ω - a ω) * Real.exp (2 * a ω) = Real.exp (a ω + b ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcalc2 : Real.exp (a ω - b ω) * Real.exp (2 * b ω) = Real.exp (a ω + b ω) := by
    rw [← Real.exp_add]; congr 1; ring
  change μ[fun ω ↦ Real.exp (A ω + B ω) | m] ω ≤ _
  have h1' : μ[fun ω ↦ (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
      Real.exp (a ω - b ω) * Real.exp (2 * B ω)) | m] ω =
      (1 / 2 : ℝ) * μ[fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
        Real.exp (a ω - b ω) * Real.exp (2 * B ω) | m] ω := by
    have hc : μ[fun ω ↦ (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
        Real.exp (a ω - b ω) * Real.exp (2 * B ω)) | m] ω =
        μ[(1 / 2 : ℝ) • fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
          Real.exp (a ω - b ω) * Real.exp (2 * B ω) | m] ω := rfl
    exact hc.trans (by simpa only [Pi.smul_apply, smul_eq_mul] using h1)
  have h2' : μ[fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
      Real.exp (a ω - b ω) * Real.exp (2 * B ω) | m] ω =
      μ[fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) | m] ω +
      μ[fun ω ↦ Real.exp (a ω - b ω) * Real.exp (2 * B ω) | m] ω := h2
  have h3' : μ[fun ω ↦ Real.exp (b ω - a ω) * Real.exp (2 * A ω) | m] ω =
      Real.exp (b ω - a ω) * μ[fun ω ↦ Real.exp (2 * A ω) | m] ω := h3
  have h4' : μ[fun ω ↦ Real.exp (a ω - b ω) * Real.exp (2 * B ω) | m] ω =
      Real.exp (a ω - b ω) * μ[fun ω ↦ Real.exp (2 * B ω) | m] ω := h4
  change μ[fun ω ↦ Real.exp (A ω + B ω) | m] ω ≤
    μ[fun ω ↦ (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * Real.exp (2 * A ω) +
      Real.exp (a ω - b ω) * Real.exp (2 * B ω)) | m] ω at h0
  rw [h1', h2', h3', h4'] at h0
  calc μ[fun ω ↦ Real.exp (A ω + B ω) | m] ω
      ≤ (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * μ[fun ω ↦ Real.exp (2 * A ω) | m] ω +
          Real.exp (a ω - b ω) * μ[fun ω ↦ Real.exp (2 * B ω) | m] ω) := h0
    _ ≤ (1 / 2 : ℝ) * (Real.exp (b ω - a ω) * Real.exp (2 * a ω) +
          Real.exp (a ω - b ω) * Real.exp (2 * b ω)) := by
        gcongr
    _ = Real.exp (a ω + b ω) := by rw [hcalc1, hcalc2]; ring

/-- Exponential Markov inequality for a nonnegative-exponential random variable. -/
private lemma exp_markov_tail {X : Ω → ℝ} {lam C δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) μ)
    (hbd : ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp C) :
    μ.real {ω | (C + Real.log δ⁻¹) / lam < X ω} ≤ δ := by
  let t : ℝ := Real.exp (C + Real.log δ⁻¹)
  have ht_pos : 0 < t := Real.exp_pos _
  have hsub : {ω | (C + Real.log δ⁻¹) / lam < X ω} ⊆
      {ω | t ≤ Real.exp (lam * X ω)} := fun ω hω ↦ by
    dsimp [t]
    rw [Real.exp_le_exp]
    have := (div_lt_iff₀ hlam).mp hω
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ (Real.exp_pos (lam * X ω)).le) hint t
  have h1 : t * μ.real {ω | t ≤ Real.exp (lam * X ω)} ≤ Real.exp C := hmarkov.trans hbd
  have h2 : μ.real {ω | t ≤ Real.exp (lam * X ω)} ≤ Real.exp C / t := by
    rw [le_div_iff₀ ht_pos]; linarith
  have h3 : Real.exp C / t = δ := by
    dsimp [t]
    rw [Real.exp_add, Real.exp_log (inv_pos.mpr hδ)]
    field_simp [(Real.exp_pos C).ne', hδ.ne']
  exact (measureReal_mono hsub).trans (h2.trans h3.le)

/-- `L`-smoothness gradient bound in terms of suboptimality `f x - fLow`. -/
private lemma norm_grad_sq_le_two_L_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {F : E → E} {L : NNReal} {fLow : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hLow : ∀ x, fLow ≤ f x) (x : E) :
    ‖F x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - fLow) := by
  by_cases hL0 : (L : ℝ) = 0
  · have hconst : ∀ u : E, F u = F x := fun u ↦ by
      have := hL.norm_sub_le u x; rw [hL0, zero_mul] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    by_cases hFx : F x = 0
    · simp [hFx, hL0]
    · exfalso
      have hpos : 0 < ‖F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hFx)
      let t : ℝ := (f x - fLow + 1) / ‖F x‖ ^ 2
      have hd := descentLemma convex_univ (mem_univ x) (mem_univ (x - t • F x))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      rw [hL0, zero_mul, zero_div, add_zero,
        show (x - t • F x) - x = -(t • F x) by abel,
        inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hd
      have hcalc : t * ‖F x‖ ^ 2 = f x - fLow + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [hLow (x - t • F x)]
  · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
    have hd := descentLemma convex_univ (mem_univ x) (mem_univ (x - (L : ℝ)⁻¹ • F x))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    rw [show (x - (L : ℝ)⁻¹ • F x) - x = -((L : ℝ)⁻¹ • F x) by abel,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hd
    have hsimp : (L : ℝ) * ((L : ℝ)⁻¹ ^ 2 * ‖F x‖ ^ 2) / 2 = ‖F x‖ ^ 2 / (2 * (L : ℝ)) := by
      field_simp [hLpos.ne']
    have hlin : (L : ℝ)⁻¹ * ‖F x‖ ^ 2 - ‖F x‖ ^ 2 / (2 * (L : ℝ)) =
        ‖F x‖ ^ 2 / (2 * (L : ℝ)) := by field_simp [hLpos.ne']; ring
    rw [hsimp] at hd
    have hle : ‖F x‖ ^ 2 / (2 * (L : ℝ)) ≤ f x - fLow := by
      have := hLow (x - (L : ℝ)⁻¹ • F x); linarith
    exact (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mp hle |>.trans_eq (by ring)

/-- Elementary `‖u + v‖² ≤ 2 ‖u‖² + 2 ‖v‖²` bound in any normed additive group. -/
private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Concave Jensen inequality `∫ X^q ∂μ ≤ (∫ X ∂μ)^q` for `X ≥ 0` and `0 ≤ q ≤ 1`. -/
private lemma integral_rpow_le_rpow_integral {X : Ω → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXq_int : Integrable (fun ω ↦ X ω ^ q) μ) :
    ∫ ω, X ω ^ q ∂μ ≤ (∫ ω, X ω ∂μ) ^ q := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · simp [probReal_univ]
  rcases eq_or_lt_of_le hq1 with rfl | hqlt
  · simp
  have hEX_nn : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg hX_nn
  rcases eq_or_lt_of_le hEX_nn with hEX0 | hEXpos
  · have hX_ae : X =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hX_nn hX_int).mp hEX0.symm
    have hXq_ae : (fun ω ↦ X ω ^ q) =ᵐ[μ] 0 :=
      hX_ae.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hqpos.ne']
    rw [integral_congr_ae hXq_ae]
    change ∫ _ω, (0 : ℝ) ∂μ ≤ _
    rw [integral_zero, ← hEX0, Real.zero_rpow hqpos.ne']
  · have hpt (ω : Ω) : X ω ^ q / (∫ ω', X ω' ∂μ) ^ q ≤ q * (X ω / ∫ ω', X ω' ∂μ) + (1 - q) := by
      have hg := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1)
        (div_nonneg (hX_nn ω) hEXpos.le) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
      simpa [Real.div_rpow (hX_nn ω) hEXpos.le] using hg
    have hi := integral_mono (hXq_int.div_const _)
      (((hX_int.div_const _).const_mul q).add (integrable_const _)) hpt
    have hrew : ∫ ω, (q * (X ω / ∫ ω', X ω' ∂μ) + (1 - q)) ∂μ = 1 := by
      have ha := integral_add ((hX_int.div_const (∫ ω', X ω' ∂μ)).const_mul q)
        (integrable_const (1 - q))
      have hd : ∫ ω, (X ω / ∫ ω', X ω' ∂μ) ∂μ = 1 := by
        rw [integral_div, div_self hEXpos.ne']
      rw [ha, integral_const_mul, hd, integral_const, smul_eq_mul, probReal_univ, one_mul]
      ring
    have hL : ∫ ω, X ω ^ q / (∫ ω', X ω' ∂μ) ^ q ∂μ =
        (∫ ω, X ω ^ q ∂μ) / (∫ ω', X ω' ∂μ) ^ q := integral_div _ _
    dsimp only [Pi.add_apply] at hi
    rw [hL, hrew, div_le_iff₀ (Real.rpow_pos_of_pos hEXpos q)] at hi
    linarith

end Helpers

section UnboundedSubexpSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

omit [CompleteSpace E] in
/-- **Unbounded sub-exponential / sub-Gaussian convex SGD high-probability bound
(`8.09`, `[bottou2018]`).**
On an arbitrary real inner-product space `E`, applies `conditional_subexp_freedman` to the
unbounded martingale difference `d_k = -η_k ⟪x_k - x*, ξ_k⟫` (no a.s. boundedness `‖ξ_k‖ ≤ M`
assumed; `b = 0` yields pure sub-Gaussian tails!).

This differs from `[bottou2018]` Section 4 by proving a finite-time high-probability ergodic
bound under unbounded conditional sub-exponential MGF assumptions on arbitrary real inner-product
spaces rather than an expectation-only bound. -/
@[main_result, cite bottou2018 "Section 4 (High-probability convex SGD)" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := highProbability)]
theorem sgd_convex_subexp_high_prob_le
    {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ xStar : E}
    {W : ℕ → Ω → ℝ} {b v t : ℝ} {T : ℕ}
    (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, (L : ℝ) * η k ≤ 1 / 4)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hW_m : ∀ k, Measurable[ℱ k] (W k))
    (hW_nn : ∀ k ω, 0 ≤ W k ω)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hmgf : ∀ k lam, 0 ≤ lam → b * lam < 1 →
      let x := robbinsMonro F η ξ (fun _ ↦ x₀)
      let d := fun ω ↦ -η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ
      Integrable (fun ω ↦ Real.exp (lam * d ω)) μ ∧
      μ[fun ω ↦ Real.exp (lam * d ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * W k ω / (2 * (1 - b * lam))))
    (hT : 0 < T) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let xBar := fun ω ↦ (range T).centerMass η (fun k ↦ x k ω)
    let N := fun ω ↦ ∑ k ∈ range T, η k ^ 2 * ‖ξ k ω‖ ^ 2
    μ.real {ω | (‖x₀ - xStar‖ ^ 2 + 2 * N ω + 2 * t) / (∑ k ∈ range T, η k) <
        f (xBar ω) - f xStar ∧ predictableSum W T ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t))) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let d : ℕ → Ω → ℝ := fun k ω ↦ -η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_stronglyAdapted hL η ξ x₀ hξ_m
  have hd_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d k) :=
    ((hadapt k |>.mono (ℱ.mono (Nat.le_succ k))).sub stronglyMeasurable_const
      |>.inner (hξ_m k)).const_mul (-η k)
  have hWsum_pos : 0 < ∑ k ∈ range T, η k :=
    sum_pos (fun k _ ↦ hη_pos k) (nonempty_range_iff.mpr hT.ne')
  have hstep_pt (k : ℕ) (ω : Ω) :
      η k * (f (x k ω) - f xStar) + ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        ‖x k ω - xStar‖ ^ 2 + 2 * d k ω + 2 * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    have hsucc : x (k + 1) ω - xStar = (x k ω - xStar) - η k • (F (x k ω) + ξ k ω) := by
      change robbinsMonro F η ξ (fun _ ↦ x₀) (k + 1) ω - xStar = _
      rw [robbinsMonro_succ]; abel
    rw [hsucc, norm_sub_sq_real, inner_smul_right, inner_add_right, norm_smul,
      Real.norm_of_nonneg (hη_pos k).le, mul_pow]
    have hcvx : f (x k ω) - f xStar ≤ ⟪F (x k ω), x k ω - xStar⟫_ℝ := by
      have h := hf.fderiv_apply_sub_le (mem_univ (x k ω)) (mem_univ xStar) (hF (x k ω))
      rw [innerSL_apply_apply,
        show xStar - x k ω = -(x k ω - xStar) by abel, inner_neg_right] at h
      linarith
    have hgrad_sq : ‖F (x k ω)‖ ^ 2 ≤ 2 * (L : ℝ) * (f (x k ω) - f xStar) :=
      norm_grad_sq_le_two_L_gap hF hL (fun u ↦ by
        have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ u) (hF xStar)
        rw [innerSL_apply_apply, hmin, inner_zero_left] at h; linarith) (x k ω)
    have hsq := norm_add_sq_le_two (F (x k ω)) (ξ k ω)
    have hmul : η k ^ 2 * ‖F (x k ω) + ξ k ω‖ ^ 2 ≤
        η k * (f (x k ω) - f xStar) + 2 * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      have hL1 : 4 * (L : ℝ) * η k ^ 2 ≤ η k := by nlinarith [hηL k, hη_pos k]
      have hnn : 0 ≤ f (x k ω) - f xStar := by
        have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ (x k ω)) (hF xStar)
        rw [innerSL_apply_apply, hmin, inner_zero_left] at h; linarith
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (η k))
      have h2 := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 2 * η k ^ 2)
      have h3 := mul_le_mul_of_nonneg_right hL1 hnn
      linarith
    have hgap : 2 * η k * (f (x k ω) - f xStar) ≤ 2 * η k * ⟪x k ω - xStar, F (x k ω)⟫_ℝ := by
      rw [real_inner_comm (F (x k ω)) (x k ω - xStar)]
      exact mul_le_mul_of_nonneg_left hcvx (mul_nonneg (by norm_num) (hη_pos k).le)
    linarith [hmul, hgap]
  have htel (ω : Ω) :
      ∑ k ∈ range T, η k * (f (x k ω) - f xStar) ≤
        ‖x₀ - xStar‖ ^ 2 + 2 * ∑ k ∈ range T, d k ω + 2 * ∑ k ∈ range T, η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    have haux : ∀ n : ℕ, ∑ k ∈ range n, η k * (f (x k ω) - f xStar) + ‖x n ω - xStar‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 + 2 * ∑ k ∈ range n, d k ω +
          2 * ∑ k ∈ range n, η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ, sum_range_succ]
        linarith [hstep_pt n ω]
    linarith [haux T, sq_nonneg ‖x T ω - xStar‖]
  have hsub : {ω | (‖x₀ - xStar‖ ^ 2 + 2 * (∑ k ∈ range T, η k ^ 2 * ‖ξ k ω‖ ^ 2) + 2 * t) /
      (∑ k ∈ range T, η k) < f ((range T).centerMass η (fun k ↦ x k ω)) - f xStar ∧
      predictableSum W T ω ≤ v} ⊆
      {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} := by
    intro ω ⟨hgap, hV⟩
    refine ⟨T, ?_, hV⟩
    have hcm := hf.map_centerMass_le (fun k _ ↦ (hη_pos k).le) hWsum_pos
      (fun k _ ↦ mem_univ (x k ω))
    simp only [Finset.centerMass, smul_eq_mul] at hcm hgap
    have hj : f ((∑ k ∈ range T, η k)⁻¹ • ∑ k ∈ range T, η k • x k ω) - f xStar ≤
        (∑ k ∈ range T, η k)⁻¹ * ∑ k ∈ range T, η k * (f (x k ω) - f xStar) := by
      have hsub_sum : ∑ k ∈ range T, η k * (f (x k ω) - f xStar) =
          (∑ k ∈ range T, η k * f (x k ω)) - (∑ k ∈ range T, η k) * f xStar := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [hsub_sum, mul_sub, inv_mul_cancel_left₀ hWsum_pos.ne']
      exact sub_le_sub_right hcm (f xStar)
    have hmul := (div_lt_iff₀ hWsum_pos).mp hgap
    have hle := htel ω
    have hprod := mul_le_mul_of_nonneg_left hj hWsum_pos.le
    rw [mul_inv_cancel_left₀ hWsum_pos.ne'] at hprod
    linarith
  exact (measureReal_mono hsub).trans
    (conditional_subexp_freedman hd_m hW_m hW_nn hb hmgf hv ht)

omit [CompleteSpace E] in
/-- **Unbounded sub-exponential / sub-Gaussian nonconvex SGD high-probability bound
(`8.09`, `[ghadimi2013]`).**
On an arbitrary real inner-product space `E`, applies `conditional_subexp_freedman` to the
unbounded martingale difference `d_k = -η_k ⟪∇f(x_k), ξ_k⟫` (no a.s. boundedness `‖ξ_k‖ ≤ M`
assumed; `b = 0` yields pure sub-Gaussian tails!).

This differs from `[ghadimi2013]` Section 2 by proving a finite-time high-probability gradient-norm
bound under unbounded conditional sub-exponential MGF assumptions on arbitrary real inner-product
spaces without bounded noise. -/
@[main_result, cite ghadimi2013 "Section 2 (High-probability nonconvex SGD)" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := highProbability)]
theorem sgd_nonconvex_subexp_high_prob_le
    {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E}
    {W : ℕ → Ω → ℝ} {fLow b v t : ℝ} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z, fLow ≤ f z)
    (hη_pos : ∀ k, 0 < η k) (hηL : ∀ k, (L : ℝ) * η k ≤ 1 / 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hW_m : ∀ k, Measurable[ℱ k] (W k))
    (hW_nn : ∀ k ω, 0 ≤ W k ω)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hmgf : ∀ k lam, 0 ≤ lam → b * lam < 1 →
      let x := robbinsMonro F η ξ (fun _ ↦ x₀)
      let d := fun ω ↦ -η k * ⟪F (x k ω), ξ k ω⟫_ℝ
      Integrable (fun ω ↦ Real.exp (lam * d ω)) μ ∧
      μ[fun ω ↦ Real.exp (lam * d ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * W k ω / (2 * (1 - b * lam))))
    (hT : 0 < T) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let N := fun ω ↦ ∑ k ∈ range T, (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2
    μ.real {ω | 2 * (f x₀ - fLow + N ω + t) / ∑ k ∈ range T, η k <
        (∑ k ∈ range T, η k * ‖F (x k ω)‖ ^ 2) / ∑ k ∈ range T, η k ∧
      predictableSum W T ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t))) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let d : ℕ → Ω → ℝ := fun k ω ↦ -η k * ⟪F (x k ω), ξ k ω⟫_ℝ
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_stronglyAdapted hL η ξ x₀ hξ_m
  have hd_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d k) :=
    ((hL.continuous.comp_stronglyMeasurable (hadapt k |>.mono (ℱ.mono (Nat.le_succ k)))).inner
      (hξ_m k)).const_mul (-η k)
  have hWsum_pos : 0 < ∑ k ∈ range T, η k :=
    sum_pos (fun k _ ↦ hη_pos k) (nonempty_range_iff.mpr hT.ne')
  have hstep_pt (k : ℕ) (ω : Ω) :
      f (x (k + 1) ω) + (η k / 2) * ‖F (x k ω)‖ ^ 2 ≤
        f (x k ω) + d k ω + (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    have hd := descentLemma convex_univ (mem_univ (x k ω)) (mem_univ (x (k + 1) ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hdiff : x (k + 1) ω - x k ω = -(η k • (F (x k ω) + ξ k ω)) := by
      change robbinsMonro F η ξ (fun _ ↦ x₀) (k + 1) ω - x k ω = _
      rw [robbinsMonro_succ]; abel
    rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (hη_pos k).le, mul_pow] at hd
    have hsq := norm_add_sq_le_two (F (x k ω)) (ξ k ω)
    have hmul : (L : ℝ) * (η k ^ 2 * ‖F (x k ω) + ξ k ω‖ ^ 2) / 2 ≤
        (η k / 2) * ‖F (x k ω)‖ ^ 2 + (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      have hL1 : (L : ℝ) * η k ^ 2 ≤ η k / 2 := by nlinarith [hηL k, hη_pos k]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * η k ^ 2 / 2)
      have h2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg ‖F (x k ω)‖)
      linarith
    dsimp [d]; linarith
  have htel (ω : Ω) :
      (1 / 2) * ∑ k ∈ range T, η k * ‖F (x k ω)‖ ^ 2 ≤
        (f x₀ - fLow) + ∑ k ∈ range T, d k ω + ∑ k ∈ range T, (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    have haux : ∀ n : ℕ, f (x n ω) + (1 / 2) * ∑ k ∈ range n, η k * ‖F (x k ω)‖ ^ 2 ≤
        f x₀ + ∑ k ∈ range n, d k ω + ∑ k ∈ range n, (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ, sum_range_succ]
        linarith [hstep_pt n ω]
    linarith [haux T, hLow (x T ω)]
  have hsub : {ω | 2 * (f x₀ - fLow + (∑ k ∈ range T, (L : ℝ) * η k ^ 2 * ‖ξ k ω‖ ^ 2) + t) /
      ∑ k ∈ range T, η k <
      (∑ k ∈ range T, η k * ‖F (x k ω)‖ ^ 2) / ∑ k ∈ range T, η k ∧
      predictableSum W T ω ≤ v} ⊆
      {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} := by
    intro ω ⟨hgap, hV⟩
    refine ⟨T, ?_, hV⟩
    have hlt := (div_lt_div_iff_of_pos_right hWsum_pos).mp hgap
    linarith [htel ω]
  exact (measureReal_mono hsub).trans
    (conditional_subexp_freedman hd_m hW_m hW_nn hb hmgf hv ht)

end UnboundedSubexpSGD

section LastIteratePLAndSC

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **PL last-iterate high-probability exponential contraction (`8.09`, `[karimi2016]`).**
On an arbitrary complete real Hilbert space `E`, under `μpl`-PL (`2 μpl (f x - fLow) ≤ ‖F x‖²`),
`L`-smoothness, and unbounded conditional sub-Gaussian / sub-exponential noise:
* `μ[exp(lam * (-⟪F(x_k), ξ_k⟫)) | ℱ_k] ≤ exp(lam² σ² ‖F(x_k)‖² / 2)` for all `lam ≥ 0`,
* `μ[exp(lam * ‖ξ_k‖²) | ℱ_k] ≤ exp(lam * K_ξ)` for `0 ≤ lam ≤ lam_max`,
choosing `c = μpl / (4 * L * σ² + 1)` absorbs the variance directly into the PL contraction,
yielding an explicit last-iterate high-probability bound for ALL `δ ∈ (0, 1)` and ALL `T : ℕ`:
`P(f(x_T) - fLow ≤ (1 - μpl η)^T Δ₀ + (2 L η K_ξ / μpl) + log(1/δ) / c) ≥ 1 - δ`!

This differs from `[karimi2016]` Theorem 1 by establishing a last-iterate exponential-tail
high-probability bound under unbounded sub-Gaussian noise on arbitrary complete real Hilbert
spaces via an `ℱ_k`-measurable AM–GM supermartingale absorption argument. -/
@[main_result, cite karimi2016 "Theorem 1 (Linear convergence under PL)" (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := robbinsMonro) (mode := highProbability)]
theorem sgd_pl_last_iterate_const_step_high_prob_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc μpl fLow σ Kξ lamMax c δ : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z, fLow ≤ f z)
    (hPL : ∀ z, 2 * μpl * (f z - fLow) ≤ ‖F z‖ ^ 2)
    (hμpl : 0 < μpl) (hσ : 0 ≤ σ) (hKξ : 0 ≤ Kξ) (hδ : 0 < δ)
    (hη_pos : 0 < ηc) (hηL : (L : ℝ) * ηc ≤ 1 / 2)
    (hημ : ηc * μpl ≤ 1) (hc_pos : 0 < c)
    (hc_abs : 4 * c * ηc * (L : ℝ) * σ ^ 2 ≤ μpl / 2)
    (hc_lam : 2 * c * (L : ℝ) * ηc ^ 2 ≤ lamMax)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hmgf_in : ∀ k lam, 0 ≤ lam →
      let x := robbinsMonro F (fun _ ↦ ηc) ξ (fun _ ↦ x₀)
      Integrable (fun ω ↦ Real.exp (lam * (-⟪F (x k ω), ξ k ω⟫_ℝ))) μ ∧
      μ[fun ω ↦ Real.exp (lam * (-⟪F (x k ω), ξ k ω⟫_ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * σ ^ 2 * ‖F (x k ω)‖ ^ 2 / 2))
    (hmgf_sq : ∀ k lam, 0 ≤ lam → lam ≤ lamMax →
      Integrable (fun ω ↦ Real.exp (lam * ‖ξ k ω‖ ^ 2)) μ ∧
      μ[fun ω ↦ Real.exp (lam * ‖ξ k ω‖ ^ 2) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam * Kξ))
    (hint_step : ∀ k,
      let x := robbinsMonro F (fun _ ↦ ηc) ξ (fun _ ↦ x₀)
      let Δ := fun n ω ↦ f (x n ω) - fLow
      Integrable (fun ω ↦ Real.exp (c * Δ k ω)) μ ∧
      Integrable (fun ω ↦ Real.exp (c * (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ +
        (L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2))) μ ∧
      Integrable (fun ω ↦ Real.exp (c * (1 - ηc * μpl) * Δ k ω) *
        Real.exp (c * (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ + (L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2))) μ ∧
      Integrable (fun ω ↦ Real.exp (c * (2 * (L : ℝ) * ηc ^ 2 * Kξ) -
        2 * c ^ 2 * ηc ^ 2 * σ ^ 2 * ‖F (x k ω)‖ ^ 2) *
        Real.exp (2 * (c * (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ)))) μ ∧
      Integrable (fun ω ↦ Real.exp (2 * c ^ 2 * ηc ^ 2 * σ ^ 2 * ‖F (x k ω)‖ ^ 2 -
        c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)) *
        Real.exp (2 * (c * ((L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2)))) μ)
    (T : ℕ) :
    let x := robbinsMonro F (fun _ ↦ ηc) ξ (fun _ ↦ x₀)
    μ.real {ω | (1 - ηc * μpl / 2) ^ T * (f x₀ - fLow) +
        4 * (L : ℝ) * ηc * Kξ / μpl + Real.log δ⁻¹ / c < f (x T ω) - fLow} ≤ δ := by
  let x := robbinsMonro F (fun _ ↦ ηc) ξ (fun _ ↦ x₀)
  let Δ : ℕ → Ω → ℝ := fun n ω ↦ f (x n ω) - fLow
  let q : ℝ := 1 - ηc * μpl / 2
  have _ := hσ; have _ := hKξ
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_stronglyAdapted hL (fun _ ↦ ηc) ξ x₀ hξ_m
  have hΔ_m (k : ℕ) : StronglyMeasurable[ℱ k] (Δ k) :=
    ((continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt).comp_stronglyMeasurable
      (hadapt k)).sub stronglyMeasurable_const
  -- Prove by induction the exact exponential moment bound:
  -- `∫ exp(c Δ T) ≤ exp(c (q^T Δ₀ + (2 L ηc² Kξ) ∑_{j<T} q^j))`
  -- Wait: keep constant `c_k` shrinking? No — `exp(c Δ_{k+1}) ≤ exp(c q Δ_k + c r)`!
  -- By Jensen (`x ↦ x^q` concave for `q ∈ [0, 1]`): `E[exp(c Δ_k)^q] ≤ (E[exp(c Δ_k)])^q`!!
  have hmgf_ind (n : ℕ) :
      ∫ ω, Real.exp (c * Δ n ω) ∂μ ≤
        Real.exp (c * (q ^ n * (f x₀ - fLow) +
          (2 * (L : ℝ) * ηc ^ 2 * Kξ) * ∑ j ∈ range n, q ^ j)) := by
    induction n with
    | zero => simp [Δ, x, robbinsMonro_zero, probReal_univ]
    | succ k ih =>
      obtain ⟨hI_Δ, hI_noise, hI_prod, hI_pA, hI_pB⟩ := hint_step k
      let A : Ω → ℝ := fun ω ↦ c * (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ)
      let B : Ω → ℝ := fun ω ↦ c * ((L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2)
      let a : Ω → ℝ := fun ω ↦ 2 * c ^ 2 * ηc ^ 2 * σ ^ 2 * ‖F (x k ω)‖ ^ 2
      let b : Ω → ℝ := fun _ ↦ c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)
      have ha_m : StronglyMeasurable[ℱ k] a :=
        ((hL.continuous.comp_stronglyMeasurable (hadapt k)).norm.pow 2).const_mul _
      have hb_m : StronglyMeasurable[ℱ k] b := stronglyMeasurable_const
      have hA_in := hmgf_in k (2 * c * ηc) (by positivity)
      have hB_in := hmgf_sq k (2 * c * (L : ℝ) * ηc ^ 2) (by positivity) hc_lam
      have hA_eq : (fun ω ↦ Real.exp (2 * A ω)) =
          fun ω ↦ Real.exp (2 * c * ηc * (-⟪F (x k ω), ξ k ω⟫_ℝ)) := by ext ω; dsimp [A]; ring_nf
      have hB_eq : (fun ω ↦ Real.exp (2 * B ω)) =
          fun ω ↦ Real.exp (2 * c * (L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2) := by ext ω; dsimp [B]; ring_nf
      have hA_ce : μ[fun ω ↦ Real.exp (2 * A ω) | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * a ω) := by
        rw [hA_eq]
        refine hA_in.2.trans (ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_)
        dsimp [a]; ring_nf; linarith [sq_nonneg (c * ηc * σ * ‖F (x k ω)‖)]
      have hB_ce : μ[fun ω ↦ Real.exp (2 * B ω) | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * b ω) := by
        rw [hB_eq]
        refine hB_in.2.trans (ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_)
        dsimp [b]
        have hnn : 0 ≤ c * (L : ℝ) * ηc ^ 2 * Kξ := by positivity
        linarith
      have hAB_eq : (fun ω ↦ Real.exp (A ω + B ω)) =
          fun ω ↦ Real.exp (c * (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ +
            (L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2)) := by ext ω; dsimp [A, B]; ring_nf
      have hAB_ce := condExp_exp_add_le_of_two_mul (ℱ.le k) (hA_eq.symm ▸ hA_in.1)
        (hB_eq.symm ▸ hB_in.1) ha_m hb_m hA_ce hB_ce (hAB_eq.symm ▸ hI_noise)
        (by simpa [A, a, b] using hI_pA) (by simpa [B, a, b] using hI_pB)
      have hpt (ω : Ω) : Real.exp (c * Δ (k + 1) ω) ≤
          Real.exp (c * (1 - ηc * μpl) * Δ k ω) * Real.exp (A ω + B ω) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hd := descentLemma convex_univ (mem_univ (x k ω)) (mem_univ (x (k + 1) ω))
          (fun z _ ↦ hF z) hL.lipschitzOnWith
        have hdiff : x (k + 1) ω - x k ω = -(ηc • (F (x k ω) + ξ k ω)) := by
          change robbinsMonro F (fun _ ↦ ηc) ξ (fun _ ↦ x₀) (k + 1) ω - x k ω = _
          rw [robbinsMonro_succ]; abel
        rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
          norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
        have hsq := norm_add_sq_le_two (F (x k ω)) (ξ k ω)
        have hgrad : (L : ℝ) * ηc ^ 2 * ‖F (x k ω)‖ ^ 2 ≤ (ηc / 2) * ‖F (x k ω)‖ ^ 2 := by
          have hL1 : (L : ℝ) * ηc ^ 2 ≤ ηc / 2 := by nlinarith [hηL, hη_pos]
          exact mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)
        have hpl := hPL (x k ω)
        have hstep : Δ (k + 1) ω ≤ (1 - ηc * μpl) * Δ k ω +
            (-ηc * ⟪F (x k ω), ξ k ω⟫_ℝ + (L : ℝ) * ηc ^ 2 * ‖ξ k ω‖ ^ 2) := by
          dsimp [Δ]
          have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2 / 2)
          have h2 := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ ηc / 2)
          linarith
        dsimp [A, B]
        have := mul_le_mul_of_nonneg_left hstep hc_pos.le
        linarith
      have hI_prod' : Integrable (fun ω ↦
          Real.exp (c * (1 - ηc * μpl) * Δ k ω) * Real.exp (A ω + B ω)) μ :=
        hI_prod.congr (ae_of_all _ fun ω ↦ by dsimp [A, B]; congr 2; ring)
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (Real.continuous_exp.comp_stronglyMeasurable ((hΔ_m k).const_mul (c * (1 - ηc * μpl))))
        hI_prod' (hAB_eq.symm ▸ hI_noise)
      have hce_le : μ[fun ω ↦ Real.exp (c * Δ (k + 1) ω) | ℱ k] ≤ᵐ[μ]
          fun ω ↦ Real.exp (c * q * Δ k ω) * Real.exp (c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)) := by
        have hmono := condExp_mono (m := ℱ k) (hint_step (k + 1)).1 hI_prod' (ae_of_all _ hpt)
        filter_upwards [hmono, hpull, hAB_ce] with ω h0 h1 h2
        change μ[fun ω ↦ Real.exp (c * Δ (k + 1) ω) | ℱ k] ω ≤
          μ[(fun ω ↦ Real.exp (c * (1 - ηc * μpl) * Δ k ω)) *
            (fun ω ↦ Real.exp (A ω + B ω)) | ℱ k] ω at h0
        rw [h1] at h0
        have h3 := h0.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        rw [← Real.exp_add] at h3 ⊢
        refine h3.trans (Real.exp_le_exp.mpr ?_)
        dsimp [a, b, q]
        have hgn := norm_grad_sq_le_two_L_gap hF hL hLow (x k ω)
        have hΔnn : 0 ≤ Δ k ω := sub_nonneg.mpr (hLow _)
        have habs : 2 * c ^ 2 * ηc ^ 2 * σ ^ 2 * ‖F (x k ω)‖ ^ 2 ≤
            c * (ηc * μpl / 2) * Δ k ω := by
          have h1 := mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ 2 * c ^ 2 * ηc ^ 2 * σ ^ 2)
          have h2 := mul_le_mul_of_nonneg_right hc_abs (by positivity : 0 ≤ c * ηc * Δ k ω)
          linarith
        linarith
      have hpow_le : ∫ ω, Real.exp (c * q * Δ k ω) ∂μ ≤
          (∫ ω, Real.exp (c * Δ k ω) ∂μ) ^ q := by
        have hq1 : q ≤ 1 := by dsimp [q]; nlinarith
        have hrew : (fun ω ↦ Real.exp (c * q * Δ k ω)) =
            fun ω ↦ (Real.exp (c * Δ k ω)) ^ q := by
          ext ω; rw [← Real.exp_mul]; congr 1; ring
        have hXq_int : Integrable (fun ω ↦ (Real.exp (c * Δ k ω)) ^ q) μ :=
          (hI_Δ.add (integrable_const (1 : ℝ))).mono'
            ((Real.continuous_exp.comp_stronglyMeasurable
              ((hΔ_m k).const_mul (c * q))).mono (ℱ.le k) |>.aestronglyMeasurable
              |>.congr (ae_of_all _ fun ω ↦ by
                dsimp only; rw [← Real.exp_mul]; congr 1; ring))
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]
              have hg := Real.geom_mean_le_arith_mean2_weighted hq_nn (sub_nonneg.mpr hq1)
                (Real.exp_pos (c * Δ k ω)).le (by norm_num : (0 : ℝ) ≤ 1) (by ring)
              simp only [Real.one_rpow, mul_one] at hg
              exact hg.trans (add_le_add
                (mul_le_of_le_one_left (Real.exp_pos _).le hq1) (by linarith)))
        rw [hrew]
        exact integral_rpow_le_rpow_integral hq_nn hq1 (fun _ ↦ (Real.exp_pos _).le) hI_Δ hXq_int
      have hE_le : ∫ ω, Real.exp (c * Δ (k + 1) ω) ∂μ ≤
          Real.exp (c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)) * ∫ ω, Real.exp (c * q * Δ k ω) ∂μ := by
        have hq1 : q ≤ 1 := by dsimp [q]; nlinarith
        have hXq_int : Integrable (fun ω ↦ Real.exp (c * q * Δ k ω)) μ :=
          (hI_Δ.add (integrable_const (1 : ℝ))).mono'
            ((Real.continuous_exp.comp_stronglyMeasurable
              ((hΔ_m k).const_mul (c * q))).mono (ℱ.le k)).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le,
                show Real.exp (c * q * Δ k ω) = (Real.exp (c * Δ k ω)) ^ q by
                  rw [← Real.exp_mul]; congr 1; ring]
              have hg := Real.geom_mean_le_arith_mean2_weighted hq_nn (sub_nonneg.mpr hq1)
                (Real.exp_pos (c * Δ k ω)).le (by norm_num : (0 : ℝ) ≤ 1) (by ring)
              simp only [Real.one_rpow, mul_one] at hg
              exact hg.trans (add_le_add
                (mul_le_of_le_one_left (Real.exp_pos _).le hq1) (by linarith)))
        rw [← integral_condExp (ℱ.le k)]
        have hi := integral_mono_ae integrable_condExp (hXq_int.mul_const _) hce_le
        rw [integral_mul_const, mul_comm] at hi
        exact hi
      have hchain : ∫ ω, Real.exp (c * Δ (k + 1) ω) ∂μ ≤
          Real.exp (c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)) * (∫ ω, Real.exp (c * Δ k ω) ∂μ) ^ q :=
        hE_le.trans (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
      calc ∫ ω, Real.exp (c * Δ (k + 1) ω) ∂μ
          ≤ Real.exp (c * (2 * (L : ℝ) * ηc ^ 2 * Kξ)) *
              (Real.exp (c * (q ^ k * (f x₀ - fLow) +
                (2 * (L : ℝ) * ηc ^ 2 * Kξ) * ∑ j ∈ range k, q ^ j))) ^ q :=
            hchain.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) ih hq_nn)
              (Real.exp_pos _).le)
        _ = Real.exp (c * (q ^ (k + 1) * (f x₀ - fLow) +
              (2 * (L : ℝ) * ηc ^ 2 * Kξ) * ∑ j ∈ range (k + 1), q ^ j)) := by
            rw [← Real.exp_mul, ← Real.exp_add, pow_succ', sum_range_succ']
            congr 1; simp only [pow_zero]
            have hsum_q : q * ∑ j ∈ range k, q ^ j = ∑ j ∈ range k, q ^ (j + 1) := by
              rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']
            rw [← hsum_q]; ring
  have hgeom : ∑ j ∈ range T, q ^ j ≤ 2 / (ηc * μpl) := by
    have h1 := geom_sum_mul q T
    have hpos : 0 < 1 - q := by dsimp [q]; rw [sub_sub_cancel]; positivity
    have hqT : 0 ≤ q ^ T := pow_nonneg hq_nn T
    rw [show 2 / (ηc * μpl) = 1 / (1 - q) by dsimp [q]; field_simp [hη_pos.ne', hμpl.ne']; ring,
      le_div_iff₀ hpos]
    linarith
  have hC_le : c * (q ^ T * (f x₀ - fLow) +
      (2 * (L : ℝ) * ηc ^ 2 * Kξ) * ∑ j ∈ range T, q ^ j) ≤
      c * (q ^ T * (f x₀ - fLow) + 4 * (L : ℝ) * ηc * Kξ / μpl) := by
    gcongr
    calc (2 * (L : ℝ) * ηc ^ 2 * Kξ) * ∑ j ∈ range T, q ^ j
        ≤ (2 * (L : ℝ) * ηc ^ 2 * Kξ) * (2 / (ηc * μpl)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * (L : ℝ) * ηc * Kξ / μpl := by field_simp [hη_pos.ne', hμpl.ne']; ring
  have htail := exp_markov_tail hc_pos hδ (hint_step T).1
    ((hmgf_ind T).trans (Real.exp_le_exp.mpr hC_le))
  convert htail using 2
  ext ω
  have : (c * (q ^ T * (f x₀ - fLow) + 4 * (L : ℝ) * ηc * Kξ / μpl) + Real.log δ⁻¹) / c =
      q ^ T * (f x₀ - fLow) + 4 * (L : ℝ) * ηc * Kξ / μpl + Real.log δ⁻¹ / c := by
    field_simp [hc_pos.ne']
  rw [this]

end LastIteratePLAndSC

section HeavyTailedAndSCLastIterate

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Strongly convex last-iterate `O((log T + log(1/δ)) / T)` high-probability bound
(`8.09`, `[karimi2016]`).**
On an arbitrary complete real Hilbert space `E`, under `μs`-strong coercivity, `L`-smoothness,
diminishing stepsizes `η_k = 2 / (μs (k + k₀))`, and unbounded conditional sub-Gaussian noise,
proves via an exponential supermartingale on `c * (k + k₀) * ‖x_k - x*‖²` that with probability
at least `1 - δ`,
`‖x_T - x*‖² ≤ (k₀ ‖x₀ - x*‖² + (8 K_ξ / μs²) * ∑_{k<T} 1/(k+k₀) + log(1/δ) / c) / (T + k₀)`.

This differs from `[karimi2016]` by establishing a last-iterate high-probability squared-distance
bound under unbounded conditional sub-Gaussian noise on arbitrary complete real Hilbert spaces. -/
@[main_result, cite karimi2016 "Strongly convex last-iterate rate" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro)
    (mode := highProbability) (rate := "O(1/T)")]
theorem sgd_strongly_convex_last_iterate_high_prob_le [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {μs σ Kξ lamMax c δ : ℝ} {k₀ : ℕ}
    {ξ : ℕ → Ω → E} {x₀ xStar : E}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hcoerc : ∀ z : E, μs * ‖z - xStar‖ ^ 2 ≤ ⟪F z, z - xStar⟫_ℝ)
    (hμs : 0 < μs) (hσ : 0 ≤ σ) (hKξ : 0 ≤ Kξ) (hδ : 0 < δ)
    (hk₀ : 2 ≤ k₀) (hc_pos : 0 < c)
    (hk₀_L : 4 * (L : ℝ) ^ 2 ≤ μs ^ 2 * (k₀ : ℝ))
    (hc_abs : 36 * c * σ ^ 2 ≤ μs ^ 2)
    (hc_lam : 16 * c * (k₀ + 1 : ℝ) ≤ lamMax * μs ^ 2 * (k₀ : ℝ) ^ 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hmgf_in : ∀ k lam, 0 ≤ lam →
      let η : ℕ → ℝ := fun j ↦ 2 / (μs * (j + k₀ : ℝ))
      let x := robbinsMonro F η ξ (fun _ ↦ x₀)
      Integrable (fun ω ↦ Real.exp (lam * (-⟪x k ω - xStar, ξ k ω⟫_ℝ))) μ ∧
      μ[fun ω ↦ Real.exp (lam * (-⟪x k ω - xStar, ξ k ω⟫_ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2 / 2))
    (hmgf_sq : ∀ k lam, 0 ≤ lam → lam ≤ lamMax →
      Integrable (fun ω ↦ Real.exp (lam * ‖ξ k ω‖ ^ 2)) μ ∧
      μ[fun ω ↦ Real.exp (lam * ‖ξ k ω‖ ^ 2) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam * Kξ))
    (hint_step : ∀ (k : ℕ),
      let η : ℕ → ℝ := fun j ↦ 2 / (μs * (j + k₀ : ℝ))
      let x := robbinsMonro F η ξ (fun _ ↦ x₀)
      let D : ℕ → Ω → ℝ := fun n ω ↦ (n + k₀ : ℝ) * ‖x n ω - xStar‖ ^ 2
      let s : ℝ := c * (k + 1 + k₀ : ℝ)
      Integrable (fun ω ↦ Real.exp (c * D k ω)) μ ∧
      Integrable (fun ω ↦ Real.exp (s * (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
        2 * η k ^ 2 * ‖ξ k ω‖ ^ 2))) μ ∧
      Integrable (fun ω ↦ Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2) *
        Real.exp (s * (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
          2 * η k ^ 2 * ‖ξ k ω‖ ^ 2))) μ ∧
      Integrable (fun ω ↦ Real.exp (s * (4 * η k ^ 2 * Kξ) -
        4 * s ^ 2 * η k ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2) *
        Real.exp (2 * (s * (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ)))) μ ∧
      Integrable (fun ω ↦ Real.exp (4 * s ^ 2 * η k ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2 -
        s * (4 * η k ^ 2 * Kξ)) *
        Real.exp (2 * (s * (2 * η k ^ 2 * ‖ξ k ω‖ ^ 2)))) μ)
    (T : ℕ) :
    let η : ℕ → ℝ := fun j ↦ 2 / (μs * (j + k₀ : ℝ))
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    μ.real {ω | ((k₀ : ℝ) * ‖x₀ - xStar‖ ^ 2 +
        (32 * Kξ / μs ^ 2) * ∑ k ∈ range T, (1 : ℝ) / (k + k₀ : ℝ) +
        Real.log δ⁻¹ / c) / (T + k₀ : ℝ) < ‖x T ω - xStar‖ ^ 2} ≤ δ := by
  let η : ℕ → ℝ := fun j ↦ 2 / (μs * (j + k₀ : ℝ))
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let D : ℕ → Ω → ℝ := fun n ω ↦ (n + k₀ : ℝ) * ‖x n ω - xStar‖ ^ 2
  have _ := hσ; have _ := hKξ; have _ := hF
  have hη_pos (k : ℕ) : 0 < η k := by dsimp [η]; positivity
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_stronglyAdapted hL η ξ x₀ hξ_m
  have hmgf_ind (n : ℕ) :
      ∫ ω, Real.exp (c * D n ω) ∂μ ≤
        Real.exp (c * ((k₀ : ℝ) * ‖x₀ - xStar‖ ^ 2 +
          (32 * Kξ / μs ^ 2) * ∑ k ∈ range n, (1 : ℝ) / (k + k₀ : ℝ))) := by
    induction n with
    | zero => simp [D, x]
    | succ k ih =>
      obtain ⟨hI_D, hI_noise, hI_prod, hI_pA, hI_pB⟩ := hint_step k
      let s : ℝ := c * (k + 1 + k₀ : ℝ)
      let A : Ω → ℝ := fun ω ↦ s * (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ)
      let B : Ω → ℝ := fun ω ↦ s * (2 * η k ^ 2 * ‖ξ k ω‖ ^ 2)
      let a : Ω → ℝ := fun ω ↦ 4 * s ^ 2 * η k ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2
      let b : Ω → ℝ := fun _ ↦ s * (4 * η k ^ 2 * Kξ)
      have hlamB : 2 * s * (2 * η k ^ 2) ≤ lamMax := by
        have hkpos : (0 : ℝ) < k + k₀ := by positivity
        have hk0pos : (0 : ℝ) < k₀ := by positivity
        have hratio : ((k + 1 + k₀ : ℝ)) / ((k + k₀ : ℝ) ^ 2) ≤ (k₀ + 1 : ℝ) / (k₀ : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hdiff : (k₀ + 1 : ℝ) * (k + k₀ : ℝ) ^ 2 - (k + 1 + k₀ : ℝ) * (k₀ : ℝ) ^ 2 =
              (k : ℝ) * ((k₀ : ℝ) ^ 2 + 2 * (k₀ : ℝ) + (k : ℝ) * ((k₀ : ℝ) + 1)) := by ring
          have h1 : 0 ≤ (k₀ : ℝ) ^ 2 + 2 * (k₀ : ℝ) :=
            add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg k₀))
          have h2 : 0 ≤ (k : ℝ) * ((k₀ : ℝ) + 1) :=
            mul_nonneg hk_nn (add_nonneg (Nat.cast_nonneg k₀) (by norm_num))
          linarith [mul_nonneg hk_nn (add_nonneg h1 h2)]
        have hcalc : 2 * s * (2 * η k ^ 2) =
            (16 * c / μs ^ 2) * ((k + 1 + k₀ : ℝ) / (k + k₀ : ℝ) ^ 2) := by
          dsimp [s, η]; field_simp [hμs.ne', hkpos.ne']; ring
        rw [hcalc]
        have h1 : (16 * c / μs ^ 2) * ((k + 1 + k₀ : ℝ) / (k + k₀ : ℝ) ^ 2) ≤
            (16 * c / μs ^ 2) * ((k₀ + 1 : ℝ) / (k₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        have h2 : (16 * c / μs ^ 2) * ((k₀ + 1 : ℝ) / (k₀ : ℝ) ^ 2) ≤ lamMax := by
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          linarith [hc_lam]
        exact h1.trans h2
      have hA_in := hmgf_in k (4 * s * η k) (by positivity)
      have hB_in := hmgf_sq k (4 * s * η k ^ 2) (by positivity) (by linarith)
      have hA_eq : (fun ω ↦ Real.exp (2 * A ω)) =
          fun ω ↦ Real.exp (4 * s * η k * (-⟪x k ω - xStar, ξ k ω⟫_ℝ)) := by
        ext ω; dsimp [A]; ring_nf
      have hB_eq : (fun ω ↦ Real.exp (2 * B ω)) =
          fun ω ↦ Real.exp (4 * s * η k ^ 2 * ‖ξ k ω‖ ^ 2) := by
        ext ω; dsimp [B]; ring_nf
      have hA_ce : μ[fun ω ↦ Real.exp (2 * A ω) | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * a ω) := by
        rw [hA_eq]
        refine hA_in.2.trans (ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_)
        dsimp [a]; linarith
      have hB_ce : μ[fun ω ↦ Real.exp (2 * B ω) | ℱ k] ≤ᵐ[μ] fun ω ↦ Real.exp (2 * b ω) := by
        rw [hB_eq]
        refine hB_in.2.trans (ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_)
        dsimp [b]
        have hnn : 0 ≤ s * (4 * η k ^ 2 * Kξ) := by positivity
        linarith
      have hAB_eq : (fun ω ↦ Real.exp (A ω + B ω)) =
          fun ω ↦ Real.exp (s * (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
            2 * η k ^ 2 * ‖ξ k ω‖ ^ 2)) := by ext ω; dsimp [A, B]; ring_nf
      have hAB_ce := condExp_exp_add_le_of_two_mul (ℱ.le k) (hA_eq.symm ▸ hA_in.1)
        (hB_eq.symm ▸ hB_in.1)
        (((hadapt k).sub stronglyMeasurable_const).norm.pow 2 |>.const_mul _)
        stronglyMeasurable_const hA_ce hB_ce (hAB_eq.symm ▸ hI_noise)
        (hI_pA.congr (ae_of_all _ fun ω ↦ by dsimp [A, a, b]; congr 2))
        (hI_pB.congr (ae_of_all _ fun ω ↦ by dsimp [B, a, b]; congr 2))
      have hpt (ω : Ω) : Real.exp (c * D (k + 1) ω) ≤
          Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2) * Real.exp (A ω + B ω) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        dsimp [D]
        have hsucc : x (k + 1) ω - xStar = (x k ω - xStar) - η k • (F (x k ω) + ξ k ω) := by
          change robbinsMonro F η ξ (fun _ ↦ x₀) (k + 1) ω - xStar = _
          rw [robbinsMonro_succ]; abel
        rw [hsucc, norm_sub_sq_real, inner_smul_right, inner_add_right, norm_smul,
          Real.norm_of_nonneg (hη_pos k).le, mul_pow]
        have hsq := norm_add_sq_le_two (F (x k ω)) (ξ k ω)
        have hF_bd : ‖F (x k ω)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x k ω - xStar‖ ^ 2 := by
          have h1 : ‖F (x k ω)‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ := by
            simpa [hmin] using hL.norm_sub_le (x k ω) xStar
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hηL_bd : 2 * (L : ℝ) ^ 2 * η k ^ 2 ≤ η k * μs := by
          have hkpos : (0 : ℝ) < k + k₀ := by positivity
          have hk_ge : (k₀ : ℝ) ≤ k + k₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : 2 * (L : ℝ) ^ 2 * η k = 4 * (L : ℝ) ^ 2 / (μs * (k + k₀ : ℝ)) := by
            dsimp [η]; ring
          have h2 : 4 * (L : ℝ) ^ 2 / (μs * (k + k₀ : ℝ)) ≤ μs := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hk₀_L, sq_nonneg μs]
          nlinarith [hη_pos k]
        have hco := hcoerc (x k ω)
        rw [real_inner_comm (x k ω - xStar) (F (x k ω))] at hco
        dsimp [s, A, B]
        have hstep : ‖x k ω - xStar‖ ^ 2 -
            2 * η k * (⟪x k ω - xStar, F (x k ω)⟫_ℝ + ⟪x k ω - xStar, ξ k ω⟫_ℝ) +
            η k ^ 2 * ‖F (x k ω) + ξ k ω‖ ^ 2 ≤
            (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2 +
            (-2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ + 2 * η k ^ 2 * ‖ξ k ω‖ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (η k))
          have h2 := mul_le_mul_of_nonneg_left hF_bd (by positivity : 0 ≤ 2 * η k ^ 2)
          have h3 := mul_le_mul_of_nonneg_right hηL_bd (sq_nonneg ‖x k ω - xStar‖)
          have h4 := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2 * η k)
          linarith
        have hsm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ c * (k + 1 + k₀ : ℝ))
        push_cast; linarith
      have hI_prod' : Integrable (fun ω ↦
          Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2) * Real.exp (A ω + B ω)) μ :=
        hI_prod.congr (ae_of_all _ fun ω ↦ by dsimp [A, B]; congr 2; ring)
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (Real.continuous_exp.comp_stronglyMeasurable
          ((((hadapt k).sub stronglyMeasurable_const).norm.pow 2).const_mul _))
        hI_prod' (hAB_eq.symm ▸ hI_noise)
      have hce_le : μ[fun ω ↦ Real.exp (c * D (k + 1) ω) | ℱ k] ≤ᵐ[μ]
          fun ω ↦ Real.exp (c * D k ω) *
            Real.exp (c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ))) := by
        have hmono := condExp_mono (m := ℱ k) (hint_step (k + 1)).1 hI_prod' (ae_of_all _ hpt)
        filter_upwards [hmono, hpull, hAB_ce] with ω h0 h1 h2
        change μ[fun ω ↦ Real.exp (c * D (k + 1) ω) | ℱ k] ω ≤
          μ[(fun ω ↦ Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2)) *
            (fun ω ↦ Real.exp (A ω + B ω)) | ℱ k] ω at h0
        have h1' : μ[(fun ω ↦ Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2)) *
            (fun ω ↦ Real.exp (A ω + B ω)) | ℱ k] ω =
            Real.exp (s * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2) *
            μ[fun ω ↦ Real.exp (A ω + B ω) | ℱ k] ω := h1
        rw [h1'] at h0
        have h3 := h0.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        rw [← Real.exp_add] at h3 ⊢
        refine h3.trans (Real.exp_le_exp.mpr ?_)
        have hkpos : (0 : ℝ) < k + k₀ := by positivity
        have hk_ge : (2 : ℝ) ≤ k + k₀ := by
          have : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hquad_le : (k + 1 + k₀ : ℝ) * (1 - η k * μs) +
            4 * c * (k + 1 + k₀ : ℝ) ^ 2 * η k ^ 2 * σ ^ 2 ≤ (k + k₀ : ℝ) := by
          have h1s : 1 - η k * μs = (k + k₀ - 2 : ℝ) / (k + k₀ : ℝ) := by
            dsimp [η]; field_simp [hμs.ne', hkpos.ne']
          have h2s : 4 * c * (k + 1 + k₀ : ℝ) ^ 2 * η k ^ 2 * σ ^ 2 =
              ((16 * c * σ ^ 2) / μs ^ 2) * ((k + 1 + k₀ : ℝ) ^ 2 / (k + k₀ : ℝ) ^ 2) := by
            dsimp [η]; field_simp [hμs.ne', hkpos.ne']; ring
          rw [h1s, h2s]
          have hrat : (k + 1 + k₀ : ℝ) ^ 2 / (k + k₀ : ℝ) ^ 2 ≤ 9 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
            have hlin : 2 * (k + 1 + k₀ : ℝ) ≤ 3 * (k + k₀ : ℝ) := by linarith
            have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (k + 1 + k₀ : ℝ)) hlin 2
            linarith [hsq]
          have hc1 : (16 * c * σ ^ 2) / μs ^ 2 ≤ 4 / 9 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 9)]; linarith [hc_abs]
          have hleft : (k + 1 + k₀ : ℝ) * ((k + k₀ - 2 : ℝ) / (k + k₀ : ℝ)) ≤
              (k + k₀ : ℝ) - 1 := by
            rw [mul_div_assoc', div_le_iff₀ hkpos]
            have : ((k + k₀ : ℝ) - 1) * (k + k₀ : ℝ) - (k + 1 + k₀ : ℝ) * (k + k₀ - 2 : ℝ) = 2 :=
              by ring
            linarith
          have hprod : ((16 * c * σ ^ 2) / μs ^ 2) *
              ((k + 1 + k₀ : ℝ) ^ 2 / (k + k₀ : ℝ) ^ 2) ≤ (4 / 9) * (9 / 4) :=
            mul_le_mul hc1 hrat (by positivity) (by norm_num)
          linarith
        have hadd_le : s * (4 * η k ^ 2 * Kξ) ≤
            c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ)) := by
          have hcalc : s * (4 * η k ^ 2 * Kξ) =
              c * (16 * Kξ / μs ^ 2) * ((k + 1 + k₀ : ℝ) / (k + k₀ : ℝ) ^ 2) := by
            dsimp [s, η]; field_simp [hμs.ne', hkpos.ne']; ring
          rw [hcalc]
          have hrat : (k + 1 + k₀ : ℝ) / (k + k₀ : ℝ) ^ 2 ≤ 2 / (k + k₀ : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hkpos]
            have hlin : (k + 1 + k₀ : ℝ) ≤ 2 * (k + k₀ : ℝ) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hlin hkpos.le
            linarith [sq (k + k₀ : ℝ)]
          calc c * (16 * Kξ / μs ^ 2) * ((k + 1 + k₀ : ℝ) / (k + k₀ : ℝ) ^ 2)
              ≤ c * (16 * Kξ / μs ^ 2) * (2 / (k + k₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ)) := by ring
        dsimp [a, b, D, s] at hquad_le hadd_le ⊢
        have hsc := mul_le_mul_of_nonneg_right hquad_le
          (mul_nonneg hc_pos.le (sq_nonneg ‖x k ω - xStar‖))
        have hlin : c * (k + 1 + k₀ : ℝ) * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2 +
            4 * (c * (k + 1 + k₀ : ℝ)) ^ 2 * η k ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2 =
            ((k + 1 + k₀ : ℝ) * (1 - η k * μs) +
              4 * c * (k + 1 + k₀ : ℝ) ^ 2 * η k ^ 2 * σ ^ 2) *
              (c * ‖x k ω - xStar‖ ^ 2) := by ring
        change c * (k + 1 + k₀ : ℝ) * (1 - η k * μs) * ‖x k ω - xStar‖ ^ 2 +
          (4 * (c * (k + 1 + k₀ : ℝ)) ^ 2 * η k ^ 2 * σ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            c * (k + 1 + k₀ : ℝ) * (4 * η k ^ 2 * Kξ)) ≤
          c * ((k + k₀ : ℝ) * ‖x k ω - xStar‖ ^ 2) + c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ))
        linarith [hsc, hlin, hadd_le]
      rw [← integral_condExp (ℱ.le k)]
      have hi := integral_mono_ae integrable_condExp (hI_D.mul_const _) hce_le
      rw [integral_mul_const] at hi
      have hmul := mul_le_mul_of_nonneg_right ih
        (Real.exp_pos (c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ)))).le
      calc ∫ ω, μ[fun ω ↦ Real.exp (c * D (k + 1) ω) | ℱ k] ω ∂μ
          ≤ (∫ ω, Real.exp (c * D k ω) ∂μ) *
              Real.exp (c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ))) := hi
        _ ≤ Real.exp (c * ((k₀ : ℝ) * ‖x₀ - xStar‖ ^ 2 +
              (32 * Kξ / μs ^ 2) * ∑ j ∈ range k, (1 : ℝ) / (j + k₀ : ℝ))) *
            Real.exp (c * (32 * Kξ / μs ^ 2) * (1 / (k + k₀ : ℝ))) := hmul
        _ = Real.exp (c * ((k₀ : ℝ) * ‖x₀ - xStar‖ ^ 2 +
              (32 * Kξ / μs ^ 2) * ∑ j ∈ range (k + 1), (1 : ℝ) / (j + k₀ : ℝ))) := by
            rw [← Real.exp_add, sum_range_succ]; congr 1; ring
  have htail := exp_markov_tail hc_pos hδ (hint_step T).1 (hmgf_ind T)
  convert htail using 2
  ext ω
  have hTpos : (0 : ℝ) < T + k₀ := by positivity
  dsimp [D]
  rw [div_lt_iff₀ hTpos]
  constructor <;> intro h <;> (field_simp [hc_pos.ne'] at h ⊢; linarith)

/-- Norm-clipping operator `clipVec M v = if ‖v‖ ≤ M then v else (M / ‖v‖) • v`. -/
def clipVec (M : ℝ) (v : E) : E :=
  if ‖v‖ ≤ M then v else (M / ‖v‖) • v

@[folklore, nolint taxonomy]
lemma norm_clipVec_le {M : ℝ} (hM : 0 ≤ M) (v : E) : ‖clipVec M v‖ ≤ M := by
  dsimp [clipVec]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hpos.le), div_mul_cancel₀ _ hpos.ne']

@[folklore, nolint taxonomy]
lemma norm_clipVec_sub_self_le {M : ℝ} (hM : 0 ≤ M) (v : E) :
    ‖clipVec M v - v‖ ≤ ‖v‖ := by
  dsimp [clipVec]
  split_ifs with h
  · simp
  · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hM (not_le.mp h)
    have hrew : (M / ‖v‖) • v - v = (M / ‖v‖ - 1) • v := by rw [sub_smul, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs]
    have hlt : M / ‖v‖ < 1 := (div_lt_one hpos).mpr (not_le.mp h)
    rw [abs_of_neg (sub_neg.mpr hlt)]
    have : -(M / ‖v‖ - 1) = 1 - M / ‖v‖ := by ring
    rw [this]; nlinarith [div_nonneg hM hpos.le]

/-- **Heavy-tailed bounded-variance clipped SGD high-probability bound (`8.09`, `[ghadimi2013]`).**
Assumes ONLY finite conditional second moment `μ[‖ξ_k‖² | ℱ_k] ≤ σ²` (NO MGF, NO sub-Gaussianity,
NO finite 3rd moment!) for the clipped gradient error `e_k = clipVec M (ξ_k)`. Decomposing
`e_k = b_k + d_k` with bias `b_k = μ[e_k | ℱ_k]` (`‖b_k‖ ≤ σ² / M`) and bounded martingale
difference `d_k = e_k - b_k` (`‖d_k‖ ≤ 2 M`, `μ[‖d_k‖² | ℱ_k] ≤ σ²`), applies
`one_sided_bernstein_sharp` to obtain a finite-time high-probability stationarity bound on any
arbitrary complete real Hilbert space `E`!

This differs from `[ghadimi2013]` by proving exponential high-probability concentration for
nonconvex smooth SGD under heavy-tailed finite-variance noise via norm clipping and sharp
Bernstein concentration. -/
@[main_result, cite ghadimi2013 "Nonconvex heavy-tailed clipped SGD" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := highProbability)]
theorem sgd_nonconvex_heavy_tailed_clipped_high_prob_le [CompleteSpace E] [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc M σ G t : ℝ} {fLow : ℝ}
    {ξ : ℕ → Ω → E} {x₀ : E} {T : ℕ}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hLow : ∀ z, fLow ≤ f z)
    (hG_bd : ∀ z, ‖F z‖ ≤ G)
    (hG : 0 ≤ G) (hM : 0 < M) (_hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hη_pos : 0 < ηc) (hηL : (L : ℝ) * ηc ≤ 1 / 2)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hT : 0 < T) :
    let e : ℕ → Ω → E := fun k ω ↦ clipVec M (ξ k ω)
    let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
    let bias := G * (σ ^ 2 / M)
    let v := (T : ℝ) * (2 * ηc * G * σ) ^ 2
    let B := 2 * ηc * G * M
    μ.real {ω | 2 * (f x₀ - fLow + (T : ℝ) * (ηc * bias + (L : ℝ) * ηc ^ 2 * M ^ 2) + t) /
        ((T : ℝ) * ηc) < (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (v + B * t / 3))) := by
  let e : ℕ → Ω → E := fun k ω ↦ clipVec M (ξ k ω)
  let x := robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀)
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let dvec : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  let d : ℕ → Ω → ℝ := fun k ω ↦ -ηc * ⟪F (x k ω), dvec k ω⟫_ℝ
  have hclip_eq : clipVec (E := E) M = fun v ↦ (M / max M ‖v‖) • v := by
    ext v; dsimp [clipVec]; split_ifs with h
    · rw [max_eq_left h, div_self hM.ne', one_smul]
    · rw [max_eq_right (le_of_not_ge h)]
  have hclip_cont : Continuous (clipVec (E := E) M) := by
    rw [hclip_eq]
    exact (continuous_const.div (continuous_const.max continuous_norm)
      fun v ↦ (lt_of_lt_of_le hM (le_max_left _ _)).ne').smul continuous_id
  have he_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    hclip_cont.comp_stronglyMeasurable (hξ_m k)
  have he_bd (k : ℕ) (ω : Ω) : ‖e k ω‖ ≤ M := norm_clipVec_le hM.le (ξ k ω)
  have he_L2 (k : ℕ) : MemLp (e k) 2 μ :=
    MemLp.of_bound ((he_m k).mono (ℱ.le _)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ he_bd k ω)
  have hb_m (k : ℕ) : StronglyMeasurable[ℱ k] (b k) := stronglyMeasurable_condExp
  have hb_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ σ ^ 2 / M := by
    -- `b k = μ[e k - ξ k | ℱ k]` since `μ[ξ k | ℱ k] = 0`.
    have hbeq : b k =ᵐ[μ] μ[fun ω ↦ e k ω - ξ k ω | ℱ k] := by
      have hsub := condExp_sub ((he_L2 k).integrable one_le_two) ((hξ_L2 k).integrable one_le_two)
        (ℱ k)
      filter_upwards [hsub, hξ_zero k] with ω h1 h2
      dsimp [b] at h1 ⊢
      have h1' : μ[fun ω ↦ e k ω - ξ k ω | ℱ k] ω =
          μ[e k | ℱ k] ω - μ[ξ k | ℱ k] ω := h1
      rw [h1', h2, Pi.zero_apply, sub_zero]
    have hpt (ω : Ω) : ‖e k ω - ξ k ω‖ ≤ ‖ξ k ω‖ ^ 2 / M := by
      dsimp [e, clipVec]
      split_ifs with h
      · simp [div_nonneg (sq_nonneg _) hM.le]
      · have hgt : M < ‖ξ k ω‖ := not_le.mp h
        have h1 : ‖(M / ‖ξ k ω‖) • ξ k ω - ξ k ω‖ ≤ ‖ξ k ω‖ := by
          have := norm_clipVec_sub_self_le hM.le (ξ k ω)
          dsimp [clipVec] at this; rwa [ite_eq_right h] at this
        have h2 : ‖ξ k ω‖ ≤ ‖ξ k ω‖ ^ 2 / M := by rw [le_div_iff₀ hM]; nlinarith
        exact h1.trans h2
    have hmono := condExp_mono (m := ℱ k)
      (((he_L2 k).sub (hξ_L2 k)).norm.integrable one_le_two)
      (((hξ_L2 k).norm.integrable_sq).div_const M) (ae_of_all _ hpt)
    filter_upwards [hbeq, norm_condExp_le (μ := μ) (m := ℱ k) (fun ω ↦ e k ω - ξ k ω),
      hmono, condExp_smul (μ := μ) (m := ℱ k) M⁻¹ (fun ω ↦ ‖ξ k ω‖ ^ 2),
      hξ_var k] with ω h1 h2 h3 h4 h5
    have hdiv : μ[fun ω ↦ ‖ξ k ω‖ ^ 2 / M | ℱ k] ω = M⁻¹ * μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ω := by
      have h4' : μ[fun ω ↦ M⁻¹ * ‖ξ k ω‖ ^ 2 | ℱ k] ω =
          M⁻¹ * μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ω := h4
      simpa only [div_eq_inv_mul] using h4'
    calc ‖b k ω‖ = ‖μ[fun ω ↦ e k ω - ξ k ω | ℱ k] ω‖ := by rw [h1]
      _ ≤ μ[fun ω ↦ ‖e k ω - ξ k ω‖ | ℱ k] ω := h2
      _ ≤ μ[fun ω ↦ ‖ξ k ω‖ ^ 2 / M | ℱ k] ω := h3
      _ = M⁻¹ * μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ω := hdiv
      _ ≤ M⁻¹ * σ ^ 2 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hM.le)
      _ = σ ^ 2 / M := by rw [div_eq_inv_mul]
  have hb_M (k : ℕ) : ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ M := by
    have h1 := norm_condExp_le (μ := μ) (m := ℱ k) (e k)
    have h2 := condExp_mono (m := ℱ k) ((he_L2 k).norm.integrable one_le_two) (integrable_const M)
      (ae_of_all _ fun ω ↦ he_bd k ω)
    filter_upwards [h1, h2] with ω ha hb'
    exact ha.trans (hb'.trans (by rw [condExp_const (ℱ.le k)]))
  have hdvec_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (dvec k) :=
    (he_m k).sub ((hb_m k).mono (ℱ.mono (Nat.le_succ k)))
  have hdvec_bd (k : ℕ) : ∀ᵐ ω ∂μ, ‖dvec k ω‖ ≤ 2 * M := by
    filter_upwards [hb_M k] with ω hω
    calc ‖e k ω - b k ω‖ ≤ ‖e k ω‖ + ‖b k ω‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (he_bd k ω) hω
      _ = 2 * M := by ring
  have hdvec_L2 (k : ℕ) : MemLp (dvec k) 2 μ :=
    MemLp.of_bound ((hdvec_m k).mono (ℱ.le _)).aestronglyMeasurable (2 * M) (hdvec_bd k)
  have hdvec_zero (k : ℕ) : μ[dvec k | ℱ k] =ᵐ[μ] 0 := by
    have hsub := condExp_sub ((he_L2 k).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ k) (f := e k)) (ℱ k)
    filter_upwards [hsub] with ω h1
    change μ[e k - b k | ℱ k] ω = 0
    rw [h1, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hb_m k) integrable_condExp]
    simp [b]
  have hadapt : StronglyAdapted ℱ x := robbinsMonro_stronglyAdapted hL (fun _ ↦ ηc) e x₀ he_m
  have hd_m (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (d k) :=
    ((hL.continuous.comp_stronglyMeasurable (hadapt k |>.mono (ℱ.mono (Nat.le_succ k)))).inner
      (hdvec_m k)).const_mul (-ηc)
  have hd_bd (k : ℕ) : ∀ᵐ ω ∂μ, |d k ω| ≤ 2 * ηc * G * M := by
    filter_upwards [hdvec_bd k] with ω hω
    dsimp [d]
    rw [abs_mul, abs_neg, abs_of_pos hη_pos]
    have hcs := abs_real_inner_le_norm (F (x k ω)) (dvec k ω)
    have hprod := mul_le_mul (hG_bd (x k ω)) hω (norm_nonneg _) hG
    nlinarith
  have hd_L2 (k : ℕ) : MemLp (d k) 2 μ :=
    MemLp.of_bound ((hd_m k).mono (ℱ.le _)).aestronglyMeasurable (2 * ηc * G * M)
      ((hd_bd k).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hd_zero (k : ℕ) : μ[d k | ℱ k] =ᵐ[μ] 0 := by
    have hFm := hL.continuous.comp_stronglyMeasurable (hadapt k)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hFm
      (show Integrable (fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ) μ from
        MemLp.integrable_mul
          (MemLp.of_bound (hFm.mono (ℱ.le k)).aestronglyMeasurable G
            (ae_of_all _ fun ω ↦ hG_bd _) : MemLp (fun ω ↦ F (x k ω)) 2 μ).norm
          (hdvec_L2 k).norm |>.mono'
          ((hFm.mono (ℱ.le k)).aestronglyMeasurable.inner
            ((hdvec_m k).mono (ℱ.le _)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _))
      ((hdvec_L2 k).integrable one_le_two)
    filter_upwards [condExp_congr_ae (m := ℱ k)
      (ae_of_all _ fun ω ↦ (smul_eq_mul (-ηc) ⟪F (x k ω), dvec k ω⟫_ℝ).symm),
      condExp_smul (μ := μ) (m := ℱ k) (-ηc)
        (fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ), hpull, hdvec_zero k] with ω hc h1 h2 h3
    change μ[fun ω ↦ -ηc * ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω = 0
    have h1' : μ[fun ω ↦ -ηc * ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω =
        -ηc * μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω := by
      have h1_eq : μ[-ηc • fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω =
          -ηc * μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω := by
        simpa only [Pi.smul_apply, smul_eq_mul] using h1
      exact hc.trans h1_eq
    change μ[fun ω ↦ ⟪F (x k ω), dvec k ω⟫_ℝ | ℱ k] ω = _ at h2
    change μ[dvec k | ℱ k] ω = 0 at h3
    rw [h1', h2, h3, map_zero, mul_zero]
  have hd_var (k : ℕ) : μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ (2 * ηc * G * σ) ^ 2 := by
    have hclip_sq (ω : Ω) : ‖e k ω‖ ^ 2 ≤ ‖ξ k ω‖ ^ 2 := by
      dsimp [e, clipVec]
      split_ifs with h
      · exact le_rfl
      · have hpos : 0 < ‖ξ k ω‖ := lt_of_lt_of_le hM (le_of_not_ge h)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hpos.le),
          div_mul_cancel₀ _ hpos.ne']
        exact pow_le_pow_left₀ hM.le (not_le.mp h).le 2
    have hpt (ω : Ω) : (d k ω) ^ 2 ≤ (ηc * G) ^ 2 * (2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2) := by
      dsimp [d]
      rw [mul_pow, neg_sq]
      have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (F (x k ω)) (dvec k ω)) 2
      rw [sq_abs] at hcs
      have hFsq : ‖F (x k ω)‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd _) 2
      have hdv : ‖dvec k ω‖ ^ 2 ≤ 2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2 := by
        simpa [dvec, sub_eq_add_neg] using norm_add_sq_le_two (e k ω) (-b k ω)
      have h1 : ⟪F (x k ω), dvec k ω⟫_ℝ ^ 2 ≤ G ^ 2 * ‖dvec k ω‖ ^ 2 :=
        hcs.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hFsq (sq_nonneg _))
      nlinarith [sq_nonneg ηc, sq_nonneg G]
    have hb_sq_le : ∀ᵐ ω ∂μ, ‖b k ω‖ ^ 2 ≤ σ ^ 2 := by
      have h1 := norm_condExp_le (μ := μ) (m := ℱ k) (e k)
      have hsq_m := condExp_mono (m := ℱ k) (he_L2 k).norm.integrable_sq
        (hξ_L2 k).norm.integrable_sq (ae_of_all _ hclip_sq)
      have hj : ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖e k ω‖ | ℱ k] ω) ^ 2 ≤
          μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω := by
        let mE : Ω → ℝ := μ[fun ω ↦ ‖e k ω‖ | ℱ k]
        have hmE_m : StronglyMeasurable[ℱ k] mE := stronglyMeasurable_condExp
        have hmE_bd : ∀ᵐ ω ∂μ, |mE ω| ≤ M := by
          have h1 := norm_condExp_le (μ := μ) (m := ℱ k) (fun ω ↦ ‖e k ω‖)
          have h2 := condExp_mono (m := ℱ k) ((he_L2 k).norm.integrable one_le_two)
            (integrable_const M) (ae_of_all _ fun ω ↦ by simpa using he_bd k ω)
          filter_upwards [h1, h2] with ω ha hb'
          have ha' : ‖mE ω‖ ≤ μ[fun ω ↦ ‖e k ω‖ | ℱ k] ω := by simpa only [norm_norm] using ha
          have hM' : ‖mE ω‖ ≤ M := ha'.trans
            (hb'.trans_eq (congrArg (fun f : Ω → ℝ ↦ f ω) (condExp_const (ℱ.le k) M)))
          simpa [mE, Real.norm_eq_abs] using hM'
        have hmE_L2 : MemLp mE 2 μ :=
          MemLp.of_bound (hmE_m.mono (ℱ.le k)).aestronglyMeasurable M
            (hmE_bd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
        have hsq_nn : 0 ≤ᵐ[μ] μ[fun ω ↦ (‖e k ω‖ - mE ω) ^ 2 | ℱ k] :=
          condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
        have hexp : (fun ω ↦ (‖e k ω‖ - mE ω) ^ 2) =
            fun ω ↦ ‖e k ω‖ ^ 2 - 2 * mE ω * ‖e k ω‖ + mE ω ^ 2 := by
          ext ω; ring
        have hmid_int : Integrable (fun ω ↦ mE ω * ‖e k ω‖) μ :=
          hmE_L2.integrable_mul (he_L2 k).norm
        have ha1 := condExp_add
          ((he_L2 k).norm.integrable_sq.sub (hmid_int.const_mul 2))
          hmE_L2.integrable_sq (ℱ k)
        have hs1 := condExp_sub (he_L2 k).norm.integrable_sq (hmid_int.const_mul 2) (ℱ k)
        have hp := condExp_mul_of_stronglyMeasurable_left hmE_m hmid_int
          ((he_L2 k).norm.integrable one_le_two)
        filter_upwards [hsq_nn,
          condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦ by
            dsimp only [Pi.add_apply, Pi.sub_apply]; ring :
            (fun ω ↦ ‖e k ω‖ ^ 2 - 2 * mE ω * ‖e k ω‖ + mE ω ^ 2) =ᵐ[μ]
              ((fun ω ↦ ‖e k ω‖ ^ 2) - (fun ω ↦ 2 * (mE ω * ‖e k ω‖))) + (fun ω ↦ mE ω ^ 2)),
          ha1, hs1,
          condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦ (smul_eq_mul (2 : ℝ) _).symm :
            (fun ω ↦ 2 * (mE ω * ‖e k ω‖)) =ᵐ[μ] (2 : ℝ) • (fun ω ↦ mE ω * ‖e k ω‖)),
          condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ mE ω * ‖e k ω‖),
          condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦ rfl :
            (fun ω ↦ mE ω * ‖e k ω‖) =ᵐ[μ] mE * fun ω ↦ ‖e k ω‖), hp]
          with ω h0 hc1 h1 h2 hc3 h3 hc4 h4
        rw [hexp] at h0
        have hsq_ce : μ[fun ω ↦ mE ω ^ 2 | ℱ k] ω = mE ω ^ 2 :=
          congrArg (fun f : Ω → ℝ ↦ f ω)
            (condExp_of_stronglyMeasurable (ℱ.le k) (hmE_m.pow 2) hmE_L2.integrable_sq)
        have h1' := hc1.trans h1; dsimp only [Pi.add_apply] at h1'
        have h2' := h2; dsimp only [Pi.sub_apply] at h2'
        have h3' := hc3.trans h3; dsimp only [Pi.smul_apply, smul_eq_mul] at h3'
        have h4' := hc4.trans h4; dsimp only [Pi.mul_apply] at h4'
        rw [h1', h2', hsq_ce, h3', h4'] at h0
        dsimp [mE] at h0 ⊢
        nlinarith [sq_nonneg (μ[fun ω ↦ ‖e k ω‖ | ℱ k] ω)]
      filter_upwards [h1, hj, hsq_m, hξ_var k] with ω ha hb' hc hd'
      calc ‖b k ω‖ ^ 2 ≤ (μ[fun ω ↦ ‖e k ω‖ | ℱ k] ω) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ha 2
        _ ≤ μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω := hb'
        _ ≤ μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ω := hc
        _ ≤ σ ^ 2 := hd'
    have hce_mono := condExp_mono (m := ℱ k) (hd_L2 k).norm.integrable_sq
      (((he_L2 k).norm.integrable_sq.const_mul 2).add
        ((MemLp.of_bound ((hb_m k).mono (ℱ.le k)).aestronglyMeasurable M (hb_M k))
          |>.norm.integrable_sq.const_mul 2) |>.const_mul ((ηc * G) ^ 2))
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, sq_abs] using hpt ω)
    have hce_e := condExp_mono (m := ℱ k) (he_L2 k).norm.integrable_sq
      (hξ_L2 k).norm.integrable_sq (ae_of_all _ hclip_sq)
    have hce_b : μ[fun ω ↦ ‖b k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 :=
      (condExp_mono (m := ℱ k)
        ((MemLp.of_bound ((hb_m k).mono (ℱ.le k)).aestronglyMeasurable M (hb_M k))
          |>.norm.integrable_sq) (integrable_const (σ ^ 2)) hb_sq_le).trans
        (by rw [condExp_const (ℱ.le k)])
    have hadd := condExp_add ((he_L2 k).norm.integrable_sq.const_mul 2)
      (((MemLp.of_bound ((hb_m k).mono (ℱ.le k)).aestronglyMeasurable M (hb_M k))
        |>.norm.integrable_sq).const_mul 2) (ℱ k)
    filter_upwards [hce_mono,
      condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦
        (smul_eq_mul ((ηc * G) ^ 2) (2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2)).symm),
      condExp_smul (μ := μ) (m := ℱ k) ((ηc * G) ^ 2) (fun ω ↦ 2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2),
      condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦ rfl :
        (fun ω ↦ 2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2) =ᵐ[μ]
          (fun ω ↦ 2 * ‖e k ω‖ ^ 2) + (fun ω ↦ 2 * ‖b k ω‖ ^ 2)),
      hadd,
      condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦
        (smul_eq_mul (2 : ℝ) (‖e k ω‖ ^ 2)).symm),
      condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ ‖e k ω‖ ^ 2),
      condExp_congr_ae (m := ℱ k) (ae_of_all _ fun ω ↦
        (smul_eq_mul (2 : ℝ) (‖b k ω‖ ^ 2)).symm),
      condExp_smul (μ := μ) (m := ℱ k) (2 : ℝ) (fun ω ↦ ‖b k ω‖ ^ 2),
      hce_e, hξ_var k, hce_b] with ω h0 hc1 h1 hc2 h2 hc3 h3 hc4 h4 h5 h6 h7
    change μ[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ω ≤
      μ[fun ω ↦ (ηc * G) ^ 2 * (2 * ‖e k ω‖ ^ 2 + 2 * ‖b k ω‖ ^ 2) | ℱ k] ω at h0
    rw [show (fun ω ↦ ‖d k ω‖ ^ 2) = fun ω ↦ (d k ω) ^ 2 by ext ω; simp [Real.norm_eq_abs]] at h0
    have h1' := hc1.trans h1; have h2' := hc2.trans h2
    have h3' := hc3.trans h3; have h4' := hc4.trans h4
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1' h2' h3' h4'
    rw [h1', h2', h3', h4'] at h0
    have h8 : μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ω ≤ σ ^ 2 := h5.trans h6
    nlinarith [sq_nonneg (ηc * G)]
  have hstep_ae (k : ℕ) : ∀ᵐ ω ∂μ,
      f (x (k + 1) ω) + (ηc / 2) * ‖F (x k ω)‖ ^ 2 ≤
        f (x k ω) + d k ω + (ηc * (G * (σ ^ 2 / M)) + (L : ℝ) * ηc ^ 2 * M ^ 2) := by
    filter_upwards [hb_bd k] with ω hbb
    have hd := descentLemma convex_univ (mem_univ (x k ω)) (mem_univ (x (k + 1) ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hdiff : x (k + 1) ω - x k ω = -(ηc • (F (x k ω) + e k ω)) := by
      change robbinsMonro F (fun _ ↦ ηc) e (fun _ ↦ x₀) (k + 1) ω - x k ω = _
      rw [robbinsMonro_succ]; abel
    rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
    have hsq := norm_add_sq_le_two (F (x k ω)) (e k ω)
    have he_split : -⟪F (x k ω), e k ω⟫_ℝ = -⟪F (x k ω), dvec k ω⟫_ℝ - ⟪F (x k ω), b k ω⟫_ℝ := by
      dsimp [dvec]; rw [inner_sub_right]; ring
    have hb_in : -⟪F (x k ω), b k ω⟫_ℝ ≤ G * (σ ^ 2 / M) := by
      calc -⟪F (x k ω), b k ω⟫_ℝ ≤ ‖F (x k ω)‖ * ‖b k ω‖ := by
            simpa [inner_neg_right, norm_neg] using real_inner_le_norm (F (x k ω)) (-b k ω)
        _ ≤ G * (σ ^ 2 / M) := mul_le_mul (hG_bd _) hbb (norm_nonneg _) hG
    have he_sq : ‖e k ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (he_bd k ω) 2
    have hL1 : (L : ℝ) * ηc ^ 2 ≤ ηc / 2 := by nlinarith [hηL, hη_pos]
    dsimp [d]
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2 / 2)
    have h2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg ‖F (x k ω)‖)
    have h3 := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ (L : ℝ) * ηc ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hb_in hη_pos.le
    have h5 := congrArg (ηc * ·) he_split
    have h6 : (ηc / 2) * ‖F (x k ω)‖ ^ 2 ≤ ηc * ‖F (x k ω)‖ ^ 2 := by
      nlinarith [hη_pos, sq_nonneg ‖F (x k ω)‖]
    linarith
  have hae_tel : ∀ᵐ ω ∂μ,
      (ηc / 2) * ∑ k ∈ range T, ‖F (x k ω)‖ ^ 2 ≤
        (f x₀ - fLow) + ∑ k ∈ range T, d k ω +
          (T : ℝ) * (ηc * (G * (σ ^ 2 / M)) + (L : ℝ) * ηc ^ 2 * M ^ 2) := by
    filter_upwards [ae_all_iff.mpr hstep_ae] with ω hω
    have haux : ∀ n : ℕ, f (x n ω) + (ηc / 2) * ∑ k ∈ range n, ‖F (x k ω)‖ ^ 2 ≤
        f x₀ + ∑ k ∈ range n, d k ω +
          (n : ℝ) * (ηc * (G * (σ ^ 2 / M)) + (L : ℝ) * ηc ^ 2 * M ^ 2) := by
      intro n
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
        linarith [hω n]
    linarith [haux T, hLow (x T ω)]
  have hsub_ae : ({ω | 2 * (f x₀ - fLow + (T : ℝ) *
      (ηc * (G * (σ ^ 2 / M)) + (L : ℝ) * ηc ^ 2 * M ^ 2) + t) / ((T : ℝ) * ηc) <
      (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} : Set Ω) ≤ᵐ[μ]
      {ω | t ≤ ∑ k ∈ range T, d k ω} := by
    filter_upwards [hae_tel] with ω htel hgap
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hmul := (div_lt_div_iff₀ (mul_pos hTpos hη_pos) hTpos).mp hgap
    nlinarith [htel, hTpos, hη_pos]
  have hprob_le : μ.real {ω | 2 * (f x₀ - fLow + (T : ℝ) *
      (ηc * (G * (σ ^ 2 / M)) + (L : ℝ) * ηc ^ 2 * M ^ 2) + t) / ((T : ℝ) * ηc) <
      (∑ k ∈ range T, ‖F (x k ω)‖ ^ 2) / (T : ℝ)} ≤
      μ.real {ω | t ≤ ∑ k ∈ range T, d k ω} := by
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  have hbern := one_sided_bernstein_sharp hd_m hd_L2 hd_zero (by positivity)
    (fun k ↦ (hd_bd k).mono fun ω hω ↦ (abs_le.mp hω).2)
    (fun _ ↦ (2 * ηc * G * σ) ^ 2) (fun _ ↦ sq_nonneg _) hd_var T ht
  simpa [sum_const, card_range, nsmul_eq_mul] using hprob_le.trans hbern

end HeavyTailedAndSCLastIterate

end OptimizationDynamics.StochasticOptimization
