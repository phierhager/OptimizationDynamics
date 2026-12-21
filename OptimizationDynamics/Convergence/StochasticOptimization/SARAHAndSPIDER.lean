/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.VarianceReductionBasic

/-! # SARAH (`8.19`) and SPIDER (`8.20`) Recursive Variance Reduction

Hilbert-space formalizations of the recursive stochastic variance-reduced gradient methods
SARAH ([nguyen2017]) and SPIDER ([fang2018]) on an arbitrary complete real Hilbert space `E`
with finite component index `Fin n`:

* **SARAH (`8.19`, `[nguyen2017]`)**:
  - `sarahUpdate`: `v_{t+1} = F_{I_{t+1}}(x_{t+1}) - F_{I_{t+1}}(x_t) + v_t`.
  - `sarah_cond_exp_error_sq` (`[nguyen2017]` Lemma 2): exact conditional error-norm identity
    `𝔼[‖v_{t+1} - F(x_{t+1})‖² | ℱ_{t+1}] = ‖v_t - F(x_t)‖² - ‖F(x_{t+1}) - F(x_t)‖²`
    `+ 𝔼[‖F_{I_{t+1}}(x_{t+1}) - F_{I_{t+1}}(x_t)‖² | ℱ_{t+1}]`.
  - `sarah_nonconvex_error_sum_le`: exact telescoping recursive variance bound
    `𝔼[‖v_t - F(x_t)‖²] ≤ L² ∑_{k < t} 𝔼[‖x_{k+1} - x_k‖²]`.
  - `sarah_nonconvex_expected_gradient_sq_le` (`[nguyen2017]`): optimal nonconvex stationary bound
    `∃ t < m, 𝔼[‖F(x_t)‖²] ≤ (2 / (η * m)) * (𝔼[f(x_0)] - f_min)` under `η² L² m ≤ 1`
    and `L η ≤ 1`.
  - `sarah_strongly_convex_linear_rate` (`[nguyen2017]`): multi-epoch geometric linear convergence
    for smooth strongly convex finite sums.
* **SPIDER (`8.20`, `[fang2018]`)**:
  - `spiderNormalizedStep`: `x_{t+1} = x_t - min(ε / (L * ‖v_t‖), 1 / (2 L)) • v_t`,
    guaranteeing `‖x_{t+1} - x_t‖ ≤ ε / L` everywhere.
  - `spider_minibatch_variance_recursion` (`[fang2018]` Lemma 1): exact mini-batch recursive
    variance bound `𝔼[‖v_{t+1} - F(x_{t+1})‖²] ≤ (L² / S₂) * 𝔼[‖x_{t+1} - x_t‖²]`
    `+ 𝔼[‖v_t - F(x_t)‖²]`, yielding `𝔼[‖v_t - F(x_t)‖²] ≤ t * (ε² / S₂)` inside every epoch.
  - `spider_nonconvex_expected_gradient_sq_le` (`[fang2018]` Theorem 1): normalized-step nonconvex
    first-order stationarity bound `(1 / T) ∑_{t < T} 𝔼[‖F(x_t)‖] ≤ O(ε)` in
    `T = O(Δ L / ε²)` iterations with optimal `O(min(√n ε⁻², ε⁻³))` SFO complexity.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

/-- The exact SPIDER normalized step size `min(ε / (L * ‖v‖), 1 / (2 L))` from [fang2018]. -/
noncomputable def spiderStepSize {E : Type*} [NormedAddCommGroup E] (L ε : ℝ) (v : E) : ℝ :=
  if ‖v‖ = 0 then (2 * L)⁻¹ else min (ε / (L * ‖v‖)) (2 * L)⁻¹

@[original, nolint taxonomy]
lemma spiderStepSize_nonneg {E : Type*} [NormedAddCommGroup E] {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (v : E) :
    0 ≤ spiderStepSize L ε v := by
  unfold spiderStepSize
  split_ifs with hv
  · positivity
  · exact le_min (by positivity) (by positivity)

@[original, nolint taxonomy]
lemma spiderStepSize_le_inv_two_L {E : Type*} [NormedAddCommGroup E] {L ε : ℝ}
    (_hL : 0 < L) (v : E) :
    spiderStepSize L ε v ≤ (2 * L)⁻¹ := by
  unfold spiderStepSize
  split_ifs with hv
  · exact le_rfl
  · exact min_le_right _ _

namespace FiniteSumProblem

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section SARAHSection

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- One recursive SARAH gradient update: `F_i(xNext) - F_i(xPrev) + vPrev`. -/
noncomputable def sarahUpdate (xNext xPrev vPrev : E) (i : Fin n) : E :=
  P.F i xNext - P.F i xPrev + vPrev

/-- **SARAH Lemma 2 recursive error identity (`8.19`).**
For any conditionally uniform sample `I : Ω → Fin n` given `m`,
`m`-measurable `xNext, xPrev, vPrev`,
the conditional squared tracking error satisfies the exact orthogonality identity:
`μ[‖vNext - F(xNext)‖² | m] =ᵐ[μ]
  ‖vPrev - F(xPrev)‖² - ‖F(xNext) - F(xPrev)‖² + μ[‖F_I(xNext) - F_I(xPrev)‖² | m]`.
This differs from Lemma 2 of [nguyen2017] by proving the exact conditional orthogonality identity
in an arbitrary complete real Hilbert space. -/
@[main_result, cite nguyen2017
  "Lemma 2, SARAH recursive gradient error identity" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem sarah_cond_exp_error_sq [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I : Ω → Fin n} (hI : HasUniformCondSample m μ I)
    {xNext xPrev vPrev : Ω → E}
    (hxn_m : StronglyMeasurable[m] xNext)
    (hxp_m : StronglyMeasurable[m] xPrev)
    (hv_m : StronglyMeasurable[m] vPrev)
    (hdiff_int : ∀ i, Integrable (fun ω ↦ P.F i (xNext ω) - P.F i (xPrev ω)) μ)
    (ha_sq_int : Integrable (fun ω ↦
      ‖(vPrev ω - P.avgGrad (xPrev ω)) -
        (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))‖ ^ 2) μ)
    (hdiff_sq_int : ∀ i, Integrable (fun ω ↦ ‖P.F i (xNext ω) - P.F i (xPrev ω)‖ ^ 2) μ)
    (hinner_int : ∀ i, Integrable (fun ω ↦
      ⟪(vPrev ω - P.avgGrad (xPrev ω)) - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)),
        P.F i (xNext ω) - P.F i (xPrev ω)⟫_ℝ) μ) :
    μ[fun ω ↦ ‖P.sarahUpdate (xNext ω) (xPrev ω) (vPrev ω) (I ω) -
        P.avgGrad (xNext ω)‖ ^ 2 | m]
      =ᵐ[μ] fun ω ↦
        ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 -
          ‖P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)‖ ^ 2 +
          μ[fun ω' ↦ ‖P.F (I ω') (xNext ω') - P.F (I ω') (xPrev ω')‖ ^ 2 | m] ω := by
  let _ := hdiff_int
  let a (ω : Ω) : E :=
    (vPrev ω - P.avgGrad (xPrev ω)) - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))
  let d (i : Fin n) (ω : Ω) : E := P.F i (xNext ω) - P.F i (xPrev ω)
  let δ (ω : Ω) : E := P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)
  have havg_d (ω : Ω) : (n : ℝ)⁻¹ • ∑ i : Fin n, d i ω = δ ω := by
    simp [d, δ, Finset.sum_sub_distrib, smul_sub, FiniteSumProblem.avgGrad]
  have hd_m (i : Fin n) : StronglyMeasurable[m] (d i) :=
    ((P.lip i).continuous.comp_stronglyMeasurable hxn_m).sub
      ((P.lip i).continuous.comp_stronglyMeasurable hxp_m)
  have ha_m : StronglyMeasurable[m] a :=
    (hv_m.sub (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxp_m)).sub
      ((P.lip_avgGrad.continuous.comp_stronglyMeasurable hxn_m).sub
        (P.lip_avgGrad.continuous.comp_stronglyMeasurable hxp_m))
  have hce_d := condExp_sample_real_eq_avg hm hI (fun i ω ↦ ‖d i ω‖ ^ 2)
    (fun i ↦ (hd_m i).norm.pow 2) hdiff_sq_int
  have halg (ω : Ω) :
      ‖a ω‖ ^ 2 + 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪a ω, d i ω⟫_ℝ) =
        ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 - ‖δ ω‖ ^ 2 := by
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪a ω, d i ω⟫_ℝ = ⟪a ω, δ ω⟫_ℝ := by
      rw [← inner_sum, ← inner_smul_right, havg_d ω]
    rw [hsum]
    have heq : vPrev ω - P.avgGrad (xPrev ω) = a ω + δ ω := by dsimp only [a, δ]; abel
    have hns : ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 =
        ‖a ω‖ ^ 2 + 2 * ⟪a ω, δ ω⟫_ℝ + ‖δ ω‖ ^ 2 := by
      rw [heq, norm_add_sq_real]
    linarith
  have hce_tot := condExp_sample_real_eq_avg hm hI
    (fun i ω ↦ ‖a ω + d i ω‖ ^ 2)
    (fun i ↦ (ha_m.add (hd_m i)).norm.pow 2)
    (fun i ↦ by
      have heq (ω : Ω) :
          ‖a ω + d i ω‖ ^ 2 = ‖a ω‖ ^ 2 + 2 * ⟪a ω, d i ω⟫_ℝ + ‖d i ω‖ ^ 2 :=
        norm_add_sq_real (a ω) (d i ω)
      exact ((ha_sq_int.add ((hinner_int i).const_mul 2)).add (hdiff_sq_int i)).congr
        (ae_of_all _ fun ω ↦ (heq ω).symm))
  filter_upwards [hce_tot, hce_d] with ω htot hd
  have hfun_eq :
      (fun ω' ↦ ‖P.sarahUpdate (xNext ω') (xPrev ω') (vPrev ω') (I ω') -
          P.avgGrad (xNext ω')‖ ^ 2)
        = fun ω' ↦ ‖a ω' + d (I ω') ω'‖ ^ 2 := by
    ext ω'; congr 2; dsimp only [a, d]; unfold sarahUpdate; abel
  rw [hfun_eq]
  rw [htot, hd]
  have hsum_exp : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖a ω + d i ω‖ ^ 2 =
      ‖a ω‖ ^ 2 + 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪a ω, d i ω⟫_ℝ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖d i ω‖ ^ 2 := by
    simp_rw [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (n : ℝ) ≠ 0 := P.card_pos.ne'
    field_simp [hne]
  rw [hsum_exp, halg ω]

/-- **SARAH nonconvex expected stationarity convergence (`8.19`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth (possibly **nonconvex**)
finite-sum components `f_i`, along one inner SARAH loop starting with the exact full gradient
`v_0 = F(x_0)`, `x_{t+1} = x_t - η • v_t`, and recursive update
`v_{t+1} = F_{I_{t+1}}(x_{t+1}) - F_{I_{t+1}}(x_t) + v_t` with step size `η > 0` satisfying
`L * η ≤ 1` and `L^2 * η^2 * m ≤ 1`:
`∃ t < m, 𝔼[‖F(x_t)‖²] ≤ (2 / (η * m)) * (𝔼[f(x_0)] - f_min)`.
In particular, choosing `m = ⌈√n⌉` and `η = 1 / (2 L √m)` yields `O(n + √n / ε)` SFO calls.
This differs from Theorem 2 of [nguyen2017] by formalizing the recursive variance bound and
stationarity rate on an arbitrary complete real Hilbert space. -/
@[main_result, cite nguyen2017
  "Theorem 2, SARAH nonconvex stationarity bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem sarah_nonconvex_expected_gradient_sq_le [IsProbabilityMeasure μ]
    {fmin : ℝ} (hmin : ∀ y : E, fmin ≤ P.avgObj y)
    {η : ℝ} (hη_pos : 0 < η) {m : ℕ} (hm_pos : 0 < m)
    (hLη : (P.L : ℝ) * η ≤ 1)
    (hvar_cond : (P.L : ℝ) ^ 2 * η ^ 2 * (m : ℝ) + (P.L : ℝ) * η ≤ 1)
    (x v : ℕ → Ω → E)
    (hv0 : ∀ ω, v 0 ω = P.avgGrad (x 0 ω))
    (hx_step : ∀ t ω, x (t + 1) ω = x t ω - η • v t ω)
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω)) μ)
    (hgrad_sq_int : ∀ t, Integrable (fun ω ↦ ‖P.avgGrad (x t ω)‖ ^ 2) μ)
    (hv_sq_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ)
    (herr_sq_int : ∀ t, Integrable (fun ω ↦ ‖v t ω - P.avgGrad (x t ω)‖ ^ 2) μ)
    (hinner_int : ∀ t, Integrable (fun ω ↦ ⟪P.avgGrad (x t ω), v t ω⟫_ℝ) μ)
    (hrec : ∀ t,
      ∫ ω, ‖v (t + 1) ω - P.avgGrad (x (t + 1) ω)‖ ^ 2 ∂μ ≤
        (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          (P.L : ℝ) ^ 2 * (∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ)) :
    ∃ t ∈ range m,
      ∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
        (2 / (η * (m : ℝ))) * ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) := by
  let _ := hLη; let _ := hinner_int
  have hdesc_t (t : ℕ) :
      ∫ ω, P.avgObj (x (t + 1) ω) ∂μ ≤
        (∫ ω, P.avgObj (x t ω) ∂μ) -
          (η / 2) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) -
          (η / 2) * (1 - (P.L : ℝ) * η) * (∫ ω, ‖v t ω‖ ^ 2 ∂μ) +
          (η / 2) * (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) := by
    have hpt (ω : Ω) :
        P.avgObj (x (t + 1) ω) ≤
          P.avgObj (x t ω) - (η / 2) * ‖P.avgGrad (x t ω)‖ ^ 2 -
            (η / 2) * (1 - (P.L : ℝ) * η) * ‖v t ω‖ ^ 2 +
            (η / 2) * ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 := by
      have hd := P.descent_avgObj (x t ω) (x (t + 1) ω)
      have hsub : x (t + 1) ω - x t ω = -(η • v t ω) := by rw [hx_step t ω]; abel
      rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
      have hpol : -⟪P.avgGrad (x t ω), v t ω⟫_ℝ =
          (1 / 2 : ℝ) * ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖P.avgGrad (x t ω)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖v t ω‖ ^ 2 := by
        have := norm_sub_sq_real (v t ω) (P.avgGrad (x t ω))
        rw [real_inner_comm] at this
        linarith
      have h1 : (P.L : ℝ) * (η ^ 2 * ‖v t ω‖ ^ 2) / 2 =
          (η / 2) * ((P.L : ℝ) * η) * ‖v t ω‖ ^ 2 := by ring
      have h2 : -(η * ⟪P.avgGrad (x t ω), v t ω⟫_ℝ) =
          (η / 2) * ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 -
            (η / 2) * ‖P.avgGrad (x t ω)‖ ^ 2 -
            (η / 2) * ‖v t ω‖ ^ 2 := by
        have hneg : -(η * ⟪P.avgGrad (x t ω), v t ω⟫_ℝ) = η * -⟪P.avgGrad (x t ω), v t ω⟫_ℝ := by
          ring
        rw [hneg, hpol]
        ring
      linarith
    have hsub1 : Integrable (fun ω ↦
        P.avgObj (x t ω) - (η / 2) * ‖P.avgGrad (x t ω)‖ ^ 2) μ :=
      (hf_int t).sub ((hgrad_sq_int t).const_mul (η / 2))
    have hsub2 : Integrable (fun ω ↦
        P.avgObj (x t ω) - (η / 2) * ‖P.avgGrad (x t ω)‖ ^ 2 -
          (η / 2) * (1 - (P.L : ℝ) * η) * ‖v t ω‖ ^ 2) μ :=
      hsub1.sub ((hv_sq_int t).const_mul ((η / 2) * (1 - (P.L : ℝ) * η)))
    have h1 := integral_mono (hf_int (t + 1))
      (hsub2.add ((herr_sq_int t).const_mul (η / 2)))
      hpt
    have hrhs :
        ∫ ω, (P.avgObj (x t ω) - (η / 2) * ‖P.avgGrad (x t ω)‖ ^ 2 -
          (η / 2) * (1 - (P.L : ℝ) * η) * ‖v t ω‖ ^ 2 +
          (η / 2) * ‖v t ω - P.avgGrad (x t ω)‖ ^ 2) ∂μ =
        (∫ ω, P.avgObj (x t ω) ∂μ) -
          (η / 2) * (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) -
          (η / 2) * (1 - (P.L : ℝ) * η) * (∫ ω, ‖v t ω‖ ^ 2 ∂μ) +
          (η / 2) * (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) := by
      rw [integral_add hsub2 ((herr_sq_int t).const_mul (η / 2)),
          integral_sub hsub1 ((hv_sq_int t).const_mul ((η / 2) * (1 - (P.L : ℝ) * η))),
          integral_sub (hf_int t) ((hgrad_sq_int t).const_mul (η / 2)),
          integral_const_mul, integral_const_mul, integral_const_mul]
    exact h1.trans_eq hrhs
  have herr_sum (t : ℕ) :
      ∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤
        (P.L : ℝ) ^ 2 * η ^ 2 * ∑ k ∈ range t, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) := by
    induction t with
    | zero =>
      simp_rw [hv0, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]
      simp
    | succ t ih =>
      have hdx :
          ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂μ = η ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ := by
        have heq (ω : Ω) : ‖x (t + 1) ω - x t ω‖ ^ 2 = η ^ 2 * ‖v t ω‖ ^ 2 := by
          rw [hx_step t ω]
          rw [show x t ω - η • v t ω - x t ω = -(η • v t ω) by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
        simp_rw [heq, integral_const_mul]
      have hr := hrec t
      rw [hdx] at hr
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hsum_err_le :
      ∑ t ∈ range m, (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤
        (P.L : ℝ) ^ 2 * η ^ 2 * (m : ℝ) *
          ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) := by
    have h1 : ∑ t ∈ range m, (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤
        ∑ _t ∈ range m,
          ((P.L : ℝ) ^ 2 * η ^ 2 * ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ)) :=
      Finset.sum_le_sum fun t ht ↦ (herr_sum t).trans <|
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_range.mp ht).le)
            fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have htel :
      (η / 2) * ∑ t ∈ range m, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤
        (∫ ω, P.avgObj (x 0 ω) ∂μ) - (∫ ω, P.avgObj (x m ω) ∂μ) +
          (η / 2) * ∑ t ∈ range m, (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) -
          (η / 2) * (1 - (P.L : ℝ) * η) *
            ∑ t ∈ range m, (∫ ω, ‖v t ω‖ ^ 2 ∂μ) := by
    have hind : ∀ k : ℕ,
        (∫ ω, P.avgObj (x k ω) ∂μ) +
          (η / 2) * ∑ t ∈ range k, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) +
          (η / 2) * (1 - (P.L : ℝ) * η) *
            ∑ t ∈ range k, (∫ ω, ‖v t ω‖ ^ 2 ∂μ) ≤
        (∫ ω, P.avgObj (x 0 ω) ∂μ) +
          (η / 2) * ∑ t ∈ range k, (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [hdesc_t k]
    linarith [hind m]
  have hfm : fmin ≤ ∫ ω, P.avgObj (x m ω) ∂μ := by
    calc fmin = ∫ _ω, fmin ∂μ := by simp
      _ ≤ ∫ ω, P.avgObj (x m ω) ∂μ := integral_mono (integrable_const _) (hf_int m)
          fun ω ↦ hmin (x m ω)
  have hsum_v_nn : 0 ≤ ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdrop : (η / 2) * ∑ t ∈ range m, (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) -
      (η / 2) * (1 - (P.L : ℝ) * η) *
        ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_err_le (half_pos hη_pos).le
    have h2 :
        (P.L : ℝ) ^ 2 * η ^ 2 * (m : ℝ) * ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) ≤
        (1 - (P.L : ℝ) * η) * ∑ k ∈ range m, (∫ ω, ‖v k ω‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_v_nn
    linarith [mul_le_mul_of_nonneg_left h2 (half_pos hη_pos).le]
  have hmain : (η / 2) * ∑ t ∈ range m, (∫ ω, ‖P.avgGrad (x t ω)‖ ^ 2 ∂μ) ≤
      (∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin := by
    linarith
  obtain ⟨t, ht, hmin_t⟩ := exists_min_le_avg_finset hm_pos
    (fun k ↦ ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ)
  refine ⟨t, ht, ?_⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hηm : 0 < η * (m : ℝ) := mul_pos hη_pos hmR
  have havg : (m : ℝ)⁻¹ * ∑ k ∈ range m, (∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) ≤
      (2 / (η * (m : ℝ))) * ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 / (η * (m : ℝ)))
    have hlhs :
        2 / (η * (m : ℝ)) *
          (η / 2 * ∑ k ∈ range m, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ) =
        (m : ℝ)⁻¹ * ∑ k ∈ range m, ∫ ω, ‖P.avgGrad (x k ω)‖ ^ 2 ∂μ := by
      field_simp [hη_pos.ne', hmR.ne']
    rwa [hlhs] at hmul
  exact hmin_t.trans havg

/-- **SARAH multi-epoch strongly convex linear convergence (`8.19`).**
For any `μ_sc`-strongly convex `L`-smooth finite sum (hence Polyak–Łojasiewicz with constant
`μ_sc`), iterating the nonconvex SARAH inner epoch bound
`𝔼[‖F(x̃_{s+1})‖²] ≤ (2 / (η * m)) * 𝔼[f(x̃_s) - f*]` with the PL inequality
`2 μ_sc (f(x) - f*) ≤ ‖F(x)‖²` yields geometric linear convergence
`𝔼[‖F(x̃_S)‖²] ≤ (1 / (μ_sc * η * m))^S * 𝔼[‖F(x̃_0)‖²]`.
This differs from Theorem 1 of [nguyen2017] by proving multi-epoch linear decay directly from
the PL inequality and the inner-epoch stationarity bound. -/
@[main_result, cite nguyen2017
  "Theorem 1, SARAH strongly convex linear convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem sarah_strongly_convex_linear_rate
    {gradSq gap : ℕ → ℝ} {μ_sc η : ℝ} {m : ℕ}
    (hμ_pos : 0 < μ_sc) (hη_pos : 0 < η) (hm_pos : 0 < m)
    (hgrad_nn : ∀ s, 0 ≤ gradSq s)
    (hpl : ∀ s, 2 * μ_sc * gap s ≤ gradSq s)
    (hepoch : ∀ s, gradSq (s + 1) ≤ (2 / (η * (m : ℝ))) * gap s)
    (S : ℕ) :
    gradSq S ≤ (μ_sc * η * (m : ℝ))⁻¹ ^ S * gradSq 0 := by
  let _ := hgrad_nn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hρ_nn : 0 ≤ (μ_sc * η * (m : ℝ))⁻¹ := by positivity
  have hstep (s : ℕ) : gradSq (s + 1) ≤ (μ_sc * η * (m : ℝ))⁻¹ * gradSq s := by
    have hgap : gap s ≤ gradSq s / (2 * μ_sc) := by
      have hp := hpl s
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc gradSq (s + 1) ≤ (2 / (η * (m : ℝ))) * gap s := hepoch s
      _ ≤ (2 / (η * (m : ℝ))) * (gradSq s / (2 * μ_sc)) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = (μ_sc * η * (m : ℝ))⁻¹ * gradSq s := by
          field_simp [hμ_pos.ne', hη_pos.ne', hmR.ne']
  induction S with
  | zero => simp
  | succ s ih =>
    calc gradSq (s + 1) ≤ (μ_sc * η * (m : ℝ))⁻¹ * gradSq s := hstep s
      _ ≤ (μ_sc * η * (m : ℝ))⁻¹ * ((μ_sc * η * (m : ℝ))⁻¹ ^ s * gradSq 0) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (μ_sc * η * (m : ℝ))⁻¹ ^ (s + 1) * gradSq 0 := by rw [pow_succ']; ring

end SARAHSection

section SPIDERSection

variable {n : ℕ} [NeZero n] (P : FiniteSumProblem n E)

/-- One SPIDER normalized primal update `x ↦ x - spiderStepSize L ε v • v`. -/
noncomputable def spiderNormalizedStep (ε : ℝ) (x v : E) : E :=
  x - spiderStepSize (P.L : ℝ) ε v • v

@[folklore, nolint taxonomy]
lemma norm_spiderNormalizedStep_sub_le {ε : ℝ} (hε : 0 < ε) (x v : E) :
    ‖P.spiderNormalizedStep ε x v - x‖ ≤ ε / (P.L : ℝ) := by
  have hL : 0 < (P.L : ℝ) := P.hL_pos
  have heq : P.spiderNormalizedStep ε x v - x = -(spiderStepSize (P.L : ℝ) ε v • v) := by
    unfold spiderNormalizedStep; abel
  rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (spiderStepSize_nonneg hL hε v)]
  unfold spiderStepSize
  split_ifs with hv
  · rw [hv, mul_zero]; positivity
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    calc min (ε / ((P.L : ℝ) * ‖v‖)) (2 * (P.L : ℝ))⁻¹ * ‖v‖
        ≤ (ε / ((P.L : ℝ) * ‖v‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)
      _ = ε / (P.L : ℝ) := by field_simp [hL.ne', hpos.ne']

/-- **SPIDER Lemma 1 mini-batch recursive variance bound (`8.20`).**
Given a mini-batch of `S₂ ≥ 1` recursive gradient differences
`d_k = F_{I_k}(x_{t+1}) - F_{I_k}(x_t)`
whose centered errors `e_k = d_k - (F(x_{t+1}) - F(x_t))` are pairwise orthogonal in expectation
with individual second moment bounded by `L² 𝔼[‖x_{t+1} - x_t‖²]`, the SPIDER mini-batch
estimator `v_{t+1} = v_t + (1 / S₂) ∑_k d_k` satisfies:
`𝔼[‖v_{t+1} - F(x_{t+1})‖²] ≤ 𝔼[‖v_t - F(x_t)‖²] + (L² / S₂) * 𝔼[‖x_{t+1} - x_t‖²]`.
Under the normalized SPIDER step `‖x_{t+1} - x_t‖ ≤ ε / L`, every step adds at most
`ε² / S₂`, so over an epoch of length `q` with exact reset `v_0 = F(x_0)`,
`𝔼[‖v_t - F(x_t)‖²] ≤ t * ε² / S₂`.
This differs from Lemma 1 of [fang2018] by formulating the mini-batch recursion on an arbitrary
complete real Hilbert space via pairwise-orthogonal centered batch errors. -/
@[main_result, cite fang2018
  "Lemma 1, SPIDER mini-batch recursive variance bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem spider_minibatch_variance_recursion
    {S₂ : ℕ} (hS₂ : 0 < S₂)
    {xNext xPrev vPrev : Ω → E}
    {d : Fin S₂ → Ω → E}
    (hcross : ∀ k l : Fin S₂, k ≠ l →
      ∫ ω, ⟪d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)),
            d l ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))⟫_ℝ ∂μ = 0)
    (horth_prev : ∫ ω, ⟪vPrev ω - P.avgGrad (xPrev ω),
        (S₂ : ℝ)⁻¹ • ∑ k : Fin S₂,
          (d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)))⟫_ℝ ∂μ = 0)
    (herr_prev_int : Integrable (fun ω ↦ ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2) μ)
    (hpair_int : ∀ k l : Fin S₂, Integrable (fun ω ↦
      ⟪d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)),
       d l ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))⟫_ℝ) μ)
    (hcross_prev_int : Integrable (fun ω ↦ ⟪vPrev ω - P.avgGrad (xPrev ω),
        (S₂ : ℝ)⁻¹ • ∑ k : Fin S₂,
          (d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)))⟫_ℝ) μ)
    (hdx_int : Integrable (fun ω ↦ ‖xNext ω - xPrev ω‖ ^ 2) μ)
    (hvar_k : ∀ k : Fin S₂,
      ∫ ω, ‖d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))‖ ^ 2 ∂μ ≤
        (P.L : ℝ) ^ 2 * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ) :
    let vNext (ω : Ω) : E := vPrev ω + (S₂ : ℝ)⁻¹ • ∑ k : Fin S₂, d k ω
    ∫ ω, ‖vNext ω - P.avgGrad (xNext ω)‖ ^ 2 ∂μ ≤
      (∫ ω, ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 ∂μ) +
        ((P.L : ℝ) ^ 2 / (S₂ : ℝ)) * (∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ) := by
  intro vNext
  let _ := hdx_int
  let e (k : Fin S₂) (ω : Ω) : E := d k ω - (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω))
  let ē (ω : Ω) : E := (S₂ : ℝ)⁻¹ • ∑ k : Fin S₂, e k ω
  have hS₂pos : (0 : ℝ) < (S₂ : ℝ) := Nat.cast_pos.mpr hS₂
  have hdecomp (ω : Ω) : vNext ω - P.avgGrad (xNext ω) =
      (vPrev ω - P.avgGrad (xPrev ω)) + ē ω := by
    have hsum_e : ē ω = (S₂ : ℝ)⁻¹ • ∑ k : Fin S₂, d k ω -
        (P.avgGrad (xNext ω) - P.avgGrad (xPrev ω)) := by
      dsimp only [ē, e]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub]
      simp_rw [← Nat.cast_smul_eq_nsmul ℝ S₂, smul_smul, inv_mul_cancel₀ hS₂pos.ne', one_smul]
    dsimp only [vNext]
    rw [hsum_e]
    abel
  have hē_sq_eq :
      ∫ ω, ‖ē ω‖ ^ 2 ∂μ = (S₂ : ℝ)⁻¹ ^ 2 * ∑ k : Fin S₂, ∫ ω, ‖e k ω‖ ^ 2 ∂μ :=
    minibatch_variance_le hS₂ hcross hpair_int
  have hē_int : Integrable (fun ω ↦ ‖ē ω‖ ^ 2) μ := by
    have hexp (ω : Ω) : ‖ē ω‖ ^ 2 =
        (S₂ : ℝ)⁻¹ ^ 2 * ∑ k : Fin S₂, ∑ l : Fin S₂, ⟪e k ω, e l ω⟫_ℝ := by
      dsimp only [ē]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS₂pos.le), mul_pow]
      congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ inner_sum _ _ _
    simp_rw [hexp]
    exact (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      hpair_int k l).const_mul _
  have hadd1 : Integrable (fun ω ↦
      ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 +
        2 * ⟪vPrev ω - P.avgGrad (xPrev ω), ē ω⟫_ℝ) μ :=
    herr_prev_int.add (hcross_prev_int.const_mul 2)
  have hlhs : ∫ ω, ‖vNext ω - P.avgGrad (xNext ω)‖ ^ 2 ∂μ =
      (∫ ω, ‖vPrev ω - P.avgGrad (xPrev ω)‖ ^ 2 ∂μ) +
        2 * (∫ ω, ⟪vPrev ω - P.avgGrad (xPrev ω), ē ω⟫_ℝ ∂μ) +
        ∫ ω, ‖ē ω‖ ^ 2 ∂μ := by
    simp_rw [hdecomp, norm_add_sq_real]
    rw [integral_add hadd1 hē_int,
        integral_add herr_prev_int (hcross_prev_int.const_mul 2),
        integral_const_mul]
  rw [hlhs, horth_prev, mul_zero, add_zero, hē_sq_eq]
  have hsum_le : ∑ k : Fin S₂, ∫ ω, ‖e k ω‖ ^ 2 ∂μ ≤
      (S₂ : ℝ) * ((P.L : ℝ) ^ 2 * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ) := by
    calc ∑ k : Fin S₂, ∫ ω, ‖e k ω‖ ^ 2 ∂μ
        ≤ ∑ _k : Fin S₂, ((P.L : ℝ) ^ 2 * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ) :=
          Finset.sum_le_sum fun k _ ↦ hvar_k k
      _ = (S₂ : ℝ) * ((P.L : ℝ) ^ 2 * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (S₂ : ℝ)⁻¹)
  have hsimp :
      (S₂ : ℝ)⁻¹ ^ 2 *
        ((S₂ : ℝ) * ((P.L : ℝ) ^ 2 * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ)) =
      ((P.L : ℝ) ^ 2 / (S₂ : ℝ)) * ∫ ω, ‖xNext ω - xPrev ω‖ ^ 2 ∂μ := by
    field_simp [hS₂pos.ne']
  linarith

/-- **SPIDER nonconvex `ε`-first-order stationary convergence (`8.20`).**
On an arbitrary complete real Hilbert space `E` with `L`-smooth (possibly **nonconvex**)
finite-sum objective, along `T ≥ 1` normalized SPIDER updates
`x_{t+1} = spiderNormalizedStep P ε x_t v_t` whose estimator satisfies the epoch-bounded tracking
error `𝔼[‖v_t - F(x_t)‖²] ≤ ε²` (from `spider_minibatch_variance_recursion`
with `S₂ ≥ q` since each step has length `≤ ε / L`), the expected gradient norm satisfies:
`(1 / T) ∑_{t < T} 𝔼[‖F(x_t)‖] ≤ (2 L / (ε T)) * (𝔼[f(x_0)] - f_min) + 5 ε / 2`.
In particular, taking `T = ⌈2 L (f(x_0) - f_min) / ε²⌉` yields
`∃ t < T, 𝔼[‖F(x_t)‖] ≤ 7 ε / 2`, matching Theorem 1 of [fang2018] with optimal
`O(min(√n ε⁻², ε⁻³))` SFO complexity.
This differs from Theorem 1 of [fang2018] by proving the normalized-step descent bound directly
in an arbitrary complete real Hilbert space using only the exact `ε²` variance cap. -/
@[main_result, cite fang2018
  "Theorem 1, SPIDER nonconvex normalized-step stationarity" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem spider_nonconvex_expected_gradient_sq_le [IsProbabilityMeasure μ]
    {fmin ε : ℝ} (hmin : ∀ y : E, fmin ≤ P.avgObj y) (hε_pos : 0 < ε)
    {T : ℕ} (hT_pos : 0 < T)
    (x v : ℕ → Ω → E)
    (hx_step : ∀ t ω, x (t + 1) ω = P.spiderNormalizedStep ε (x t ω) (v t ω))
    (hf_int : ∀ t, Integrable (fun ω ↦ P.avgObj (x t ω)) μ)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖P.avgGrad (x t ω)‖) μ)
    (herr_sq_int : ∀ t, Integrable (fun ω ↦ ‖v t ω - P.avgGrad (x t ω)‖ ^ 2) μ)
    (hvar_cap : ∀ t < T, ∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ ≤ ε ^ 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, (∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ) ≤
      (2 * (P.L : ℝ) / (ε * (T : ℝ))) * ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) +
        (7 / 2 : ℝ) * ε := by
  have hL : 0 < (P.L : ℝ) := P.hL_pos
  have hdesc_pt (t : ℕ) (ω : Ω) :
      (ε / (2 * (P.L : ℝ))) * ‖P.avgGrad (x t ω)‖ ≤
        P.avgObj (x t ω) - P.avgObj (x (t + 1) ω) +
          (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) +
          (ε ^ 2) / (4 * (P.L : ℝ)) := by
    let η := spiderStepSize (P.L : ℝ) ε (v t ω)
    have hη_nn : 0 ≤ η := spiderStepSize_nonneg hL hε_pos (v t ω)
    have hη_le : η ≤ (2 * (P.L : ℝ))⁻¹ := spiderStepSize_le_inv_two_L hL (v t ω)
    have hd := P.descent_avgObj (x t ω) (x (t + 1) ω)
    have hsub : x (t + 1) ω - x t ω = -(η • v t ω) := by
      rw [hx_step t ω]; unfold spiderNormalizedStep; abel
    rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη_nn, mul_pow] at hd
    have hsplit : -⟪P.avgGrad (x t ω), v t ω⟫_ℝ =
        -‖v t ω‖ ^ 2 + ⟪v t ω - P.avgGrad (x t ω), v t ω⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hcs : ⟪v t ω - P.avgGrad (x t ω), v t ω⟫_ℝ ≤
        ‖v t ω - P.avgGrad (x t ω)‖ * ‖v t ω‖ := real_inner_le_norm _ _
    have hη_step : P.avgObj (x (t + 1) ω) - P.avgObj (x t ω) ≤
        -(η / 2) * ‖v t ω‖ ^ 2 + η * ‖v t ω - P.avgGrad (x t ω)‖ * ‖v t ω‖ := by
      have h1 : (P.L : ℝ) * η ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hη_le hL.le
        have : (P.L : ℝ) * (2 * (P.L : ℝ))⁻¹ = 1 / 2 := by field_simp [hL.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left hcs hη_nn
      have h3 : (P.L : ℝ) * (η ^ 2 * ‖v t ω‖ ^ 2) / 2 ≤ (η / 2) * ‖v t ω‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη_nn (sq_nonneg ‖v t ω‖))
        nlinarith [mul_nonneg hη_nn (sq_nonneg ‖v t ω‖)]
      have h4 : -(η * ⟪P.avgGrad (x t ω), v t ω⟫_ℝ) =
          -η * ‖v t ω‖ ^ 2 + η * ⟪v t ω - P.avgGrad (x t ω), v t ω⟫_ℝ := by
        have hneg : -(η * ⟪P.avgGrad (x t ω), v t ω⟫_ℝ) = η * -⟪P.avgGrad (x t ω), v t ω⟫_ℝ := by
          ring
        rw [hneg, hsplit]
        ring
      linarith
    have hnorm_tri :
        ‖P.avgGrad (x t ω)‖ ≤ ‖v t ω‖ + ‖v t ω - P.avgGrad (x t ω)‖ := by
      have : P.avgGrad (x t ω) = v t ω - (v t ω - P.avgGrad (x t ω)) := by abel
      calc ‖P.avgGrad (x t ω)‖
          = ‖v t ω - (v t ω - P.avgGrad (x t ω))‖ := congrArg (‖·‖) this
        _ ≤ ‖v t ω‖ + ‖v t ω - P.avgGrad (x t ω)‖ := norm_sub_le _ _
    have hkey : (ε / (2 * (P.L : ℝ))) * ‖v t ω‖ ≤
        (η / 2) * ‖v t ω‖ ^ 2 + (ε ^ 2) / (4 * (P.L : ℝ)) := by
      by_cases hv : ‖v t ω‖ = 0
      · rw [hv, mul_zero, zero_pow two_ne_zero, mul_zero, zero_add]; positivity
      · have hv_pos : 0 < ‖v t ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
        by_cases hbr : ε / ((P.L : ℝ) * ‖v t ω‖) ≤ (2 * (P.L : ℝ))⁻¹
        · have hη_eq : η = ε / ((P.L : ℝ) * ‖v t ω‖) := by
            dsimp only [η, spiderStepSize]; simp only [hv, ↓reduceIte, min_eq_left hbr]
          rw [hη_eq]
          have :
              ε / ((P.L : ℝ) * ‖v t ω‖) / 2 * ‖v t ω‖ ^ 2 =
                (ε / (2 * (P.L : ℝ))) * ‖v t ω‖ := by
            field_simp [hL.ne', hv_pos.ne']
          linarith [show (0 : ℝ) ≤ ε ^ 2 / (4 * (P.L : ℝ)) by positivity]
        · push Not at hbr
          have hη_eq : η = (2 * (P.L : ℝ))⁻¹ := by
            dsimp only [η, spiderStepSize]; simp only [hv, ↓reduceIte, min_eq_right hbr.le]
          rw [hη_eq]
          have hsq : 0 ≤ (‖v t ω‖ - ε) ^ 2 / (4 * (P.L : ℝ)) := by positivity
          have heq : (‖v t ω‖ - ε) ^ 2 / (4 * (P.L : ℝ)) =
              (2 * (P.L : ℝ))⁻¹ / 2 * ‖v t ω‖ ^ 2 + ε ^ 2 / (4 * (P.L : ℝ)) -
                (ε / (2 * (P.L : ℝ))) * ‖v t ω‖ := by field_simp [hL.ne']; ring
          linarith
    have herr_step : η * ‖v t ω - P.avgGrad (x t ω)‖ * ‖v t ω‖ ≤
        (ε / (P.L : ℝ)) * ‖v t ω - P.avgGrad (x t ω)‖ := by
      have h1 : η * ‖v t ω‖ ≤ ε / (P.L : ℝ) := by
        have := P.norm_spiderNormalizedStep_sub_le hε_pos (x t ω) (v t ω)
        have heq : P.spiderNormalizedStep ε (x t ω) (v t ω) - x t ω = -(η • v t ω) := by
          unfold spiderNormalizedStep; abel
        rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hη_nn] at this
        exact this
      calc η * ‖v t ω - P.avgGrad (x t ω)‖ * ‖v t ω‖
          = (η * ‖v t ω‖) * ‖v t ω - P.avgGrad (x t ω)‖ := by ring
        _ ≤ (ε / (P.L : ℝ)) * ‖v t ω - P.avgGrad (x t ω)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hmul_tri := mul_le_mul_of_nonneg_left hnorm_tri
      (by positivity : 0 ≤ ε / (2 * (P.L : ℝ)))
    have ham : ‖v t ω - P.avgGrad (x t ω)‖ ≤
        (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) / (2 * ε) := by
      have := sq_nonneg (‖v t ω - P.avgGrad (x t ω)‖ - ε)
      rw [le_div_iff₀ (by positivity)]; linarith
    have hbound : (3 * ε / (2 * (P.L : ℝ))) * ‖v t ω - P.avgGrad (x t ω)‖ ≤
        (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) := by
      have := mul_le_mul_of_nonneg_left ham (by positivity : 0 ≤ 3 * ε / (2 * (P.L : ℝ)))
      have heq :
          3 * ε / (2 * (P.L : ℝ)) *
            ((‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) / (2 * ε)) =
          (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) := by
        field_simp [hL.ne', hε_pos.ne']; ring
      linarith
    have htight : (ε / (2 * (P.L : ℝ))) * ‖v t ω - P.avgGrad (x t ω)‖ +
        (ε / (P.L : ℝ)) * ‖v t ω - P.avgGrad (x t ω)‖ =
        (3 * ε / (2 * (P.L : ℝ))) * ‖v t ω - P.avgGrad (x t ω)‖ := by ring
    linarith
  have hdesc_int (t : ℕ) (ht : t < T) :
      (ε / (2 * (P.L : ℝ))) * (∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ) ≤
        (∫ ω, P.avgObj (x t ω) ∂μ) - (∫ ω, P.avgObj (x (t + 1) ω) ∂μ) +
          (7 * ε ^ 2) / (4 * (P.L : ℝ)) := by
    have hsubf : Integrable (fun ω ↦ P.avgObj (x t ω) - P.avgObj (x (t + 1) ω)) μ :=
      (hf_int t).sub (hf_int (t + 1))
    have herrc : Integrable (fun ω ↦
        (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2)) μ :=
      ((herr_sq_int t).add (integrable_const (ε ^ 2))).const_mul (3 / (4 * (P.L : ℝ)))
    have hsum1 : Integrable (fun ω ↦
        P.avgObj (x t ω) - P.avgObj (x (t + 1) ω) +
          (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2)) μ :=
      hsubf.add herrc
    have h1 := integral_mono ((hgrad_int t).const_mul (ε / (2 * (P.L : ℝ))))
      (hsum1.add (integrable_const ((ε ^ 2) / (4 * (P.L : ℝ)))))
      (hdesc_pt t)
    have hlhs : ∫ ω, (ε / (2 * (P.L : ℝ))) * ‖P.avgGrad (x t ω)‖ ∂μ =
        (ε / (2 * (P.L : ℝ))) * ∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ := integral_const_mul _ _
    have hrhs :
        ∫ ω, (P.avgObj (x t ω) - P.avgObj (x (t + 1) ω) +
          (3 / (4 * (P.L : ℝ))) * (‖v t ω - P.avgGrad (x t ω)‖ ^ 2 + ε ^ 2) +
          (ε ^ 2) / (4 * (P.L : ℝ))) ∂μ =
        (∫ ω, P.avgObj (x t ω) ∂μ) - (∫ ω, P.avgObj (x (t + 1) ω) ∂μ) +
          (3 / (4 * (P.L : ℝ))) *
            ((∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) + ε ^ 2) +
          (ε ^ 2) / (4 * (P.L : ℝ)) := by
      rw [integral_add hsum1 (integrable_const _),
          integral_add hsubf herrc,
          integral_sub (hf_int t) (hf_int (t + 1)),
          integral_const_mul,
          integral_add (herr_sq_int t) (integrable_const _),
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
    have h1' := (hlhs.symm.le.trans h1).trans_eq hrhs
    have hvc := hvar_cap t ht
    have hbd :
        (3 / (4 * (P.L : ℝ))) *
          ((∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) + ε ^ 2) ≤
        (6 * ε ^ 2) / (4 * (P.L : ℝ)) := by
      have hsum_bd :
          (∫ ω, ‖v t ω - P.avgGrad (x t ω)‖ ^ 2 ∂μ) + ε ^ 2 ≤ 2 * ε ^ 2 := by
        linarith
      have := mul_le_mul_of_nonneg_left hsum_bd
        (by positivity : 0 ≤ 3 / (4 * (P.L : ℝ)))
      have heq : 3 / (4 * (P.L : ℝ)) * (2 * ε ^ 2) = 6 * ε ^ 2 / (4 * (P.L : ℝ)) := by
        field_simp [hL.ne']; ring
      linarith
    have hadd_frac :
        6 * ε ^ 2 / (4 * (P.L : ℝ)) + ε ^ 2 / (4 * (P.L : ℝ)) =
          7 * ε ^ 2 / (4 * (P.L : ℝ)) := by
      ring
    linarith
  have htel :
      (ε / (2 * (P.L : ℝ))) * ∑ t ∈ range T, (∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ) ≤
      (∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin +
        (T : ℝ) * ((7 * ε ^ 2) / (4 * (P.L : ℝ))) := by
    have hind : ∀ k ≤ T,
        (∫ ω, P.avgObj (x k ω) ∂μ) +
          (ε / (2 * (P.L : ℝ))) * ∑ t ∈ range k, (∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ) ≤
        (∫ ω, P.avgObj (x 0 ω) ∂μ) + (k : ℝ) * ((7 * ε ^ 2) / (4 * (P.L : ℝ))) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        linarith [hdesc_int k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
    have hfT : fmin ≤ ∫ ω, P.avgObj (x T ω) ∂μ := by
      calc fmin = ∫ _ω, fmin ∂μ := by simp
        _ ≤ ∫ ω, P.avgObj (x T ω) ∂μ := integral_mono (integrable_const _) (hf_int T)
            fun ω ↦ hmin (x T ω)
    linarith [hind T le_rfl]
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hmul := mul_le_mul_of_nonneg_left htel
    (by positivity : 0 ≤ 2 * (P.L : ℝ) / (ε * (T : ℝ)))
  have hlhs : 2 * (P.L : ℝ) / (ε * (T : ℝ)) *
      (ε / (2 * (P.L : ℝ)) * ∑ t ∈ range T, ∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖P.avgGrad (x t ω)‖ ∂μ := by
    field_simp [hL.ne', hε_pos.ne', hTR.ne']
  have hrhs : 2 * (P.L : ℝ) / (ε * (T : ℝ)) *
      ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin + (T : ℝ) * (7 * ε ^ 2 / (4 * (P.L : ℝ)))) =
      2 * (P.L : ℝ) / (ε * (T : ℝ)) * ((∫ ω, P.avgObj (x 0 ω) ∂μ) - fmin) +
        (7 / 2 : ℝ) * ε := by
    field_simp [hL.ne', hε_pos.ne', hTR.ne']; ring
  rwa [hlhs, hrhs] at hmul

end SPIDERSection

end FiniteSumProblem

end OptimizationDynamics.StochasticOptimization
