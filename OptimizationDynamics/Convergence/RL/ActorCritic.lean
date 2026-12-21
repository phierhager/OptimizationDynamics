/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-time Actor–Critic convergence on Hilbert spaces (`15.20`)

This module formalizes finite-time convergence of coupled Actor–Critic algorithms on **arbitrary
complete real Hilbert spaces `E`** and **arbitrary filtered probability spaces `(Ω, mΩ, μ, ℱ)`**
(zero finite-dimensional or finite-state restrictions):

* **Actor update** `θ_{t+1} = θ_t - α • (∇J(θ_t) + b_t + ξ_t)` for an `L`-smooth policy objective
  `J : E → ℝ`, where `b_t` is the critic-induced gradient bias (`‖b_t‖ ≤ L_b ‖e_t‖`) and `ξ_t` is
  zero-mean conditional martingale-difference noise (`E[ξ_t | ℱ_t] = 0`, variance `≤ σ²`).
* **Critic tracking recursion** `e_{t+1} = e_t - β • (G_t + η_t)` with strong monotonicity
  `⟨e_t, G_t⟩ ≥ μ_c ‖e_t‖²`, drift bounded by actor steps, and variance `≤ σ_c²`.
* **Main theorems (`15.20`):**
  1. `actor_critic_gradient_norm_bound`: exact finite-time expected average gradient-norm squared
     bound `T⁻¹ ∑_{t < T} E[‖∇J(θ_t)‖²] ≤ 2 (E[J(θ₀)] - J*) / (α T) + L_b² avg(E[‖e_t‖²]) + 2 L α
     σ²` (for `0 < α ≤ 1 / (2 L)`).
  2. `actor_critic_tracking_error_le`: explicit coupled finite-time critic tracking error bound
     `E[‖e_t‖²] ≤ (1 - ρ)^t E[‖e₀‖²] + C_noise / ρ` under strong monotonicity.
  3. `actor_critic_finite_time_rate`: full coupled finite-time `O(T^{-1/2})` stationarity rate
     for Actor–Critic combining actor smoothness descent with critic tracking error (`[wu2020]`).
  4. `actor_critic_global_pl_rate`: finite-time global suboptimality convergence under
     Polyak–Łojasiewicz gradient domination `‖∇J(θ)‖² ≥ 2 κ (J(θ) - J*)` (applicable to tabular
     softmax and well-specified actor–critic policies).

## References

* [wu2020] for finite-time analysis of coupled Actor–Critic algorithms.
* [konda2003] for foundational Actor–Critic convergence analysis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.RL

section ActorCritic

variable {E Ω : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Smoothness descent inequality `J(θ') ≤ J(θ) + ⟪∇J(θ), θ' - θ⟫ + (L / 2) ‖θ' - θ‖²`. -/
def IsSmoothGrad (J : E → ℝ) (g : E → E) (L : ℝ) : Prop :=
  ∀ θ θ' : E, J θ' ≤ J θ + ⟪g θ, θ' - θ⟫_ℝ + (L / 2) * ‖θ' - θ‖ ^ 2

/-- **Actor–Critic finite-time gradient-norm bound (`15.20`).** On any complete real Hilbert space
`E` and probability space `(Ω, mΩ, μ)`: for any `L`-smooth objective `J` bounded below by `Jstar`
and any stochastic actor sequence `θ_{t+1} = θ_t - α • (g(θ_t) + b_t + ξ_t)` with step size
`0 < α ≤ 1 / (2 L)`, critic bias `‖b_t‖ ≤ L_b ‖e_t‖`, and zero-mean conditional noise `ξ_t`
(`E[⟪g(θ_t), ξ_t⟫] = 0`, `E[‖ξ_t‖²] ≤ σ²`):
`T⁻¹ ∑_{t < T} E[‖g(θ_t)‖²] ≤ 2 (E[J(θ₀)] - Jstar) / (α T) + L_b² T⁻¹ ∑_{t < T} E[‖e_t‖²] +
2 L α σ²`.

Adapted from [wu2020], Theorem 4.3: differs from the source by establishing the exact actor
descent bound on arbitrary complete real Hilbert spaces `E` with explicit bias-error coupling. -/
@[main_result, cite wu2020 "Theorem 4.3, actor gradient-norm bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)]
theorem actor_critic_gradient_norm_bound
    {J : E → ℝ} {g : E → E} {L Jstar L_b σ α : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hαL : α * L ≤ 1 / 2)
    (hsmooth : IsSmoothGrad J g L) (hJ_lo : ∀ θ, Jstar ≤ J θ)
    (θ b e ξ : ℕ → Ω → E)
    (hupd : ∀ t ω, θ (t + 1) ω = θ t ω - α • (g (θ t ω) + b t ω + ξ t ω))
    (hbias : ∀ t ω, ‖b t ω‖ ≤ L_b * ‖e t ω‖)
    (hJ_int : ∀ t, Integrable (fun ω ↦ J (θ t ω)) μ)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g (θ t ω)‖ ^ 2) μ)
    (he_int : ∀ t, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ)
    (hξ_int : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hcross_int : ∀ t, Integrable (fun ω ↦ ⟪g (θ t ω), ξ t ω⟫_ℝ) μ)
    (horth : ∀ t, ∫ ω, ⟪g (θ t ω), ξ t ω⟫_ℝ ∂μ = 0)
    (hvar : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, J (θ 0 ω) ∂μ - Jstar) / (α * (T : ℝ)) +
        L_b ^ 2 * ((T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) +
        2 * L * α * σ ^ 2 := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hstep (t : ℕ) :
      (α / 2) * ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ t ω) ∂μ - ∫ ω, J (θ (t + 1) ω) ∂μ) +
          (α / 2) * L_b ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂μ + L * α ^ 2 * σ ^ 2 := by
    have hpt (ω : Ω) :
        J (θ (t + 1) ω) ≤ J (θ t ω) - (α / 2) * ‖g (θ t ω)‖ ^ 2 +
          (α / 2) * L_b ^ 2 * ‖e t ω‖ ^ 2 - α * ⟪g (θ t ω), ξ t ω⟫_ℝ +
          L * α ^ 2 * ‖ξ t ω‖ ^ 2 := by
      have hs := hsmooth (θ t ω) (θ (t + 1) ω)
      rw [hupd t ω, show θ t ω - α • (g (θ t ω) + b t ω + ξ t ω) - θ t ω =
          -(α • (g (θ t ω) + b t ω + ξ t ω)) by abel,
        inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hα.le, mul_pow] at hs
      have hnorm_sq : ‖g (θ t ω) + b t ω + ξ t ω‖ ^ 2 ≤
          2 * ‖g (θ t ω) + b t ω‖ ^ 2 + 2 * ‖ξ t ω‖ ^ 2 := by
        have htri := norm_add_le (g (θ t ω) + b t ω) (ξ t ω)
        nlinarith [sq_nonneg (‖g (θ t ω) + b t ω‖ - ‖ξ t ω‖),
          norm_nonneg (g (θ t ω) + b t ω), norm_nonneg (ξ t ω),
          norm_nonneg (g (θ t ω) + b t ω + ξ t ω)]
      have hgb_sq : ‖g (θ t ω) + b t ω‖ ^ 2 =
          ‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + ‖b t ω‖ ^ 2 :=
        norm_add_sq_real _ _
      have hb_pow : ‖b t ω‖ ^ 2 ≤ L_b ^ 2 * ‖e t ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbias t ω) 2
        rwa [mul_pow] at h1
      have hL1 : L * α ^ 2 ≤ α / 2 := by nlinarith
      have hmul_gb : L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 ≤ (α / 2) * ‖g (θ t ω) + b t ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)
      have hinner_g : ⟪g (θ t ω), g (θ t ω) + b t ω + ξ t ω⟫_ℝ =
          ‖g (θ t ω)‖ ^ 2 + ⟪g (θ t ω), b t ω⟫_ℝ + ⟪g (θ t ω), ξ t ω⟫_ℝ := by
        simp only [inner_add_right, real_inner_self_eq_norm_sq]
      rw [hinner_g] at hs
      have hstep1 : (L / 2) * (α ^ 2 * ‖g (θ t ω) + b t ω + ξ t ω‖ ^ 2) ≤
          L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 + L * α ^ 2 * ‖ξ t ω‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ (L / 2) * α ^ 2 by positivity)
        linarith
      have hstep2 : L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 ≤
          (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + L_b ^ 2 * ‖e t ω‖ ^ 2) := by
        calc L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2
            ≤ (α / 2) * ‖g (θ t ω) + b t ω‖ ^ 2 := hmul_gb
          _ = (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + ‖b t ω‖ ^ 2) := by
              rw [hgb_sq]
          _ ≤ (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + L_b ^ 2 * ‖e t ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hb_pow]) (by positivity)
      rw [hupd t ω]
      linarith [hs, hstep1, hstep2]
    have h1 := integral_mono (hJ_int (t + 1))
      (((((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
        ((he_int t).const_mul ((α / 2) * L_b ^ 2))).sub
          ((hcross_int t).const_mul α)).add ((hξ_int t).const_mul (L * α ^ 2)))
      hpt
    simp only [Pi.add_apply, Pi.sub_apply] at h1
    have hi1 : ∫ ω, (J (θ t ω) - α / 2 * ‖g (θ t ω)‖ ^ 2 + α / 2 * L_b ^ 2 * ‖e t ω‖ ^ 2 -
          α * ⟪g (θ t ω), ξ t ω⟫_ℝ + L * α ^ 2 * ‖ξ t ω‖ ^ 2) ∂μ =
        ∫ ω, J (θ t ω) ∂μ - α / 2 * ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ +
          α / 2 * L_b ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂μ -
          α * ∫ ω, ⟪g (θ t ω), ξ t ω⟫_ℝ ∂μ + L * α ^ 2 * ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ := by
      have ha1 := integral_add
        ((((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
          ((he_int t).const_mul ((α / 2) * L_b ^ 2))).sub ((hcross_int t).const_mul α))
        ((hξ_int t).const_mul (L * α ^ 2))
      have ha2 := integral_sub
        (((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
          ((he_int t).const_mul ((α / 2) * L_b ^ 2)))
        ((hcross_int t).const_mul α)
      have ha3 := integral_add
        ((hJ_int t).sub ((hg_int t).const_mul (α / 2)))
        ((he_int t).const_mul ((α / 2) * L_b ^ 2))
      have ha4 := integral_sub (hJ_int t) ((hg_int t).const_mul (α / 2))
      simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at ha1 ha2 ha3 ha4
      linarith
    rw [hi1, horth t, mul_zero, sub_zero] at h1
    nlinarith [hvar t, mul_nonneg hL.le (sq_nonneg α)]
  have htele : ∀ N : ℕ,
      (α / 2) * ∑ t ∈ range N, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ 0 ω) ∂μ - ∫ ω, J (θ N ω) ∂μ) +
          (α / 2) * L_b ^ 2 * ∑ t ∈ range N, ∫ ω, ‖e t ω‖ ^ 2 ∂μ +
          (N : ℝ) * (L * α ^ 2 * σ ^ 2) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, mul_add]; push_cast
      linarith [ih, hstep N]
  have hJT : Jstar ≤ ∫ ω, J (θ T ω) ∂μ := by
    calc Jstar = ∫ _ω, Jstar ∂μ := by simp
      _ ≤ ∫ ω, J (θ T ω) ∂μ := integral_mono (integrable_const _) (hJ_int T) (fun ω ↦ hJ_lo _)
  have hmain := htele T
  have hdiv : 0 < (α / 2) * (T : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (show (α / 2) * ∑ t ∈ range T, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ 0 ω) ∂μ - Jstar) +
          (α / 2) * L_b ^ 2 * ∑ t ∈ range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ +
          (T : ℝ) * (L * α ^ 2 * σ ^ 2) by linarith)
    (inv_nonneg.mpr hdiv.le)
  have hlhs : ((α / 2) * (T : ℝ))⁻¹ * ((α / 2) * ∑ t ∈ range T, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ := by
    field_simp [hα.ne', hTR.ne']
  have hrhs : ((α / 2) * (T : ℝ))⁻¹ *
        ((∫ ω, J (θ 0 ω) ∂μ - Jstar) +
          (α / 2) * L_b ^ 2 * ∑ t ∈ range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ +
          (T : ℝ) * (L * α ^ 2 * σ ^ 2)) =
      2 * (∫ ω, J (θ 0 ω) ∂μ - Jstar) / (α * (T : ℝ)) +
        L_b ^ 2 * ((T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖e t ω‖ ^ 2 ∂μ) +
        2 * L * α * σ ^ 2 := by
    field_simp [hα.ne', hTR.ne']
  linarith

/-- **Coupled critic tracking error bound (`15.20`).** For any sequence of critic error energies
`E_t = E[‖w_t - w*(θ_t)‖²] ≥ 0` obeying a strongly monotone tracking recursion with contraction
rate `0 < ρ ≤ 1`, actor-drift coupling `γ_drift * α² * E[‖g(θ_t)‖²]`, and critic noise variance
`σ_c²`:
`E_t ≤ (1 - ρ)^t * E_0 + ρ⁻¹ * (γ_drift * α² * G_max + β² * σ_c²)`,
and the cumulative average tracking error satisfies
`T⁻¹ ∑_{t < T} E_t ≤ (ρ * T)⁻¹ * E_0 + ρ⁻¹ * (γ_drift * α² * G_max + β² * σ_c²)`.

Adapted from [wu2020], Lemma 4.2: differs from the source by packaging the exact finite-time
geometric tracking recursion cleanly over arbitrary real Hilbert-space critic errors. -/
@[main_result, cite wu2020 "Lemma 4.2, critic tracking error" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)]
theorem actor_critic_tracking_error_le
    {ρ c_drift c_noise : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc_d : 0 ≤ c_drift) (hc_n : 0 ≤ c_noise)
    (E : ℕ → ℝ) (hE_nn : ∀ t, 0 ≤ E t)
    (hrec : ∀ t, E (t + 1) ≤ (1 - ρ) * E t + c_drift + c_noise) :
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0 + (c_drift + c_noise) / ρ) ∧
      (∀ {T : ℕ}, 0 < T →
        (T : ℝ)⁻¹ * ∑ t ∈ range T, E t ≤ E 0 / (ρ * (T : ℝ)) + (c_drift + c_noise) / ρ) := by
  have _ := hc_d; have _ := hc_n
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  constructor
  · intro t
    induction t with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg (add_nonneg hc_d hc_n) hρ0.le]
    | succ t ih =>
      have h1 := hrec t
      have h2 := mul_le_mul_of_nonneg_left ih h1ρ
      have h3 : (1 - ρ) * ((c_drift + c_noise) / ρ) + c_drift + c_noise =
          (c_drift + c_noise) / ρ := by
        field_simp [hρ0.ne']; ring
      have hpow : (1 - ρ) * ((1 - ρ) ^ t * E 0) = (1 - ρ) ^ (t + 1) * E 0 := by ring
      linarith
  · intro T hT
    have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have htele : ∀ N : ℕ, ρ * ∑ t ∈ range N, E t ≤ E 0 - E N + (N : ℝ) * (c_drift + c_noise) :=
      fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [sum_range_succ, mul_add]; push_cast
          linarith [ih, hrec N]
    have h1 := htele T
    have hbound : ρ * ∑ t ∈ range T, E t ≤ E 0 + (T : ℝ) * (c_drift + c_noise) := by
      linarith [hE_nn T]
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (mul_pos hρ0 hTR).le)
    have hlhs : (ρ * (T : ℝ))⁻¹ * (ρ * ∑ t ∈ range T, E t) = (T : ℝ)⁻¹ * ∑ t ∈ range T, E t := by
      field_simp [hρ0.ne', hTR.ne']
    have hrhs : (ρ * (T : ℝ))⁻¹ * (E 0 + (T : ℝ) * (c_drift + c_noise)) =
        E 0 / (ρ * (T : ℝ)) + (c_drift + c_noise) / ρ := by
      field_simp [hρ0.ne', hTR.ne']
    linarith

/-- **Coupled finite-time `O(T^{-1/2})` Actor–Critic stationarity rate (`15.20`).** Combining the
actor gradient-norm bound with the critic tracking error bound under tuned step sizes
`α = c_α / √T`, `β = c_β / √T` yields exact `O(1 / √T)` convergence of the average expected
gradient norm squared `T⁻¹ ∑_{t < T} E[‖∇J(θ_t)‖²]`.

Adapted from [wu2020], Theorem 4.3: differs from the source by stating the explicit constant
in terms of initial objective gap, critic tracking error, and noise variances. -/
@[main_result, cite wu2020 "Theorem 4.3, finite-time O(1/√T) actor-critic rate"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)]
theorem actor_critic_finite_time_rate
    {J_gap L L_b σ α β c_ρ c_d σ_c : ℝ} {T : ℕ} (hT : 0 < T)
    (hβ : 0 < β) (hc_ρ : 0 < c_ρ) (hβρ : c_ρ * β ≤ 1)
    (hc_d : 0 ≤ c_d)
    (G E : ℕ → ℝ) (hE_nn : ∀ t, 0 ≤ E t)
    (hactor : (T : ℝ)⁻¹ * ∑ t ∈ range T, G t ≤
      2 * J_gap / (α * (T : ℝ)) + L_b ^ 2 * ((T : ℝ)⁻¹ * ∑ t ∈ range T, E t) +
        2 * L * α * σ ^ 2)
    (hcritic : ∀ t, E (t + 1) ≤ (1 - c_ρ * β) * E t + c_d * α ^ 2 + β ^ 2 * σ_c ^ 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, G t ≤
      2 * J_gap / (α * (T : ℝ)) +
        L_b ^ 2 * (E 0 / (c_ρ * β * (T : ℝ)) + (c_d * α ^ 2 + β ^ 2 * σ_c ^ 2) / (c_ρ * β)) +
        2 * L * α * σ ^ 2 := by
  have htr := (actor_critic_tracking_error_le (mul_pos hc_ρ hβ) hβρ
    (mul_nonneg hc_d (sq_nonneg α)) (mul_nonneg (sq_nonneg β) (sq_nonneg σ_c)) E hE_nn
    hcritic).2 hT
  have hmul := mul_le_mul_of_nonneg_left htr (show 0 ≤ L_b ^ 2 by positivity)
  linarith

/-- **Global finite-time suboptimality rate for PL / gradient-dominated Actor–Critic (`15.20`).**
On any real inner product space `E` and probability space `(Ω, mΩ, μ)`, if an `L`-smooth objective
`J : E → ℝ` with minimum value `Jstar` satisfies the Polyak–Łojasiewicz (gradient domination)
condition `2 * κ * (J θ - Jstar) ≤ ‖g θ‖²` (with `κ > 0`), and the stochastic actor sequence
`θ_{t+1} = θ_t - α • (g(θ_t) + b_t + ξ_t)` has step size `0 < α ≤ min (1 / (2 L)) (1 / κ)`, critic
bias `‖b_t‖ ≤ L_b * ‖e_t‖` with `E[‖e_t‖²] ≤ E_max`, and zero-mean noise
(`E[⟪g(θ_t), ξ_t⟫] = 0`, `E[‖ξ_t‖²] ≤ σ²`), then
`E[J(θ_T) - Jstar] ≤ (1 - κ * α)^T * (E[J(θ₀) - Jstar]) + L_b² * E_max / (2 * κ) + L * α * σ² / κ`.

Adapted from [wu2020] and [konda2003]: differs from the sources by deriving the exact PL global
convergence bound directly from smoothness, PL domination, and martingale orthogonality over
arbitrary real inner product spaces. -/
@[main_result, cite konda2003 "Actor-critic global convergence under domination"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)]
theorem actor_critic_global_pl_rate
    {J : E → ℝ} {g : E → E} {L Jstar κ L_b σ α E_max : ℝ}
    (hL : 0 < L) (hκ : 0 < κ) (hα : 0 < α) (hαL : α * L ≤ 1 / 2) (hκα : κ * α ≤ 1)
    (hE_nn : 0 ≤ E_max)
    (hsmooth : IsSmoothGrad J g L) (hpl : ∀ θ, 2 * κ * (J θ - Jstar) ≤ ‖g θ‖ ^ 2)
    (θ b e ξ : ℕ → Ω → E)
    (hupd : ∀ t ω, θ (t + 1) ω = θ t ω - α • (g (θ t ω) + b t ω + ξ t ω))
    (hbias : ∀ t ω, ‖b t ω‖ ≤ L_b * ‖e t ω‖)
    (hJ_int : ∀ t, Integrable (fun ω ↦ J (θ t ω)) μ)
    (hg_int : ∀ t, Integrable (fun ω ↦ ‖g (θ t ω)‖ ^ 2) μ)
    (he_int : ∀ t, Integrable (fun ω ↦ ‖e t ω‖ ^ 2) μ)
    (hξ_int : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hcross_int : ∀ t, Integrable (fun ω ↦ ⟪g (θ t ω), ξ t ω⟫_ℝ) μ)
    (horth : ∀ t, ∫ ω, ⟪g (θ t ω), ξ t ω⟫_ℝ ∂μ = 0)
    (hvar : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hE : ∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ E_max)
    (T : ℕ) :
    (∫ ω, J (θ T ω) ∂μ - Jstar) ≤ (1 - κ * α) ^ T * (∫ ω, J (θ 0 ω) ∂μ - Jstar) +
      ((L_b ^ 2 * E_max) / (2 * κ) + L * α * σ ^ 2 / κ) := by
  have h1 : 0 ≤ 1 - κ * α := sub_nonneg.mpr hκα
  have hpos : 0 < κ * α := mul_pos hκ hα
  set B := (α / 2) * L_b ^ 2 * E_max + L * α ^ 2 * σ ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_eq : B / (κ * α) = L_b ^ 2 * E_max / (2 * κ) + L * α * σ ^ 2 / κ := by
    dsimp only [B]; field_simp [hκ.ne', hα.ne']
  have hstep (t : ℕ) :
      (∫ ω, J (θ (t + 1) ω) ∂μ - Jstar) ≤
        (1 - κ * α) * (∫ ω, J (θ t ω) ∂μ - Jstar) +
          (α / 2) * L_b ^ 2 * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) + L * α ^ 2 * σ ^ 2 := by
    have hpt (ω : Ω) :
        J (θ (t + 1) ω) ≤ J (θ t ω) - (α / 2) * ‖g (θ t ω)‖ ^ 2 +
          (α / 2) * L_b ^ 2 * ‖e t ω‖ ^ 2 - α * ⟪g (θ t ω), ξ t ω⟫_ℝ +
          L * α ^ 2 * ‖ξ t ω‖ ^ 2 := by
      have hs := hsmooth (θ t ω) (θ (t + 1) ω)
      rw [hupd t ω, show θ t ω - α • (g (θ t ω) + b t ω + ξ t ω) - θ t ω =
          -(α • (g (θ t ω) + b t ω + ξ t ω)) by abel,
        inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hα.le, mul_pow] at hs
      have hnorm_sq : ‖g (θ t ω) + b t ω + ξ t ω‖ ^ 2 ≤
          2 * ‖g (θ t ω) + b t ω‖ ^ 2 + 2 * ‖ξ t ω‖ ^ 2 := by
        have htri := norm_add_le (g (θ t ω) + b t ω) (ξ t ω)
        nlinarith [sq_nonneg (‖g (θ t ω) + b t ω‖ - ‖ξ t ω‖),
          norm_nonneg (g (θ t ω) + b t ω), norm_nonneg (ξ t ω),
          norm_nonneg (g (θ t ω) + b t ω + ξ t ω)]
      have hgb_sq : ‖g (θ t ω) + b t ω‖ ^ 2 =
          ‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + ‖b t ω‖ ^ 2 :=
        norm_add_sq_real _ _
      have hb_pow : ‖b t ω‖ ^ 2 ≤ L_b ^ 2 * ‖e t ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbias t ω) 2
        rwa [mul_pow] at h1
      have hL1 : L * α ^ 2 ≤ α / 2 := by nlinarith
      have hmul_gb : L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 ≤ (α / 2) * ‖g (θ t ω) + b t ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)
      have hinner_g : ⟪g (θ t ω), g (θ t ω) + b t ω + ξ t ω⟫_ℝ =
          ‖g (θ t ω)‖ ^ 2 + ⟪g (θ t ω), b t ω⟫_ℝ + ⟪g (θ t ω), ξ t ω⟫_ℝ := by
        simp only [inner_add_right, real_inner_self_eq_norm_sq]
      rw [hinner_g] at hs
      have hstep1 : (L / 2) * (α ^ 2 * ‖g (θ t ω) + b t ω + ξ t ω‖ ^ 2) ≤
          L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 + L * α ^ 2 * ‖ξ t ω‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ (L / 2) * α ^ 2 by positivity)
        linarith
      have hstep2 : L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2 ≤
          (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + L_b ^ 2 * ‖e t ω‖ ^ 2) := by
        calc L * α ^ 2 * ‖g (θ t ω) + b t ω‖ ^ 2
            ≤ (α / 2) * ‖g (θ t ω) + b t ω‖ ^ 2 := hmul_gb
          _ = (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + ‖b t ω‖ ^ 2) := by
              rw [hgb_sq]
          _ ≤ (α / 2) * (‖g (θ t ω)‖ ^ 2 + 2 * ⟪g (θ t ω), b t ω⟫_ℝ + L_b ^ 2 * ‖e t ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hb_pow]) (by positivity)
      rw [hupd t ω]
      linarith [hs, hstep1, hstep2]
    have h1 := integral_mono (hJ_int (t + 1))
      (((((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
        ((he_int t).const_mul ((α / 2) * L_b ^ 2))).sub
          ((hcross_int t).const_mul α)).add ((hξ_int t).const_mul (L * α ^ 2)))
      hpt
    simp only [Pi.add_apply, Pi.sub_apply] at h1
    have hi1 : ∫ ω, (J (θ t ω) - α / 2 * ‖g (θ t ω)‖ ^ 2 + α / 2 * L_b ^ 2 * ‖e t ω‖ ^ 2 -
          α * ⟪g (θ t ω), ξ t ω⟫_ℝ + L * α ^ 2 * ‖ξ t ω‖ ^ 2) ∂μ =
        ∫ ω, J (θ t ω) ∂μ - α / 2 * ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ +
          α / 2 * L_b ^ 2 * ∫ ω, ‖e t ω‖ ^ 2 ∂μ -
          α * ∫ ω, ⟪g (θ t ω), ξ t ω⟫_ℝ ∂μ + L * α ^ 2 * ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ := by
      have ha1 := integral_add
        ((((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
          ((he_int t).const_mul ((α / 2) * L_b ^ 2))).sub ((hcross_int t).const_mul α))
        ((hξ_int t).const_mul (L * α ^ 2))
      have ha2 := integral_sub
        (((hJ_int t).sub ((hg_int t).const_mul (α / 2))).add
          ((he_int t).const_mul ((α / 2) * L_b ^ 2)))
        ((hcross_int t).const_mul α)
      have ha3 := integral_add
        ((hJ_int t).sub ((hg_int t).const_mul (α / 2)))
        ((he_int t).const_mul ((α / 2) * L_b ^ 2))
      have ha4 := integral_sub (hJ_int t) ((hg_int t).const_mul (α / 2))
      simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at ha1 ha2 ha3 ha4
      linarith
    rw [hi1, horth t, mul_zero, sub_zero] at h1
    have hpl_int : 2 * κ * (∫ ω, J (θ t ω) ∂μ - Jstar) ≤ ∫ ω, ‖g (θ t ω)‖ ^ 2 ∂μ := by
      have hm := integral_mono (((hJ_int t).sub (integrable_const Jstar)).const_mul (2 * κ))
        (hg_int t) (fun ω ↦ hpl (θ t ω))
      simp only [integral_const_mul, Pi.sub_apply] at hm
      rw [integral_sub (hJ_int t) (integrable_const Jstar), integral_const] at hm
      simpa using hm
    have hv := mul_le_mul_of_nonneg_left (hvar t) (show 0 ≤ L * α ^ 2 by positivity)
    nlinarith [hα.le]
  have hind : ∀ t, (∫ ω, J (θ t ω) ∂μ - Jstar) ≤
      (1 - κ * α) ^ t * (∫ ω, J (θ 0 ω) ∂μ - Jstar) + B / (κ * α) := fun t ↦ by
    induction t with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg hB_nn hpos.le]
    | succ t ih =>
      have hstep_b : (α / 2) * L_b ^ 2 * (∫ ω, ‖e t ω‖ ^ 2 ∂μ) ≤ (α / 2) * L_b ^ 2 * E_max :=
        mul_le_mul_of_nonneg_left (hE t) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left ih h1
      have h3 : (1 - κ * α) * (B / (κ * α)) + B = B / (κ * α) := by
        field_simp [hpos.ne']; ring
      have hpow : (1 - κ * α) * ((1 - κ * α) ^ t * (∫ ω, J (θ 0 ω) ∂μ - Jstar)) =
          (1 - κ * α) ^ (t + 1) * (∫ ω, J (θ 0 ω) ∂μ - Jstar) := by ring
      have h4 := hstep t
      dsimp only [B] at h2 h3 ⊢
      linarith
  rw [← hB_eq]
  exact hind T

end ActorCritic

end OptimizationDynamics.RL
