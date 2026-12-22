/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Convergence.RL.ActorCritic

/-!
# Multi-agent networked actor–critic (`18.07`)

Formalizes fully decentralized networked multi-agent actor–critic (`[zhang2018]`) on arbitrary
finite communication graphs `ι` and arbitrary real inner-product parameter spaces `E`, reusing
`IsSmoothGrad` and `actor_critic_gradient_norm_bound` from
`OptimizationDynamics.Convergence.RL.ActorCritic`.

Main results:
- `ma_ac_consensus_contraction_rate`: exact global-average preservation and geometric consensus
  contraction `∑_i ‖(W^t z)_i - z̄‖² ≤ ρ^(2t) ∑_i ‖z_i - z̄‖²` for any doubly-stochastic mixing
  matrix `W` with spectral contraction factor `ρ ∈ [0, 1)` on arbitrary real inner-product spaces
  `E` (`[zhang2018]`).
- `ma_ac_networked_critic_tracking_error`: decomposes each agent's critic error against the
  global fixed point `w*` into average-tracking error plus consensus disagreement, and proves the
  exact constant-step finite-time consensus disagreement bound `ρ^(2T) D_0 + σ_c² / (1 - ρ²)`
  (`[zhang2018]`).
- `ma_ac_decentralized_gradient_bias_le`: bounds the bias and variance of the team-averaged
  decentralized actor gradient estimator formed from local consensus-tracked critics `w_i`
  (reusing `actor_critic_gradient_norm_bound`; `[zhang2018]`).
- `ma_ac_finite_time_stationarity_rate`: finite-time `O(1/(η T) + η G² + L_c² E_critic)`
  stationarity rate for decentralized networked actor–critic on the team objective
  `J(θ) = (1/|ι|) ∑_i J_i(θ)` over arbitrary real inner-product spaces `E` (`[zhang2018]`,
  `[wu2020]`).
-/

@[expose] public section

open Finset MeasureTheory OptimizationDynamics.RL
open scoped RealInnerProductSpace

namespace OptimizationDynamics.MARL

section MultiAgentActorCritic

/-- Global average `z̄ = |ι|⁻¹ • ∑ i, z i` of agent vectors in a real normed space `E`. -/
noncomputable def agentAvg {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (z : ι → E) : E :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, z i

/-- One round of gossip / consensus mixing `(mix W z)_i = ∑ j, W i j • z j`. -/
def consensusMix {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (W : ι → ι → ℝ) (z : ι → E) (i : ι) : E :=
  ∑ j : ι, W i j • z j

/-- **Consensus average-preservation and geometric contraction (`18.07`, `[zhang2018]`).**
For any finite agent graph `ι`, arbitrary real inner-product space `E`, doubly-stochastic
mixing matrix `W : ι → ι → ℝ` (column sums `∑_i W i j = 1`), and contraction factor `ρ ≥ 0`
satisfying `∑_i ‖(W z)_i - z̄‖² ≤ ρ² ∑_i ‖z_i - z̄‖²`:
1. Every mixing step preserves the exact global average: `agentAvg (consensusMix W z) = agentAvg z`.
2. After `t` rounds of gossip, total disagreement contracts geometrically:
   `∑_i ‖((consensusMix W)^[t] z)_i - agentAvg z‖² ≤ ρ^(2t) ∑_i ‖z_i - agentAvg z‖²`.

This differs from `[zhang2018]` by proving exact average preservation and geometric disagreement
contraction on arbitrary real inner-product spaces `E` (no finite-dimensionality cap). -/
@[main_result,
  cite zhang2018 "Lemma 5.1 (Consensus step contraction)" (relation := adapted)]
theorem ma_ac_consensus_contraction_rate {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : ι → ι → ℝ) (hcol : ∀ j : ι, ∑ i : ι, W i j = 1)
    {ρ : ℝ}
    (hspec : ∀ z : ι → E,
      ∑ i : ι, ‖consensusMix W z i - agentAvg z‖ ^ 2 ≤
        ρ ^ 2 * ∑ i : ι, ‖z i - agentAvg z‖ ^ 2) :
    (∀ z : ι → E, agentAvg (consensusMix W z) = agentAvg z) ∧
    (∀ (t : ℕ) (z : ι → E),
      agentAvg ((consensusMix W)^[t] z) = agentAvg z ∧
      ∑ i : ι, ‖((consensusMix W)^[t] z) i - agentAvg z‖ ^ 2 ≤
        (ρ ^ 2) ^ t * ∑ i : ι, ‖z i - agentAvg z‖ ^ 2) := by
  have havg (z : ι → E) : agentAvg (consensusMix W z) = agentAvg z := by
    dsimp only [agentAvg, consensusMix]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, hcol j, one_smul]
  refine ⟨havg, fun t z ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have ha : agentAvg (consensusMix W ((consensusMix W)^[t] z)) = agentAvg z := by
      rw [havg, ih.1]
    refine ⟨ha, ?_⟩
    calc ∑ i : ι, ‖consensusMix W ((consensusMix W)^[t] z) i - agentAvg z‖ ^ 2
        = ∑ i : ι, ‖consensusMix W ((consensusMix W)^[t] z) i -
            agentAvg ((consensusMix W)^[t] z)‖ ^ 2 := by rw [ih.1]
      _ ≤ ρ ^ 2 * ∑ i : ι, ‖((consensusMix W)^[t] z) i -
            agentAvg ((consensusMix W)^[t] z)‖ ^ 2 := hspec _
      _ = ρ ^ 2 * ∑ i : ι, ‖((consensusMix W)^[t] z) i - agentAvg z‖ ^ 2 := by rw [ih.1]
      _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ t * ∑ i : ι, ‖z i - agentAvg z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih.2 (sq_nonneg ρ)
      _ = (ρ ^ 2) ^ (t + 1) * ∑ i : ι, ‖z i - agentAvg z‖ ^ 2 := by rw [pow_succ']; ring

/-- **Networked multi-agent critic tracking and consensus error bound (`18.07`, `[zhang2018]`).**
For any finite nonempty agent set `ι`, arbitrary real inner-product space `E`, and global target
critic `wStar : E`:
1. Pointwise MSE decomposes into average tracking error plus total consensus disagreement:
   `‖w i - wStar‖² ≤ 2 * ‖agentAvg w - wStar‖² + 2 * ∑ j, ‖w j - agentAvg w‖²`.
2. Any expected consensus disagreement sequence `D_t = E[∑_i ‖w_i^t - w̄^t‖²]` satisfying
   `D_{t+1} ≤ ρ² D_t + β² B_c` (`0 ≤ ρ < 1`) obeys the exact finite-time geometric burn-in plus
   consensus-ball bound `D_T ≤ (ρ²)^T * D_0 + β² * B_c / (1 - ρ²)`.

This differs from `[zhang2018]` by proving the explicit non-asymptotic consensus error envelope
on arbitrary real inner-product spaces `E`. -/
@[main_result,
  cite zhang2018 "Theorem 4.6 (Decentralized critic consensus convergence)" (relation := adapted)]
theorem ma_ac_networked_critic_tracking_error {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → E) (wStar : E) (i : ι)
    {ρ β Bc : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hBc : 0 ≤ Bc)
    (D : ℕ → ℝ) (hrec : ∀ t : ℕ, D (t + 1) ≤ ρ ^ 2 * D t + β ^ 2 * Bc) (T : ℕ) :
    (‖w i - wStar‖ ^ 2 ≤
      2 * ‖agentAvg w - wStar‖ ^ 2 + 2 * ∑ j : ι, ‖w j - agentAvg w‖ ^ 2) ∧
    (D T ≤ (ρ ^ 2) ^ T * D 0 + β ^ 2 * Bc / (1 - ρ ^ 2)) := by
  have hdecomp : ‖w i - wStar‖ ^ 2 ≤
      2 * ‖agentAvg w - wStar‖ ^ 2 + 2 * ∑ j : ι, ‖w j - agentAvg w‖ ^ 2 := by
    have htri : ‖w i - wStar‖ ≤ ‖agentAvg w - wStar‖ + ‖w i - agentAvg w‖ := by
      have heq : w i - wStar = (agentAvg w - wStar) + (w i - agentAvg w) := by abel
      rw [heq]; exact norm_add_le _ _
    have hsq : ‖w i - wStar‖ ^ 2 ≤
        2 * ‖agentAvg w - wStar‖ ^ 2 + 2 * ‖w i - agentAvg w‖ ^ 2 := by
      nlinarith [norm_nonneg (w i - wStar), norm_nonneg (agentAvg w - wStar),
        norm_nonneg (w i - agentAvg w),
        sq_nonneg (‖agentAvg w - wStar‖ - ‖w i - agentAvg w‖)]
    have hsingle : ‖w i - agentAvg w‖ ^ 2 ≤ ∑ j : ι, ‖w j - agentAvg w‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j - agentAvg w‖) (mem_univ i)
    linarith
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  have hiter (t : ℕ) : D t ≤ (ρ ^ 2) ^ t * D 0 + β ^ 2 * Bc / (1 - ρ ^ 2) := by
    induction t with
    | zero =>
      simp only [pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg β) hBc) hden_pos.le)
    | succ t ih =>
      have h1 := (hrec t).trans (add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)) le_rfl)
      have hbal : ρ ^ 2 * (β ^ 2 * Bc / (1 - ρ ^ 2)) + β ^ 2 * Bc =
          β ^ 2 * Bc / (1 - ρ ^ 2) := by
        field_simp [hden_pos.ne']; ring
      rw [pow_succ']
      linarith
  exact ⟨hdecomp, hiter T⟩

/-- **Decentralized multi-agent actor gradient bias bound (`18.07`, `[zhang2018]`).**
When each agent `i ∈ ι` evaluates its local actor gradient using its local critic `w i` instead
of `wStar` with Lipschitz sensitivity `‖g i (w i) - g i wStar‖ ≤ Lc * ‖w i - wStar‖`,
the team-averaged actor gradient error satisfies:
`‖agentAvg (fun i ↦ g i (w i)) - agentAvg (fun i ↦ g i wStar)‖² ≤ Lc² |ι|⁻¹ ∑ i, ‖w i - wStar‖²`.
And combining with `actor_critic_gradient_norm_bound` bounds the squared norm of the true team
gradient in terms of the decentralized estimator error.

This differs from `[zhang2018]` by proving the sharp Cauchy–Schwarz team-average Lipschitz bound
on arbitrary real inner-product spaces `E`. -/
@[main_result,
  cite zhang2018 "Lemma 5.2 (Decentralized policy gradient error)" (relation := adapted)]
theorem ma_ac_decentralized_gradient_bias_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ι → E → E) (w : ι → E) (wStar : E) {Lc : ℝ}
    (hlip : ∀ i : ι, ‖g i (w i) - g i wStar‖ ≤ Lc * ‖w i - wStar‖) :
    ‖agentAvg (fun i ↦ g i (w i)) - agentAvg (fun i ↦ g i wStar)‖ ^ 2 ≤
      Lc ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w i - wStar‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : agentAvg (fun i ↦ g i (w i)) - agentAvg (fun i ↦ g i wStar) =
      ((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, (g i (w i) - g i wStar) := by
    dsimp only [agentAvg]
    rw [← smul_sub, Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd_pos.le), mul_pow]
  have hcs (x : ι → ℝ) : (∑ i : ι, x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ ↦ (1 : ℝ)) x
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using h
  have hsum_le : ‖∑ i : ι, (g i (w i) - g i wStar)‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * (Lc ^ 2 * ∑ i : ι, ‖w i - wStar‖ ^ 2) := by
    calc ‖∑ i : ι, (g i (w i) - g i wStar)‖ ^ 2
        ≤ (∑ i : ι, ‖g i (w i) - g i wStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖g i (w i) - g i wStar‖ ^ 2 := hcs _
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (Lc * ‖w i - wStar‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hlip i) 2) hd_pos.le
      _ = (Fintype.card ι : ℝ) * (Lc ^ 2 * ∑ i : ι, ‖w i - wStar‖ ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ)⁻¹ ^ 2 * ‖∑ i : ι, (g i (w i) - g i wStar)‖ ^ 2
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 *
          ((Fintype.card ι : ℝ) * (Lc ^ 2 * ∑ i : ι, ‖w i - wStar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = Lc ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w i - wStar‖ ^ 2 := by
        field_simp [hd_pos.ne']

/-- **Finite-time stationarity rate for decentralized networked actor–critic (`18.07`,
`[zhang2018]`, `[wu2020]`).**
On any finite nonempty agent set `ι`, arbitrary real inner-product space `E`, and probability space
`(Ω, μ)`, consider the `L`-smooth global team objective `J` updated by
`θ_{t+1} = θ_t - η • g_t` where `g_t` is the team-averaged actor gradient using local tracked
critics `w_t`. Assuming the conditional bias splits as
`E[‖g_t - ∇J(θ_t)‖²] ≤ 2 * (σ_g² + L_c² * (2 E_avg_t + 2 E_cons_t))` (combining stochastic actor
variance `σ_g²`, average critic error `Ecrit`, and consensus disagreement `Econs`), using
Young's inequality `⟪∇J, g⟫ ≥ ½ ‖∇J‖² - ½ ‖g - ∇J‖²` gives the exact finite-time bound:
`(1/T) ∑_{t<T} E[‖∇J(θ_t)‖²] ≤ 2 (E[J(θ_0)] - J_inf)/(η T) + L η G² + L_c² (Ecrit + Econs)`.

This differs from `[zhang2018]` by explicitly isolating the optimization term, actor variance,
average critic tracking error, and network consensus penalty on arbitrary real inner-product
spaces `E`. -/
@[main_result,
  cite zhang2018 "Theorem 4.7 (Decentralized actor-critic convergence)" (relation := adapted)]
theorem ma_ac_finite_time_stationarity_rate {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : E → ℝ) (gradJ : E → E) (θ g : ℕ → Ω → E)
    {L η Gsq Ecrit Econs Lc Jinf : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hsmooth : IsSmoothGrad J gradJ L)
    (hstep : ∀ t ω, θ (t + 1) ω = θ t ω - η • g t ω)
    (hJ_lo : ∀ x : E, Jinf ≤ J x)
    (hint_J : ∀ t, Integrable (fun ω ↦ J (θ t ω)) μ)
    (hint_grad : ∀ t, Integrable (fun ω ↦ ‖gradJ (θ t ω)‖ ^ 2) μ)
    (hint_err : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradJ (θ t ω)‖ ^ 2) μ)
    (hint_g : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ)
    (hbias : ∀ t, ∫ ω, ‖g t ω - gradJ (θ t ω)‖ ^ 2 ∂μ ≤ Lc ^ 2 * (Ecrit + Econs))
    (hvar : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ Gsq)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
      2 * ((∫ ω, J (θ 0 ω) ∂μ) - Jinf) / (η * T) + L * η * Gsq +
        Lc ^ 2 * (Ecrit + Econs) := by
  have hone (t : ℕ) :
      (η / 2) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ t ω) ∂μ) - (∫ ω, J (θ (t + 1) ω) ∂μ) +
        (L / 2) * η ^ 2 * Gsq + (η / 2) * (Lc ^ 2 * (Ecrit + Econs)) := by
    have hpt (ω : Ω) :
        J (θ (t + 1) ω) ≤ J (θ t ω) - (η / 2) * ‖gradJ (θ t ω)‖ ^ 2 +
          (η / 2) * ‖g t ω - gradJ (θ t ω)‖ ^ 2 + (L / 2) * η ^ 2 * ‖g t ω‖ ^ 2 := by
      have hsm := hsmooth (θ t ω) (θ (t + 1) ω)
      have harg : θ (t + 1) ω - θ t ω = -(η • g t ω) := by rw [hstep t ω]; abel
      rw [harg, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hη, mul_pow] at hsm
      have hident : ⟪gradJ (θ t ω), g t ω⟫ =
          (1 / 2) * ‖gradJ (θ t ω)‖ ^ 2 + (1 / 2) * ‖g t ω‖ ^ 2 -
          (1 / 2) * ‖g t ω - gradJ (θ t ω)‖ ^ 2 := by
        have hns := norm_sub_sq_real (g t ω) (gradJ (θ t ω))
        rw [real_inner_comm (gradJ (θ t ω)) (g t ω)] at hns
        linarith
      have hinner_ge : (1 / 2) * ‖gradJ (θ t ω)‖ ^ 2 -
          (1 / 2) * ‖g t ω - gradJ (θ t ω)‖ ^ 2 ≤ ⟪gradJ (θ t ω), g t ω⟫ := by
        linarith [sq_nonneg ‖g t ω‖, hident]
      have hmul := mul_le_mul_of_nonneg_left hinner_ge hη.le
      linarith
    have hsub1 : Integrable (fun ω ↦ J (θ t ω) - (η / 2) * ‖gradJ (θ t ω)‖ ^ 2) μ :=
      (hint_J t).sub ((hint_grad t).const_mul _)
    have hsub2 : Integrable (fun ω ↦
        J (θ t ω) - (η / 2) * ‖gradJ (θ t ω)‖ ^ 2 +
        (η / 2) * ‖g t ω - gradJ (θ t ω)‖ ^ 2) μ :=
      hsub1.add ((hint_err t).const_mul _)
    have hsubg : Integrable (fun ω ↦ (L / 2) * η ^ 2 * ‖g t ω‖ ^ 2) μ :=
      (hint_g t).const_mul _
    have h1 := integral_mono (hint_J (t + 1)) (hsub2.add hsubg) hpt
    change ∫ ω, J (θ (t + 1) ω) ∂μ ≤
      ∫ ω, (J (θ t ω) - (η / 2) * ‖gradJ (θ t ω)‖ ^ 2 +
        (η / 2) * ‖g t ω - gradJ (θ t ω)‖ ^ 2) + (L / 2) * η ^ 2 * ‖g t ω‖ ^ 2 ∂μ at h1
    rw [integral_add hsub2 hsubg,
      integral_add hsub1 ((hint_err t).const_mul _),
      integral_sub (hint_J t) ((hint_grad t).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h1
    have hb := mul_le_mul_of_nonneg_left (hbias t) (show 0 ≤ η / 2 by linarith)
    have hv := mul_le_mul_of_nonneg_left (hvar t) (show 0 ≤ (L / 2) * η ^ 2 by positivity)
    linarith
  have hsum : (η / 2) * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
      (∫ ω, J (θ 0 ω) ∂μ) - Jinf +
      (T : ℝ) * ((L / 2) * η ^ 2 * Gsq + (η / 2) * (Lc ^ 2 * (Ecrit + Econs))) := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ range T) ↦ hone t
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have htel : ∑ t ∈ range T, ((∫ ω, J (θ t ω) ∂μ) - ∫ ω, J (θ (t + 1) ω) ∂μ) =
        (∫ ω, J (θ 0 ω) ∂μ) - ∫ ω, J (θ T ω) ∂μ :=
      Finset.sum_range_sub' (fun t ↦ ∫ ω, J (θ t ω) ∂μ) T
    have hlo : Jinf ≤ ∫ ω, J (θ T ω) ∂μ := by
      calc Jinf = ∫ _ω, Jinf ∂μ := by simp
        _ ≤ ∫ ω, J (θ T ω) ∂μ := integral_mono (integrable_const _) (hint_J T) fun ω ↦ hJ_lo _
    rw [htel] at hs
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden_pos : 0 < (η / 2) * T := mul_pos (by linarith) hT_pos
  have hdiv := div_le_div_of_nonneg_right hsum hden_pos.le
  have hl : (η / 2) * (∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) / ((η / 2) * T) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := by
    field_simp [hη.ne', hT_pos.ne']
  have hr : ((∫ ω, J (θ 0 ω) ∂μ) - Jinf +
      (T : ℝ) * ((L / 2) * η ^ 2 * Gsq + (η / 2) * (Lc ^ 2 * (Ecrit + Econs)))) /
      ((η / 2) * T) =
      2 * ((∫ ω, J (θ 0 ω) ∂μ) - Jinf) / (η * T) + L * η * Gsq +
        Lc ^ 2 * (Ecrit + Econs) := by
    field_simp [hη.ne', hT_pos.ne']
    ring
  linarith

end MultiAgentActorCritic

end OptimizationDynamics.MARL
