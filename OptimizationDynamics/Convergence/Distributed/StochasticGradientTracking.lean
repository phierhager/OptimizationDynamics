/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Sequences.Recurrence
public import OptimizationDynamics.Distributed.GradientHelpers
public import OptimizationDynamics.Probability.OracleNoise
import OptimizationDynamics.Convergence.Distributed.GradientTracking

/-!
# Stochastic Gradient Tracking (`21.09`)

Proves expected linear-to-neighborhood convergence with exact `|V|` linear worker speedup for
Decentralized Stochastic Gradient Tracking (`DSGT`, `[pu2021]`, Theorem 1) over an arbitrary
probability space `(Ω, ℙ)` and arbitrary real Hilbert space `H`:

* `IsDSGT`: trajectory predicate for `DSGT` with mixing matrix `W`, stepsize `α`, local gradients
  `F`, and oracle noise `ξ`.
* `stochastic_gradient_tracking_expected_convergence` (`[pu2021]`, Theorem 1): derives the
  Bochner-integral three-term Lyapunov contraction from `IsCenteredOracleNoise`, per-worker second
  moments `σ²`, and pairwise uncorrelated inter-agent noise, giving the exact leading variance
  term `4 α σ² / (μ |V|)`.
-/

@[expose] public section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace OptimizationDynamics.Convergence.Distributed

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma dsgt_mix_sub_avg {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) (z d : V → H) (α : ℝ)
    (hz_sum : ∑ i : V, d i = 0) :
    consensusEnergy (fun i ↦ mixVec W z i + α • d i) ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy z +
        (2 / (1 - ρ ^ 2)) * α ^ 2 * ∑ i : V, ‖d i‖ ^ 2 := by
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have havg : avgVec (fun i ↦ mixVec W z i + α • d i) = avgVec z := by
    simp only [avgVec, Finset.sum_add_distrib, ← Finset.smul_sum, hz_sum, smul_zero, add_zero]
    exact avgVec_mixVec hW.col_sum z
  have hη_pos : 0 < (1 - ρ ^ 2) / (1 + ρ ^ 2) := by positivity
  have hterm (i : V) :
      ‖mixVec W z i + α • d i - avgVec z‖ ^ 2 ≤
        (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) * ‖mixVec W z i - avgVec (mixVec W z)‖ ^ 2 +
          (1 + ((1 - ρ ^ 2) / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ‖d i‖ ^ 2 := by
    have heq : mixVec W z i + α • d i - avgVec z =
        (mixVec W z i - avgVec (mixVec W z)) + α • d i := by
      rw [avgVec_mixVec hW.col_sum z]; abel
    rw [heq]
    have hy := young_add_sq (mixVec W z i - avgVec (mixVec W z)) (α • d i) hη_pos
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
    linarith
  have hsum : consensusEnergy (fun i ↦ mixVec W z i + α • d i) ≤
      (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) * consensusEnergy (mixVec W z) +
        (1 + ((1 - ρ ^ 2) / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ∑ i : V, ‖d i‖ ^ 2 := by
    simp only [consensusEnergy, havg]
    calc _ ≤ ∑ i : V, ((1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) * ‖mixVec W z i - avgVec (mixVec W z)‖ ^ 2 +
          (1 + ((1 - ρ ^ 2) / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ‖d i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc1 : (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    have h1 : 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
      field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg (1 - ρ ^ 2)]
  have hc2 : 1 + ((1 - ρ ^ 2) / (1 + ρ ^ 2))⁻¹ = 2 / (1 - ρ ^ 2) := by
    field_simp [hδ_pos.ne', show 1 + ρ ^ 2 ≠ 0 by positivity]; ring
  have hm1 := mul_le_mul_of_nonneg_left (hW.consensusEnergy_mixVec_le z)
    (show 0 ≤ 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) by positivity)
  have hm2 := mul_le_mul_of_nonneg_right hc1
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖z i - avgVec z‖)
  rw [hc2] at hsum
  dsimp only [consensusEnergy] at hm1 hm2 hsum ⊢
  nlinarith

private lemma tv_gt_hcy_next {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * (L : ℝ) ^ 2))
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let δ := 1 - ρ ^ 2
    let nxt := gradientTrackingStep W F α (x₀, y₀)
    let ex := ‖avgVec x₀ - xStar‖ ^ 2
    let cx := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
    let cy := (Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀
    (Fintype.card V : ℝ)⁻¹ * consensusEnergy nxt.2 ≤
      ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * cy +
        (24 * (L : ℝ) ^ 2 / δ) * cx + (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex := by
  intro δ nxt ex cx cy
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith [hρ_nn, hρ_lt]
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ_le1]
  have hx1 : nxt.1 = fun i ↦ mixVec W x₀ i - α • y₀ i := rfl
  have hy1 : nxt.2 = fun i ↦ mixVec W y₀ i + (F i (nxt.1 i) - F i (x₀ i)) := rfl
  let ΔF : V → H := fun i ↦ F i (nxt.1 i) - F i (x₀ i)
  let dF : V → H := fun i ↦ ΔF i - avgVec ΔF
  have hsub := dsgt_mix_sub_avg hW y₀ dF 1 (sum_sub_avgVec ΔF)
  have hshift : consensusEnergy nxt.2 =
      consensusEnergy (fun i ↦ mixVec W y₀ i + (1 : ℝ) • dF i) := by
    have havg_2 : avgVec nxt.2 = avgVec y₀ + avgVec ΔF := by
      rw [hy1]
      simp only [avgVec, Finset.sum_add_distrib, smul_add]
      congr 1; exact avgVec_mixVec hW.col_sum y₀
    have havg_r : avgVec (fun r ↦ mixVec W y₀ r + (1 : ℝ) • dF r) = avgVec y₀ := by
      have hsd : ∑ r : V, (1 : ℝ) • dF r = 0 := by
        simp only [one_smul]; exact sum_sub_avgVec ΔF
      simp only [avgVec, Finset.sum_add_distrib, hsd, add_zero]
      exact avgVec_mixVec hW.col_sum y₀
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvec : nxt.2 i - avgVec nxt.2 =
        (mixVec W y₀ i + (1 : ℝ) • dF i) - avgVec (fun r ↦ mixVec W y₀ r + (1 : ℝ) • dF r) := by
      have hi := congrArg (· i) hy1
      rw [havg_2, havg_r, one_smul, hi]; dsimp only [dF, ΔF]; abel
    rw [hvec]
  rw [← hshift] at hsub
  rw [one_pow, mul_one] at hsub
  have hmix_diff : ∑ i : V, ‖mixVec W x₀ i - x₀ i‖ ^ 2 ≤ 4 * consensusEnergy x₀ := by
    have h1 : ∀ i : V, mixVec W x₀ i - x₀ i =
        (mixVec W x₀ i - avgVec (mixVec W x₀)) - (x₀ i - avgVec x₀) := fun i ↦ by
      rw [avgVec_mixVec hW.col_sum]; abel
    have hterm (i : V) : ‖mixVec W x₀ i - x₀ i‖ ^ 2 ≤
        2 * ‖mixVec W x₀ i - avgVec (mixVec W x₀)‖ ^ 2 + 2 * ‖x₀ i - avgVec x₀‖ ^ 2 := by
      have hy := young_sub_sq (mixVec W x₀ i - avgVec (mixVec W x₀)) (x₀ i - avgVec x₀) one_pos
      rw [inv_one, ← h1 i] at hy
      linarith only [hy]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hce := hW.consensusEnergy_mixVec_le x₀
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ consensusEnergy x₀ :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖x₀ i - avgVec x₀‖
    have hce_le : consensusEnergy (mixVec W x₀) ≤ consensusEnergy x₀ := by
      have hm := mul_le_mul_of_nonneg_right hρ2 hnn
      linarith only [hce, hm]
    dsimp only [consensusEnergy] at hs hce_le ⊢
    linarith only [hs, hce_le]
  have havg_y_bd : ‖avgVec y₀‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex := by
    rw [havg_y0]
    have hy := young_add_sq (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀))
      (FAvg F (avgVec x₀) - FAvg F xStar) one_pos
    rw [show (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)) +
        (FAvg F (avgVec x₀) - FAvg F xStar) = avgVec (fun i ↦ F i (x₀ i)) by
      rw [hxStar]; abel, show (1 : ℝ) + 1 = 2 by norm_num, inv_one] at hy
    have h1 := norm_avg_grad_sub_sq_le hL x₀
    have h2 : ‖FAvg F (avgVec x₀) - FAvg F xStar‖ ^ 2 ≤ (L : ℝ) ^ 2 * ex := by
      have hl := (avg_lipschitzWith hL).dist_le_mul (avgVec x₀) xStar
      rw [dist_eq_norm, dist_eq_norm] at hl
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
      rw [mul_pow] at hsq; exact hsq
    have h1' : ‖avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)‖ ^ 2 ≤ (L : ℝ) ^ 2 * cx := by
      dsimp only [cx]; simpa only [mul_assoc] using h1
    dsimp only [ex] at h2 ⊢
    linarith only [hy, h1', h2]
  have hdx_sum : ∑ i : V, ‖nxt.1 i - x₀ i‖ ^ 2 ≤
      12 * consensusEnergy x₀ + 2 * α ^ 2 * consensusEnergy y₀ +
        4 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ex) := by
    have hs : ∑ i : V, ‖nxt.1 i - x₀ i‖ ^ 2 ≤
        ∑ i : V, (2 * ‖mixVec W x₀ i - x₀ i‖ ^ 2 + 2 * α ^ 2 * ‖y₀ i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : nxt.1 i - x₀ i = (mixVec W x₀ i - x₀ i) - α • y₀ i := by
        have hi : nxt.1 i = mixVec W x₀ i - α • y₀ i := congrArg (· i) hx1
        rw [hi, sub_right_comm]
      have hy := young_sub_sq (mixVec W x₀ i - x₀ i) (α • y₀ i) one_pos
      rw [inv_one, ← heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11] at hy
      have hassoc : 2 * (α ^ 2 * ‖y₀ i‖ ^ 2) = 2 * α ^ 2 * ‖y₀ i‖ ^ 2 := by ring
      linarith only [hy, hassoc]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hpyth := sum_norm_sub_eq_add y₀ (0 : H)
    simp only [sub_zero] at hpyth
    have h4L2 : 4 * (L : ℝ) ^ 2 * α ^ 2 ≤ 4 := by
      have h1 : (L : ℝ) * α ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_left hα_ub hL_pos.le
        have hμL_d : μ / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hμL
        have hrew : (L : ℝ) * (μ * δ ^ 2 / (64 * (L : ℝ) ^ 2)) =
            (μ / (L : ℝ)) * (δ ^ 2 / 64) := by field_simp [hL_pos.ne']
        have hm := mul_le_mul_of_nonneg_right hμL_d (show 0 ≤ δ ^ 2 / 64 by positivity)
        linarith only [h2, hrew, hm, hδ2_le1]
      have hsq : ((L : ℝ) * α) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hl : 4 * (L : ℝ) ^ 2 * α ^ 2 = 4 * ((L : ℝ) * α) ^ 2 := by ring
      linarith only [hsq, hl]
    have hce_nn : 0 ≤ consensusEnergy x₀ :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖x₀ i - avgVec x₀‖
    have hscaled_avg := mul_le_mul_of_nonneg_left havg_y_bd
      (show 0 ≤ 2 * α ^ 2 * (Fintype.card V : ℝ) by positivity)
    have hcancel : 2 * α ^ 2 * (Fintype.card V : ℝ) * (2 * (L : ℝ) ^ 2 * cx) =
        4 * (L : ℝ) ^ 2 * α ^ 2 * consensusEnergy x₀ := by
      dsimp only [cx]; field_simp [hn_pos.ne']; ring
    have hce_bd := mul_le_mul_of_nonneg_right h4L2 hce_nn
    have hp_scaled := congrArg (fun r : ℝ ↦ 2 * α ^ 2 * r) hpyth
    have hp_dist : 2 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec y₀‖ ^ 2 + consensusEnergy y₀) =
        2 * α ^ 2 * (Fintype.card V : ℝ) * ‖avgVec y₀‖ ^ 2 + 2 * α ^ 2 * consensusEnergy y₀ := by
      ring
    have havg_dist : 2 * α ^ 2 * (Fintype.card V : ℝ) *
        (2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex) =
        2 * α ^ 2 * (Fintype.card V : ℝ) * (2 * (L : ℝ) ^ 2 * cx) +
          4 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ex) := by ring
    linarith only [hs, hmix_diff, hp_scaled, hp_dist, hscaled_avg, havg_dist, hcancel, hce_bd]
  have hdF_bd : ∑ i : V, ‖dF i‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i : V, ‖nxt.1 i - x₀ i‖ ^ 2 := by
    calc ∑ i : V, ‖dF i‖ ^ 2
        ≤ ∑ i : V, ‖ΔF i‖ ^ 2 := consensusEnergy_le_sum_norm_sq ΔF
      _ ≤ ∑ i : V, ((L : ℝ) * ‖nxt.1 i - x₀ i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have h := (hL i).dist_le_mul (nxt.1 i) (x₀ i)
            rw [dist_eq_norm, dist_eq_norm] at h
            exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (L : ℝ) ^ 2 * ∑ i : V, ‖nxt.1 i - x₀ i‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_pow _ _ _
  have hd_all := hdF_bd.trans (mul_le_mul_of_nonneg_left hdx_sum (sq_nonneg _))
  have htot : consensusEnergy nxt.2 ≤
      (1 + ρ ^ 2) / 2 * consensusEnergy y₀ +
        2 / δ * ((L : ℝ) ^ 2 * (12 * consensusEnergy x₀ + 2 * α ^ 2 * consensusEnergy y₀ +
          4 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ex))) := by
    have hm := mul_le_mul_of_nonneg_left hd_all (show 0 ≤ 2 / δ by positivity)
    exact hsub.trans (add_le_add le_rfl hm)
  have hsc := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
  have hrhs_eq : (Fintype.card V : ℝ)⁻¹ *
      ((1 + ρ ^ 2) / 2 * consensusEnergy y₀ +
        2 / δ * ((L : ℝ) ^ 2 * (12 * consensusEnergy x₀ + 2 * α ^ 2 * consensusEnergy y₀ +
          4 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ex)))) =
      ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * cy +
        (24 * (L : ℝ) ^ 2 / δ) * cx + (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex := by
    dsimp only [cx, cy, δ]; field_simp [hn_pos.ne', hδ_pos.ne']; ring
  exact hsc.trans_eq hrhs_eq


section StochasticGradientTracking


variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Trajectory predicate for Decentralized Stochastic Gradient Tracking (`DSGT`, `[pu2021]`)
with mixing matrix `W`, constant stepsize `α`, local gradients `F`, and noise `ξ`. -/
def IsDSGT (W : Matrix V V ℝ) (α : ℝ) (F : V → H → H)
    (x y : ℕ → Ω → V → H) (ξ : ℕ → V → Ω → H) : Prop :=
  (∀ ω i, y 0 ω i = F i (x 0 ω i) + ξ 0 i ω) ∧
  (∀ k ω i, x (k + 1) ω i = mixVec W (x k ω) i - α • y k ω i) ∧
  (∀ k ω i, y (k + 1) ω i =
    mixVec W (y k ω) i + ((F i (x (k + 1) ω i) + ξ (k + 1) i ω) - (F i (x k ω i) + ξ k i ω)))

private lemma dsgt_avg_noise_var {ℙ : Measure Ω} {ξ : V → Ω → H} {σ : ℝ}
    (hL2 : ∀ i, MemLp (ξ i) 2 ℙ)
    (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ = 0) :
    Integrable (fun ω ↦ ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2) ℙ ∧
      ∫ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 ∂ℙ ≤ σ ^ 2 / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_mem : MemLp (fun ω ↦ avgVec (fun i ↦ ξ i ω)) 2 ℙ := by
    convert (memLp_finsetSum Finset.univ fun i _ ↦ hL2 i).const_smul (Fintype.card V : ℝ)⁻¹ using 1
    ext ω; simp [avgVec]
  have hint_pair : ∀ i j : V, Integrable (fun ω ↦ ⟪ξ i ω, ξ j ω⟫_ℝ) ℙ := fun i j ↦
    ((hL2 i).norm.integrable_mul (hL2 j).norm).mono'
      ((hL2 i).aestronglyMeasurable.inner (hL2 j).aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hexpand : ∀ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 =
      (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ⟪ξ i ω, ξ j ω⟫_ℝ := fun ω ↦ by
    simp only [avgVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  refine ⟨havg_mem.norm.integrable_sq, ?_⟩
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_pair i j]
  have hsum : ∑ i : V, ∫ ω, ∑ j : V, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ ≤ (Fintype.card V : ℝ) * σ ^ 2 := by
    calc ∑ i : V, ∫ ω, ∑ j : V, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ
        = ∑ i : V, ∑ j : V, ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_pair i j
      _ = ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single i]
            · simp_rw [real_inner_self_eq_norm_sq]
            · intro j _ hji; exact huncorr i j hji.symm
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _i : V, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (Fintype.card V : ℝ) * σ ^ 2 := by simp
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma dsgt_coeff_bounds {ρ μ L α : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (128 * L ^ 2)) :
    let δ := 1 - ρ ^ 2
    let β := 16 * L ^ 2 * α / (μ * δ)
    let γ := 128 * L ^ 2 * α ^ 3 / (μ * δ ^ 3)
    (1 - α * μ / 2) + γ * (32 * L ^ 4 * α ^ 2 / δ) ≤ 1 - α * μ / 4 ∧
      (3 * L ^ 2 / μ) * α + β * ((1 + ρ ^ 2) / 2) + γ * (64 * L ^ 2 / δ) ≤ (1 - α * μ / 4) * β ∧
      β * (2 * α ^ 2 / δ) + γ * ((1 + ρ ^ 2) / 2 + 8 * L ^ 2 * α ^ 2 / δ) ≤ (1 - α * μ / 4) * γ ∧
      0 ≤ 1 - α * μ / 4 := by
  intro δ β γ
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hmuL2 : μ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hL_pos)]; exact pow_le_pow_left₀ hμ.le hμL 2
  have hα_sq : α ^ 2 ≤ μ ^ 2 * δ ^ 4 / (128 ^ 2 * L ^ 4) := by
    refine (pow_le_pow_left₀ hα_pos.le hα_ub 2).trans_eq ?_; ring
  have hrate_4 : α * μ / 4 ≤ δ / 16 := by
    have hm := mul_le_mul_of_nonneg_right hα_ub (show 0 ≤ μ / 4 by positivity)
    have hrew : μ * δ ^ 2 / (128 * L ^ 2) * (μ / 4) =
        (μ ^ 2 / L ^ 2) * δ * (δ / 512) := by field_simp [hL_pos.ne']; ring
    have hf1 : (μ ^ 2 / L ^ 2) * δ ≤ 1 :=
      (mul_le_mul hmuL2 hδ_le1 hδ_pos.le zero_le_one).trans_eq (one_mul 1)
    have hf2 := mul_le_mul_of_nonneg_right hf1 (show 0 ≤ δ / 512 by positivity)
    linarith only [hm, hrew, hf2, hδ_pos]
  refine ⟨?_, ?_, ?_, by linarith only [hrate_4, hδ_le1]⟩
  · have hrew : γ * (32 * L ^ 4 * α ^ 2 / δ) =
        (4096 * L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4)) * (α * μ) := by
      dsimp only [γ, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
    have hα4 : α ^ 4 ≤ μ ^ 4 * δ ^ 8 / (128 ^ 4 * L ^ 8) := by
      rw [show α ^ 4 = (α ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg α) hα_sq 2).trans_eq (by ring)
    have hbd : 4096 * L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hα4
        (show 0 ≤ 4096 * L ^ 6 / (μ ^ 2 * δ ^ 4) by positivity)
      have halg : 4096 * L ^ 6 / (μ ^ 2 * δ ^ 4) * (μ ^ 4 * δ ^ 8 / (128 ^ 4 * L ^ 8)) =
          (μ ^ 2 / L ^ 2) * δ ^ 4 * (4096 / 128 ^ 4) := by
        field_simp [hμ.ne', hL_pos.ne', hδ_pos.ne']
      have hf1 : (μ ^ 2 / L ^ 2) * δ ^ 4 ≤ 1 :=
        (mul_le_mul hmuL2 (pow_le_one₀ hδ_pos.le hδ_le1) (by positivity) zero_le_one).trans_eq
          (one_mul 1)
      have hf2 := mul_le_mul_of_nonneg_right hf1 (show (0 : ℝ) ≤ 4096 / 128 ^ 4 by norm_num)
      have hlhs : 4096 * L ^ 6 / (μ ^ 2 * δ ^ 4) * α ^ 4 =
          4096 * L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) := by ring
      linarith only [hm, halg, hf2, hlhs]
    rw [hrew]
    linarith only [mul_le_mul_of_nonneg_right hbd (mul_pos hα_pos hμ).le]
  · have h1 : (3 * L ^ 2 / μ) * α = β * (3 * δ / 16) := by
      dsimp only [β, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']
    have h2 : γ * (64 * L ^ 2 / δ) ≤ β * (δ / 16) := by
      have heq : γ * (64 * L ^ 2 / δ) = β * (512 * L ^ 2 * α ^ 2 / δ ^ 3) := by
        dsimp only [β, γ, δ]; field_simp [hμ.ne', hδ_pos.ne']; ring
      have hbd : 512 * L ^ 2 * α ^ 2 / δ ^ 3 ≤ δ / 16 := by
        have hm := mul_le_mul_of_nonneg_left hα_sq (show 0 ≤ 512 * L ^ 2 / δ ^ 3 by positivity)
        have halg : 512 * L ^ 2 / δ ^ 3 * (μ ^ 2 * δ ^ 4 / (128 ^ 2 * L ^ 4)) =
            (μ ^ 2 / L ^ 2) * (512 / 128 ^ 2 * δ) := by
          field_simp [hL_pos.ne', hδ_pos.ne']
        have hf2 := mul_le_mul_of_nonneg_right hmuL2 (show 0 ≤ 512 / 128 ^ 2 * δ by positivity)
        have hlhs : 512 * L ^ 2 / δ ^ 3 * α ^ 2 = 512 * L ^ 2 * α ^ 2 / δ ^ 3 := by ring
        linarith only [hm, halg, hf2, hlhs, hδ_pos]
      rw [heq]; exact mul_le_mul_of_nonneg_left hbd hβ_pos.le
    have h3 : β * (α * μ / 4) ≤ β * (δ / 16) := mul_le_mul_of_nonneg_left hrate_4 hβ_pos.le
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf, h1]
    have halg : β * (3 * δ / 16) + β * (1 - δ / 2) + β * (δ / 16) + β * (δ / 16) =
        β - β * (3 * δ / 16) := by ring
    have hdist_r : (1 - α * μ / 4) * β = β - β * (α * μ / 4) := by ring
    have hnn : 0 ≤ β * (3 * δ / 16) := by positivity
    linarith only [h2, h3, halg, hdist_r, hnn]
  · have h1 : β * (2 * α ^ 2 / δ) = γ * (δ / 4) := by
      dsimp only [β, γ, δ]; field_simp [hμ.ne', hδ_pos.ne']; ring
    have h2 : 8 * L ^ 2 * α ^ 2 / δ ≤ δ / 8 := by
      have hm := mul_le_mul_of_nonneg_left hα_sq (show 0 ≤ 8 * L ^ 2 / δ by positivity)
      have halg : 8 * L ^ 2 / δ * (μ ^ 2 * δ ^ 4 / (128 ^ 2 * L ^ 4)) =
          (μ ^ 2 / L ^ 2) * δ ^ 2 * (8 / 128 ^ 2 * δ) := by
        field_simp [hL_pos.ne', hδ_pos.ne']
      have hf1 : (μ ^ 2 / L ^ 2) * δ ^ 2 ≤ 1 :=
        (mul_le_mul hmuL2 hδ2_le1 (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hf2 := mul_le_mul_of_nonneg_right hf1 (show 0 ≤ 8 / 128 ^ 2 * δ by positivity)
      have hlhs : 8 * L ^ 2 / δ * α ^ 2 = 8 * L ^ 2 * α ^ 2 / δ := by ring
      linarith only [hm, halg, hf2, hlhs, hδ_pos]
    have hmul_2 : γ * (8 * L ^ 2 * α ^ 2 / δ) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left h2 hγ_pos.le
    have hmul_r : γ * (α * μ / 4) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrate_4, hδ_pos]) hγ_pos.le
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf]
    have hdist_l : γ * (1 - δ / 2 + 8 * L ^ 2 * α ^ 2 / δ) =
        γ * (1 - δ / 2) + γ * (8 * L ^ 2 * α ^ 2 / δ) := by ring
    have halg : γ * (δ / 4) + γ * (1 - δ / 2) + γ * (δ / 8) + γ * (δ / 8) = γ := by ring
    have hdist_r : (1 - α * μ / 4) * γ = γ - γ * (α * μ / 4) := by ring
    linarith only [h1, hmul_2, hmul_r, hdist_l, halg, hdist_r]

private lemma dsgt_y_pointwise {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hL2α2_le1 : (L : ℝ) ^ 2 * α ^ 2 ≤ 1)
    (xm x1 ym y1 : V → H) (ξm ξ1 : V → H)
    (hx_eq : ∀ i, x1 i = mixVec W xm i - α • ym i)
    (hy_eq : ∀ i, y1 i = mixVec W ym i + ((F i (x1 i) + ξ1 i) - (F i (xm i) + ξm i)))
    (havg_ym : avgVec ym = avgVec (fun i ↦ F i (xm i)) + avgVec ξm) :
    let δ := 1 - ρ ^ 2
    consensusEnergy y1 ≤
      ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * consensusEnergy ym +
        (64 * (L : ℝ) ^ 2 / δ) * consensusEnergy xm +
        (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * ‖avgVec xm - xStar‖ ^ 2) +
        (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * ‖avgVec ξm‖ ^ 2) +
        (8 / δ) * (∑ i : V, ‖ξ1 i‖ ^ 2 + ∑ i : V, ‖ξm i‖ ^ 2) := by
  intro δ
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  let ΔF : V → H := fun i ↦ F i (x1 i) - F i (xm i)
  let Δξ : V → H := fun i ↦ ξ1 i - ξm i
  let d : V → H := fun i ↦ (ΔF i + Δξ i) - avgVec (fun r ↦ ΔF r + Δξ r)
  have hsub := dsgt_mix_sub_avg hW ym d 1 (sum_sub_avgVec _)
  have hshift : consensusEnergy y1 = consensusEnergy (fun i ↦ mixVec W ym i + (1 : ℝ) • d i) := by
    have havg_1 : avgVec y1 = avgVec ym + avgVec (fun r ↦ ΔF r + Δξ r) := by
      simp only [avgVec, hy_eq, Finset.sum_add_distrib, smul_add]
      congr 1
      · exact avgVec_mixVec hW.col_sum ym
      · rw [← smul_add]; congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ΔF, Δξ]; abel
    have havg_r : avgVec (fun r ↦ mixVec W ym r + (1 : ℝ) • d r) = avgVec ym := by
      have hsd : ∑ r : V, (1 : ℝ) • d r = 0 := by simp only [one_smul]; exact sum_sub_avgVec _
      simp only [avgVec, Finset.sum_add_distrib, hsd, add_zero]
      exact avgVec_mixVec hW.col_sum ym
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvec : y1 i - avgVec y1 =
        (mixVec W ym i + (1 : ℝ) • d i) - avgVec (fun r ↦ mixVec W ym r + (1 : ℝ) • d r) := by
      rw [hy_eq i, havg_1, havg_r, one_smul]; dsimp only [d, ΔF, Δξ]; abel
    rw [hvec]
  rw [← hshift, one_pow, mul_one] at hsub
  have hd_bd : ∑ i : V, ‖d i‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 * ∑ i : V, ‖x1 i - xm i‖ ^ 2 +
        4 * (∑ i : V, ‖ξ1 i‖ ^ 2 + ∑ i : V, ‖ξm i‖ ^ 2) := by
    calc ∑ i : V, ‖d i‖ ^ 2
        ≤ ∑ i : V, ‖ΔF i + Δξ i‖ ^ 2 := consensusEnergy_le_sum_norm_sq _
      _ ≤ ∑ i : V, (2 * ‖ΔF i‖ ^ 2 + 2 * ‖Δξ i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hy := young_add_sq (ΔF i) (Δξ i) one_pos
            rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy; exact hy
      _ ≤ ∑ i : V, (2 * ((L : ℝ) ^ 2 * ‖x1 i - xm i‖ ^ 2) + 4 * (‖ξ1 i‖ ^ 2 + ‖ξm i‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hlip := (hL i).dist_le_mul (x1 i) (xm i)
            rw [dist_eq_norm, dist_eq_norm] at hlip
            have h1 : ‖ΔF i‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x1 i - xm i‖ ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (mul_pow _ _ _)
            have hy := young_sub_sq (ξ1 i) (ξm i) one_pos
            rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy
            dsimp only [Δξ] at hy ⊢; linarith only [h1, hy]
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hmix_diff : ∑ i : V, ‖mixVec W xm i - xm i‖ ^ 2 ≤ 4 * consensusEnergy xm := by
    have hs : ∑ i : V, ‖mixVec W xm i - xm i‖ ^ 2 ≤
        ∑ i : V, (2 * ‖mixVec W xm i - avgVec (mixVec W xm)‖ ^ 2 + 2 * ‖xm i - avgVec xm‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : mixVec W xm i - xm i =
          (mixVec W xm i - avgVec (mixVec W xm)) - (xm i - avgVec xm) := by
        rw [avgVec_mixVec hW.col_sum]; abel
      have hy := young_sub_sq (mixVec W xm i - avgVec (mixVec W xm)) (xm i - avgVec xm) one_pos
      rw [inv_one, ← h1, show (1 : ℝ) + 1 = 2 by norm_num] at hy; exact hy
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hce := hW.consensusEnergy_mixVec_le xm
    have hnn : 0 ≤ consensusEnergy xm := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right (show ρ ^ 2 ≤ 1 by nlinarith) hnn
    dsimp only [consensusEnergy] at hs hce hm ⊢; linarith only [hs, hce, hm]
  have havg_y_pt : ‖avgVec ym‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy xm) +
        4 * (L : ℝ) ^ 2 * ‖avgVec xm - xStar‖ ^ 2 + 2 * ‖avgVec ξm‖ ^ 2 := by
    rw [havg_ym]
    have hy1 := young_add_sq (avgVec (fun i ↦ F i (xm i))) (avgVec ξm) one_pos
    rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy1
    have hy2 := young_add_sq (avgVec (fun i ↦ F i (xm i)) - FAvg F (avgVec xm))
      (FAvg F (avgVec xm) - FAvg F xStar) one_pos
    rw [show (avgVec (fun i ↦ F i (xm i)) - FAvg F (avgVec xm)) +
        (FAvg F (avgVec xm) - FAvg F xStar) = avgVec (fun i ↦ F i (xm i)) by
      rw [hxStar]; abel, inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy2
    have hgd := norm_avg_grad_sub_sq_le hL xm
    have hlip : ‖FAvg F (avgVec xm) - FAvg F xStar‖ ^ 2 ≤
        (L : ℝ) ^ 2 * ‖avgVec xm - xStar‖ ^ 2 := by
      have hl := (avg_lipschitzWith hL).dist_le_mul (avgVec xm) xStar
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow _ _ _)
    linarith only [hy1, hy2, hgd, hlip]
  have hdx : ∑ i : V, ‖x1 i - xm i‖ ^ 2 ≤
      16 * consensusEnergy xm + 2 * α ^ 2 * consensusEnergy ym +
        8 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec xm - xStar‖ ^ 2) +
        4 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec ξm‖ ^ 2) := by
    have hs : ∑ i : V, ‖x1 i - xm i‖ ^ 2 ≤
        ∑ i : V, (2 * ‖mixVec W xm i - xm i‖ ^ 2 + 2 * α ^ 2 * ‖ym i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : x1 i - xm i = (mixVec W xm i - xm i) - α • ym i := by
        rw [hx_eq i, sub_right_comm]
      have hy := young_sub_sq (mixVec W xm i - xm i) (α • ym i) one_pos
      rw [inv_one, ← h1, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow,
        show (1 : ℝ) + 1 = 2 by norm_num] at hy
      have hr : 2 * (α ^ 2 * ‖ym i‖ ^ 2) = 2 * α ^ 2 * ‖ym i‖ ^ 2 := by ring
      linarith only [hy, hr]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hpyth := sum_norm_sub_eq_add ym (0 : H)
    simp only [sub_zero] at hpyth
    have hsc := mul_le_mul_of_nonneg_left havg_y_pt
      (show 0 ≤ 2 * α ^ 2 * (Fintype.card V : ℝ) by positivity)
    have hcan : 2 * α ^ 2 * (Fintype.card V : ℝ) *
        (4 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy xm)) =
        8 * (L : ℝ) ^ 2 * α ^ 2 * consensusEnergy xm := by
      field_simp [hn_pos.ne']; ring
    have hm_L := mul_le_mul_of_nonneg_right hL2α2_le1
      (show 0 ≤ 8 * consensusEnergy xm from
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hpy := congrArg (fun r : ℝ ↦ 2 * α ^ 2 * r) hpyth
    have hpy_d : 2 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec ym‖ ^ 2 + consensusEnergy ym) =
        2 * α ^ 2 * (Fintype.card V : ℝ) * ‖avgVec ym‖ ^ 2 + 2 * α ^ 2 * consensusEnergy ym := by
      ring
    have hsc_d : 2 * α ^ 2 * (Fintype.card V : ℝ) *
        (4 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy xm) +
          4 * (L : ℝ) ^ 2 * ‖avgVec xm - xStar‖ ^ 2 + 2 * ‖avgVec ξm‖ ^ 2) =
        2 * α ^ 2 * (Fintype.card V : ℝ) *
          (4 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy xm)) +
        8 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec xm - xStar‖ ^ 2) +
        4 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec ξm‖ ^ 2) := by ring
    have hce_d : ((L : ℝ) ^ 2 * α ^ 2) * (8 * consensusEnergy xm) =
        8 * (L : ℝ) ^ 2 * α ^ 2 * consensusEnergy xm := by ring
    have hm_mix := mul_le_mul_of_nonneg_left hmix_diff (show (0 : ℝ) ≤ 2 by norm_num)
    have h1_d : (1 : ℝ) * (8 * consensusEnergy xm) = 8 * consensusEnergy xm := one_mul _
    linarith only [hs, hm_mix, hpy, hpy_d, hsc, hsc_d, hcan, hm_L, hce_d, h1_d]
  have h1 : 2 / δ * ∑ i : V, ‖d i‖ ^ 2 ≤
      2 / δ * (2 * (L : ℝ) ^ 2 * (16 * consensusEnergy xm + 2 * α ^ 2 * consensusEnergy ym +
        8 * (L : ℝ) ^ 2 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec xm - xStar‖ ^ 2) +
        4 * α ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec ξm‖ ^ 2)) +
        4 * (∑ i : V, ‖ξ1 i‖ ^ 2 + ∑ i : V, ‖ξm i‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hd_bd.trans (add_le_add
      (mul_le_mul_of_nonneg_left hdx (by positivity)) le_rfl)) (by positivity)
  have htot := hsub.trans (add_le_add le_rfl h1)
  refine htot.trans_eq ?_
  dsimp only [δ]; field_simp [show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring

/-- **Stochastic Gradient Tracking (`DSGT`) linear-to-neighborhood convergence with linear
speedup (`21.09`, [pu2021], Theorem 1).**
For an actual `DSGT` trajectory `IsDSGT W α F x y ξ` on a probability space `(Ω, ℙ)` with
filtration `ℱ` and arbitrary real Hilbert space `H`, assuming `HasSpectralMixingGap W ρ`,
`μ`-strongly convex `L`-smooth local objectives, conditionally unbiased oracle noise
`IsCenteredOracleNoise ℙ ℱ (fun k ω ↦ x k ω i) (fun k ω ↦ innerSL ℝ (ξ k i ω))`, bounded
per-worker second moments `∫ ‖ξ k i ω‖² ∂ℙ ≤ σ²`, and pairwise uncorrelated inter-agent noise
`i ≠ j → ∫ ⟪ξ k i ω, ξ k j ω⟫_ℝ ∂ℙ = 0`, any constant stepsize
`0 < α ≤ μ (1 - ρ²)² / (128 L²)` yields linear contraction `(1 - α μ / 4)^k` of the expected
three-term Lyapunov potential to an explicit neighborhood whose leading `O(α)` variance term
`4 α σ² / (μ |V|)` exhibits exact `|V|` linear worker speedup and zero heterogeneity bias.

This formalization differs from [pu2021] Theorem 1 by working on an arbitrary real Hilbert space
`H` and probability space `(Ω, ℙ)` with explicit closed-form Lyapunov weights `β` and `γ`. -/
@[main_result, cite pu2021 "Theorem 1, stochastic gradient tracking linear speedup"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Linear (1 − αμ/4)ᵏ to 4ασ²/(μ|V|) + 128γσ²/(αμδ) neighborhood")]
theorem stochastic_gradient_tracking_expected_convergence
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {σ : ℝ} {x y : ℕ → Ω → V → H} {ξ : ℕ → V → Ω → H}
    (hnoise : ∀ i, IsCenteredOracleNoise ℙ ℱ (fun k ω ↦ x k ω i)
      (fun k ω ↦ innerSL ℝ (ξ k i ω)))
    (hx_L2 : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 ℙ)
    (hy_L2 : ∀ k i, MemLp (fun ω ↦ y k ω i) 2 ℙ)
    (hξ_L2 : ∀ k i, MemLp (ξ k i) 2 ℙ)
    (hvar : ∀ k i, ∫ ω, ‖ξ k i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ k i j, i ≠ j → ∫ ω, ⟪ξ k i ω, ξ k j ω⟫_ℝ ∂ℙ = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (128 * (L : ℝ) ^ 2))
    (hdsgt : IsDSGT W α F x y ξ) (k : ℕ) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let Vlyap (m : ℕ) : ℝ :=
      (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
        β * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (x m ω) ∂ℙ) +
        γ * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (y m ω) ∂ℙ)
    Vlyap k ≤
      (1 - α * μ / 4) ^ k * Vlyap 0 +
        4 * α * σ ^ 2 / (μ * (Fintype.card V : ℝ)) +
        128 * γ * σ ^ 2 / (α * μ * δ) := by
  intro δ β γ Vlyap
  obtain ⟨hy0, hx_step, hy_step⟩ := hdsgt
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨hc_e, hc_x, hc_y, hq_nn⟩ := dsgt_coeff_bounds hρ_nn hρ_lt hμ hμL hα_pos hα_ub
  have hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
    have h1 : α ≤ 1 / (128 * (L : ℝ)) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : μ * δ ^ 2 ≤ (L : ℝ) :=
        (mul_le_mul hμL hδ2_le1 (by positivity) hL_pos.le).trans_eq (mul_one _)
      have hm := mul_le_mul_of_nonneg_left hnum (show (0 : ℝ) ≤ 128 * (L : ℝ) by positivity)
      linarith only [hm, show μ * (1 - ρ ^ 2) ^ 2 = μ * δ ^ 2 by ring]
    refine h1.trans ?_
    rw [mul_comm ((L : ℝ) + μ)⁻¹, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hα_inv_mu : α ≤ μ⁻¹ := by
    have h1 : α ≤ 1 / (128 * μ) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmuL2 : μ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      nlinarith [hmuL2, hδ2_le1, sq_nonneg μ]
    refine h1.trans ?_
    rw [one_div, inv_le_inv₀ (by positivity) hμ]; linarith
  have hL2α2_le1 : (L : ℝ) ^ 2 * α ^ 2 ≤ 1 := by
    have h1 : (L : ℝ) * α ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hα_ub hL_pos.le
      have hmuL_d : μ / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hμL
      have hrew : (L : ℝ) * (μ * δ ^ 2 / (128 * (L : ℝ) ^ 2)) =
          (μ / (L : ℝ)) * (δ ^ 2 / 128) := by field_simp [hL_pos.ne']
      have hf := mul_le_mul_of_nonneg_right hmuL_d (show 0 ≤ δ ^ 2 / 128 by positivity)
      linarith only [hm, hrew, hf, hδ2_le1]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [one_pow, mul_pow] at h2
    exact h2
  have havg_y : ∀ m ω, avgVec (y m ω) =
      avgVec (fun i ↦ F i (x m ω i)) + avgVec (fun i ↦ ξ m i ω) := fun m ω ↦ by
    induction m with
    | zero =>
      simp only [avgVec, hy0 ω, Finset.sum_add_distrib, smul_add]
    | succ m ih =>
      have h1 : avgVec (y (m + 1) ω) = avgVec (mixVec W (y m ω)) +
          avgVec (fun i ↦ (F i (x (m + 1) ω i) + ξ (m + 1) i ω) - (F i (x m ω i) + ξ m i ω)) := by
        simp only [avgVec, hy_step m ω, Finset.sum_add_distrib, smul_add]
      rw [h1, avgVec_mixVec hW.col_sum, ih]
      simp only [avgVec, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
      abel
  have havg_x_L2 : ∀ m, MemLp (fun ω ↦ avgVec (x m ω)) 2 ℙ := fun m ↦ by
    convert (memLp_finsetSum Finset.univ fun i _ ↦ hx_L2 m i).const_smul
      (Fintype.card V : ℝ)⁻¹ using 1
    ext ω; simp [avgVec]
  have havg_y_L2 : ∀ m, MemLp (fun ω ↦ avgVec (y m ω)) 2 ℙ := fun m ↦ by
    convert (memLp_finsetSum Finset.univ fun i _ ↦ hy_L2 m i).const_smul
      (Fintype.card V : ℝ)⁻¹ using 1
    ext ω; simp [avgVec]
  have havg_ξ_L2 : ∀ m, MemLp (fun ω ↦ avgVec (fun i ↦ ξ m i ω)) 2 ℙ := fun m ↦ by
    convert (memLp_finsetSum Finset.univ fun i _ ↦ hξ_L2 m i).const_smul
      (Fintype.card V : ℝ)⁻¹ using 1
    ext ω; simp [avgVec]
  have hF_L2 : ∀ m i, MemLp (fun ω ↦ F i (x m ω i)) 2 ℙ := fun m i ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ F i (x m ω i)) ℙ :=
      (hL i).continuous.comp_aestronglyMeasurable (hx_L2 m i).aestronglyMeasurable
    have hbd : ∀ ω, ‖F i (x m ω i)‖ ≤ (L : ℝ) * ‖x m ω i - xStar‖ + ‖F i xStar‖ := fun ω ↦ by
      have hl := (hL i).dist_le_mul (x m ω i) xStar
      rw [dist_eq_norm, dist_eq_norm] at hl
      have ht := norm_add_le (F i (x m ω i) - F i xStar) (F i xStar)
      rw [sub_add_cancel] at ht
      linarith
    exact (((hx_L2 m i).sub (memLp_const xStar)).norm.const_mul (L : ℝ) |>.add
      (memLp_const ‖F i xStar‖)).mono hmeas (ae_of_all ℙ fun ω ↦ by
        change ‖F i (x m ω i)‖ ≤ ‖(L : ℝ) * ‖x m ω i - xStar‖ + ‖F i xStar‖‖
        rw [Real.norm_of_nonneg (by positivity)]; exact hbd ω)
  have he_int : ∀ m, Integrable (fun ω ↦ ‖avgVec (x m ω) - xStar‖ ^ 2) ℙ := fun m ↦
    ((havg_x_L2 m).sub (memLp_const xStar)).norm.integrable_sq
  have hcx_int : ∀ m, Integrable (fun ω ↦ consensusEnergy (x m ω)) ℙ := fun m ↦
    integrable_finsetSum _ fun i _ ↦ ((hx_L2 m i).sub (havg_x_L2 m)).norm.integrable_sq
  have hcy_int : ∀ m, Integrable (fun ω ↦ consensusEnergy (y m ω)) ℙ := fun m ↦
    integrable_finsetSum _ fun i _ ↦ ((hy_L2 m i).sub (havg_y_L2 m)).norm.integrable_sq
  let b : ℝ := α ^ 2 * (σ ^ 2 / (Fintype.card V : ℝ)) + γ * ((32 / δ) * σ ^ 2)
  have hstep : ∀ m, Vlyap (m + 1) ≤ (1 - α * μ / 4) * Vlyap m + b := by
    intro m
    set ex := ∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ
    set cx := (Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (x m ω) ∂ℙ
    set cy := (Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (y m ω) ∂ℙ
    have havg_x_next : ∀ ω, avgVec (x (m + 1) ω) =
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) -
          α • avgVec (fun i ↦ ξ m i ω) := fun ω ↦ by
      have h1 : avgVec (x (m + 1) ω) = avgVec (mixVec W (x m ω)) - α • avgVec (y m ω) := by
        simp only [avgVec, hx_step m ω, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
        congr 1; rw [smul_comm]
      rw [h1, avgVec_mixVec hW.col_sum, havg_y m ω, smul_add]; abel
    have hF_avg_L2 : MemLp (fun ω ↦ avgVec (fun i ↦ F i (x m ω i))) 2 ℙ := by
      convert (memLp_finsetSum Finset.univ fun i _ ↦ hF_L2 m i).const_smul
        (Fintype.card V : ℝ)⁻¹ using 1
      ext ω; simp [avgVec]
    have hdet_L2 : MemLp (fun ω ↦
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar) 2 ℙ :=
      ((havg_x_L2 m).sub (hF_avg_L2.const_smul α)).sub (memLp_const xStar)
    have hdet_meas : StronglyMeasurable[ℱ m] (fun ω ↦
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar) := by
      have hxm : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ x m ω i) :=
        fun i ↦ (hnoise i).query_adapted m
      have ham : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (x m ω)) := by
        convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hxm i).const_smul
          (Fintype.card V : ℝ)⁻¹ using 1
        ext ω; simp [avgVec]
      have hFm : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ F i (x m ω i)) :=
        fun i ↦ (hL i).continuous.comp_stronglyMeasurable (hxm i)
      have hFam : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (fun i ↦ F i (x m ω i))) := by
        convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hFm i).const_smul
          (Fintype.card V : ℝ)⁻¹ using 1
        ext ω; simp [avgVec]
      exact (ham.sub (hFam.const_smul α)).sub stronglyMeasurable_const
    have hcross_0 : ∫ ω, ⟪α • avgVec (fun i ↦ ξ m i ω),
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar⟫_ℝ ∂ℙ = 0 := by
      let d := fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar
      have hint_i : ∀ i, Integrable (fun ω ↦ ⟪ξ m i ω, d ω⟫_ℝ) ℙ := fun i ↦
        ((hξ_L2 m i).norm.integrable_mul hdet_L2.norm).mono'
          ((hξ_L2 m i).aestronglyMeasurable.inner hdet_L2.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have heq_ω : ∀ ω, ⟪α • avgVec (fun i ↦ ξ m i ω), d ω⟫_ℝ =
          (α * (Fintype.card V : ℝ)⁻¹) * ∑ i : V, ⟪ξ m i ω, d ω⟫_ℝ := fun ω ↦ by
        simp only [avgVec, real_inner_smul_left, sum_inner]; ring
      change ∫ ω, ⟪α • avgVec (fun i ↦ ξ m i ω), d ω⟫_ℝ ∂ℙ = 0
      simp_rw [heq_ω]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
      have h0 : ∑ i : V, ∫ ω, ⟪ξ m i ω, d ω⟫_ℝ ∂ℙ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        simpa only [innerSL_apply_apply] using
          integral_apply_eq_zero (ℱ.le m) hdet_meas (hint_i i)
            ((hnoise i).integrable m) ((hnoise i).condExp_eq_zero m)
      rw [h0, mul_zero]
    have ⟨hξ_avg_int, hξ_avg_bd⟩ := dsgt_avg_noise_var (hξ_L2 m) (hvar m) (huncorr m)
    have he_next : ∫ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 ∂ℙ ≤
        (1 - α * μ / 2) * ex + (3 * (L : ℝ) ^ 2 / μ) * α * cx +
          α ^ 2 * (σ ^ 2 / (Fintype.card V : ℝ)) := by
      let d := fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar
      let s := fun ω ↦ α • avgVec (fun i ↦ ξ m i ω)
      have hexp : ∀ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 =
          ‖d ω‖ ^ 2 - 2 * ⟪s ω, d ω⟫_ℝ + ‖s ω‖ ^ 2 := fun ω ↦ by
        have hrew : avgVec (x (m + 1) ω) - xStar = d ω - s ω := by
          dsimp only [d, s]; rw [havg_x_next ω]; abel
        rw [hrew, norm_sub_sq_real, real_inner_comm]
      have hdet_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) ℙ := hdet_L2.norm.integrable_sq
      have hcross_int : Integrable (fun ω ↦ 2 * ⟪s ω, d ω⟫_ℝ) ℙ :=
        (((havg_ξ_L2 m).const_smul α).norm.integrable_mul hdet_L2.norm |>.mono'
          (((havg_ξ_L2 m).const_smul α).aestronglyMeasurable.inner hdet_L2.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).const_mul 2
      have hs_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2) ℙ := by
        convert hξ_avg_int.const_mul (α ^ 2) using 1
        ext ω; dsimp only [s]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
      have hint_eq : ∫ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 ∂ℙ =
          (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) + α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ := by
        have heq_fun : (fun ω ↦ ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2) =
            fun ω ↦ (‖d ω‖ ^ 2 - 2 * ⟪s ω, d ω⟫_ℝ) + ‖s ω‖ ^ 2 := funext hexp
        have hsub_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2 - 2 * ⟪s ω, d ω⟫_ℝ) ℙ :=
          hdet_int.sub hcross_int
        have h1 := integral_add hsub_int hs_int
        have h2 := integral_sub hdet_int hcross_int
        have h3 := integral_const_mul (μ := ℙ) (2 : ℝ) (fun ω ↦ ⟪s ω, d ω⟫_ℝ)
        have h4 : ∫ ω, ‖s ω‖ ^ 2 ∂ℙ = α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ := by
          have hs_eq : (fun ω ↦ ‖s ω‖ ^ 2) =
              fun ω ↦ α ^ 2 * ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 := funext fun ω ↦ by
            dsimp only [s]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
          rw [hs_eq]; exact integral_const_mul _ _
        rw [heq_fun]; linarith only [h1, h2, h3, h4, hcross_0]
      have hdet_pt : ∀ ω, ‖d ω‖ ^ 2 ≤ (1 - α * μ / 2) * ‖avgVec (x m ω) - xStar‖ ^ 2 +
          (3 * (L : ℝ) ^ 2 / μ) * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x m ω)) :=
        fun ω ↦ by
          have hsplit : d ω = ((avgVec (x m ω) - α • FAvg F (avgVec (x m ω))) - xStar) -
              α • (avgVec (fun i ↦ F i (x m ω i)) - FAvg F (avgVec (x m ω))) := by
            dsimp only [d]; module
          have hy := young_sub_sq ((avgVec (x m ω) - α • FAvg F (avgVec (x m ω))) - xStar)
            (α • (avgVec (fun i ↦ F i (x m ω i)) - FAvg F (avgVec (x m ω))))
            (show 0 < α * μ / 2 by positivity)
          have hcs := strongSmooth_grad_step_contraction
            (avg_strongConvexOn hf) (avg_hasFDerivAt hF) (avg_lipschitzWith hL) hμ hμL hxStar
            hα_pos.le hα_ub_L (avgVec (x m ω))
          have h1 : (1 + α * μ / 2) *
              ‖(avgVec (x m ω) - α • FAvg F (avgVec (x m ω))) - xStar‖ ^ 2 ≤
              (1 - α * μ / 2) * ‖avgVec (x m ω) - xStar‖ ^ 2 := by
            have hle : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
              nlinarith [mul_pos hα_pos hμ]
            have hm1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 1 + α * μ / 2 by positivity)
            have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖avgVec (x m ω) - xStar‖)
            linarith only [hm1, hm2]
          have h2 : (1 + (α * μ / 2)⁻¹) *
              ‖α • (avgVec (fun i ↦ F i (x m ω i)) - FAvg F (avgVec (x m ω)))‖ ^ 2 ≤
              (3 * (L : ℝ) ^ 2 / μ) * α *
                ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x m ω)) := by
            have hαμ1 : α * μ ≤ 1 := by
              have := mul_le_mul_of_nonneg_right hα_inv_mu hμ.le
              rwa [inv_mul_cancel₀ hμ.ne'] at this
            have hcoeff : (1 + (α * μ / 2)⁻¹) * α ^ 2 ≤ 3 * α / μ := by
              have heq : (1 + (α * μ / 2)⁻¹) * α ^ 2 = α * (α + 2 / μ) := by
                field_simp [hα_pos.ne', hμ.ne']
              have h1' : α ≤ 1 / μ := by rwa [one_div]
              have hsum : 1 / μ + 2 / μ = 3 / μ := by ring
              rw [heq]
              have hm := mul_le_mul_of_nonneg_left
                (show α + 2 / μ ≤ 3 / μ by linarith only [h1', hsum]) hα_pos.le
              have hrew : α * (3 / μ) = 3 * α / μ := by ring
              linarith only [hm, hrew]
            have hgd := norm_avg_grad_sub_sq_le hL (x m ω)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow, ← mul_assoc]
            have hm1 := mul_le_mul_of_nonneg_right hcoeff
              (sq_nonneg ‖avgVec (fun i ↦ F i (x m ω i)) - FAvg F (avgVec (x m ω))‖)
            have hm2 := mul_le_mul_of_nonneg_left hgd (show 0 ≤ 3 * α / μ by positivity)
            have hrew : 3 * α / μ *
                ((L : ℝ) ^ 2 * (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x m ω)) =
                3 * (L : ℝ) ^ 2 / μ * α *
                  ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x m ω)) := by ring
            linarith only [hm1, hm2, hrew]
          rw [hsplit]; linarith only [hy, h1, h2]
      have hdet_int_le : ∫ ω, ‖d ω‖ ^ 2 ∂ℙ ≤
          (1 - α * μ / 2) * ex + (3 * (L : ℝ) ^ 2 / μ) * α * cx := by
        have hrhs_int : Integrable (fun ω ↦
            (1 - α * μ / 2) * ‖avgVec (x m ω) - xStar‖ ^ 2 +
              (3 * (L : ℝ) ^ 2 / μ) * α *
                ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x m ω))) ℙ :=
          ((he_int m).const_mul _).add (((hcx_int m).const_mul _).const_mul _)
        refine (integral_mono hdet_int hrhs_int hdet_pt).trans_eq ?_
        rw [integral_add ((he_int m).const_mul _) (((hcx_int m).const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hint_eq]
      exact add_le_add hdet_int_le (mul_le_mul_of_nonneg_left hξ_avg_bd (sq_nonneg α))
    have hcx_next : (Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (x (m + 1) ω) ∂ℙ ≤
        ((1 + ρ ^ 2) / 2) * cx + (2 * α ^ 2 / δ) * cy := by
      have hpt : ∀ ω, consensusEnergy (x (m + 1) ω) ≤
          ((1 + ρ ^ 2) / 2) * consensusEnergy (x m ω) +
            (2 * α ^ 2 / δ) * consensusEnergy (y m ω) := fun ω ↦ by
        let dy : V → H := fun i ↦ avgVec (y m ω) - y m ω i
        have hdy_sum : ∑ i : V, dy i = 0 := by
          simp only [dy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, avgVec]
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
        have hsub := dsgt_mix_sub_avg hW (x m ω) dy α hdy_sum
        have hshift : consensusEnergy (x (m + 1) ω) =
            consensusEnergy (fun i ↦ mixVec W (x m ω) i + α • dy i) := by
          have havg_1 : avgVec (x (m + 1) ω) = avgVec (x m ω) - α • avgVec (y m ω) := by
            simp only [avgVec, hx_step m ω, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
            congr 1
            · exact avgVec_mixVec hW.col_sum (x m ω)
            · rw [smul_comm]
          have havg_r : avgVec (fun r ↦ mixVec W (x m ω) r + α • dy r) = avgVec (x m ω) := by
            have hm : avgVec (mixVec W (x m ω)) = avgVec (x m ω) :=
              avgVec_mixVec hW.col_sum (x m ω)
            have hadd : avgVec (fun r ↦ mixVec W (x m ω) r + α • dy r) =
                avgVec (mixVec W (x m ω)) := by
              simp only [avgVec, Finset.sum_add_distrib, ← Finset.smul_sum, hdy_sum, smul_zero,
                add_zero]
            exact hadd.trans hm
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hvec : x (m + 1) ω i - avgVec (x (m + 1) ω) =
              (mixVec W (x m ω) i + α • dy i) -
                avgVec (fun r ↦ mixVec W (x m ω) r + α • dy r) := by
            rw [hx_step m ω i, havg_1, havg_r]; dsimp only [dy]; module
          rw [hvec]
        have hnorm : ∑ i : V, ‖dy i‖ ^ 2 = consensusEnergy (y m ω) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_sub_rev (avgVec (y m ω)) (y m ω i)]
        rw [← hshift, hnorm] at hsub
        exact hsub.trans_eq (by dsimp only [δ]; ring)
      have hi : ∫ ω, consensusEnergy (x (m + 1) ω) ∂ℙ ≤
          ((1 + ρ ^ 2) / 2) * ∫ ω, consensusEnergy (x m ω) ∂ℙ +
            (2 * α ^ 2 / δ) * ∫ ω, consensusEnergy (y m ω) ∂ℙ := by
        have h1 := integral_mono (hcx_int (m + 1))
          (((hcx_int m).const_mul ((1 + ρ ^ 2) / 2)).add
            ((hcy_int m).const_mul (2 * α ^ 2 / δ))) hpt
        dsimp only [Pi.add_apply] at h1
        rw [integral_add ((hcx_int m).const_mul _) ((hcy_int m).const_mul _),
          integral_const_mul, integral_const_mul] at h1
        exact h1
      exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by dsimp only [cx, cy]; ring)
    have hcy_next : (Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (y (m + 1) ω) ∂ℙ ≤
        ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * cy +
          (64 * (L : ℝ) ^ 2 / δ) * cx + (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex +
          (32 / δ) * σ ^ 2 := by
      have hξ_sum_bd : ∀ t, (Fintype.card V : ℝ)⁻¹ * ∫ ω, ∑ i : V, ‖ξ t i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2 :=
        fun t ↦ by
          rw [integral_finsetSum _ fun i _ ↦ (hξ_L2 t i).norm.integrable_sq]
          have hs : ∑ i : V, ∫ ω, ‖ξ t i ω‖ ^ 2 ∂ℙ ≤ (Fintype.card V : ℝ) * σ ^ 2 :=
            (Finset.sum_le_sum fun i _ ↦ hvar t i).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)).trans_eq
            (by field_simp [hn_pos.ne'])
      have hpt : ∀ ω, consensusEnergy (y (m + 1) ω) ≤
          ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * consensusEnergy (y m ω) +
            (64 * (L : ℝ) ^ 2 / δ) * consensusEnergy (x m ω) +
            (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * ‖avgVec (x m ω) - xStar‖ ^ 2) +
            (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2) +
            (8 / δ) * (∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 + ∑ i : V, ‖ξ m i ω‖ ^ 2) := fun ω ↦
        dsgt_y_pointwise hW hL hxStar hα_pos hL2α2_le1
          (x m ω) (x (m + 1) ω) (y m ω) (y (m + 1) ω) (fun i ↦ ξ m i ω) (fun i ↦ ξ (m + 1) i ω)
          (hx_step m ω) (hy_step m ω) (havg_y m ω)
      have hξ_sum_int : ∀ t, Integrable (fun ω ↦ ∑ i : V, ‖ξ t i ω‖ ^ 2) ℙ := fun t ↦
        integrable_finsetSum _ fun i _ ↦ (hξ_L2 t i).norm.integrable_sq
      have i1 : Integrable (fun ω ↦ ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
          consensusEnergy (y m ω)) ℙ := (hcy_int m).const_mul _
      have i2 : Integrable (fun ω ↦ (64 * (L : ℝ) ^ 2 / δ) *
          consensusEnergy (x m ω)) ℙ := (hcx_int m).const_mul _
      have i3 : Integrable (fun ω ↦ (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) *
          ((Fintype.card V : ℝ) * ‖avgVec (x m ω) - xStar‖ ^ 2)) ℙ :=
        ((he_int m).const_mul _).const_mul _
      have i4 : Integrable (fun ω ↦ (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
          ((Fintype.card V : ℝ) * ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2)) ℙ :=
        (hξ_avg_int.const_mul _).const_mul _
      have i5 : Integrable (fun ω ↦ (8 / δ) *
          (∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 + ∑ i : V, ‖ξ m i ω‖ ^ 2)) ℙ :=
        ((hξ_sum_int (m + 1)).add (hξ_sum_int m)).const_mul _
      have hi := integral_mono (hcy_int (m + 1)) ((((i1.add i2).add i3).add i4).add i5) hpt
      have hInt_sum : ∫ ω, (((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              consensusEnergy (y m ω) +
            (64 * (L : ℝ) ^ 2 / δ) * consensusEnergy (x m ω) +
            (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ‖avgVec (x m ω) - xStar‖ ^ 2) +
            (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2) +
            (8 / δ) * (∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 + ∑ i : V, ‖ξ m i ω‖ ^ 2)) ∂ℙ =
          ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * ∫ ω, consensusEnergy (y m ω) ∂ℙ +
            (64 * (L : ℝ) ^ 2 / δ) * ∫ ω, consensusEnergy (x m ω) ∂ℙ +
            (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * ex) +
            (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ) +
            (8 / δ) * (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ +
              ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ) := by
        have h1 := integral_add (((i1.add i2).add i3).add i4) i5
        have h2 := integral_add ((i1.add i2).add i3) i4
        have h3 := integral_add (i1.add i2) i3
        have h4 := integral_add i1 i2
        have h5 := integral_add (hξ_sum_int (m + 1)) (hξ_sum_int m)
        dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4]
        simp only [integral_const_mul, h5, ex]
      dsimp only [Pi.add_apply] at hi
      rw [hInt_sum] at hi
      have hsc := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn_pos.le)
      have hξ_avg_le : (Fintype.card V : ℝ)⁻¹ * ((16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
          ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ)) ≤
          (16 / δ) * σ ^ 2 := by
        have hc : (Fintype.card V : ℝ)⁻¹ * ((16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
            ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ)) =
            (16 / δ) * ((L : ℝ) ^ 2 * α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ) := by
          field_simp [hn_pos.ne']
        rw [hc]
        have h1 : (L : ℝ) ^ 2 * α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ ≤
            1 * (σ ^ 2 / (Fintype.card V : ℝ)) :=
          mul_le_mul hL2α2_le1 hξ_avg_bd (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
        have h2 : σ ^ 2 / (Fintype.card V : ℝ) ≤ σ ^ 2 := div_le_self (sq_nonneg σ) hn_ge1
        exact mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h2])) (by positivity)
      have hξ_m1 := hξ_sum_bd (m + 1)
      have hξ_m := hξ_sum_bd m
      have hξ_tot : (Fintype.card V : ℝ)⁻¹ * ((8 / δ) *
          (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ + ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ)) ≤
          (16 / δ) * σ ^ 2 := by
        have hdist : (Fintype.card V : ℝ)⁻¹ * ((8 / δ) *
            (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ + ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ)) =
            (8 / δ) * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ +
              (Fintype.card V : ℝ)⁻¹ * ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ) := by ring
        rw [hdist]
        exact (mul_le_mul_of_nonneg_left (add_le_add hξ_m1 hξ_m)
          (show 0 ≤ 8 / δ by positivity)).trans_eq (by ring)
      have hξ_all : (Fintype.card V : ℝ)⁻¹ * ((16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
          ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ)) +
          (Fintype.card V : ℝ)⁻¹ * ((8 / δ) *
            (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ + ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ)) ≤
          (32 / δ) * σ ^ 2 :=
        (add_le_add hξ_avg_le hξ_tot).trans_eq (by ring)
      have hdist_all : (Fintype.card V : ℝ)⁻¹ *
          (((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * ∫ ω, consensusEnergy (y m ω) ∂ℙ +
            (64 * (L : ℝ) ^ 2 / δ) * ∫ ω, consensusEnergy (x m ω) ∂ℙ +
            (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * ex) +
            (16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ) +
            (8 / δ) * (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ +
              ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ)) =
          ((1 + ρ ^ 2) / 2 + 8 * (L : ℝ) ^ 2 * α ^ 2 / δ) * cy +
            (64 * (L : ℝ) ^ 2 / δ) * cx + (32 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex +
            ((Fintype.card V : ℝ)⁻¹ * ((16 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
              ((Fintype.card V : ℝ) * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ)) +
            (Fintype.card V : ℝ)⁻¹ * ((8 / δ) *
              (∫ ω, ∑ i : V, ‖ξ (m + 1) i ω‖ ^ 2 ∂ℙ + ∫ ω, ∑ i : V, ‖ξ m i ω‖ ^ 2 ∂ℙ))) := by
        dsimp only [cx, cy]; field_simp [hn_pos.ne']; ring
      exact (hsc.trans_eq hdist_all).trans (add_le_add le_rfl hξ_all)
    have h1 := he_next
    have h2 := mul_le_mul_of_nonneg_left hcx_next hβ_pos.le
    have h3 := mul_le_mul_of_nonneg_left hcy_next hγ_pos.le
    have hex_nn : 0 ≤ ex := integral_nonneg fun _ ↦ sq_nonneg _
    have hcx_nn : 0 ≤ cx := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcy_nn : 0 ≤ cy := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hce := mul_le_mul_of_nonneg_right hc_e hex_nn
    have hcx := mul_le_mul_of_nonneg_right hc_x hcx_nn
    have hcy := mul_le_mul_of_nonneg_right hc_y hcy_nn
    rw [mul_add] at h2
    rw [mul_add, mul_add, mul_add] at h3
    dsimp only [Vlyap, b, ex, cx, cy] at h1 h2 h3 hce hcx hcy ⊢
    have hrhs_d : (1 - α * μ / 4) *
        ((∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
          β * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (x m ω) ∂ℙ) +
          γ * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (y m ω) ∂ℙ)) =
        (1 - α * μ / 4) * (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
          (1 - α * μ / 4) * β * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (x m ω) ∂ℙ) +
          (1 - α * μ / 4) * γ * ((Fintype.card V : ℝ)⁻¹ * ∫ ω, consensusEnergy (y m ω) ∂ℙ) := by
      ring
    rw [hrhs_d]
    linarith only [h1, h2, h3, hce, hcx, hcy]
  have hgeom := le_pow_mul_add_one_sub_pow_mul_div (u := Vlyap) (q := 1 - α * μ / 4) (b := b)
    hq_nn (by linarith [mul_pos hα_pos hμ]) hstep k
  refine hgeom.trans ?_
  have hsub : 1 - (1 - α * μ / 4) = α * μ / 4 := by ring
  have h1_sub : 1 - (1 - α * μ / 4) ^ k ≤ 1 := by linarith [pow_nonneg hq_nn k]
  have hquot : b / (α * μ / 4) =
      4 * α * σ ^ 2 / (μ * (Fintype.card V : ℝ)) + 128 * γ * σ ^ 2 / (α * μ * δ) := by
    dsimp only [b]; field_simp [hα_pos.ne', hμ.ne', hn_pos.ne', hδ_pos.ne']; ring
  rw [hsub, hquot]
  have hterm := mul_le_mul_of_nonneg_right h1_sub
    (show 0 ≤ 4 * α * σ ^ 2 / (μ * (Fintype.card V : ℝ)) + 128 * γ * σ ^ 2 / (α * μ * δ) by
      positivity)
  linarith only [hterm]

end StochasticGradientTracking

end OptimizationDynamics.Convergence.Distributed
