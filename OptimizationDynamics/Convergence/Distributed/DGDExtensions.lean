/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.GradientDescent
public import OptimizationDynamics.Convergence.Distributed.PushSum
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Sequences.Recurrence

/-!
# Extended Distributed Gradient Descent (`21.08`)

Complements `OptimizationDynamics.Convergence.Distributed.GradientDescent` with nonconvex smooth,
Polyak–Łojasiewicz (PL), time-varying doubly stochastic, and directed push-sum DGD convergence
theorems over an arbitrary real Hilbert space `H`:

* **Nonconvex smooth DGD** (`[lian2017]`): `dgd_nonconvex_smooth_rate` and
  `dgd_nonconvex_sqrt_rate` yield `O(1 / (α T) + α² L² σ_b² / (1 - ρ²)²)` and `O(1 / √T)`
  average squared gradient norm rates with no convexity assumption.
* **Polyak–Łojasiewicz DGD** (`[yuan2016]`): `dgd_pl_linear_neighborhood_rate` proves linear
  contraction `(1 - α μ / 2)^k` of the function-gap plus consensus Lyapunov potential to an
  explicit `O(α² L² σ_b² / (μ (1 - ρ²)²))` neighborhood without convexity.
* **Time-varying doubly stochastic DGD** (`[nedic2009]`):
  `dgd_time_varying_strongly_convex_rate` and `dgd_time_varying_diminishing_convergence` extend
  DGD to time-varying mixing matrix sequences `W : ℕ → Matrix V V ℝ`.
* **Directed time-varying subgradient-push consensus** (`[nedic2015]`):
  `subgradientPush_consensus_bound` lifts `transitionMatrix_pos_of_joint_connectivity` and
  `pushSumY_ge_uniform` to arbitrary real Hilbert spaces `H` with bounded local gradients.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open Filter OptimizationDynamics OptimizationDynamics.Distributed Matrix
open scoped Topology InnerProductSpace

section DGDNonconvexAndPL

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Nonempty V] in
private lemma avgVec_dgdStep_tv {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    (F : V → H → H) (α : ℝ) (x : V → H) :
    avgVec (dgdStep W F α x) = avgVec x - α • avgVec (fun i ↦ F i (x i)) := by
  simp only [avgVec, dgdStep, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
  have hmix : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, mixVec W x i = avgVec x := by
    simpa only [avgVec] using avgVec_mixVec hW.col_sum x
  rw [hmix, smul_comm]; rfl

private lemma dgd_consensus_one_step_het {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) {F : V → H → H} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (F i))
    {σ_b : ℝ} (hhet : ∀ z : H, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i z - FAvg F z‖ ^ 2 ≤ σ_b ^ 2)
    {α : ℝ} (hα_pos : 0 < α) (x : V → H) :
    let c := fun y : V → H ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy y
    let δ := 1 - ρ ^ 2
    c (dgdStep W F α x) ≤
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c x + (4 * α ^ 2 / δ) * σ_b ^ 2 := by
  intro c δ
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := by positivity
  have hstep : ∀ i : V, dgdStep W F α x i - avgVec (dgdStep W F α x) =
      (mixVec W x i - avgVec (mixVec W x)) -
        α • (F i (x i) - avgVec (fun j ↦ F j (x j))) := by
    intro i
    rw [avgVec_dgdStep_tv hW, avgVec_mixVec hW.col_sum x, dgdStep]
    module
  have hsum_le : consensusEnergy (dgdStep W F α x) ≤
      (1 + δ / (1 + ρ ^ 2)) * consensusEnergy (mixVec W x) +
      (1 + (1 + ρ ^ 2) / δ) * α ^ 2 *
        ∑ i : V, ‖F i (x i) - avgVec (fun j ↦ F j (x j))‖ ^ 2 := by
    have hmul : (1 + (δ / (1 + ρ ^ 2))⁻¹) = 1 + (1 + ρ ^ 2) / δ := by
      field_simp [hδ_pos.ne']
    calc consensusEnergy (dgdStep W F α x)
        = ∑ i : V, ‖(mixVec W x i - avgVec (mixVec W x)) -
            α • (F i (x i) - avgVec (fun j ↦ F j (x j)))‖ ^ 2 := by
          simp only [consensusEnergy]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hstep i]
      _ ≤ ∑ i : V, ((1 + δ / (1 + ρ ^ 2)) * ‖mixVec W x i - avgVec (mixVec W x)‖ ^ 2 +
            (1 + (δ / (1 + ρ ^ 2))⁻¹) *
              ‖α • (F i (x i) - avgVec (fun j ↦ F j (x j)))‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ young_sub_sq _ _ hη_pos
      _ = (1 + δ / (1 + ρ ^ 2)) * consensusEnergy (mixVec W x) +
            (1 + (1 + ρ ^ 2) / δ) * α ^ 2 *
              ∑ i : V, ‖F i (x i) - avgVec (fun j ↦ F j (x j))‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmul, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, ← Finset.mul_sum, mul_assoc]
          rfl
  have hmix_bd : (1 + δ / (1 + ρ ^ 2)) * consensusEnergy (mixVec W x) ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy x := by
    have hce := hW.consensusEnergy_mixVec_le x
    have hc1 : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
      have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
        field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
      rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (1 - ρ ^ 2)]
    have hm1 := mul_le_mul_of_nonneg_left hce (show 0 ≤ 1 + δ / (1 + ρ ^ 2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hc1
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖x i - avgVec x‖)
    dsimp only [consensusEnergy] at hm1 hm2 ⊢
    nlinarith
  have hcoef_le : 1 + (1 + ρ ^ 2) / δ = 2 / δ := by
    field_simp [hδ_pos.ne']; dsimp [δ]; ring
  have hgrad_sum : ∑ i : V, ‖F i (x i) - avgVec (fun j ↦ F j (x j))‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 * consensusEnergy x + 2 * (Fintype.card V : ℝ) * σ_b ^ 2 := by
    have hmin_avg : ∑ i : V, ‖F i (x i) - avgVec (fun j ↦ F j (x j))‖ ^ 2 ≤
        ∑ i : V, ‖F i (x i) - FAvg F (avgVec x)‖ ^ 2 := by
      have h := sum_norm_sub_eq_add (fun i ↦ F i (x i)) (FAvg F (avgVec x))
      have hnn : 0 ≤ (Fintype.card V : ℝ) *
          ‖avgVec (fun i ↦ F i (x i)) - FAvg F (avgVec x)‖ ^ 2 := by positivity
      simp only [consensusEnergy] at h; linarith
    have hsplit : ∑ i : V, ‖F i (x i) - FAvg F (avgVec x)‖ ^ 2 ≤
        2 * ∑ i : V, ‖F i (x i) - F i (avgVec x)‖ ^ 2 +
        2 * ∑ i : V, ‖F i (avgVec x) - FAvg F (avgVec x)‖ ^ 2 := by
      calc ∑ i : V, ‖F i (x i) - FAvg F (avgVec x)‖ ^ 2
          = ∑ i : V, ‖(F i (x i) - F i (avgVec x)) + (F i (avgVec x) - FAvg F (avgVec x))‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by congr 1; abel_nf
        _ ≤ ∑ i : V, (2 * ‖F i (x i) - F i (avgVec x)‖ ^ 2 +
              2 * ‖F i (avgVec x) - FAvg F (avgVec x)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hy := young_add_sq (F i (x i) - F i (avgVec x))
                (F i (avgVec x) - FAvg F (avgVec x)) one_pos
              rw [inv_one] at hy
              norm_num at hy
              have heq : (F i (x i) - F i (avgVec x)) + (F i (avgVec x) - FAvg F (avgVec x)) =
                  F i (x i) - FAvg F (avgVec x) := by abel
              rw [heq]; exact hy
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlip_sum : ∑ i : V, ‖F i (x i) - F i (avgVec x)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * consensusEnergy x := by
      calc ∑ i : V, ‖F i (x i) - F i (avgVec x)‖ ^ 2
          ≤ ∑ i : V, ((L : ℝ) * ‖x i - avgVec x‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have h := (hL i).dist_le_mul (x i) (avgVec x)
              rw [dist_eq_norm, dist_eq_norm] at h
              exact pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (L : ℝ) ^ 2 * consensusEnergy x := by
            simp_rw [mul_pow, ← Finset.mul_sum]; rfl
    have hhet_sum : ∑ i : V, ‖F i (avgVec x) - FAvg F (avgVec x)‖ ^ 2 ≤
        (Fintype.card V : ℝ) * σ_b ^ 2 := by
      have h := hhet (avgVec x)
      rw [inv_mul_le_iff₀ hn_pos] at h
      exact h
    linarith
  have hcoef2 : (1 + (1 + ρ ^ 2) / δ) * α ^ 2 *
      ∑ i : V, ‖F i (x i) - avgVec (fun j ↦ F j (x j))‖ ^ 2 ≤
      (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * consensusEnergy x +
      (4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * σ_b ^ 2) := by
    rw [hcoef_le]
    have h2 := mul_le_mul_of_nonneg_left hgrad_sum
      (show 0 ≤ 2 / δ * α ^ 2 by positivity)
    have hdist : 2 / δ * α ^ 2 * (2 * (L : ℝ) ^ 2 * consensusEnergy x +
        2 * (Fintype.card V : ℝ) * σ_b ^ 2) =
        (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * consensusEnergy x +
          (4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * σ_b ^ 2) := by ring
    linarith
  have hcomb : consensusEnergy (dgdStep W F α x) ≤
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * consensusEnergy x +
      (4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * σ_b ^ 2) := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hn_pos.le)
  dsimp only [c]
  have hrhs : (Fintype.card V : ℝ)⁻¹ *
      (((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * consensusEnergy x +
      (4 * α ^ 2 / δ) * ((Fintype.card V : ℝ) * σ_b ^ 2)) =
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) *
        ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x) + (4 * α ^ 2 / δ) * σ_b ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

private lemma dgd_nonconvex_one_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    {α : ℝ} (hα_pos : 0 < α) (hαL : α * (L : ℝ) ≤ 1 / 4) (x : V → H) :
    let c := fun y : V → H ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy y
    fAvg f (avgVec (dgdStep W F α x)) ≤
      fAvg f (avgVec x) - (α / 4) * ‖FAvg F (avgVec x)‖ ^ 2 +
        (α * (L : ℝ) ^ 2) * c x := by
  intro c
  have hdesc := descentLemma convex_univ (Set.mem_univ (avgVec x))
    (Set.mem_univ (avgVec (dgdStep W F α x)))
    (fun z _ ↦ avg_hasFDerivAt hF z)
    (avg_lipschitzWith hL).lipschitzOnWith
  set g := avgVec (fun i ↦ F i (x i))
  set gBar := FAvg F (avgVec x)
  have hstep_eq : avgVec (dgdStep W F α x) - avgVec x = -(α • g) := by
    rw [avgVec_dgdStep_tv hW]; abel
  rw [hstep_eq, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow] at hdesc
  have hg_err : ‖g - gBar‖ ^ 2 ≤ (L : ℝ) ^ 2 * c x := by
    have h := norm_avg_grad_sub_sq_le hL x
    dsimp only [g, gBar, c]
    simpa only [mul_assoc, mul_left_comm] using h
  have hinner : -⟪gBar, g⟫_ℝ = -‖gBar‖ ^ 2 + ⟪gBar, gBar - g⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hcs : ⟪gBar, gBar - g⟫_ℝ ≤ (1 / 2 : ℝ) * ‖gBar‖ ^ 2 + (1 / 2 : ℝ) * ‖g - gBar‖ ^ 2 := by
    have h1 := real_inner_le_norm gBar (gBar - g)
    have h2 : ‖gBar - g‖ = ‖g - gBar‖ := norm_sub_rev _ _
    rw [h2] at h1
    nlinarith [sq_nonneg (‖gBar‖ - ‖g - gBar‖)]
  have hg_sq : ‖g‖ ^ 2 ≤ 2 * ‖gBar‖ ^ 2 + 2 * ‖g - gBar‖ ^ 2 := by
    have hy := young_add_sq gBar (g - gBar) one_pos
    rw [show gBar + (g - gBar) = g by abel, show (1 : ℝ) + 1 = 2 by norm_num, inv_one] at hy
    linarith
  have h1a : -(α * ⟪gBar, g⟫_ℝ) ≤ -(α / 2) * ‖gBar‖ ^ 2 + (α / 2) * ‖g - gBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (show -⟪gBar, g⟫_ℝ ≤ -(1 / 2) * ‖gBar‖ ^ 2 +
      (1 / 2) * ‖g - gBar‖ ^ 2 by linarith [hinner, hcs]) hα_pos.le
    linarith
  have h1b : (L : ℝ) * (α ^ 2 * ‖g‖ ^ 2) / 2 ≤
      (L : ℝ) * α ^ 2 * ‖gBar‖ ^ 2 + (L : ℝ) * α ^ 2 * ‖g - gBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hg_sq (show 0 ≤ (L : ℝ) * α ^ 2 / 2 by positivity)
    linarith
  have h6 : α * ‖g - gBar‖ ^ 2 ≤ α * (L : ℝ) ^ 2 * c x := by
    have := mul_le_mul_of_nonneg_left hg_err hα_pos.le; linarith
  have hα2L_le : (L : ℝ) * α ^ 2 ≤ α / 4 := by
    have hm := mul_le_mul_of_nonneg_left hαL hα_pos.le
    linarith
  have h_err_comb : (α / 2) * ‖g - gBar‖ ^ 2 + (L : ℝ) * α ^ 2 * ‖g - gBar‖ ^ 2 ≤
      α * ‖g - gBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hα2L_le (sq_nonneg ‖g - gBar‖)
    have hnn : 0 ≤ α * ‖g - gBar‖ ^ 2 := by positivity
    linarith only [hm, hnn]
  have h_bar_comb : -(α / 2) * ‖gBar‖ ^ 2 + (L : ℝ) * α ^ 2 * ‖gBar‖ ^ 2 ≤
      -(α / 4) * ‖gBar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hα2L_le (sq_nonneg ‖gBar‖)
    linarith
  linarith [hdesc, h1a, h1b, h_err_comb, h_bar_comb, h6]

/-- **Nonconvex smooth DGD stationarity rate (`21.08`, [lian2017], Theorem 1).**
For `L`-smooth (possibly nonconvex) local objectives `f i : H → ℝ` on an arbitrary real Hilbert
space `H` whose global average `fAvg f` is bounded below by `fStar`, with bounded gradient
heterogeneity `n⁻¹ ∑ i, ‖F i z - FAvg F z‖² ≤ σ_b²` and constant stepsize
`0 < α ≤ (1 - ρ²) / (8 L)`, the average squared global gradient norm over `T ≥ 1` iterations
satisfies
`T⁻¹ ∑_{k<T} ‖FAvg F (x̄_k)‖² ≤ 4 (fAvg f x̄_0 - fStar + (4 α L² / (1 - ρ²)) c_0) / (α T) +
64 α² L² σ_b² / (1 - ρ²)²`.

This formalization differs from [lian2017] Theorem 1 by working deterministically on an arbitrary
real Hilbert space `H` with explicit closed-form Lyapunov constants and no finite-dimensionality
assumption. -/
@[main_result, cite lian2017 "Theorem 1, nonconvex smooth decentralized gradient rate"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := bestIterate)
    (rate := "O(1/(αT) + α²L²σ_b²/(1−ρ²)²) average squared gradient norm")]
theorem dgd_nonconvex_smooth_rate {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    {fStar : ℝ} (hmin : ∀ z : H, fStar ≤ fAvg f z)
    {σ_b : ℝ} (hhet : ∀ z : H, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i z - FAvg F z‖ ^ 2 ≤ σ_b ^ 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ (1 - ρ ^ 2) / (8 * (L : ℝ)))
    (hL_pos : 0 < (L : ℝ)) (x₀ : V → H) {T : ℕ} (hT : 0 < T) :
    let δ := 1 - ρ ^ 2
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let c₀ := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
      4 * (fAvg f (avgVec x₀) - fStar + (4 * α * (L : ℝ) ^ 2 / δ) * c₀) / (α * (T : ℝ)) +
        64 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
  intro δ x c₀
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hαL_le_δ : α * (L : ℝ) ≤ δ / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (L : ℝ))).mp hα_ub
    linarith
  have hαL_le_quarter : α * (L : ℝ) ≤ 1 / 4 := by linarith
  let c : ℕ → ℝ := fun k ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x k)
  let Φ : ℕ → ℝ := fun k ↦
    (fAvg f (avgVec (x k)) - fStar) + (4 * α * (L : ℝ) ^ 2 / δ) * c k
  have hstep_dec (k : ℕ) :
      (α / 4) * ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
        Φ k - Φ (k + 1) + 16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
    have hf_step : fAvg f (avgVec (x (k + 1))) ≤
        fAvg f (avgVec (x k)) - (α / 4) * ‖FAvg F (avgVec (x k))‖ ^ 2 +
          α * (L : ℝ) ^ 2 * c k :=
      dgd_nonconvex_one_step hW hF hL hα_pos (by linarith) (x k)
    have hc_step : c (k + 1) ≤
        ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c k + (4 * α ^ 2 / δ) * σ_b ^ 2 :=
      dgd_consensus_one_step_het hW hL hhet hα_pos (x k)
    have hα2L2 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ δ / 4 := by
      have hsq : (α * (L : ℝ)) ^ 2 ≤ (δ / 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hαL_le_δ 2
      have h1 : 4 * (α * (L : ℝ)) ^ 2 / δ ≤ 4 * (δ / 8) ^ 2 / δ :=
        div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      have h2 : 4 * (δ / 8) ^ 2 / δ = δ / 16 := by field_simp [hδ_pos.ne']; ring
      have h3 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ = 4 * (α * (L : ℝ)) ^ 2 / δ := by ring
      linarith
    have hc_contr : c (k + 1) ≤ (1 - δ / 4) * c k + (4 * α ^ 2 / δ) * σ_b ^ 2 := by
      have h1 : (1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ 1 - δ / 4 := by
        dsimp [δ] at hα2L2 ⊢; linarith
      have hc_nn : 0 ≤ c k := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right h1 hc_nn
      linarith
    have hcoef_nn : 0 ≤ 4 * α * (L : ℝ) ^ 2 / δ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hc_contr hcoef_nn
    have hcancel : (4 * α * (L : ℝ) ^ 2 / δ) * (-(δ / 4) * c k) = -(α * (L : ℝ) ^ 2 * c k) := by
      field_simp [hδ_pos.ne']
    have hnoise : (4 * α * (L : ℝ) ^ 2 / δ) * ((4 * α ^ 2 / δ) * σ_b ^ 2) =
        16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    dsimp only [Φ]
    linarith
  have hteles : ∑ k ∈ Finset.range T, (Φ k - Φ (k + 1)) = Φ 0 - Φ T := by
    have h := Finset.sum_range_sub' Φ T
    exact h
  have hsum : (α / 4) * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
      Φ 0 - Φ T + (T : ℝ) * (16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2) := by
    rw [Finset.mul_sum, ← hteles]
    calc ∑ k ∈ Finset.range T, (α / 4) * ‖FAvg F (avgVec (x k))‖ ^ 2
        ≤ ∑ k ∈ Finset.range T, (Φ k - Φ (k + 1) + 16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep_dec k
      _ = ∑ k ∈ Finset.range T, (Φ k - Φ (k + 1)) +
            (T : ℝ) * (16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hΦT_nn : 0 ≤ Φ T := by
    dsimp only [Φ]
    have h1 : 0 ≤ fAvg f (avgVec (x T)) - fStar := sub_nonneg.mpr (hmin _)
    have h2 : 0 ≤ (4 * α * (L : ℝ) ^ 2 / δ) * c T :=
      mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv := mul_le_mul_of_nonneg_left (show (α / 4) * ∑ k ∈ Finset.range T,
      ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
      Φ 0 + (T : ℝ) * (16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2) by linarith)
    (show 0 ≤ 4 / (α * (T : ℝ)) by positivity)
  have hlhs : 4 / (α * (T : ℝ)) * ((α / 4) * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2) =
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2 := by
    field_simp [hα_pos.ne', hT_pos.ne']
  have hrhs : 4 / (α * (T : ℝ)) * (Φ 0 + (T : ℝ) * (16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2)) =
      4 * Φ 0 / (α * (T : ℝ)) + 64 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
    field_simp [hα_pos.ne', hT_pos.ne', hδ_pos.ne']; ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- **`O(1 / √T)` nonconvex smooth DGD rate (`21.08`, [lian2017], Corollary 1).**
Choosing `α = (1 - ρ²) / (8 L √T)` in `dgd_nonconvex_smooth_rate` yields an explicit
`O(1 / √T)` rate for the average squared global gradient norm over any `T ≥ 1` iterations.

This formalization differs from [lian2017] Corollary 1 by instantiating the deterministic
Hilbert-space theorem `dgd_nonconvex_smooth_rate` with the explicit closed-form stepsize
`α = (1 - ρ²) / (8 L √T)`. -/
@[main_result, cite lian2017 "Corollary 1, O(1/sqrt(T)) nonconvex DGD rate" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := bestIterate)
    (rate := "O(1/√T) average squared gradient norm")]
theorem dgd_nonconvex_sqrt_rate {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {L : NNReal}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    {fStar : ℝ} (hmin : ∀ z : H, fStar ≤ fAvg f z)
    {σ_b : ℝ} (hhet : ∀ z : H, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i z - FAvg F z‖ ^ 2 ≤ σ_b ^ 2)
    (hL_pos : 0 < (L : ℝ)) (x₀ : V → H) {T : ℕ} (hT : 0 < T) :
    let δ := 1 - ρ ^ 2
    let α := δ / (8 * (L : ℝ) * Real.sqrt (T : ℝ))
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let c₀ := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
      (32 * (L : ℝ) * (fAvg f (avgVec x₀) - fStar) / δ + 16 * (L : ℝ) ^ 2 * c₀ / δ + σ_b ^ 2) /
        Real.sqrt (T : ℝ) := by
  intro δ α x c₀
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hα_pos : 0 < α := by positivity
  have hα_ub : α ≤ δ / (8 * (L : ℝ)) := by
    dsimp [α]
    exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
      (by nlinarith : 8 * (L : ℝ) ≤ 8 * (L : ℝ) * Real.sqrt (T : ℝ))
  have hrate := dgd_nonconvex_smooth_rate hW hF hL hmin hhet hα_pos hα_ub hL_pos x₀ hT
  refine hrate.trans ?_
  have hterm1 : 4 * (fAvg f (avgVec x₀) - fStar) / (α * (T : ℝ)) =
      32 * (L : ℝ) * (fAvg f (avgVec x₀) - fStar) / δ / Real.sqrt (T : ℝ) := by
    have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    dsimp [α]
    field_simp [hδ_pos.ne', hL_pos.ne', hsqrt_pos.ne', hT_pos.ne']
    rw [hsq]; ring
  have hterm2 : 4 * ((4 * α * (L : ℝ) ^ 2 / δ) * c₀) / (α * (T : ℝ)) =
      16 * (L : ℝ) ^ 2 * c₀ / (δ * (T : ℝ)) := by
    field_simp [hα_pos.ne', hδ_pos.ne', hT_pos.ne']; ring
  have hterm2_le : 16 * (L : ℝ) ^ 2 * c₀ / (δ * (T : ℝ)) ≤
      16 * (L : ℝ) ^ 2 * c₀ / (δ * Real.sqrt (T : ℝ)) := by
    have hc0_nn : 0 ≤ c₀ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hle : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
      have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hterm3 : 64 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 = σ_b ^ 2 / (T : ℝ) := by
    have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    dsimp [α]
    field_simp [hδ_pos.ne', hL_pos.ne', hsqrt_pos.ne', hT_pos.ne']
    nlinarith [hsq]
  have hterm3_le : σ_b ^ 2 / (T : ℝ) ≤ σ_b ^ 2 / Real.sqrt (T : ℝ) := by
    have hle : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
      have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hsqrt_pos hle
  have hsplit_lhs :
      4 * (fAvg f (avgVec x₀) - fStar + 4 * α * (L : ℝ) ^ 2 / δ * c₀) / (α * (T : ℝ)) =
      4 * (fAvg f (avgVec x₀) - fStar) / (α * (T : ℝ)) +
        4 * (4 * α * (L : ℝ) ^ 2 / δ * c₀) / (α * (T : ℝ)) := by ring
  rw [hsplit_lhs, hterm1, hterm2, hterm3]
  have hsplit_rhs :
      (32 * (L : ℝ) * (fAvg f (avgVec x₀) - fStar) / δ + 16 * (L : ℝ) ^ 2 * c₀ / δ + σ_b ^ 2) /
        Real.sqrt (T : ℝ) =
      32 * (L : ℝ) * (fAvg f (avgVec x₀) - fStar) / δ / Real.sqrt (T : ℝ) +
        16 * (L : ℝ) ^ 2 * c₀ / (δ * Real.sqrt (T : ℝ)) + σ_b ^ 2 / Real.sqrt (T : ℝ) := by
    field_simp [hδ_pos.ne', hsqrt_pos.ne']
  rw [hsplit_rhs]
  linarith [hterm2_le, hterm3_le]

/-- **Polyak–Łojasiewicz DGD linear-to-neighborhood rate (`21.08`, [yuan2016]).**
For `L`-smooth local objectives whose global average `fAvg f` satisfies the `μ`-PL inequality
`2 μ (fAvg f z - fStar) ≤ ‖FAvg F z‖²` (with NO convexity required), constant-stepsize DGD with
`0 < α ≤ (1 - ρ²) / (8 L)` contracts linearly at rate `(1 - α μ / 2)^k` to an explicit
`O(α² L² σ_b² / (μ (1 - ρ²)²))` neighborhood.

This formalization differs from [yuan2016] by replacing strong convexity with the strictly weaker
Polyak–Łojasiewicz condition on the global average `fAvg f` over an arbitrary real Hilbert space. -/
@[main_result, cite yuan2016 "Theorem 3, DGD linear-to-neighborhood convergence under PL"
  (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear (1 − αμ/2)ᵏ to O(α²L²σ_b²/(μ(1−ρ²)²)) neighborhood")]
theorem dgd_pl_linear_neighborhood_rate {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    {fStar : ℝ} (_hmin : ∀ z : H, fStar ≤ fAvg f z)
    (hpl : ∀ z : H, 2 * μ * (fAvg f z - fStar) ≤ ‖FAvg F z‖ ^ 2)
    (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ))
    {σ_b : ℝ} (hhet : ∀ z : H, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i z - FAvg F z‖ ^ 2 ≤ σ_b ^ 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ (1 - ρ ^ 2) / (8 * (L : ℝ)))
    (x₀ : V → H) (k : ℕ) :
    let δ := 1 - ρ ^ 2
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let Φ := fun y : V → H ↦
      (fAvg f (avgVec y) - fStar) +
        (4 * α * (L : ℝ) ^ 2 / δ) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y)
    Φ (x k) ≤
      (1 - α * μ / 2) ^ k * Φ x₀ + 32 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / (μ * δ ^ 2) := by
  intro δ x Φ
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hαL_le_δ : α * (L : ℝ) ≤ δ / 8 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * (L : ℝ))).mp hα_ub]
  have hαμ_le : α * μ / 2 ≤ δ / 4 := by
    have h1 : α * μ ≤ α * (L : ℝ) := mul_le_mul_of_nonneg_left hμL hα_pos.le
    linarith
  have hstep (j : ℕ) :
      Φ (x (j + 1)) ≤ (1 - α * μ / 2) * Φ (x j) + 16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
    have hf_step := dgd_nonconvex_one_step hW hF hL hα_pos (by linarith) (x j)
    have hpl_step : -(α / 4) * ‖FAvg F (avgVec (x j))‖ ^ 2 ≤
        -(α * μ / 2) * (fAvg f (avgVec (x j)) - fStar) := by
      have hm := mul_le_mul_of_nonneg_left (hpl (avgVec (x j))) (show 0 ≤ α / 4 by positivity)
      linarith
    have hc_step := dgd_consensus_one_step_het hW hL hhet hα_pos (x j)
    have hα2L2 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ δ / 4 := by
      have hsq : (α * (L : ℝ)) ^ 2 ≤ (δ / 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hαL_le_δ 2
      have h1 : 4 * (α * (L : ℝ)) ^ 2 / δ ≤ 4 * (δ / 8) ^ 2 / δ :=
        div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      have h2 : 4 * (δ / 8) ^ 2 / δ = δ / 16 := by field_simp [hδ_pos.ne']; ring
      have h3 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ = 4 * (α * (L : ℝ)) ^ 2 / δ := by ring
      linarith
    set cj := (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x j)
    have hcj_nn : 0 ≤ cj := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hc_contr2 : (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x (j + 1)) ≤
        (1 - δ / 4 - α * μ / 2) * cj + (4 * α ^ 2 / δ) * σ_b ^ 2 := by
      have hα2L2' : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ δ / 16 := by
        have hsq : (α * (L : ℝ)) ^ 2 ≤ (δ / 8) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hαL_le_δ 2
        have h1 : 4 * (α * (L : ℝ)) ^ 2 / δ ≤ 4 * (δ / 8) ^ 2 / δ :=
          div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        have h2 : 4 * (δ / 8) ^ 2 / δ = δ / 16 := by field_simp [hδ_pos.ne']; ring
        have h3 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ = 4 * (α * (L : ℝ)) ^ 2 / δ := by ring
        linarith
      have hαμ_le16 : α * μ / 2 ≤ δ / 16 := by
        have h1 : α * μ ≤ α * (L : ℝ) := mul_le_mul_of_nonneg_left hμL hα_pos.le
        linarith
      have h1 : (1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ 1 - δ / 4 - α * μ / 2 := by
        have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
        rw [hhalf]; linarith
      have hm := mul_le_mul_of_nonneg_right h1 hcj_nn
      dsimp only [cj] at hm ⊢
      change (Fintype.card V : ℝ)⁻¹ * consensusEnergy (dgdStep W F α (x j)) ≤ _
      linarith only [hc_step, hm]
    have hmul2 := mul_le_mul_of_nonneg_left hc_contr2
      (show 0 ≤ 4 * α * (L : ℝ) ^ 2 / δ by positivity)
    have hcancel2 : (4 * α * (L : ℝ) ^ 2 / δ) * ((1 - δ / 4 - α * μ / 2) * cj) +
        α * (L : ℝ) ^ 2 * cj =
        (1 - α * μ / 2) * ((4 * α * (L : ℝ) ^ 2 / δ) * cj) := by
      field_simp [hδ_pos.ne']; ring
    have hnoise : (4 * α * (L : ℝ) ^ 2 / δ) * ((4 * α ^ 2 / δ) * σ_b ^ 2) =
        16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    have hmul2' : (4 * α * (L : ℝ) ^ 2 / δ) *
        ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x (j + 1))) ≤
        (4 * α * (L : ℝ) ^ 2 / δ) * ((1 - δ / 4 - α * μ / 2) * cj) +
          16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2 := by
      rw [mul_add, hnoise] at hmul2; exact hmul2
    have hpl_sub : -(α / 4) * ‖FAvg F (avgVec (x j))‖ ^ 2 ≤
        -(α * μ / 2) * (fAvg f (avgVec (x j)) - fStar) := hpl_step
    dsimp only [Φ]
    have hmul_c : (1 - α * μ / 2) * ((fAvg f (avgVec (x j)) - fStar) +
        4 * α * (L : ℝ) ^ 2 / δ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x j))) =
        (1 - α * μ / 2) * (fAvg f (avgVec (x j)) - fStar) +
          (1 - α * μ / 2) * (4 * α * (L : ℝ) ^ 2 / δ * cj) := by
      dsimp only [cj]; ring
    rw [hmul_c]
    have hf_step' : fAvg f (avgVec (x (j + 1))) ≤ fAvg f (avgVec (x j)) -
        (α / 4) * ‖FAvg F (avgVec (x j))‖ ^ 2 + (α * (L : ℝ) ^ 2) * cj := hf_step
    linarith only [hf_step', hpl_sub, hmul2', hcancel2]
  have hgeom := le_pow_mul_add_one_sub_pow_mul_div (u := fun j ↦ Φ (x j)) (q := 1 - α * μ / 2)
    (b := 16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2)
    (by linarith) (by linarith [mul_pos hα_pos hμ]) (fun j ↦ hstep j) k
  refine hgeom.trans ?_
  have hsub : 1 - (1 - α * μ / 2) = α * μ / 2 := by ring
  have h1_sub : 1 - (1 - α * μ / 2) ^ k ≤ 1 := by
    have hnn : 0 ≤ (1 - α * μ / 2) ^ k := pow_nonneg (by linarith) k
    linarith
  have hquot : (16 * α ^ 3 * (L : ℝ) ^ 2 * σ_b ^ 2 / δ ^ 2) / (α * μ / 2) =
      32 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / (μ * δ ^ 2) := by
    field_simp [hα_pos.ne', hμ.ne', hδ_pos.ne']; ring
  rw [hsub, hquot]
  have hterm : (1 - (1 - α * μ / 2) ^ k) * (32 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / (μ * δ ^ 2)) ≤
      1 * (32 * α ^ 2 * (L : ℝ) ^ 2 * σ_b ^ 2 / (μ * δ ^ 2)) :=
    mul_le_mul_of_nonneg_right h1_sub (by positivity)
  have hx0 : x 0 = x₀ := rfl
  rw [hx0]
  linarith [hterm]

end DGDNonconvexAndPL

section DGDTimeVaryingAndPush

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory of time-varying DGD `x_{k+1} = W_k x_k - α_k ∇F(x_k)`. -/
def dgdTimeVaryingTrajectory (W : ℕ → Matrix V V ℝ) (F : V → H → H) (α : ℕ → ℝ) (x₀ : V → H) :
    ℕ → V → H
  | 0 => x₀
  | k + 1 => dgdStep (W k) F (α k) (dgdTimeVaryingTrajectory W F α x₀ k)

private lemma dgd_tv_hc_next {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {F : V → H → H} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} {α : ℝ} (y : V → H) :
    let δ := 1 - ρ ^ 2
    let e := ‖avgVec y - xStar‖ ^ 2
    let c := (Fintype.card V : ℝ)⁻¹ * consensusEnergy y
    let σSq := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2
    (Fintype.card V : ℝ)⁻¹ * consensusEnergy (dgdStep W F α y) ≤
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c +
        (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * e + (4 * α ^ 2 / δ) * σSq := by
  intro δ e c σSq
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hgrad_star : ∑ i : V, ‖F i (y i) - avgVec (fun r ↦ F r (y r))‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 * ∑ i : V, ‖y i - xStar‖ ^ 2 + 2 * ∑ i : V, ‖F i xStar‖ ^ 2 := by
    have hmin := consensusEnergy_le_sum_norm_sq (fun i ↦ F i (y i))
    have hterm (i : V) : ‖F i (y i)‖ ^ 2 ≤
        2 * ‖F i (y i) - F i xStar‖ ^ 2 + 2 * ‖F i xStar‖ ^ 2 := by
      have hy := young_add_sq (F i (y i) - F i xStar) (F i xStar) one_pos
      rw [inv_one, show (F i (y i) - F i xStar) + F i xStar = F i (y i) by abel] at hy
      linarith only [hy]
    have hlip : ∑ i : V, ‖F i (y i) - F i xStar‖ ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ i : V, ‖y i - xStar‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := (hL i).dist_le_mul (y i) xStar
      rw [dist_eq_norm, dist_eq_norm] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow] at hsq; exact hsq
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    dsimp only [consensusEnergy] at hmin
    linarith
  have hdecomp := sum_norm_sub_eq_add y xStar
  have hstep_c (i : V) : dgdStep W F α y i - avgVec (dgdStep W F α y) =
      (mixVec W y i - avgVec (mixVec W y)) - α • (F i (y i) - avgVec (fun r ↦ F r (y r))) := by
    rw [avgVec_dgdStep_tv hW, avgVec_mixVec hW.col_sum y, dgdStep]; module
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := by positivity
  have hmul_η : 1 + (δ / (1 + ρ ^ 2))⁻¹ = 2 / δ := by
    field_simp [hδ_pos.ne', show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
  have hmix_bd : (1 + δ / (1 + ρ ^ 2)) * consensusEnergy (mixVec W y) ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy y := by
    have hc1 : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
      have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
        field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
      rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (1 - ρ ^ 2)]
    have hm1 := mul_le_mul_of_nonneg_left (hW.consensusEnergy_mixVec_le y)
      (show 0 ≤ 1 + δ / (1 + ρ ^ 2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hc1
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖y i - avgVec y‖)
    dsimp only [consensusEnergy] at hm1 hm2 ⊢
    nlinarith
  have hsum_le : consensusEnergy (dgdStep W F α y) ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy y +
        (2 / δ) * α ^ 2 * ∑ i : V, ‖F i (y i) - avgVec (fun r ↦ F r (y r))‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hy := young_sub_sq (mixVec W y i - avgVec (mixVec W y))
        (α • (F i (y i) - avgVec (fun r ↦ F r (y r)))) hη_pos
      rw [← hstep_c i, hmul_η, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
      exact hy
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    dsimp only [consensusEnergy] at hmix_bd ⊢
    linarith
  have htot : consensusEnergy (dgdStep W F α y) ≤
      (1 + ρ ^ 2) / 2 * consensusEnergy y +
        2 / δ * α ^ 2 * (2 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec y - xStar‖ ^ 2 +
          consensusEnergy y) + 2 * ∑ i : V, ‖F i xStar‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hgrad_star (show 0 ≤ (2 / δ) * α ^ 2 by positivity)
    rw [hdecomp] at hm
    exact hsum_le.trans (add_le_add le_rfl hm)
  have hsc := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
  have hrhs_eq : (Fintype.card V : ℝ)⁻¹ *
      ((1 + ρ ^ 2) / 2 * consensusEnergy y +
        2 / δ * α ^ 2 * (2 * (L : ℝ) ^ 2 * ((Fintype.card V : ℝ) * ‖avgVec y - xStar‖ ^ 2 +
          consensusEnergy y) + 2 * ∑ i : V, ‖F i xStar‖ ^ 2)) =
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c +
        (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * e + (4 * α ^ 2 / δ) * σSq := by
    dsimp only [c, e, σSq]; field_simp [hn_pos.ne', hδ_pos.ne']; ring
  exact hsc.trans_eq hrhs_eq

private lemma dgd_tv_one_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) / (16 * (L : ℝ) ^ 2))
    (y : V → H) :
    let e := fun z : V → H ↦ ‖avgVec z - xStar‖ ^ 2
    let c := fun z : V → H ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy z
    let M₀ := 12 * (L : ℝ) ^ 2 * α / (μ * (1 - ρ ^ 2))
    let Vlyap := fun z : V → H ↦ e z + M₀ * c z
    let σSq := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2
    Vlyap (dgdStep W F α y) ≤
      (1 - α * μ / 4) * Vlyap y + (4 * M₀ / (1 - ρ ^ 2)) * α ^ 2 * σSq := by
  intro e c M₀ Vlyap σSq
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  set δ := 1 - ρ ^ 2
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hmuL2 : μ ^ 2 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hL_pos)]; exact pow_le_pow_left₀ hμ.le hμL 2
  have hα_inv_mu : α ≤ μ⁻¹ := by
    have h1 : α ≤ 1 / (16 * μ) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hμ2 : μ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      nlinarith
    refine h1.trans ?_
    rw [one_div, inv_le_inv₀ (by positivity) hμ]; linarith
  have hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
    have h1 : α ≤ 1 / (16 * (L : ℝ)) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hμδ : μ * δ ≤ (L : ℝ) := by nlinarith [hμL, hδ_le1, hμ]
      nlinarith
    refine h1.trans ?_
    rw [mul_comm ((L : ℝ) + μ)⁻¹, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he_next : e (dgdStep W F α y) ≤
      (1 - α * μ / 2) * e y + (3 * (L : ℝ) ^ 2 / μ) * α * c y := by
    have hsplit : avgVec (dgdStep W F α y) - xStar =
        ((avgVec y - α • FAvg F (avgVec y)) - xStar) -
          α • (avgVec (fun i ↦ F i (y i)) - FAvg F (avgVec y)) := by
      rw [avgVec_dgdStep_tv hW]; module
    have hy := young_sub_sq ((avgVec y - α • FAvg F (avgVec y)) - xStar)
      (α • (avgVec (fun i ↦ F i (y i)) - FAvg F (avgVec y)))
      (show 0 < α * μ / 2 by positivity)
    have hcontr := strongSmooth_grad_step_contraction
      (avg_strongConvexOn hf) (avg_hasFDerivAt hF) (avg_lipschitzWith hL) hμ hμL hxStar
      hα_pos.le hα_ub_L (avgVec y)
    have h1 : (1 + α * μ / 2) * ‖(avgVec y - α • FAvg F (avgVec y)) - xStar‖ ^ 2 ≤
        (1 - α * μ / 2) * e y := by
      have hle : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
        nlinarith [mul_pos hα_pos hμ]
      have hm1 := mul_le_mul_of_nonneg_left hcontr (show 0 ≤ 1 + α * μ / 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖avgVec y - xStar‖)
      dsimp only [e]
      linarith [hm1, hm2]
    have h2 : (1 + (α * μ / 2)⁻¹) *
        ‖α • (avgVec (fun i ↦ F i (y i)) - FAvg F (avgVec y))‖ ^ 2 ≤
        (3 * (L : ℝ) ^ 2 / μ) * α * c y := by
      have hαμ1 : α * μ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hα_inv_mu hμ.le
        rwa [inv_mul_cancel₀ hμ.ne'] at this
      have hcoeff : (1 + (α * μ / 2)⁻¹) * α ^ 2 ≤ 3 * α / μ := by
        have heq : (1 + (α * μ / 2)⁻¹) * α ^ 2 = α * (α + 2 / μ) := by
          field_simp [hα_pos.ne', hμ.ne']
        have hbd : α + 2 / μ ≤ 3 / μ := by
          have h1 : α ≤ 1 / μ := by rwa [one_div]
          have hsum : 1 / μ + 2 / μ = 3 / μ := by ring
          linarith only [h1, hsum]
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hbd hα_pos.le
        have hrew_a : α * (3 / μ) = 3 * α / μ := by ring
        linarith only [hm, hrew_a]
      have hgd := norm_avg_grad_sub_sq_le hL y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow, ← mul_assoc]
      have hm1 := mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg ‖avgVec (fun i ↦ F i (y i)) - FAvg F (avgVec y)‖)
      have hm2 := mul_le_mul_of_nonneg_left hgd (show 0 ≤ 3 * α / μ by positivity)
      dsimp only [c]
      have hrew : 3 * α / μ * ((L : ℝ) ^ 2 * (Fintype.card V : ℝ)⁻¹ * consensusEnergy y) =
          3 * (L : ℝ) ^ 2 / μ * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y) := by ring
      linarith [hm1, hm2, hrew]
    dsimp only [e]; rw [hsplit]; linarith [hy, h1, h2]
  have hc_next : c (dgdStep W F α y) ≤
      ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c y +
        (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * e y + (4 * α ^ 2 / δ) * σSq :=
    dgd_tv_hc_next hW hL y
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hrate_e : (1 - α * μ / 2) + M₀ * (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) ≤ 1 - α * μ / 4 := by
    have heq : M₀ * (4 * α ^ 2 * (L : ℝ) ^ 2 / δ) =
        (48 * (L : ℝ) ^ 4 * α ^ 2 / (μ ^ 2 * δ ^ 2)) * (α * μ) := by
      dsimp only [M₀, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
    have hbd : 48 * (L : ℝ) ^ 4 * α ^ 2 / (μ ^ 2 * δ ^ 2) ≤ 1 / 4 := by
      have hsq : α ^ 2 ≤ (μ * δ / (16 * (L : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_ub 2
      have hm := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 48 * (L : ℝ) ^ 4 / (μ ^ 2 * δ ^ 2) by positivity)
      have halg : 48 * (L : ℝ) ^ 4 / (μ ^ 2 * δ ^ 2) * (μ * δ / (16 * (L : ℝ) ^ 2)) ^ 2 =
          3 / 16 := by field_simp [hL_pos.ne', hμ.ne', hδ_pos.ne']; ring
      have hlhs : 48 * (L : ℝ) ^ 4 / (μ ^ 2 * δ ^ 2) * α ^ 2 =
          48 * (L : ℝ) ^ 4 * α ^ 2 / (μ ^ 2 * δ ^ 2) := by ring
      linarith
    rw [heq]; nlinarith [mul_pos hα_pos hμ]
  have hrate_c : (3 * (L : ℝ) ^ 2 / μ) * α + M₀ * ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) ≤
      (1 - α * μ / 4) * M₀ := by
    have h1 : (3 * (L : ℝ) ^ 2 / μ) * α = M₀ * (δ / 4) := by
      dsimp only [M₀, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
    have h2 : 4 * α ^ 2 * (L : ℝ) ^ 2 / δ ≤ δ / 16 := by
      have hsq : α ^ 2 ≤ (μ * δ / (16 * (L : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_ub 2
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * (L : ℝ) ^ 2 / δ by positivity)
      have halg : 4 * (L : ℝ) ^ 2 / δ * (μ * δ / (16 * (L : ℝ) ^ 2)) ^ 2 =
          (μ ^ 2 / (L : ℝ) ^ 2) * (δ / 64) := by field_simp [hL_pos.ne', hδ_pos.ne']; ring
      have hlhs : 4 * (L : ℝ) ^ 2 / δ * α ^ 2 = 4 * α ^ 2 * (L : ℝ) ^ 2 / δ := by ring
      nlinarith [mul_le_mul_of_nonneg_right hmuL2 (show 0 ≤ δ / 64 by positivity)]
    have h3 : α * μ / 4 ≤ δ / 16 := by
      have hm := mul_le_mul_of_nonneg_right hα_ub (show 0 ≤ μ / 4 by positivity)
      have halg : μ * δ / (16 * (L : ℝ) ^ 2) * (μ / 4) =
          (μ ^ 2 / (L : ℝ) ^ 2) * (δ / 64) := by ring
      nlinarith [mul_le_mul_of_nonneg_right hmuL2 (show 0 ≤ δ / 64 by positivity)]
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf, h1]
    have hm_c : M₀ * (1 - δ / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) ≤
        M₀ * (1 - δ / 2 + δ / 16) := mul_le_mul_of_nonneg_left (by linarith only [h2]) hM0_pos.le
    have hm_a : M₀ * (α * μ / 4) ≤ M₀ * (δ / 16) := mul_le_mul_of_nonneg_left h3 hM0_pos.le
    have halg : M₀ * (δ / 4) + M₀ * (1 - δ / 2 + δ / 16) + M₀ * (δ / 16) =
        M₀ - M₀ * (δ / 8) := by ring
    have hMδ_nn : 0 ≤ M₀ * (δ / 8) := by positivity
    have hdist : (1 - α * μ / 4) * M₀ = M₀ - M₀ * (α * μ / 4) := by ring
    linarith only [hm_c, hm_a, halg, hMδ_nn, hdist]
  have hmul := mul_le_mul_of_nonneg_left hc_next hM0_pos.le
  have he_nn : 0 ≤ e y := sq_nonneg _
  have hc_nn : 0 ≤ c y := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖y i - avgVec y‖)
  have hcomb_e := mul_le_mul_of_nonneg_right hrate_e he_nn
  have hcomb_c := mul_le_mul_of_nonneg_right hrate_c hc_nn
  have hnoise_eq : M₀ * ((4 * α ^ 2 / δ) * σSq) = (4 * M₀ / δ) * α ^ 2 * σSq := by
    have hcoeff : M₀ * (4 * α ^ 2 / δ) = (4 * M₀ / δ) * α ^ 2 := by ring
    rw [← mul_assoc, hcoeff]
  dsimp only [Vlyap]
  rw [mul_add, mul_add, hnoise_eq] at hmul
  have hrhs_dist : (1 - α * μ / 4) * (e y + M₀ * c y) =
      (1 - α * μ / 4) * e y + (1 - α * μ / 4) * M₀ * c y := by ring
  rw [hrhs_dist]
  have hce_d : ((1 - α * μ / 2) + M₀ * (4 * α ^ 2 * (L : ℝ) ^ 2 / δ)) * e y =
      (1 - α * μ / 2) * e y + M₀ * ((4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * e y) := by ring
  have hcc_d : ((3 * (L : ℝ) ^ 2 / μ) * α +
      M₀ * ((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ)) * c y =
      (3 * (L : ℝ) ^ 2 / μ) * α * c y +
        M₀ * (((1 + ρ ^ 2) / 2 + 4 * α ^ 2 * (L : ℝ) ^ 2 / δ) * c y) := by ring
  linarith only [he_next, hmul, hcomb_e, hcomb_c, hce_d, hcc_d]

/-- **Time-varying doubly stochastic DGD linear-to-neighborhood rate (`21.08`, [nedic2009]).**
For a sequence of symmetric doubly stochastic matrices `W : ℕ → Matrix V V ℝ` with uniform
spectral mixing gap `ρ ∈ [0, 1)`, `μ`-strongly convex `L`-smooth local objectives on an arbitrary
real Hilbert space `H`, and constant stepsize `0 < α ≤ μ (1 - ρ²) / (16 L²)`, the Lyapunov
potential contracts linearly at rate `(1 - α μ / 4)^k` to an explicit
`O(α² σ_*² / (μ² (1 - ρ²)²))` neighborhood.

This formalization differs from [nedic2009] by establishing a nonasymptotic constant-stepsize
Lyapunov contraction over an arbitrary real Hilbert space `H` for time-varying doubly stochastic
mixing matrices with uniform spectral gap `ρ < 1`. -/
@[main_result, cite nedic2009 "Proposition 1, time-varying DGD rate" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear (1 − αμ/4)ᵏ to O(α²σ_*²/(μ²(1−ρ²)²)) neighborhood")]
theorem dgd_time_varying_strongly_convex_rate {W : ℕ → Matrix V V ℝ} {ρ : ℝ}
    (hW : ∀ k, HasSpectralMixingGap (W k) ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) / (16 * (L : ℝ) ^ 2))
    (x₀ : V → H) (k : ℕ) :
    let e := fun y : V → H ↦ ‖avgVec y - xStar‖ ^ 2
    let c := fun y : V → H ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy y
    let M₀ := 12 * (L : ℝ) ^ 2 * α / (μ * (1 - ρ ^ 2))
    let Vlyap := fun y : V → H ↦ e y + M₀ * c y
    let σSq := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2
    let x := dgdTimeVaryingTrajectory W F (fun _ ↦ α) x₀
    Vlyap (x k) ≤
      (1 - α * μ / 4) ^ k * Vlyap x₀ +
        (16 * M₀ / (μ * (1 - ρ ^ 2))) * α * σSq := by
  intro e c M₀ Vlyap σSq x
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := (hW 0).2.2.1
  have hρ_lt : ρ < 1 := (hW 0).2.2.2.1
  have hδ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hstep (j : ℕ) :
      Vlyap (x (j + 1)) ≤
        (1 - α * μ / 4) * Vlyap (x j) + (4 * M₀ / (1 - ρ ^ 2)) * α ^ 2 * σSq :=
    dgd_tv_one_step (hW j) hf hF hL hμ hμL hxStar hα_pos hα_ub (x j)
  have hαμ_le : α * μ / 4 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hα_ub hμ.le
    have hmuL2 : μ ^ 2 / (L : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hL_pos)]; exact pow_le_pow_left₀ hμ.le hμL 2
    have hδ1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have halg : μ * (1 - ρ ^ 2) / (16 * (L : ℝ) ^ 2) * μ =
        (μ ^ 2 / (L : ℝ) ^ 2) * ((1 - ρ ^ 2) / 16) := by ring
    nlinarith [mul_le_mul_of_nonneg_right hmuL2 (show 0 ≤ (1 - ρ ^ 2) / 16 by positivity)]
  have hgeom := le_pow_mul_add_one_sub_pow_mul_div (u := fun j ↦ Vlyap (x j))
    (q := 1 - α * μ / 4) (b := (4 * M₀ / (1 - ρ ^ 2)) * α ^ 2 * σSq)
    (by linarith) (by linarith [mul_pos hα_pos hμ]) hstep k
  refine hgeom.trans ?_
  have hsub : 1 - (1 - α * μ / 4) = α * μ / 4 := by ring
  have h1_sub : 1 - (1 - α * μ / 4) ^ k ≤ 1 := by
    linarith [pow_nonneg (show 0 ≤ 1 - α * μ / 4 by linarith) k]
  have hquot : ((4 * M₀ / (1 - ρ ^ 2)) * α ^ 2 * σSq) / (α * μ / 4) =
      (16 * M₀ / (μ * (1 - ρ ^ 2))) * α * σSq := by
    field_simp [hα_pos.ne', hμ.ne', hδ_pos.ne']; ring
  rw [hsub, hquot]
  have hterm : (1 - (1 - α * μ / 4) ^ k) * ((16 * M₀ / (μ * (1 - ρ ^ 2))) * α * σSq) ≤
      1 * ((16 * M₀ / (μ * (1 - ρ ^ 2))) * α * σSq) :=
    mul_le_mul_of_nonneg_right h1_sub (by
      have hM0_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
      have hσ_nn : 0 ≤ σSq := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      positivity)
  have hx0 : x 0 = x₀ := rfl
  rw [hx0] at hgeom ⊢
  linarith only [hgeom, hterm]

omit [Nonempty V] in
private theorem pushSumY_add_local [DecidableEq V] (A : ℕ → Matrix V V ℝ) (s n : ℕ) :
    pushSumY A (s + n) = transitionMatrix A s n *ᵥ pushSumY A s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : pushSumY A (s + n + 1) = A (s + n) *ᵥ pushSumY A (s + n) := rfl
    rw [← Nat.add_assoc, hy, ih, transitionMatrix_succ, Matrix.mulVec_mulVec]

omit [Nonempty V] in
private theorem sum_pushSumY_local {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (t : ℕ) : ∑ i : V, pushSumY A t i = Fintype.card V := by
  induction t with
  | zero => simp [pushSumY]
  | succ t ih =>
    have hy : pushSumY A (t + 1) = A t *ᵥ pushSumY A t := rfl
    simp only [hy, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    calc ∑ j : V, ∑ i : V, A t i j * pushSumY A t j
        = ∑ j : V, (∑ i : V, A t i j) * pushSumY A t j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ j : V, pushSumY A t j := by
          simp_rw [(hA t).2, one_mul]
      _ = Fintype.card V := ih

omit [Nonempty V] in
private theorem pushSumY_nonneg_local {A : ℕ → Matrix V V ℝ} (hA : ∀ t, IsColumnStochastic (A t))
    (t : ℕ) (i : V) : 0 ≤ pushSumY A t i := by
  induction t generalizing i with
  | zero => simp [pushSumY]
  | succ t ih =>
    have hy : pushSumY A (t + 1) = A t *ᵥ pushSumY A t := rfl
    rw [hy]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hA t).1 i j) (ih j)

private theorem pushSumY_ge_uniform_local {A : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η) (t : ℕ) (i : V) :
    η ^ ((Fintype.card V - 1) * B) ≤ pushSumY A t i := by
  classical
  let M := (Fintype.card V - 1) * B
  have hη1 : η ≤ 1 := by
    have hdiag : η ≤ A 0 i i := hEdges.2.2.1 0 i
    have hsum : A 0 i i ≤ ∑ j : V, A 0 j i :=
      Finset.single_le_sum (fun j _ ↦ (hCol 0).1 j i) (Finset.mem_univ i)
    linarith [(hCol 0).2 i]
  by_cases ht : t < M
  · calc η ^ M
        ≤ η ^ t := pow_le_pow_of_le_one hEdges.1.le hη1 ht.le
      _ ≤ transitionMatrix A 0 t i i := transitionMatrix_diag_ge hEdges 0 t i
      _ ≤ ∑ j : V, transitionMatrix A 0 t i j * pushSumY A 0 j := by
          have h1 : transitionMatrix A 0 t i i =
              transitionMatrix A 0 t i i * pushSumY A 0 i := by
            simp [pushSumY]
          rw [h1]
          exact Finset.single_le_sum (fun j _ ↦
            mul_nonneg (transitionMatrix_nonneg hEdges.2.1 0 t i j)
              (pushSumY_nonneg_local hCol 0 j)) (Finset.mem_univ i)
      _ = pushSumY A t i := by
          have heq := congrFun (pushSumY_add_local A 0 t) i
          simpa [Matrix.mulVec, dotProduct] using heq.symm
  · have hge : M ≤ t := le_of_not_gt ht
    have hsplit : t - M + M = t := Nat.sub_add_cancel hge
    have hpos_M : ∀ j : V, η ^ M ≤ transitionMatrix A (t - M) M i j :=
      fun j ↦ transitionMatrix_pos_of_joint_connectivity hConn hEdges (t - M) i j
    have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    calc η ^ M
        ≤ η ^ M * Fintype.card V := le_mul_of_one_le_right (pow_nonneg hEdges.1.le M) hcard
      _ = ∑ j : V, η ^ M * pushSumY A (t - M) j := by
          rw [← Finset.mul_sum, sum_pushSumY_local hCol (t - M)]
      _ ≤ ∑ j : V, transitionMatrix A (t - M) M i j * pushSumY A (t - M) j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpos_M j)
            (pushSumY_nonneg_local hCol (t - M) j)
      _ = pushSumY A t i := by
          have heq := congrFun (pushSumY_add_local A (t - M) M) i
          rw [hsplit] at heq
          simpa [Matrix.mulVec, dotProduct] using heq.symm

omit [Nonempty V] in
private lemma dobrushin_mix_contraction {Q : Matrix V V ℝ} {δ : ℝ}
    (hQ : IsRowStochastic Q) (hδ : ∀ i j, δ ≤ Q i j)
    (z : V → H) {D : ℝ} (hD : ∀ j k, ‖z j - z k‖ ≤ D) (i i' : V) :
    ‖(∑ j : V, Q i j • z j) - (∑ j : V, Q i' j • z j)‖ ≤
      (1 - (Fintype.card V : ℝ) * δ) * D := by
  have hD_nn : 0 ≤ D := le_trans (norm_nonneg _) (hD i i)
  let m : V → ℝ := fun j ↦ min (Q i j) (Q i' j)
  let p : V → ℝ := fun j ↦ Q i j - m j
  let q : V → ℝ := fun j ↦ Q i' j - m j
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ sub_nonneg.mpr (min_le_left _ _)
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ sub_nonneg.mpr (min_le_right _ _)
  have hm_ge : ∀ j, δ ≤ m j := fun j ↦ le_min (hδ i j) (hδ i' j)
  let s : ℝ := ∑ j : V, m j
  have hs_ge : (Fintype.card V : ℝ) * δ ≤ s := by
    calc (Fintype.card V : ℝ) * δ = ∑ _j : V, δ := by simp
      _ ≤ ∑ j : V, m j := Finset.sum_le_sum fun j _ ↦ hm_ge j
  have hp_sum : ∑ j : V, p j = 1 - s := by
    simp only [p, s, Finset.sum_sub_distrib, hQ.2 i]
  have hq_sum : ∑ j : V, q j = 1 - s := by
    simp only [q, s, Finset.sum_sub_distrib, hQ.2 i']
  have h1s_nn : 0 ≤ 1 - s := by rw [← hp_sum]; exact Finset.sum_nonneg fun j _ ↦ hp_nn j
  have hdiff_eq : (∑ j : V, Q i j • z j) - (∑ j : V, Q i' j • z j) =
      (∑ j : V, p j • z j) - (∑ j : V, q j • z j) := by
    have h1 : ∀ j : V, Q i j • z j - Q i' j • z j = p j • z j - q j • z j := fun j ↦ by
      simp only [p, q, sub_smul]; abel
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ h1 j
  rw [hdiff_eq]
  by_cases h1s : 1 - s = 0
  · have hp0 : ∀ j, p j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp_nn j)).mp (hp_sum.trans h1s) j
        (Finset.mem_univ j)
    have hq0 : ∀ j, q j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hq_nn j)).mp (hq_sum.trans h1s) j
        (Finset.mem_univ j)
    simp only [hp0, hq0, zero_smul, Finset.sum_const_zero, sub_self, norm_zero]
    exact mul_nonneg (by linarith) hD_nn
  · have h1s_pos : 0 < 1 - s := lt_of_le_of_ne h1s_nn (Ne.symm h1s)
    have hdouble : (1 - s) • ((∑ j : V, p j • z j) - (∑ k : V, q k • z k)) =
        ∑ j : V, ∑ k : V, (p j * q k) • (z j - z k) := by
      have hL : (1 - s) • (∑ j : V, p j • z j) = ∑ j : V, ∑ k : V, (p j * q k) • z j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hq_sum, smul_smul, mul_comm, Finset.mul_sum, Finset.sum_smul]
      have hR : (1 - s) • (∑ k : V, q k • z k) = ∑ j : V, ∑ k : V, (p j * q k) • z k := by
        rw [Finset.smul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hp_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
      rw [smul_sub, hL, hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub (p j * q k) (z j) (z k)).symm
    have hnorm_double : (1 - s) * ‖(∑ j : V, p j • z j) - (∑ k : V, q k • z k)‖ ≤
        (1 - s) ^ 2 * D := by
      have h1 : ‖(1 - s) • ((∑ j : V, p j • z j) - (∑ k : V, q k • z k))‖ =
          (1 - s) * ‖(∑ j : V, p j • z j) - (∑ k : V, q k • z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1s_pos]
      rw [← h1, hdouble]
      calc ‖∑ j : V, ∑ k : V, (p j * q k) • (z j - z k)‖
          ≤ ∑ j : V, ‖∑ k : V, (p j * q k) • (z j - z k)‖ := norm_sum_le _ _
        _ ≤ ∑ j : V, ∑ k : V, ‖(p j * q k) • (z j - z k)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ j : V, ∑ k : V, (p j * q k) * D :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_nn j) (hq_nn k))]
              exact mul_le_mul_of_nonneg_left (hD j k) (mul_nonneg (hp_nn j) (hq_nn k))
        _ = (∑ j : V, p j) * (∑ k : V, q k) * D := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
        _ = (1 - s) ^ 2 * D := by rw [hp_sum, hq_sum]; ring
    have hle1 : ‖(∑ j : V, p j • z j) - (∑ k : V, q k • z k)‖ ≤ (1 - s) * D := by
      have := mul_le_mul_of_nonneg_left hnorm_double (inv_nonneg.mpr h1s_pos.le)
      have hL : (1 - s)⁻¹ * ((1 - s) * ‖(∑ j : V, p j • z j) - (∑ k : V, q k • z k)‖) =
          ‖(∑ j : V, p j • z j) - (∑ k : V, q k • z k)‖ := by field_simp [h1s_pos.ne']
      have hR : (1 - s)⁻¹ * ((1 - s) ^ 2 * D) = (1 - s) * D := by field_simp [h1s_pos.ne']
      linarith
    exact hle1.trans (mul_le_mul_of_nonneg_right (by linarith) hD_nn)

omit [Nonempty V] in
private lemma pushSum_vec_unroll_tight [DecidableEq V] {A : ℕ → Matrix V V ℝ}
    {x g : ℕ → V → H} {α : ℕ → ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hstep : ∀ t i, x (t + 1) i = (∑ j : V, A t i j • x t j) - α t • g t i)
    {G : ℝ} (_hG_nn : 0 ≤ G) (hα_nn : ∀ t, 0 ≤ α t) (hg_bd : ∀ t j, ‖g t j‖ ≤ G)
    (s n : ℕ) (i : V) :
    ‖x (s + n) i - (∑ j : V, transitionMatrix A s n i j • x s j)‖ ≤
      (Fintype.card V : ℝ) * G * ∑ r ∈ Finset.range n, α (s + r) := by
  have hcol_T : ∀ a b, IsColumnStochastic (transitionMatrix A a b) := fun a b ↦ by
    induction b with
    | zero =>
      refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
      · by_cases h : u = v <;> simp [transitionMatrix, Matrix.one_apply, h]
      · simp [transitionMatrix, Matrix.one_apply]
    | succ b ih =>
      refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
      · rw [transitionMatrix_succ]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg ((hCol (a + b)).1 u w) (ih.1 w v)
      · rw [transitionMatrix_succ]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ w : V, ∑ u : V, A (a + b) u w * transitionMatrix A a b w v
            = ∑ w : V, (∑ u : V, A (a + b) u w) * transitionMatrix A a b w v :=
              Finset.sum_congr rfl fun w _ ↦ (Finset.sum_mul ..).symm
          _ = ∑ w : V, transitionMatrix A a b w v := by
              simp_rw [(hCol (a + b)).2, one_mul]
          _ = 1 := ih.2 v
  have hunroll : ∀ m a, x (s + m) a =
      (∑ j : V, transitionMatrix A s m a j • x s j) -
        ∑ r ∈ Finset.range m, α (s + r) •
          (∑ j : V, transitionMatrix A (s + r + 1) (m - 1 - r) a j • g (s + r) j) := by
    intro m
    induction m with
    | zero =>
      intro a
      simp only [transitionMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.range_zero, Finset.sum_empty,
        sub_zero, Nat.add_zero]
    | succ m ih =>
      intro a
      have h1 : x (s + (m + 1)) a =
          (∑ j : V, A (s + m) a j • x (s + m) j) - α (s + m) • g (s + m) a := by
        rw [← Nat.add_assoc]; exact hstep (s + m) a
      rw [h1]
      simp_rw [ih, smul_sub, Finset.sum_sub_distrib]
      have hmain : ∑ j : V, A (s + m) a j • ∑ k : V, transitionMatrix A s m j k • x s k =
          ∑ k : V, transitionMatrix A s (m + 1) a k • x s k := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_smul, transitionMatrix_succ]; rfl
      have hpert : (∑ j : V, A (s + m) a j •
            ∑ r ∈ Finset.range m, α (s + r) •
              ∑ k : V, transitionMatrix A (s + r + 1) (m - 1 - r) j k • g (s + r) k) +
          α (s + m) • g (s + m) a =
          ∑ r ∈ Finset.range (m + 1), α (s + r) •
            ∑ k : V, transitionMatrix A (s + r + 1) (m - r) a k • g (s + r) k := by
        rw [Finset.sum_range_succ]
        congr 1
        · simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrm : r < m := Finset.mem_range.mp hr
          have hidx : s + r + 1 + (m - 1 - r) = s + m := by omega
          have hidx2 : m - r = (m - 1 - r) + 1 := by omega
          simp_rw [smul_comm (A (s + m) a _) (α (s + r)), ← Finset.smul_sum]
          congr 1
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul, hidx2, transitionMatrix_succ, hidx]; rfl
        · simp [Matrix.one_apply]
      rw [hmain]
      have hsub_eq : (∑ k : V, transitionMatrix A s (m + 1) a k • x s k) -
          (∑ j : V, A (s + m) a j • ∑ r ∈ Finset.range m, α (s + r) •
            ∑ k : V, transitionMatrix A (s + r + 1) (m - 1 - r) j k • g (s + r) k) -
          α (s + m) • g (s + m) a =
          (∑ k : V, transitionMatrix A s (m + 1) a k • x s k) -
          ((∑ j : V, A (s + m) a j • ∑ r ∈ Finset.range m, α (s + r) •
            ∑ k : V, transitionMatrix A (s + r + 1) (m - 1 - r) j k • g (s + r) k) +
            α (s + m) • g (s + m) a) := by abel
      rw [hsub_eq, hpert]
      simp only [Nat.add_sub_cancel]
  rw [hunroll n i]
  have hneg : (∑ j : V, transitionMatrix A s n i j • x s j) -
      (∑ r ∈ Finset.range n, α (s + r) •
        ∑ j : V, transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j) -
      (∑ j : V, transitionMatrix A s n i j • x s j) =
      -(∑ r ∈ Finset.range n, α (s + r) •
        ∑ j : V, transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j) := by abel
  rw [hneg, norm_neg]
  calc ‖∑ r ∈ Finset.range n, α (s + r) •
          ∑ j : V, transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j‖
      ≤ ∑ r ∈ Finset.range n,
          ‖α (s + r) • ∑ j : V, transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range n, α (s + r) * ((Fintype.card V : ℝ) * G) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn (s + r))]
        refine mul_le_mul_of_nonneg_left ?_ (hα_nn (s + r))
        calc ‖∑ j : V, transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j‖
            ≤ ∑ j : V, ‖transitionMatrix A (s + r + 1) (n - 1 - r) i j • g (s + r) j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : V, G := Finset.sum_le_sum fun j _ ↦ by
              have hT := hcol_T (s + r + 1) (n - 1 - r)
              have hT_le1 : transitionMatrix A (s + r + 1) (n - 1 - r) i j ≤ 1 :=
                (Finset.single_le_sum (fun a _ ↦ hT.1 a j) (Finset.mem_univ i)).trans_eq (hT.2 j)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hT.1 i j)]
              exact (mul_le_mul hT_le1 (hg_bd (s + r) j) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul G)
          _ = (Fintype.card V : ℝ) * G := by simp
    _ = (Fintype.card V : ℝ) * G * ∑ r ∈ Finset.range n, α (s + r) := by
        rw [← Finset.sum_mul, mul_comm]

/-- **Subgradient-push consensus bound over time-varying directed graphs (`21.08`,
[nedic2015], Lemma 1).**
For column-stochastic time-varying mixing matrices `A : ℕ → Matrix V V ℝ` adapted to a
`B`-jointly strongly connected directed graph sequence with uniform positive self-loops and active
edge weights `η > 0`, consider the vector-valued subgradient-push update in an arbitrary real
Hilbert space `H`:
`x_{t+1} i = (∑ j, A_t i j • x_t j) - α_t • g_t i`, `y_{t+1} = A_t y_t` (`y_0 = 1`),
`z_t i = (y_t i)⁻¹ • x_t i`, with `α_t ≥ 0` and `‖g_t i‖ ≤ G`.
Setting `M = (|V| - 1) * B` and `q = 1 - η ^ (2 * M) ∈ [0, 1)`, this theorem establishes:
1. the uniform weight lower bound `y_t i ≥ η ^ M > 0`,
2. the geometric + stepsize-weighted pairwise consensus contraction
   `‖z_t i - z_t j‖ ≤ q^(t/M) D₀ + (2 |V| G / η^M) (∑_{r<t/M} q^(t/M-1-r) S_r + R_t)`
   where `D₀` is any initial diameter bound, `S_r = ∑_{m<M} α (r M + m)` is the `r`-th block
   stepsize sum, and `R_t = ∑_{m<t%M} α ((t/M) M + m)` is the trailing remainder sum, and
3. the identical bound on every node's deviation `‖z_t i - x̄_t‖` from the exact network average
   `x̄_t = |V|⁻¹ ∑ j, x_t j`.

This formalization differs from [nedic2015] Lemma 1 by working on an arbitrary real Hilbert space
`H` with explicit closed-form Dobrushin block-contraction constants. -/
@[main_result, cite nedic2015 "Lemma 1, directed subgradient-push consensus bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Geometric q^⌊t/M⌋ + stepsize-weighted perturbation bound")]
theorem subgradientPush_consensus_bound {A : ℕ → Matrix V V ℝ}
    {B : ℕ} {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η)
    {x : ℕ → V → H} {g : ℕ → V → H} {α : ℕ → ℝ} {G D₀ : ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hG_nn : 0 ≤ G)
    (hg_bd : ∀ t i, ‖g t i‖ ≤ G)
    (hD0 : ∀ i j : V, ‖x 0 i - x 0 j‖ ≤ D₀)
    (hstep : ∀ t i, x (t + 1) i = (∑ j : V, A t i j • x t j) - α t • g t i)
    (t : ℕ) (i : V) :
    let y := pushSumY A
    let M := (Fintype.card V - 1) * B
    let q := 1 - η ^ (2 * M)
    let xBar := (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x t j
    let bound :=
      q ^ (t / M) * D₀ +
        (2 * (Fintype.card V : ℝ) * G / η ^ M) *
          ((∑ r ∈ Finset.range (t / M),
              q ^ (t / M - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m)) +
            ∑ m ∈ Finset.range (t % M), α ((t / M) * M + m))
    0 < y t i ∧ η ^ M ≤ y t i ∧
      (∀ j : V, ‖(y t i)⁻¹ • x t i - (y t j)⁻¹ • x t j‖ ≤ bound) ∧
      ‖(y t i)⁻¹ • x t i - xBar‖ ≤ bound := by
  classical
  intro y M q xBar bound
  have hη_pos : 0 < η := hEdges.1
  have hη1 : η ≤ 1 := by
    have hdiag : η ≤ A 0 i i := hEdges.2.2.1 0 i
    exact hdiag.trans ((Finset.single_le_sum (fun a _ ↦ (hCol 0).1 a i)
      (Finset.mem_univ i)).trans_eq ((hCol 0).2 i))
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hη_pos.le hη1)
  have hq_le1 : q ≤ 1 := sub_le_self 1 (pow_nonneg hη_pos.le _)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hy_lb : ∀ s a, η ^ M ≤ y s a := pushSumY_ge_uniform_local hCol hConn hEdges
  have hy_pos : ∀ s a, 0 < y s a := fun s a ↦ lt_of_lt_of_le (pow_pos hη_pos M) (hy_lb s a)
  let z : ℕ → V → H := fun s a ↦ (y s a)⁻¹ • x s a
  have hD_avg : ∀ (s : ℕ) (Bnd : ℝ), (∀ a b : V, ‖z s a - z s b‖ ≤ Bnd) →
      ∀ a : V, ‖z s a - (Fintype.card V : ℝ)⁻¹ • ∑ b : V, x s b‖ ≤ Bnd := by
    intro s Bnd hBnd a
    have hsum_w : ∑ b : V, y s b / (Fintype.card V : ℝ) = 1 := by
      rw [← Finset.sum_div, sum_pushSumY_local hCol s, div_self hn_pos.ne']
    have hrew : z s a - (Fintype.card V : ℝ)⁻¹ • ∑ b : V, x s b =
        ∑ b : V, (y s b / (Fintype.card V : ℝ)) • (z s a - z s b) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [z]
      rw [smul_smul]
      congr 1; field_simp [(hy_pos s b).ne', hn_pos.ne']
    rw [hrew]
    calc ‖∑ b : V, (y s b / (Fintype.card V : ℝ)) • (z s a - z s b)‖
        ≤ ∑ b : V, ‖(y s b / (Fintype.card V : ℝ)) • (z s a - z s b)‖ := norm_sum_le _ _
      _ ≤ ∑ b : V, (y s b / (Fintype.card V : ℝ)) * Bnd :=
          Finset.sum_le_sum fun b _ ↦ by
            have hw_nn : 0 ≤ y s b / (Fintype.card V : ℝ) :=
              div_nonneg (hy_pos s b).le hn_pos.le
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
            exact mul_le_mul_of_nonneg_left (hBnd a b) hw_nn
      _ = (∑ b : V, y s b / (Fintype.card V : ℝ)) * Bnd := (Finset.sum_mul ..).symm
      _ = Bnd := by rw [hsum_w, one_mul]
  have hstep_ratio : ∀ (s n : ℕ) (γ : ℝ),
      (∀ a b : V, η ^ (2 * M) / (Fintype.card V : ℝ) ≤
          transitionMatrix A s n a b * y s b / y (s + n) a → True) →
      (∀ a b : V, γ ≤ transitionMatrix A s n a b * y s b / y (s + n) a) →
      ∀ (D : ℝ), (∀ a b : V, ‖z s a - z s b‖ ≤ D) →
      ∀ a b : V, ‖z (s + n) a - z (s + n) b‖ ≤
        (1 - (Fintype.card V : ℝ) * γ) * D +
          (2 * (Fintype.card V : ℝ) * G / η ^ M) * ∑ r ∈ Finset.range n, α (s + r) := by
    intro s n γ _ hγ D hD a b
    let T := transitionMatrix A s n
    let Q : Matrix V V ℝ := fun u v ↦ T u v * y s v / y (s + n) u
    have hT_nn : ∀ u v, 0 ≤ T u v := transitionMatrix_nonneg hEdges.2.1 s n
    have hTy : ∀ u, (T *ᵥ y s) u = y (s + n) u := fun u ↦
      (congrFun (pushSumY_add_local A s n) u).symm
    have hQ : IsRowStochastic Q := by
      refine ⟨fun u v ↦ div_nonneg (mul_nonneg (hT_nn u v) (hy_pos s v).le) (hy_pos (s + n) u).le,
        fun u ↦ ?_⟩
      simp only [Q, ← Finset.sum_div]
      have hnum : ∑ v : V, T u v * y s v = y (s + n) u := hTy u
      rw [hnum, div_self (hy_pos (s + n) u).ne']
    have hQ_z : ∀ u, ∑ v : V, Q u v • z s v =
        (y (s + n) u)⁻¹ • ∑ v : V, T u v • x s v := fun u ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [Q, z]
      rw [smul_smul, smul_smul]
      congr 1; field_simp [(hy_pos s v).ne', (hy_pos (s + n) u).ne']
    have hpert : ∀ u, ‖z (s + n) u - ∑ v : V, Q u v • z s v‖ ≤
        ((Fintype.card V : ℝ) * G / η ^ M) * ∑ r ∈ Finset.range n, α (s + r) := fun u ↦ by
      rw [hQ_z u]
      have heq : z (s + n) u - (y (s + n) u)⁻¹ • ∑ v : V, T u v • x s v =
          (y (s + n) u)⁻¹ • (x (s + n) u - ∑ v : V, T u v • x s v) := by
        dsimp only [z]; rw [smul_sub]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hy_pos (s + n) u))]
      have hinv : (y (s + n) u)⁻¹ ≤ (η ^ M)⁻¹ := inv_anti₀ (pow_pos hη_pos M) (hy_lb (s + n) u)
      have hun := pushSum_vec_unroll_tight hCol hstep hG_nn hα_nn hg_bd s n u
      calc (y (s + n) u)⁻¹ * ‖x (s + n) u - ∑ v : V, T u v • x s v‖
          ≤ (η ^ M)⁻¹ * ((Fintype.card V : ℝ) * G * ∑ r ∈ Finset.range n, α (s + r)) :=
            mul_le_mul hinv hun (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg hη_pos.le M))
        _ = ((Fintype.card V : ℝ) * G / η ^ M) * ∑ r ∈ Finset.range n, α (s + r) := by ring
    have hmix := dobrushin_mix_contraction hQ hγ (z s) hD a b
    have htri : ‖z (s + n) a - z (s + n) b‖ ≤
        ‖z (s + n) a - ∑ v : V, Q a v • z s v‖ +
        ‖(∑ v : V, Q a v • z s v) - (∑ v : V, Q b v • z s v)‖ +
        ‖z (s + n) b - ∑ v : V, Q b v • z s v‖ := by
      have heq : z (s + n) a - z (s + n) b =
          (z (s + n) a - ∑ v : V, Q a v • z s v) +
          ((∑ v : V, Q a v • z s v) - (∑ v : V, Q b v • z s v)) +
          -(z (s + n) b - ∑ v : V, Q b v • z s v) := by abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      exact add_le_add (norm_add_le _ _) le_rfl
    have htri' : ‖z (s + n) a - z (s + n) b‖ ≤
        ((Fintype.card V : ℝ) * G / η ^ M) * (∑ r ∈ Finset.range n, α (s + r)) +
        (1 - (Fintype.card V : ℝ) * γ) * D +
        ((Fintype.card V : ℝ) * G / η ^ M) * (∑ r ∈ Finset.range n, α (s + r)) :=
      htri.trans (add_le_add (add_le_add (hpert a) hmix) (hpert b))
    have hrew : ((Fintype.card V : ℝ) * G / η ^ M) * (∑ r ∈ Finset.range n, α (s + r)) +
        (1 - (Fintype.card V : ℝ) * γ) * D +
        ((Fintype.card V : ℝ) * G / η ^ M) * (∑ r ∈ Finset.range n, α (s + r)) =
        (1 - (Fintype.card V : ℝ) * γ) * D +
        (2 * (Fintype.card V : ℝ) * G / η ^ M) * ∑ r ∈ Finset.range n, α (s + r) := by ring
    linarith only [htri', hrew]
  have hD_block : ∀ k : ℕ, ∀ a b : V,
      ‖z (k * M) a - z (k * M) b‖ ≤
        q ^ k * D₀ + (2 * (Fintype.card V : ℝ) * G / η ^ M) *
          ∑ r ∈ Finset.range k, q ^ (k - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m) := by
    intro k
    induction k with
    | zero =>
      intro a b
      have h0 : z 0 = x 0 := by ext u; simp [z, y, pushSumY]
      simp [h0, hD0 a b]
    | succ k ih =>
      intro a b
      have hγ_lb : ∀ u v : V, η ^ (2 * M) / (Fintype.card V : ℝ) ≤
          transitionMatrix A (k * M) M u v * y (k * M) v / y (k * M + M) u := fun u v ↦ by
        have hP_lb := transitionMatrix_pos_of_joint_connectivity hConn hEdges (k * M) u v
        have hy_u : y (k * M + M) u ≤ Fintype.card V :=
          (Finset.single_le_sum (fun w _ ↦ (hy_pos (k * M + M) w).le) (Finset.mem_univ u)).trans_eq
            (sum_pushSumY_local hCol (k * M + M))
        have hnum : η ^ (2 * M) ≤ transitionMatrix A (k * M) M u v * y (k * M) v := by
          rw [two_mul, pow_add]
          exact mul_le_mul hP_lb (hy_lb (k * M) v) (pow_nonneg hη_pos.le M)
            (transitionMatrix_nonneg hEdges.2.1 (k * M) M u v)
        exact div_le_div₀ (mul_nonneg (transitionMatrix_nonneg hEdges.2.1 (k * M) M u v)
          (hy_pos (k * M) v).le) hnum (hy_pos (k * M + M) u) hy_u
      have hst := hstep_ratio (k * M) M (η ^ (2 * M) / (Fintype.card V : ℝ))
        (fun _ _ _ ↦ trivial) hγ_lb _ ih a b
      have hq_eq : 1 - (Fintype.card V : ℝ) * (η ^ (2 * M) / (Fintype.card V : ℝ)) = q := by
        dsimp only [q]; rw [mul_div_cancel₀ _ hn_pos.ne']
      rw [Nat.add_mul, Nat.one_mul]
      rw [hq_eq] at hst
      refine hst.trans_eq ?_
      rw [Finset.sum_range_succ]
      have hsum_eq : q * ∑ r ∈ Finset.range k,
            q ^ (k - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m) =
          ∑ r ∈ Finset.range k, q ^ (k - r) * ∑ m ∈ Finset.range M, α (r * M + m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        have hidx : k - r = (k - 1 - r) + 1 := by omega
        rw [hidx, pow_succ', mul_assoc]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ']
      rw [mul_add, ← mul_assoc]
      have hmul_c : q * (2 * (Fintype.card V : ℝ) * G / η ^ M *
            ∑ r ∈ Finset.range k, q ^ (k - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m)) =
          2 * (Fintype.card V : ℝ) * G / η ^ M *
            (q * ∑ r ∈ Finset.range k, q ^ (k - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m)) := by
        ring
      rw [hmul_c, hsum_eq]; ring
  have hD_all : ∀ a b : V, ‖z t a - z t b‖ ≤ bound := by
    intro a b
    have hsplit : (t / M) * M + t % M = t := by rw [mul_comm]; exact Nat.div_add_mod t M
    have hst := hstep_ratio ((t / M) * M) (t % M) 0 (fun _ _ _ ↦ trivial)
      (fun u v ↦ div_nonneg (mul_nonneg (transitionMatrix_nonneg hEdges.2.1 _ _ u v)
        (hy_pos _ v).le) (hy_pos _ u).le) _ (hD_block (t / M)) a b
    rw [hsplit] at hst
    simp only [mul_zero, sub_zero, one_mul] at hst
    refine hst.trans_eq ?_
    dsimp only [bound]; ring
  exact ⟨hy_pos t i, hy_lb t i, fun j ↦ hD_all i j, hD_avg t bound hD_all i⟩

end DGDTimeVaryingAndPush

end

end OptimizationDynamics.Convergence.Distributed
