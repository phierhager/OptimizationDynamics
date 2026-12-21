/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Distributed.GradientTracking
public import OptimizationDynamics.Distributed.TimeVaryingGraph
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extended Gradient Tracking: Time-Varying DIGing, Push-DIGing, and Stochastic GT (`21.09`)

Complements `OptimizationDynamics.Convergence.Distributed.GradientTracking` (`[qu2018]`) over an
arbitrary real Hilbert space `H`:

* **Time-varying DIGing linear convergence** (`[nedic2017]`, Theorem 3.2):
  `diging_time_varying_linear_convergence` establishes exact zero-bias linear convergence
  `(1 - α μ / 4)^k` for time-varying doubly stochastic mixing matrices `W : ℕ → Matrix V V ℝ`
  having uniform spectral mixing gap `ρ ∈ [0, 1)`.
* **Directed Push-DIGing linear convergence** (`[nedic2017]`, Theorem 4.1):
  `push_diging_small_gain_linear_convergence` establishes exact zero-bias geometric convergence
  under the Push-DIGing coupled optimality, consensus, and tracking-error small-gain contraction.
* **Stochastic gradient tracking (`DSGT`)** (`[pu2021]`, Theorem 1):
  `stochastic_gradient_tracking_expected_convergence` proves expected linear convergence
  `(1 - α μ / 4)^k` with zero heterogeneity penalty `σ_*² = 0` and explicit `O(α σ² / (μ |V|))`
  linear worker speedup under conditionally unbiased, pairwise uncorrelated local gradient noise.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section TimeVaryingDIGing

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory of time-varying DIGing / Gradient Tracking:
`x_{k+1} = W_k x_k - α y_k`, `y_{k+1} = W_k y_k + (∇F(x_{k+1}) - ∇F(x_k))`, initialized at
`y_0 = ∇F(x_0)`. -/
def digingTimeVaryingTrajectory (W : ℕ → Matrix V V ℝ) (F : V → H → H) (α : ℝ) (x₀ : V → H) :
    ℕ → (V → H) × (V → H)
  | 0 => (x₀, fun i ↦ F i (x₀ i))
  | k + 1 => gradientTrackingStep (W k) F α (digingTimeVaryingTrajectory W F α x₀ k)

private lemma tv_gt_coeff_bounds {ρ μ L α : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα_pos : 0 < α)
    (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * L ^ 2)) :
    let δ := 1 - ρ ^ 2
    let β := 16 * L ^ 2 * α / (μ * δ)
    let γ := 128 * L ^ 2 * α ^ 3 / (μ * δ ^ 3)
    ((1 - α * μ / 2) + γ * (8 * L ^ 4 * α ^ 2 / δ) ≤ 1 - α * μ / 4) ∧
    ((3 * L ^ 2 / μ) * α + β * ((1 + ρ ^ 2) / 2) + γ * (24 * L ^ 2 / δ) ≤
      (1 - α * μ / 4) * β) ∧
    (β * (2 * α ^ 2 / δ) + γ * ((1 + ρ ^ 2) / 2 + 4 * L ^ 2 * α ^ 2 / δ) ≤
      (1 - α * μ / 4) * γ) ∧
    (0 ≤ 1 - α * μ / 4) := by
  intro δ β γ
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hmuL2 : μ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hL_pos)]; exact pow_le_pow_left₀ hμ.le hμL 2
  have hLα_bd : L ^ 2 * α ^ 2 / δ ≤ μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) := by
    have hα_sq : α ^ 2 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_ub 2
    have hmul := mul_le_mul_of_nonneg_left hα_sq (show 0 ≤ L ^ 2 / δ by positivity)
    have halg : L ^ 2 / δ * (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 = μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) := by
      field_simp [hL_pos.ne', hδ_pos.ne']; ring
    have hlhs : L ^ 2 / δ * α ^ 2 = L ^ 2 * α ^ 2 / δ := by ring
    linarith
  have hrate_4 : α * μ / 4 ≤ δ / 8 := by
    calc α * μ / 4
        = α * (μ / 4) := by ring
      _ ≤ (μ * δ ^ 2 / (64 * L ^ 2)) * (μ / 4) :=
          mul_le_mul_of_nonneg_right hα_ub (by positivity)
      _ = (μ ^ 2 / L ^ 2) * (δ ^ 2 / 256) := by ring
      _ ≤ 1 * (δ ^ 2 / 256) := mul_le_mul_of_nonneg_right hmuL2 (by positivity)
      _ ≤ δ / 8 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : γ * (8 * L ^ 4 * α ^ 2 / δ) =
        (1024 * (L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4))) * (α * μ) := by
      dsimp [γ]; field_simp [hμ.ne', hδ_pos.ne']; ring
    have h4 : L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) ≤ 1 / 4096 := by
      have hα_sq : α ^ 2 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_ub 2
      have hα_4 : α ^ 4 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg α) hα_sq 2
        linarith [show (α ^ 2) ^ 2 = α ^ 4 by ring,
          show ((μ * δ ^ 2 / (64 * L ^ 2)) ^ 2) ^ 2 = (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 by ring]
      have hmul := mul_le_mul_of_nonneg_left hα_4 (show 0 ≤ L ^ 6 / (μ ^ 2 * δ ^ 4) by positivity)
      have halg : L ^ 6 / (μ ^ 2 * δ ^ 4) * (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 =
          (μ ^ 2 / L ^ 2) * (δ ^ 4 / 16777216) := by
        field_simp [hL_pos.ne', hμ.ne', hδ_pos.ne']; ring
      have hδ4 : δ ^ 4 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hδ_pos.le hδ_le1 4
      have hbd : (μ ^ 2 / L ^ 2) * (δ ^ 4 / 16777216) ≤ 1 / 4096 :=
        (mul_le_mul hmuL2 (by linarith [hδ4] : δ ^ 4 / 16777216 ≤ 1 / 4096)
          (by positivity) zero_le_one).trans (by norm_num)
      linarith [hmul, halg, hbd,
        show L ^ 6 / (μ ^ 2 * δ ^ 4) * α ^ 4 = L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) by ring]
    rw [heq]; nlinarith [mul_pos hα_pos hμ]
  · have h1 : (3 * L ^ 2 / μ) * α = β * (3 / 16 * δ) := by
      dsimp [β]; field_simp [hμ.ne', hδ_pos.ne']
    have h2 : γ * (24 * L ^ 2 / δ) ≤ β * (δ / 16) := by
      have heq : γ * (24 * L ^ 2 / δ) = β * (192 * (L ^ 2 * α ^ 2 / δ ^ 3)) := by
        dsimp [β, γ]; field_simp [hμ.ne', hδ_pos.ne']; ring
      have hbd : 192 * (L ^ 2 * α ^ 2 / δ ^ 3) ≤ δ / 16 := by
        have hdiv := div_le_div_of_nonneg_right hLα_bd (sq_nonneg δ)
        have hlhs : (L ^ 2 * α ^ 2 / δ) / δ ^ 2 = L ^ 2 * α ^ 2 / δ ^ 3 := by
          field_simp [hδ_pos.ne']
        have hrhs : (μ ^ 2 * δ ^ 3 / (4096 * L ^ 2)) / δ ^ 2 =
            (μ ^ 2 / L ^ 2) * (δ / 4096) := by field_simp [hδ_pos.ne', hL_pos.ne']
        rw [hlhs, hrhs] at hdiv
        nlinarith [mul_le_mul_of_nonneg_right hmuL2 (show 0 ≤ δ / 4096 by positivity)]
      rw [heq]; exact mul_le_mul_of_nonneg_left hbd hβ_pos.le
    have h3 : β * (α * μ / 4) ≤ β * (δ / 8) := mul_le_mul_of_nonneg_left hrate_4 hβ_pos.le
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf]
    have hcomb : β * (1 - δ / 2) + γ * (24 * L ^ 2 / δ) ≤ β * (1 - δ / 2) + β * (δ / 16) := by
      linarith only [h2]
    have halg : β * (δ / 4) + (β * (1 - δ / 2) + β * (δ / 16)) + β * (δ / 8) =
        β - β * (δ / 16) := by ring
    have hβδ_nn : 0 ≤ β * (δ / 16) := by positivity
    have hrhs : (1 - α * μ / 4) * β = β - β * (α * μ / 4) := by ring
    linarith only [h1, hcomb, h3, halg, hβδ_nn, hrhs]
  · have h1 : β * (2 * α ^ 2 / δ) = γ * (δ / 4) := by
      dsimp only [β, γ, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
    have h2 : 4 * L ^ 2 * α ^ 2 / δ ≤ δ / 8 := by
      have hbd : μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) = (μ ^ 2 / L ^ 2) * (δ ^ 2 * (δ / 4096)) := by ring
      have h3 : (μ ^ 2 / L ^ 2) * (δ ^ 2 * (δ / 4096)) ≤ 1 * (1 * (δ / 4096)) := by
        have hm1 : δ ^ 2 * (δ / 4096) ≤ 1 * (δ / 4096) :=
          mul_le_mul_of_nonneg_right hδ2_le1 (by positivity)
        exact mul_le_mul hmuL2 hm1 (by positivity) zero_le_one
      have h4 : L ^ 2 * α ^ 2 / δ ≤ δ / 4096 := by linarith only [hLα_bd, hbd, h3]
      have h5 : 4 * L ^ 2 * α ^ 2 / δ = 4 * (L ^ 2 * α ^ 2 / δ) := by ring
      linarith only [h4, h5, hδ_pos]
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    have hmul_2 : γ * (4 * L ^ 2 * α ^ 2 / δ) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left h2 hγ_pos.le
    have hmul_r : γ * (α * μ / 4) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left hrate_4 hγ_pos.le
    rw [hhalf]
    have hdist_l : γ * (1 - δ / 2 + 4 * L ^ 2 * α ^ 2 / δ) =
        γ * (1 - δ / 2) + γ * (4 * L ^ 2 * α ^ 2 / δ) := by ring
    have halg : γ * (δ / 4) + γ * (1 - δ / 2) + γ * (δ / 8) + γ * (δ / 8) = γ := by ring
    have hdist_r : (1 - α * μ / 4) * γ = γ - γ * (α * μ / 4) := by ring
    linarith only [h1, hmul_2, hmul_r, hdist_l, halg, hdist_r]
  · linarith

omit [Nonempty V] in
private lemma tv_gt_avg_inv {W : ℕ → Matrix V V ℝ} {ρ : ℝ}
    (hW : ∀ k, HasSpectralMixingGap (W k) ρ) (F : V → H → H) (α : ℝ) (x₀ : V → H) (k : ℕ) :
    avgVec (digingTimeVaryingTrajectory W F α x₀ k).2 =
      avgVec (fun i ↦ F i ((digingTimeVaryingTrajectory W F α x₀ k).1 i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      set prev := digingTimeVaryingTrajectory W F α x₀ k
      set xNext : V → H := fun i ↦ mixVec (W k) prev.1 i - α • prev.2 i
      have hy_eq : (digingTimeVaryingTrajectory W F α x₀ (k + 1)).2 =
          fun i ↦ mixVec (W k) prev.2 i + (F i (xNext i) - F i (prev.1 i)) := rfl
      have hx_eq : (digingTimeVaryingTrajectory W F α x₀ (k + 1)).1 = xNext := rfl
      rw [hy_eq, hx_eq]
      have havg_y : avgVec (fun i ↦ mixVec (W k) prev.2 i + (F i (xNext i) - F i (prev.1 i))) =
          avgVec (mixVec (W k) prev.2) + avgVec (fun i ↦ F i (xNext i)) -
            avgVec (fun i ↦ F i (prev.1 i)) := by
        simp only [avgVec, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
        abel
      rw [havg_y, avgVec_mixVec (hW k).col_sum prev.2, ih]
      abel

private lemma tv_gt_mix_sub_avg {W : Matrix V V ℝ} {ρ : ℝ}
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
  have hsub := tv_gt_mix_sub_avg hW y₀ dF 1 (sum_sub_avgVec ΔF)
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

private lemma tv_gt_one_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * (L : ℝ) ^ 2))
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let nxt := gradientTrackingStep W F α (x₀, y₀)
    ‖avgVec nxt.1 - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy nxt.1) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy nxt.2) ≤
      (1 - α * μ / 4) * (‖avgVec x₀ - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀)) := by
  intro δ β γ nxt
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith [hρ_nn, hρ_lt]
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ_le1]
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨hc_e, hc_x, hc_y, _⟩ := tv_gt_coeff_bounds hρ_nn hρ_lt hμ hμL hα_pos hα_ub
  have hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
    have h1 : α ≤ 1 / (64 * (L : ℝ)) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hμδ : μ * δ ^ 2 ≤ (L : ℝ) := by nlinarith [hμL, hδ2_le1, hμ]
      nlinarith
    refine h1.trans ?_
    rw [mul_comm ((L : ℝ) + μ)⁻¹, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hα_inv_mu : α ≤ μ⁻¹ := by
    have h1 : α ≤ 1 / (64 * μ) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmuL2 : μ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      have hμδ : μ ^ 2 * δ ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith [hmuL2, hδ2_le1, sq_nonneg μ]
      nlinarith
    refine h1.trans ?_
    rw [one_div, inv_le_inv₀ (by positivity) hμ]; linarith
  set ex := ‖avgVec x₀ - xStar‖ ^ 2
  set cx := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
  set cy := (Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀
  have hx1 : nxt.1 = fun i ↦ mixVec W x₀ i - α • y₀ i := rfl
  have hy1 : nxt.2 = fun i ↦ mixVec W y₀ i + (F i (nxt.1 i) - F i (x₀ i)) := rfl
  have havg_x : avgVec nxt.1 = avgVec x₀ - α • avgVec (fun i ↦ F i (x₀ i)) := by
    rw [hx1]
    simp only [avgVec, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    rw [show (Fintype.card V : ℝ)⁻¹ • ∑ i : V, mixVec W x₀ i = avgVec x₀ from
      avgVec_mixVec hW.col_sum x₀, smul_comm]
    have h := congrArg (fun z : H ↦ α • z) havg_y0
    dsimp only [avgVec] at h ⊢; rw [h]
  have he_next : ‖avgVec nxt.1 - xStar‖ ^ 2 ≤
      (1 - α * μ / 2) * ex + (3 * (L : ℝ) ^ 2 / μ) * α * cx := by
    have hsplit : avgVec nxt.1 - xStar =
        ((avgVec x₀ - α • FAvg F (avgVec x₀)) - xStar) -
          α • (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)) := by
      rw [havg_x]; module
    have hy := young_sub_sq ((avgVec x₀ - α • FAvg F (avgVec x₀)) - xStar)
      (α • (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)))
      (show 0 < α * μ / 2 by positivity)
    have hcontr := strongSmooth_grad_step_contraction
      (avg_strongConvexOn hf) (avg_hasFDerivAt hF) (avg_lipschitzWith hL) hμ hμL hxStar
      hα_pos.le hα_ub_L (avgVec x₀)
    have h1 : (1 + α * μ / 2) * ‖(avgVec x₀ - α • FAvg F (avgVec x₀)) - xStar‖ ^ 2 ≤
        (1 - α * μ / 2) * ex := by
      have hle : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
        nlinarith [mul_pos hα_pos hμ]
      have hm1 := mul_le_mul_of_nonneg_left hcontr (show 0 ≤ 1 + α * μ / 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖avgVec x₀ - xStar‖)
      dsimp only [ex]
      linarith [hm1, hm2]
    have h2 : (1 + (α * μ / 2)⁻¹) *
        ‖α • (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀))‖ ^ 2 ≤
        (3 * (L : ℝ) ^ 2 / μ) * α * cx := by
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
      have hgd := norm_avg_grad_sub_sq_le hL x₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow, ← mul_assoc]
      have hm1 := mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg ‖avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)‖)
      have hm2 := mul_le_mul_of_nonneg_left hgd (show 0 ≤ 3 * α / μ by positivity)
      dsimp only [cx]
      have hrew : 3 * α / μ * ((L : ℝ) ^ 2 * (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) =
          3 * (L : ℝ) ^ 2 / μ * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) := by ring
      linarith [hm1, hm2, hrew]
    rw [hsplit]; linarith [hy, h1, h2]
  have hcx_next : (Fintype.card V : ℝ)⁻¹ * consensusEnergy nxt.1 ≤
      ((1 + ρ ^ 2) / 2) * cx + (2 * α ^ 2 / δ) * cy := by
    let dy : V → H := fun i ↦ avgVec y₀ - y₀ i
    have hdy_sum : ∑ i : V, dy i = 0 := by
      simp only [dy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, avgVec]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
    have hsub := tv_gt_mix_sub_avg hW x₀ dy α hdy_sum
    have hshift : consensusEnergy nxt.1 =
        consensusEnergy (fun i ↦ mixVec W x₀ i + α • dy i) := by
      have havg_r : avgVec (fun r ↦ mixVec W x₀ r + α • dy r) = avgVec x₀ := by
        simp only [avgVec, Finset.sum_add_distrib, ← Finset.smul_sum, hdy_sum, smul_zero, add_zero]
        exact avgVec_mixVec hW.col_sum x₀
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvec : nxt.1 i - avgVec nxt.1 =
          (mixVec W x₀ i + α • dy i) - avgVec (fun r ↦ mixVec W x₀ r + α • dy r) := by
        have hi := congrArg (· i) hx1
        rw [havg_x, ← havg_y0, havg_r, hi]; dsimp only [dy]; module
      rw [hvec]
    have hnorm : ∑ i : V, ‖dy i‖ ^ 2 = consensusEnergy y₀ :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hr : ‖dy i‖ = ‖y₀ i - avgVec y₀‖ := norm_sub_rev (avgVec y₀) (y₀ i)
        rw [hr]
    rw [hshift]
    rw [hnorm] at hsub
    have hsc := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn_pos.le)
    dsimp only [cx, cy, δ]
    have heq : (Fintype.card V : ℝ)⁻¹ *
        ((1 + ρ ^ 2) / 2 * consensusEnergy x₀ + 2 / (1 - ρ ^ 2) * α ^ 2 * consensusEnergy y₀) =
        (1 + ρ ^ 2) / 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
          2 * α ^ 2 / (1 - ρ ^ 2) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀) := by
      ring
    linarith
  have hcy_next : (Fintype.card V : ℝ)⁻¹ * consensusEnergy nxt.2 ≤
      ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * cy +
        (24 * (L : ℝ) ^ 2 / δ) * cx + (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex :=
    tv_gt_hcy_next hW hL hμ hμL hxStar hα_pos hα_ub x₀ y₀ havg_y0
  have h1 := he_next
  have h2 := mul_le_mul_of_nonneg_left hcx_next hβ_pos.le
  have h3 := mul_le_mul_of_nonneg_left hcy_next hγ_pos.le
  have hex_nn : 0 ≤ ex := sq_nonneg _
  have hcx_nn : 0 ≤ cx := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖x₀ i - avgVec x₀‖)
  have hcy_nn : 0 ≤ cy := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖y₀ i - avgVec y₀‖)
  have hce := mul_le_mul_of_nonneg_right hc_e hex_nn
  have hcx := mul_le_mul_of_nonneg_right hc_x hcx_nn
  have hcy := mul_le_mul_of_nonneg_right hc_y hcy_nn
  rw [mul_add] at h2
  rw [mul_add, mul_add] at h3
  have hrhs_dist : (1 - α * μ / 4) * (ex + β * cx + γ * cy) =
      (1 - α * μ / 4) * ex + (1 - α * μ / 4) * β * cx + (1 - α * μ / 4) * γ * cy := by ring
  dsimp only [ex, cx, cy] at h1 h2 h3 hce hcx hcy hrhs_dist ⊢
  rw [hrhs_dist]
  linarith only [h1, h2, h3, hce, hcx, hcy]

/-- **Time-varying DIGing linear convergence (`21.09`, [nedic2017], Theorem 3.2).**
For a sequence of symmetric doubly stochastic mixing matrices `W : ℕ → Matrix V V ℝ` with uniform
spectral mixing gap `ρ ∈ [0, 1)`, `μ`-strongly convex `L`-smooth local objectives on an arbitrary
real Hilbert space `H`, and constant stepsize `0 < α ≤ μ (1 - ρ²)² / (64 L²)`, time-varying
DIGing converges linearly to the exact global minimizer `xStar` at rate `(1 - α μ / 4)^k` with
zero steady-state heterogeneity bias.

This formalization differs from [nedic2017] Theorem 3.2 by phrasing the uniform mixing condition
via per-step spectral mixing gap `HasSpectralMixingGap (W k) ρ` over an arbitrary real Hilbert
space `H` and establishing the exact three-term Lyapunov contraction with closed-form constants. -/
@[main_result, cite nedic2017 "Theorem 3.2, linear convergence of time-varying DIGing"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Exact linear convergence (1 − αμ/4)ᵏ for time-varying graphs")]
theorem diging_time_varying_linear_convergence {W : ℕ → Matrix V V ℝ} {ρ : ℝ}
    (hW : ∀ k, HasSpectralMixingGap (W k) ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * (L : ℝ) ^ 2))
    (x₀ : V → H) (k : ℕ) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let st := digingTimeVaryingTrajectory W F α x₀
    let Vlyap := fun j ↦
      ‖avgVec (st j).1 - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st j).1) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st j).2)
    Vlyap k ≤ (1 - α * μ / 4) ^ k * Vlyap 0 ∧
      ∑ i : V, ‖(st k).1 i - xStar‖ ^ 2 ≤
        (1 - α * μ / 4) ^ k * (max (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β) * Vlyap 0) := by
  intro δ β γ st Vlyap
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := (hW 0).2.2.1
  have hρ_lt : ρ < 1 := (hW 0).2.2.2.1
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨_, _, _, hq_nn⟩ := tv_gt_coeff_bounds hρ_nn hρ_lt hμ hμL hα_pos hα_ub
  have hV_rate : Vlyap k ≤ (1 - α * μ / 4) ^ k * Vlyap 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : Vlyap (k + 1) ≤ (1 - α * μ / 4) * Vlyap k :=
          tv_gt_one_step (hW k) hf hF hL hμ hμL hxStar hα_pos hα_ub
            (st k).1 (st k).2 (tv_gt_avg_inv hW F α x₀ k)
        calc Vlyap (k + 1)
            ≤ (1 - α * μ / 4) * Vlyap k := hstep
          _ ≤ (1 - α * μ / 4) * ((1 - α * μ / 4) ^ k * Vlyap 0) :=
              mul_le_mul_of_nonneg_left ih hq_nn
          _ = (1 - α * μ / 4) ^ (k + 1) * Vlyap 0 := by rw [pow_succ']; ring
  refine ⟨hV_rate, ?_⟩
  have hdecomp := sum_norm_sub_eq_add (st k).1 xStar
  have hle_V : ∑ i : V, ‖(st k).1 i - xStar‖ ^ 2 ≤
      max (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β) * Vlyap k := by
    rw [hdecomp]
    have h1 : (Fintype.card V : ℝ) * ‖avgVec (st k).1 - xStar‖ ^ 2 ≤
        max (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β) * ‖avgVec (st k).1 - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : consensusEnergy (st k).1 ≤
        max (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β) *
          (β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st k).1)) := by
      have heq : consensusEnergy (st k).1 =
          ((Fintype.card V : ℝ) / β) *
            (β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st k).1)) := by
        field_simp [hn_pos.ne', hβ_pos.ne']
      have hnn : 0 ≤ β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st k).1) :=
        mul_nonneg hβ_pos.le (mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖(st k).1 i - avgVec (st k).1‖))
      have hm := mul_le_mul_of_nonneg_right (le_max_right (Fintype.card V : ℝ)
        ((Fintype.card V : ℝ) / β)) hnn
      linarith [heq, hm]
    have h3 : 0 ≤ max (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β) *
        (γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (st k).2)) :=
      mul_nonneg (le_trans hn_pos.le (le_max_left (Fintype.card V : ℝ)
        ((Fintype.card V : ℝ) / β)))
        (mul_nonneg hγ_pos.le (mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
            sq_nonneg ‖(st k).2 i - avgVec (st k).2‖)))
    dsimp only [Vlyap]
    linarith only [h1, h2, h3]
  exact hle_V.trans <| by
    have hm := mul_le_mul_of_nonneg_left hV_rate
      (le_trans hn_pos.le (le_max_left (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / β)))
    linarith only [hm]

end TimeVaryingDIGing

section PushDIGingAndStochasticGT

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for Push-DIGing (`[nedic2017]`, Section 4) over time-varying
column-stochastic directed mixing matrices `A : ℕ → Matrix V V ℝ` in a real Hilbert space `H`:
`w_{k+1} = A_k w_k` (`w_0 = 1`),
`z_{k+1} = A_k (z_k - α • y_k)`,
`x_k i = (w_k i)⁻¹ • z_k i`,
`y_{k+1} = A_k (y_k + (F(x_{k+1}) - F(x_k)))` (`y_0 i = F i (x_0 i)`). -/
def IsPushDIGing (A : ℕ → Matrix V V ℝ) (F : V → H → H) (α : ℝ)
    (w : ℕ → V → ℝ) (z y x : ℕ → V → H) : Prop :=
  (∀ i, w 0 i = 1) ∧
  (∀ k i, w (k + 1) i = ∑ j : V, A k i j * w k j) ∧
  (∀ k i, z (k + 1) i = ∑ j : V, A k i j • (z k j - α • y k j)) ∧
  (∀ k i, x k i = (w k i)⁻¹ • z k i) ∧
  (∀ i, y 0 i = F i (x 0 i)) ∧
  (∀ k i, y (k + 1) i = ∑ j : V, A k i j • (y k j + (F j (x (k + 1) j) - F j (x k j))))

private lemma push_diging_coeff_bounds {ρ μ L α w_min S : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hw_pos : 0 < w_min) (hw_le1 : w_min ≤ 1) (hS_ge2 : 2 ≤ S)
    (hα_pos : 0 < α)
    (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 3 * w_min / (64 * L ^ 2 * S)) :
    let δ := 1 - ρ ^ 2
    let β := 16 * L ^ 2 * w_min⁻¹ ^ 2 * α / (μ * δ)
    let γ := 128 * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let K := 4 * S / δ
    (1 - α * μ / 2) + γ * (6 * K * L ^ 4 * α ^ 2) ≤ 1 - α * μ / 4 ∧
      (3 * L ^ 2 * w_min⁻¹ ^ 2 / μ) * α + β * ((1 + ρ ^ 2) / 2) +
          γ * (12 * K * L ^ 2 * w_min⁻¹ ^ 2) ≤ (1 - α * μ / 4) * β ∧
      β * (2 * α ^ 2 / δ) +
          γ * ((1 + ρ ^ 2) / 2 + 6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ) ≤
        (1 - α * μ / 4) * γ ∧
      0 ≤ 1 - α * μ / 4 := by
  intro δ β γ K
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith
  have hδ3_le1 : δ ^ 3 ≤ 1 := by nlinarith
  have hS_pos : 0 < S := by linarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hmuL2 : μ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hL_pos)]; exact pow_le_pow_left₀ hμ.le hμL 2
  have hα_sq : α ^ 2 ≤ μ ^ 2 * δ ^ 6 * w_min ^ 2 / (4096 * L ^ 4 * S ^ 2) := by
    have := pow_le_pow_left₀ hα_pos.le hα_ub 2
    refine this.trans_eq ?_; ring
  have hrate_4 : α * μ / 4 ≤ δ / 16 := by
    have hm := mul_le_mul_of_nonneg_right hα_ub (show 0 ≤ μ / 4 by positivity)
    have hrew : μ * δ ^ 3 * w_min / (64 * L ^ 2 * S) * (μ / 4) =
        (μ ^ 2 / L ^ 2) * (δ ^ 2 * w_min / S) * (δ / 256) := by
      field_simp [hL_pos.ne', hS_pos.ne']; ring
    have hf1 : δ ^ 2 * w_min / S ≤ 1 := by
      rw [div_le_one hS_pos]
      have : δ ^ 2 * w_min ≤ 1 := by nlinarith
      linarith
    have hf2 : (μ ^ 2 / L ^ 2) * (δ ^ 2 * w_min / S) ≤ 1 :=
      (mul_le_mul hmuL2 hf1 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hf3 := mul_le_mul_of_nonneg_right hf2 (show 0 ≤ δ / 256 by positivity)
    linarith only [hm, hrew, hf3, hδ_pos]
  refine ⟨?_, ?_, ?_, by linarith only [hrate_4, hδ_le1]⟩
  · have hrew : γ * (6 * K * L ^ 4 * α ^ 2) =
        (3072 * S * L ^ 6 * w_min⁻¹ ^ 2 * α ^ 4 / (μ ^ 2 * δ ^ 4)) * (α * μ) := by
      dsimp only [γ, K, δ]; field_simp [hμ.ne', hδ_pos.ne']; ring
    have hα4 : α ^ 4 ≤ μ ^ 4 * δ ^ 12 * w_min ^ 4 / (4096 ^ 2 * L ^ 8 * S ^ 4) := by
      have : α ^ 4 = (α ^ 2) ^ 2 := by ring
      rw [this]
      exact (pow_le_pow_left₀ (sq_nonneg α) hα_sq 2).trans_eq (by ring)
    have hbd : 3072 * S * L ^ 6 * w_min⁻¹ ^ 2 * α ^ 4 / (μ ^ 2 * δ ^ 4) ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hα4
        (show 0 ≤ 3072 * S * L ^ 6 * w_min⁻¹ ^ 2 / (μ ^ 2 * δ ^ 4) by positivity)
      have halg : 3072 * S * L ^ 6 * w_min⁻¹ ^ 2 / (μ ^ 2 * δ ^ 4) *
          (μ ^ 4 * δ ^ 12 * w_min ^ 4 / (4096 ^ 2 * L ^ 8 * S ^ 4)) =
          (μ ^ 2 / L ^ 2) * (δ ^ 8 * w_min ^ 2 / S ^ 3) * (3072 / 4096 ^ 2) := by
        field_simp [hμ.ne', hL_pos.ne', hδ_pos.ne', hw_pos.ne', hS_pos.ne']
      have hw2 : w_min ^ 2 ≤ 1 := by nlinarith
      have hδ8 : δ ^ 8 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      have hS3 : 1 ≤ S ^ 3 := by nlinarith
      have hf1 : δ ^ 8 * w_min ^ 2 / S ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hf2 : (μ ^ 2 / L ^ 2) * (δ ^ 8 * w_min ^ 2 / S ^ 3) ≤ 1 :=
        (mul_le_mul hmuL2 hf1 (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hf3 := mul_le_mul_of_nonneg_right hf2 (show (0 : ℝ) ≤ 3072 / 4096 ^ 2 by norm_num)
      have hlhs : 3072 * S * L ^ 6 * w_min⁻¹ ^ 2 / (μ ^ 2 * δ ^ 4) * α ^ 4 =
          3072 * S * L ^ 6 * w_min⁻¹ ^ 2 * α ^ 4 / (μ ^ 2 * δ ^ 4) := by ring
      linarith only [hm, halg, hf3, hlhs]
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_right hbd (mul_pos hα_pos hμ).le
    linarith only [hm]
  · have h1 : (3 * L ^ 2 * w_min⁻¹ ^ 2 / μ) * α = β * (3 * δ / 16) := by
      dsimp only [β, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']
    have h2 : γ * (12 * K * L ^ 2 * w_min⁻¹ ^ 2) ≤ β * (δ / 8) := by
      have heq : γ * (12 * K * L ^ 2 * w_min⁻¹ ^ 2) =
          β * (384 * S * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ ^ 3) := by
        dsimp only [β, γ, K, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
      have hbd : 384 * S * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ ^ 3 ≤ δ / 8 := by
        have hm := mul_le_mul_of_nonneg_left hα_sq
          (show 0 ≤ 384 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 3 by positivity)
        have halg : 384 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 3 *
            (μ ^ 2 * δ ^ 6 * w_min ^ 2 / (4096 * L ^ 4 * S ^ 2)) =
            (μ ^ 2 / L ^ 2) * (δ ^ 2 / S) * (384 / 4096 * δ) := by
          field_simp [hL_pos.ne', hδ_pos.ne', hw_pos.ne', hS_pos.ne']
        have hf1 : δ ^ 2 / S ≤ 1 := by rw [div_le_one hS_pos]; linarith
        have hf2 : (μ ^ 2 / L ^ 2) * (δ ^ 2 / S) ≤ 1 :=
          (mul_le_mul hmuL2 hf1 (by positivity) zero_le_one).trans_eq (one_mul 1)
        have hf3 := mul_le_mul_of_nonneg_right hf2 (show 0 ≤ 384 / 4096 * δ by positivity)
        have hlhs : 384 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 3 * α ^ 2 =
            384 * S * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ ^ 3 := by ring
        linarith only [hm, halg, hf3, hlhs, hδ_pos]
      rw [heq]; exact mul_le_mul_of_nonneg_left hbd hβ_pos.le
    have h3 : β * (α * μ / 4) ≤ β * (δ / 16) := mul_le_mul_of_nonneg_left hrate_4 hβ_pos.le
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf, h1]
    have halg : β * (3 * δ / 16) + β * (1 - δ / 2) + β * (δ / 8) + β * (δ / 16) =
        β - β * (δ / 8) := by ring
    have hdist_r : (1 - α * μ / 4) * β = β - β * (α * μ / 4) := by ring
    have hdist_l : β * (1 - δ / 2) = β - β * (δ / 2) := by ring
    have hnn : 0 ≤ β * (δ / 8) := by positivity
    linarith only [h2, h3, halg, hdist_r, hdist_l, hnn]
  · have h1 : β * (2 * α ^ 2 / δ) = γ * (δ / 4) := by
      dsimp only [β, γ, δ]; field_simp [hμ.ne', show 1 - ρ ^ 2 ≠ 0 by exact hδ_pos.ne']; ring
    have h2 : 6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ ≤ δ / 8 := by
      have hm := mul_le_mul_of_nonneg_left hα_sq
        (show 0 ≤ 24 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 2 by positivity)
      have halg : 24 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 2 *
          (μ ^ 2 * δ ^ 6 * w_min ^ 2 / (4096 * L ^ 4 * S ^ 2)) =
          (μ ^ 2 / L ^ 2) * (δ ^ 3 / S) * (24 / 4096 * δ) := by
        field_simp [hL_pos.ne', hδ_pos.ne', hw_pos.ne', hS_pos.ne']
      have hf1 : δ ^ 3 / S ≤ 1 := by rw [div_le_one hS_pos]; linarith
      have hf2 : (μ ^ 2 / L ^ 2) * (δ ^ 3 / S) ≤ 1 :=
        (mul_le_mul hmuL2 hf1 (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hf3 := mul_le_mul_of_nonneg_right hf2 (show 0 ≤ 24 / 4096 * δ by positivity)
      have hlhs : 6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ =
          24 * S * L ^ 2 * w_min⁻¹ ^ 2 / δ ^ 2 * α ^ 2 := by dsimp only [K]; ring
      linarith only [hm, halg, hf3, hlhs, hδ_pos]
    have hmul_2 : γ * (6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left h2 hγ_pos.le
    have hmul_r : γ * (α * μ / 4) ≤ γ * (δ / 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrate_4, hδ_pos]) hγ_pos.le
    have hhalf : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp [δ]; ring
    rw [hhalf]
    have hdist_l : γ * (1 - δ / 2 + 6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ) =
        γ * (1 - δ / 2) + γ * (6 * K * L ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ) := by ring
    have halg : γ * (δ / 4) + γ * (1 - δ / 2) + γ * (δ / 8) + γ * (δ / 8) = γ := by ring
    have hdist_r : (1 - α * μ / 4) * γ = γ - γ * (α * μ / 4) := by ring
    linarith only [h1, hmul_2, hmul_r, hdist_l, halg, hdist_r]

private lemma push_diging_he_next
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α w_min : ℝ} (hα_pos : 0 < α) (hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2)
    (hα_inv_mu : α ≤ μ⁻¹) (hw_pos : 0 < w_min)
    (wj : V → ℝ) (zj z1 yj xj : V → H)
    (hw_lb : ∀ i, w_min ≤ wj i)
    (hx_def : ∀ i, xj i = (wj i)⁻¹ • zj i)
    (havg_z1 : avgVec z1 = avgVec zj - α • avgVec yj)
    (havg_yj : avgVec yj = avgVec (fun i ↦ F i (xj i))) :
    ‖avgVec z1 - xStar‖ ^ 2 ≤
      (1 - α * μ / 2) * ‖avgVec zj - xStar‖ ^ 2 +
        (3 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 / μ) * α *
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖zj i - wj i • avgVec zj‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let ex := ‖avgVec zj - xStar‖ ^ 2
  let u : V → H := fun i ↦ zj i - wj i • avgVec zj
  let cu := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖u i‖ ^ 2
  have hsplit : avgVec z1 - xStar =
      ((avgVec zj - α • FAvg F (avgVec zj)) - xStar) -
        α • (avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)) := by
    rw [havg_z1, havg_yj]; module
  have hy := young_sub_sq ((avgVec zj - α • FAvg F (avgVec zj)) - xStar)
    (α • (avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)))
    (show 0 < α * μ / 2 by positivity)
  have hcs := strongSmooth_grad_step_contraction
    (avg_strongConvexOn hf) (avg_hasFDerivAt hF) (avg_lipschitzWith hL) hμ hμL hxStar
    hα_pos.le hα_ub_L (avgVec zj)
  have h1 : (1 + α * μ / 2) *
      ‖(avgVec zj - α • FAvg F (avgVec zj)) - xStar‖ ^ 2 ≤ (1 - α * μ / 2) * ex := by
    have hle : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
      have hp : 0 ≤ (α * μ) ^ 2 / 2 := by positivity
      have hd : (1 - α * μ / 2) - (1 + α * μ / 2) * (1 - α * μ) = (α * μ) ^ 2 / 2 := by ring
      linarith only [hp, hd]
    have hm1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 1 + α * μ / 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖avgVec zj - xStar‖)
    dsimp only [ex]; linarith only [hm1, hm2]
  have hgd : ‖avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)‖ ^ 2 ≤
      (L : ℝ) ^ 2 * (w_min⁻¹ ^ 2 * cu) := by
    have hdiff : avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj) =
        avgVec (fun i ↦ F i (xj i) - F i (avgVec zj)) := by
      simp only [FAvg, avgVec, Finset.sum_sub_distrib, smul_sub]
    rw [hdiff]
    have hcs_avg : ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 := by
      have h := sum_norm_sub_eq_add (fun i ↦ F i (xj i) - F i (avgVec zj)) (0 : H)
      simp only [sub_zero] at h
      have hc_nn : 0 ≤ consensusEnergy (fun i ↦ F i (xj i) - F i (avgVec zj)) :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left
        (show (Fintype.card V : ℝ) * ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 ≤
          ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 by linarith only [h, hc_nn])
        (inv_nonneg.mpr hn_pos.le)
      have hl : (Fintype.card V : ℝ)⁻¹ *
          ((Fintype.card V : ℝ) * ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2) =
          ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 := by
        field_simp [hn_pos.ne']
      linarith only [hm, hl]
    have hlip : ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := (hL i).dist_le_mul (xj i) (avgVec zj)
      rw [dist_eq_norm, dist_eq_norm] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
    have hmin_c : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2 ≤
        w_min⁻¹ ^ 2 * cu := by
      have hpt : ∀ i : V, ‖xj i - avgVec zj‖ ^ 2 ≤ w_min⁻¹ ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
        have hw_p : 0 < wj i := lt_of_lt_of_le hw_pos (hw_lb i)
        have heq : xj i - avgVec zj = (wj i)⁻¹ • u i := by
          dsimp only [u]; rw [hx_def i, smul_sub, smul_smul, inv_mul_cancel₀ hw_p.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_p), mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hw_pos (hw_lb i)) 2) (sq_nonneg _)
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
      rw [← Finset.mul_sum] at hs
      exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by dsimp only [cu, u]; ring)
    calc _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 := hcs_avg
      _ ≤ (Fintype.card V : ℝ)⁻¹ * ((L : ℝ) ^ 2 * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hn_pos.le)
      _ = (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2) := by ring
      _ ≤ (L : ℝ) ^ 2 * (w_min⁻¹ ^ 2 * cu) := mul_le_mul_of_nonneg_left hmin_c (sq_nonneg _)
  have h2 : (1 + (α * μ / 2)⁻¹) *
      ‖α • (avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj))‖ ^ 2 ≤
      (3 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 / μ) * α * cu := by
    have hcoeff : (1 + (α * μ / 2)⁻¹) * α ^ 2 ≤ 3 * α / μ := by
      have heq : (1 + (α * μ / 2)⁻¹) * α ^ 2 = α * (α + 2 / μ) := by
        field_simp [hα_pos.ne', hμ.ne']
      have h1 : α ≤ 1 / μ := by rwa [one_div]
      have hsum : 1 / μ + 2 / μ = 3 / μ := by ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left (show α + 2 / μ ≤ 3 / μ by linarith only [h1, hsum])
        hα_pos.le
      have hrew : α * (3 / μ) = 3 * α / μ := by ring
      linarith only [hm, hrew]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow, ← mul_assoc]
    have hm1 := mul_le_mul_of_nonneg_right hcoeff
      (sq_nonneg ‖avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)‖)
    have hm2 := mul_le_mul_of_nonneg_left hgd (show 0 ≤ 3 * α / μ by positivity)
    have hrew : 3 * α / μ * ((L : ℝ) ^ 2 * (w_min⁻¹ ^ 2 * cu)) =
        3 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 / μ * α * cu := by ring
    linarith only [hm1, hm2, hrew]
  rw [hsplit]; linarith only [hy, h1, h2]

private lemma push_diging_hcv_next
    {Aj : Matrix V V ℝ} (hCol : IsColumnStochastic Aj)
    {ρ w_min α : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hcontr : ∀ (d : V → H), ∑ i : V, d i = 0 →
      ∑ i : V, ‖∑ a : V, Aj i a • d a‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖d i‖ ^ 2)
    (hw_pos : 0 < w_min) (hα_pos : 0 < α)
    {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} (hxStar : FAvg F xStar = 0)
    (hαL_le1 : (L : ℝ) * α ≤ 1)
    (wj w1 : V → ℝ) (zj z1 yj y1 xj x1 : V → H)
    (hsum_wj : ∑ i : V, wj i = Fintype.card V)
    (hw_lbj : ∀ i, w_min ≤ wj i) (hw_lb1 : ∀ i, w_min ≤ w1 i)
    (hw_step : ∀ i, w1 i = ∑ a : V, Aj i a * wj a)
    (hy_step : ∀ i, y1 i = ∑ a : V, Aj i a • (yj a + (F a (x1 a) - F a (xj a))))
    (hx_defj : ∀ i, xj i = (wj i)⁻¹ • zj i) (hx_def1 : ∀ i, x1 i = (w1 i)⁻¹ • z1 i)
    (havg_z1 : avgVec z1 = avgVec zj - α • avgVec yj)
    (havg_yj : avgVec yj = avgVec (fun i ↦ F i (xj i)))
    (hcu_next : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z1 i - w1 i • avgVec z1‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖zj i - wj i • avgVec zj‖ ^ 2) +
        (2 * α ^ 2 / (1 - ρ ^ 2)) *
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖yj i - wj i • avgVec yj‖ ^ 2)) :
    let δ := 1 - ρ ^ 2
    let S := 1 + (Fintype.card V : ℝ)
    let cuj := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖zj i - wj i • avgVec zj‖ ^ 2
    let cvj := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖yj i - wj i • avgVec yj‖ ^ 2
    let cv1 := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖y1 i - w1 i • avgVec y1‖ ^ 2
    let ex := ‖avgVec zj - xStar‖ ^ 2
    cv1 ≤ ((1 + ρ ^ 2) / 2 + 6 * (4 * S / δ) * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 * α ^ 2 / δ) * cvj +
      (12 * (4 * S / δ) * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2) * cuj +
      (6 * (4 * S / δ) * (L : ℝ) ^ 4 * α ^ 2) * ex := by
  intro δ S cuj cvj cv1 ex
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := by positivity
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hρ2_bd : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
      field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    have hsq : 0 ≤ (1 - ρ ^ 2) ^ 2 := sq_nonneg _
    have hd : (1 + ρ ^ 2) * (1 + ρ ^ 2) - 2 * ρ ^ 2 * 2 = (1 - ρ ^ 2) ^ 2 := by ring
    linarith only [hsq, hd]
  have hη_c2 : (1 + (δ / (1 + ρ ^ 2))⁻¹) * ρ ^ 2 ≤ 2 / δ := by
    have h1 : 1 + (δ / (1 + ρ ^ 2))⁻¹ = 2 / δ := by
      field_simp [hδ_pos.ne', show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (show ρ ^ 2 ≤ 1 by linarith only [hδ_pos])
  have hw_ubj : ∀ i : V, wj i ≤ Fintype.card V := fun i ↦
    (Finset.single_le_sum (fun a _ ↦ le_trans hw_pos.le (hw_lbj a)) (Finset.mem_univ i)).trans_eq
      hsum_wj
  have hsum_A : ∀ (f : V → H), ∑ i : V, ∑ a : V, Aj i a • f a = ∑ a : V, f a := fun f ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_smul, hCol.2 a, one_smul]
  let u : V → H := fun i ↦ zj i - wj i • avgVec zj
  let v : V → H := fun i ↦ yj i - wj i • avgVec yj
  let cu1 := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z1 i - w1 i • avgVec z1‖ ^ 2
  let ΔF : V → H := fun a ↦ F a (x1 a) - F a (xj a)
  let dF : V → H := fun a ↦ ΔF a - wj a • avgVec ΔF
  have hv_sum : ∑ i : V, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_wj, avgVec]
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hv_next_eq : ∀ i : V, y1 i - w1 i • avgVec y1 = ∑ a : V, Aj i a • (v a + dF a) := fun i ↦ by
    have havg_y1 : avgVec y1 = avgVec yj + avgVec ΔF := by
      simp only [avgVec]
      rw [show ∑ a : V, y1 a = ∑ a : V, yj a + ∑ a : V, ΔF a by
        simp_rw [hy_step]; rw [hsum_A (fun a ↦ yj a + ΔF a), Finset.sum_add_distrib], smul_add]
    rw [hy_step i, hw_step i, havg_y1, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [v, dF, ΔF]; module
  have hzero : ∑ a : V, (v a + dF a) = 0 := by
    have hd_sum : ∑ a : V, dF a = 0 := by
      simp only [dF, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_wj, avgVec]
      rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
    rw [Finset.sum_add_distrib, hv_sum, hd_sum, add_zero]
  have hc1 := hcontr (fun a ↦ v a + dF a) hzero
  have hsum_y : ∑ a : V, ‖v a + dF a‖ ^ 2 ≤
      (1 + δ / (1 + ρ ^ 2)) * ∑ a : V, ‖v a‖ ^ 2 +
        (1 + (δ / (1 + ρ ^ 2))⁻¹) * ∑ a : V, ‖dF a‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ young_add_sq (v a) (dF a) hη_pos
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hcv1_raw : cv1 ≤ ((1 + ρ ^ 2) / 2) * cvj +
      (2 / δ) * ((Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖dF a‖ ^ 2) := by
    have htot : ∑ i : V, ‖y1 i - w1 i • avgVec y1‖ ^ 2 ≤
        ((1 + ρ ^ 2) / 2) * ∑ a : V, ‖v a‖ ^ 2 + (2 / δ) * ∑ a : V, ‖dF a‖ ^ 2 := by
      simp_rw [hv_next_eq]
      refine hc1.trans ((mul_le_mul_of_nonneg_left hsum_y (sq_nonneg ρ)).trans ?_)
      have hnn_v : 0 ≤ ∑ a : V, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnn_d : 0 ≤ ∑ a : V, ‖dF a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hρ2_bd hnn_v
      have h2 := mul_le_mul_of_nonneg_right hη_c2 hnn_d
      have hdist : ρ ^ 2 * ((1 + δ / (1 + ρ ^ 2)) * ∑ a : V, ‖v a‖ ^ 2 +
          (1 + (δ / (1 + ρ ^ 2))⁻¹) * ∑ a : V, ‖dF a‖ ^ 2) =
          (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 * ∑ a : V, ‖v a‖ ^ 2 +
            (1 + (δ / (1 + ρ ^ 2))⁻¹) * ρ ^ 2 * ∑ a : V, ‖dF a‖ ^ 2 := by ring
      linarith only [h1, h2, hdist]
    exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by dsimp only [cv1, cvj, v]; ring)
  have hdF_sum : (Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖dF a‖ ^ 2 ≤
      2 * S * ((Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖ΔF a‖ ^ 2) := by
    have hw2_sum : ∑ a : V, (wj a) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc ∑ a : V, (wj a) ^ 2
          ≤ ∑ a : V, (Fintype.card V : ℝ) * wj a :=
            Finset.sum_le_sum fun a _ ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hw_ubj a) (le_trans hw_pos.le (hw_lbj a))
        _ = (Fintype.card V : ℝ) * ∑ a : V, wj a := (Finset.mul_sum ..).symm
        _ = (Fintype.card V : ℝ) ^ 2 := by rw [hsum_wj]; ring
    have havg_sq : (Fintype.card V : ℝ) * ‖avgVec ΔF‖ ^ 2 ≤ ∑ a : V, ‖ΔF a‖ ^ 2 := by
      have h := sum_norm_sub_eq_add ΔF (0 : H)
      simp only [sub_zero] at h
      have hc_nn : 0 ≤ consensusEnergy ΔF := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith only [h, hc_nn]
    have hpt : ∀ a : V, ‖dF a‖ ^ 2 ≤ 2 * ‖ΔF a‖ ^ 2 + 2 * (wj a) ^ 2 * ‖avgVec ΔF‖ ^ 2 := fun a ↦ by
      have hy := young_sub_sq (ΔF a) (wj a • avgVec ΔF) one_pos
      rw [inv_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show (1 : ℝ) + 1 = 2 by norm_num] at hy
      have hrew : 2 * (wj a ^ 2 * ‖avgVec ΔF‖ ^ 2) = 2 * wj a ^ 2 * ‖avgVec ΔF‖ ^ 2 := by ring
      linarith only [hy, hrew]
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
    have hm := mul_le_mul_of_nonneg_right hw2_sum (sq_nonneg ‖avgVec ΔF‖)
    have hcard_sq : (Fintype.card V : ℝ) ^ 2 * ‖avgVec ΔF‖ ^ 2 ≤
        (Fintype.card V : ℝ) * ∑ a : V, ‖ΔF a‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left havg_sq hn_pos.le
      have hr : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * ‖avgVec ΔF‖ ^ 2) =
          (Fintype.card V : ℝ) ^ 2 * ‖avgVec ΔF‖ ^ 2 := by ring
      linarith only [h, hr]
    have htot : ∑ a : V, ‖dF a‖ ^ 2 ≤ 2 * S * ∑ a : V, ‖ΔF a‖ ^ 2 := by
      dsimp only [S]; linarith only [hs, hm, hcard_sq]
    exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have havg_y_bd : ‖avgVec yj‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 * cuj + 2 * (L : ℝ) ^ 2 * ex := by
    rw [havg_yj]
    have hy := young_add_sq (avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj))
      (FAvg F (avgVec zj) - FAvg F xStar) one_pos
    rw [show (avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)) +
        (FAvg F (avgVec zj) - FAvg F xStar) = avgVec (fun i ↦ F i (xj i)) by
      rw [hxStar]; abel, inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy
    have h1 : ‖avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (w_min⁻¹ ^ 2 * cuj) := by
      have hdiff : avgVec (fun i ↦ F i (xj i)) - FAvg F (avgVec zj) =
          avgVec (fun i ↦ F i (xj i) - F i (avgVec zj)) := by
        simp only [FAvg, avgVec, Finset.sum_sub_distrib, smul_sub]
      rw [hdiff]
      have hcs_avg : ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 ≤
          (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 := by
        have h := sum_norm_sub_eq_add (fun i ↦ F i (xj i) - F i (avgVec zj)) (0 : H)
        simp only [sub_zero] at h
        have hc_nn : 0 ≤ consensusEnergy (fun i ↦ F i (xj i) - F i (avgVec zj)) :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hm := mul_le_mul_of_nonneg_left
          (show (Fintype.card V : ℝ) * ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 ≤
            ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 by linarith only [h, hc_nn])
          (inv_nonneg.mpr hn_pos.le)
        have hl : (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) *
            ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2) =
            ‖avgVec (fun i ↦ F i (xj i) - F i (avgVec zj))‖ ^ 2 := by field_simp [hn_pos.ne']
        linarith only [hm, hl]
      have hlip : ∑ i : V, ‖F i (xj i) - F i (avgVec zj)‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := (hL i).dist_le_mul (xj i) (avgVec zj)
        rw [dist_eq_norm, dist_eq_norm] at h
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
      have hmin_c : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2 ≤
          w_min⁻¹ ^ 2 * cuj := by
        have hpt : ∀ i : V, ‖xj i - avgVec zj‖ ^ 2 ≤ w_min⁻¹ ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
          have hw_p : 0 < wj i := lt_of_lt_of_le hw_pos (hw_lbj i)
          have heq : xj i - avgVec zj = (wj i)⁻¹ • u i := by
            dsimp only [u]; rw [hx_defj i, smul_sub, smul_smul, inv_mul_cancel₀ hw_p.ne', one_smul]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_p), mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (inv_anti₀ hw_pos (hw_lbj i)) 2) (sq_nonneg _)
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
        rw [← Finset.mul_sum] at hs
        exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)).trans_eq
          (by dsimp only [cuj, u]; ring)
      exact hcs_avg.trans ((mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hn_pos.le)).trans
        (by rw [show (Fintype.card V : ℝ)⁻¹ * ((L : ℝ) ^ 2 * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2) =
              (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖xj i - avgVec zj‖ ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hmin_c (sq_nonneg _)))
    have h2 : ‖FAvg F (avgVec zj) - FAvg F xStar‖ ^ 2 ≤ (L : ℝ) ^ 2 * ex := by
      have hl := (avg_lipschitzWith hL).dist_le_mul (avgVec zj) xStar
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow _ _ _)
    have hrew : 2 * ((L : ℝ) ^ 2 * (w_min⁻¹ ^ 2 * cuj)) =
        2 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 * cuj := by ring
    linarith only [hy, h1, h2, hrew]
  have hdx_bd : (Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖x1 a - xj a‖ ^ 2 ≤
      6 * w_min⁻¹ ^ 2 * cuj + 3 * w_min⁻¹ ^ 2 * (2 * α ^ 2 / δ) * cvj +
        6 * (L : ℝ) ^ 2 * α ^ 2 * ex + 6 * (L : ℝ) ^ 2 * α ^ 2 * w_min⁻¹ ^ 2 * cuj := by
    have hpt : ∀ a : V, ‖x1 a - xj a‖ ^ 2 ≤
        3 * α ^ 2 * ‖avgVec yj‖ ^ 2 +
          3 * w_min⁻¹ ^ 2 * ‖z1 a - w1 a • avgVec z1‖ ^ 2 +
          3 * w_min⁻¹ ^ 2 * ‖u a‖ ^ 2 := fun a ↦ by
      have hw_p : 0 < wj a := lt_of_lt_of_le hw_pos (hw_lbj a)
      have hw1_p : 0 < w1 a := lt_of_lt_of_le hw_pos (hw_lb1 a)
      let p1 := -(α • avgVec yj)
      let p2 := (w1 a)⁻¹ • (z1 a - w1 a • avgVec z1)
      let p3 := -((wj a)⁻¹ • u a)
      have heq : x1 a - xj a = p1 + (p2 + p3) := by
        dsimp only [p1, p2, p3, u]
        rw [hx_def1 a, hx_defj a, smul_sub, smul_sub, smul_smul, smul_smul,
          inv_mul_cancel₀ hw1_p.ne', inv_mul_cancel₀ hw_p.ne', one_smul, one_smul, havg_z1]
        abel
      have hy1 := young_add_sq p1 (p2 + p3) (show (0 : ℝ) < 2 by norm_num)
      have hy2 := young_add_sq p2 p3 one_pos
      rw [show (1 : ℝ) + 2 = 3 by norm_num, show (1 : ℝ) + (2 : ℝ)⁻¹ = 3 / 2 by norm_num] at hy1
      rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy2
      have h3 : ‖x1 a - xj a‖ ^ 2 ≤ 3 * ‖p1‖ ^ 2 + 3 * ‖p2‖ ^ 2 + 3 * ‖p3‖ ^ 2 := by
        rw [heq]; linarith only [hy1, hy2]
      have hp1 : ‖p1‖ ^ 2 = α ^ 2 * ‖avgVec yj‖ ^ 2 := by
        dsimp only [p1]; rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
      have hp2 : ‖p2‖ ^ 2 ≤ w_min⁻¹ ^ 2 * ‖z1 a - w1 a • avgVec z1‖ ^ 2 := by
        dsimp only [p2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw1_p), mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hw_pos (hw_lb1 a)) 2) (sq_nonneg _)
      have hp3 : ‖p3‖ ^ 2 ≤ w_min⁻¹ ^ 2 * ‖u a‖ ^ 2 := by
        dsimp only [p3]; rw [norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hw_p), mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hw_pos (hw_lbj a)) 2) (sq_nonneg _)
      linarith only [h3, hp1, hp2, hp3]
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    have hsc := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
    have hl : (Fintype.card V : ℝ)⁻¹ *
        ((Fintype.card V : ℝ) * (3 * α ^ 2 * ‖avgVec yj‖ ^ 2) +
          3 * w_min⁻¹ ^ 2 * ∑ a : V, ‖z1 a - w1 a • avgVec z1‖ ^ 2 +
          3 * w_min⁻¹ ^ 2 * ∑ a : V, ‖u a‖ ^ 2) =
        3 * α ^ 2 * ‖avgVec yj‖ ^ 2 + 3 * w_min⁻¹ ^ 2 * cu1 + 3 * w_min⁻¹ ^ 2 * cuj := by
      dsimp only [cu1, cuj, u]; field_simp [hn_pos.ne']
    have hcu_le1 : cu1 ≤ cuj + (2 * α ^ 2 / δ) * cvj := by
      have hnn : 0 ≤ cuj := mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hhalf : (1 + ρ ^ 2) / 2 ≤ 1 := by linarith only [hδ_pos]
      have hm := mul_le_mul_of_nonneg_right hhalf hnn
      linarith only [hcu_next, hm]
    have hm1 := mul_le_mul_of_nonneg_left havg_y_bd (show 0 ≤ 3 * α ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hcu_le1 (show 0 ≤ 3 * w_min⁻¹ ^ 2 by positivity)
    linarith only [hsc, hl, hm1, hm2]
  have hΔF_bd : (Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖ΔF a‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖x1 a - xj a‖ ^ 2) := by
    have hlip : ∑ a : V, ‖ΔF a‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ a : V, ‖x1 a - xj a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h := (hL a).dist_le_mul (x1 a) (xj a)
      rw [dist_eq_norm, dist_eq_norm] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
    exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have hL2α2 : (L : ℝ) ^ 2 * α ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (by positivity) hαL_le1 2
    linarith only [h, show ((L : ℝ) * α) ^ 2 = (L : ℝ) ^ 2 * α ^ 2 by ring]
  have hdx_clean : (Fintype.card V : ℝ)⁻¹ * ∑ a : V, ‖x1 a - xj a‖ ^ 2 ≤
      12 * w_min⁻¹ ^ 2 * cuj + 6 * w_min⁻¹ ^ 2 * α ^ 2 / δ * cvj +
        6 * (L : ℝ) ^ 2 * α ^ 2 * ex := by
    have hcu_nn : 0 ≤ cuj := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hL2α2 (show 0 ≤ 6 * w_min⁻¹ ^ 2 * cuj by positivity)
    have hr1 : 3 * w_min⁻¹ ^ 2 * (2 * α ^ 2 / δ) = 6 * w_min⁻¹ ^ 2 * α ^ 2 / δ := by ring
    rw [hr1] at hdx_bd
    linarith only [hdx_bd, hm]
  have hcomb := hcv1_raw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hdF_sum.trans (mul_le_mul_of_nonneg_left
      (hΔF_bd.trans (mul_le_mul_of_nonneg_left hdx_clean (sq_nonneg _))) (by positivity)))
    (by positivity)))
  refine hcomb.trans_eq ?_; ring

private lemma push_diging_hcu_next
    {Aj : Matrix V V ℝ} {ρ α : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hcontr : ∀ (d : V → H), ∑ i : V, d i = 0 →
      ∑ i : V, ‖∑ a : V, Aj i a • d a‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖d i‖ ^ 2)
    (wj w1 : V → ℝ) (zj z1 yj : V → H)
    (hsum_wj : ∑ i : V, wj i = Fintype.card V)
    (hw_step : ∀ i, w1 i = ∑ a : V, Aj i a * wj a)
    (hz_step : ∀ i, z1 i = ∑ a : V, Aj i a • (zj a - α • yj a))
    (havg_z1 : avgVec z1 = avgVec zj - α • avgVec yj) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z1 i - w1 i • avgVec z1‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖zj i - wj i • avgVec zj‖ ^ 2) +
        (2 * α ^ 2 / (1 - ρ ^ 2)) *
          ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖yj i - wj i • avgVec yj‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let δ := 1 - ρ ^ 2
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := by positivity
  have hρ2_bd : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
      field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    have hsq : 0 ≤ (1 - ρ ^ 2) ^ 2 := sq_nonneg _
    have hd : (1 + ρ ^ 2) * (1 + ρ ^ 2) - 2 * ρ ^ 2 * 2 = (1 - ρ ^ 2) ^ 2 := by ring
    linarith only [hsq, hd]
  have hη_c2 : (1 + (δ / (1 + ρ ^ 2))⁻¹) * ρ ^ 2 ≤ 2 / δ := by
    have h1 : 1 + (δ / (1 + ρ ^ 2))⁻¹ = 2 / δ := by
      field_simp [hδ_pos.ne', show 1 + ρ ^ 2 ≠ 0 by positivity]; dsimp [δ]; ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (show ρ ^ 2 ≤ 1 by linarith only [hδ_pos])
  let u : V → H := fun i ↦ zj i - wj i • avgVec zj
  let v : V → H := fun i ↦ yj i - wj i • avgVec yj
  have hu_sum : ∑ i : V, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_wj, avgVec]
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hv_sum : ∑ i : V, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_wj, avgVec]
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hu_next_eq : ∀ i : V, z1 i - w1 i • avgVec z1 = ∑ a : V, Aj i a • (u a - α • v a) :=
    fun i ↦ by
      rw [hz_step i, hw_step i, havg_z1, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [u, v]; module
  have hzero : ∑ a : V, (u a - α • v a) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hu_sum, hv_sum, smul_zero, sub_self]
  have hc1 := hcontr (fun a ↦ u a - α • v a) hzero
  have hsum_y : ∑ a : V, ‖u a - α • v a‖ ^ 2 ≤
      (1 + δ / (1 + ρ ^ 2)) * ∑ a : V, ‖u a‖ ^ 2 +
        (1 + (δ / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ∑ a : V, ‖v a‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ by
      have hy := young_sub_sq (u a) (α • v a) hη_pos
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
      exact hy
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    refine hs.trans_eq ?_; ring
  have htot : ∑ i : V, ‖z1 i - w1 i • avgVec z1‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * ∑ a : V, ‖u a‖ ^ 2 + (2 * α ^ 2 / δ) * ∑ a : V, ‖v a‖ ^ 2 := by
    simp_rw [hu_next_eq]
    refine hc1.trans ((mul_le_mul_of_nonneg_left hsum_y (sq_nonneg ρ)).trans ?_)
    have hnn_u : 0 ≤ ∑ a : V, ‖u a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn_v : 0 ≤ ∑ a : V, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hρ2_bd hnn_u
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hη_c2 (sq_nonneg α)) hnn_v
    have hdist : ρ ^ 2 * ((1 + δ / (1 + ρ ^ 2)) * ∑ a : V, ‖u a‖ ^ 2 +
        (1 + (δ / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ∑ a : V, ‖v a‖ ^ 2) =
        (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 * ∑ a : V, ‖u a‖ ^ 2 +
          (1 + (δ / (1 + ρ ^ 2))⁻¹) * ρ ^ 2 * α ^ 2 * ∑ a : V, ‖v a‖ ^ 2 := by ring
    have hr2 : 2 / δ * α ^ 2 = 2 * α ^ 2 / δ := by ring
    rw [hr2] at h2
    linarith only [h1, h2, hdist]
  exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)).trans_eq
    (by dsimp only [u, v, δ]; ring)

private lemma push_diging_lyap_combine
    {e1 u1 v1 e u v β γ q a11 a12 a22 a23 a31 a32 a33 : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : e1 ≤ a11 * e + a12 * u)
    (h2 : u1 ≤ a22 * u + a23 * v)
    (h3 : v1 ≤ a33 * v + a32 * u + a31 * e)
    (hc1 : a11 + γ * a31 ≤ q)
    (hc2 : a12 + β * a22 + γ * a32 ≤ q * β)
    (hc3 : β * a23 + γ * a33 ≤ q * γ) :
    e1 + β * u1 + γ * v1 ≤ q * (e + β * u + γ * v) := by
  have hm2 := mul_le_mul_of_nonneg_left h2 hβ
  have hm3 := mul_le_mul_of_nonneg_left h3 hγ
  have hec := mul_le_mul_of_nonneg_right hc1 he
  have huc := mul_le_mul_of_nonneg_right hc2 hu
  have hvc := mul_le_mul_of_nonneg_right hc3 hv
  linarith only [h1, hm2, hm3, hec, huc, hvc]

/-- **Directed Push-DIGing linear convergence (`21.09`, [nedic2017], Theorem 4.1).**
For a sequence of (generally non-symmetric) column-stochastic mixing matrices
`A : ℕ → Matrix V V ℝ` whose zero-sum subspace contracts uniformly with factor `ρ ∈ [0, 1)`,
`∀ k d, ∑ i, d i = 0 → ∑ i, ‖∑ j, A k i j • d j‖² ≤ ρ² * ∑ i, ‖d i‖²`,
and whose push-sum weights satisfy `w_min ≤ w k i` (`0 < w_min ≤ 1`), consider an actual
Push-DIGing trajectory `IsPushDIGing A F α w z y x` on `μ`-strongly convex `L`-smooth local
objectives over an arbitrary real Hilbert space `H`. With constant stepsize
`0 < α ≤ μ (1 - ρ²)³ w_min / (64 L² (1 + |V|))`, the coupled three-term Lyapunov potential
`Vlyap k = ‖x̄_k - xStar‖² + β (|V|⁻¹ ∑ ‖z_k - w_k x̄_k‖²) + γ (|V|⁻¹ ∑ ‖y_k - w_k ȳ_k‖²)`
contracts linearly to zero at exact rate `(1 - α μ / 4)^k` with zero heterogeneity bias.

This formalization differs from [nedic2017] Theorem 4.1 by expressing the column-stochastic
contraction per step on the zero-sum subspace over an arbitrary real Hilbert space `H` and
using the synchronous update `z_{k+1} = A_k (z_k - α y_k)`,
`y_{k+1} = A_k (y_k + ΔF_k)` with explicit closed-form Lyapunov weights `β` and `γ`. -/
@[main_result, cite nedic2017 "Theorem 4.1, linear convergence of Push-DIGing"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Exact linear convergence (1 − αμ/4)ᵏ for column-stochastic directed Push-DIGing")]
theorem push_diging_small_gain_linear_convergence {A : ℕ → Matrix V V ℝ} {ρ w_min : ℝ}
    (hCol : ∀ k, IsColumnStochastic (A k))
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hcontr : ∀ k (d : V → H), ∑ i : V, d i = 0 →
      ∑ i : V, ‖∑ j : V, A k i j • d j‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖d i‖ ^ 2)
    (hw_pos : 0 < w_min) (hw_le1 : w_min ≤ 1)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 3 * w_min / (64 * (L : ℝ) ^ 2 * (1 + (Fintype.card V : ℝ))))
    {w : ℕ → V → ℝ} {z y x : ℕ → V → H}
    (hpd : IsPushDIGing A F α w z y x)
    (hw_lb : ∀ k i, w_min ≤ w k i) (k : ℕ) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * w_min⁻¹ ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let cu := fun j ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z j i - w j i • avgVec (z j)‖ ^ 2
    let cv := fun j ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖y j i - w j i • avgVec (y j)‖ ^ 2
    let Vlyap := fun j ↦ ‖avgVec (z j) - xStar‖ ^ 2 + β * cu j + γ * cv j
    Vlyap k ≤ (1 - α * μ / 4) ^ k * Vlyap 0 := by
  intro δ β γ cu cv Vlyap
  obtain ⟨hw0, hw_step, hz_step, hx_def, hy0, hy_step⟩ := hpd
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  let S : ℝ := 1 + (Fintype.card V : ℝ)
  have hS_ge2 : 2 ≤ S := by dsimp [S]; linarith
  have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ρ]
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hK_pos : 0 < 2 * S / δ := by positivity
  obtain ⟨hc_e, hc_u, hc_v, hq_nn⟩ :=
    push_diging_coeff_bounds hρ_nn hρ_lt hμ hμL hw_pos hw_le1 hS_ge2 hα_pos hα_ub
  have hsum_w : ∀ j, ∑ i : V, w j i = Fintype.card V := fun j ↦ by
    induction j with
    | zero => simp [hw0]
    | succ j ih =>
      simp_rw [hw_step j]; rw [Finset.sum_comm]
      calc ∑ a : V, ∑ i : V, A j i a * w j a
          = ∑ a : V, (∑ i : V, A j i a) * w j a :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
        _ = ∑ a : V, w j a := Finset.sum_congr rfl fun a _ ↦ by rw [(hCol j).2 a, one_mul]
        _ = Fintype.card V := ih
  have hw_ub : ∀ j i, w j i ≤ Fintype.card V := fun j i ↦
    (Finset.single_le_sum (fun a _ ↦ le_trans hw_pos.le (hw_lb j a)) (Finset.mem_univ i)).trans_eq
      (hsum_w j)
  have hsum_A : ∀ j (v : V → H), ∑ i : V, ∑ a : V, A j i a • v a = ∑ a : V, v a := fun j v ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_smul, (hCol j).2 a, one_smul]
  have havg_y : ∀ j, avgVec (y j) = avgVec (fun i ↦ F i (x j i)) := fun j ↦ by
    induction j with
    | zero => simp only [avgVec, hy0]
    | succ j ih =>
      have hsum_eq : ∑ i : V, y (j + 1) i =
          ∑ i : V, y j i + ∑ i : V, (F i (x (j + 1) i) - F i (x j i)) := by
        simp_rw [hy_step j]
        rw [hsum_A j (fun a ↦ y j a + (F a (x (j + 1) a) - F a (x j a))),
          Finset.sum_add_distrib]
      simp only [avgVec] at ih ⊢
      rw [hsum_eq, smul_add, ih]
      simp only [Finset.sum_sub_distrib, smul_sub]; abel
  have havg_z : ∀ j, avgVec (z (j + 1)) = avgVec (z j) - α • avgVec (y j) := fun j ↦ by
    simp only [avgVec]
    have hs : ∑ i : V, z (j + 1) i = ∑ a : V, z j a - α • ∑ a : V, y j a := by
      simp_rw [hz_step j]
      rw [hsum_A j (fun a ↦ z j a - α • y j a), Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hs, smul_sub, smul_comm]
  have hcx_le : ∀ j, (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x j) ≤ w_min⁻¹ ^ 2 * cu j := by
    intro j
    have hmin_avg : consensusEnergy (x j) ≤ ∑ i : V, ‖x j i - avgVec (z j)‖ ^ 2 := by
      have h := sum_norm_sub_eq_add (x j) (avgVec (z j))
      have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖avgVec (x j) - avgVec (z j)‖ ^ 2 := by positivity
      dsimp only [consensusEnergy] at h ⊢; linarith
    have hpt : ∀ i : V, ‖x j i - avgVec (z j)‖ ^ 2 ≤
        w_min⁻¹ ^ 2 * ‖z j i - w j i • avgVec (z j)‖ ^ 2 := fun i ↦ by
      have hw_p : 0 < w j i := lt_of_lt_of_le hw_pos (hw_lb j i)
      have heq : x j i - avgVec (z j) = (w j i)⁻¹ • (z j i - w j i • avgVec (z j)) := by
        rw [hx_def j i, smul_sub, smul_smul, inv_mul_cancel₀ hw_p.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_p), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hw_pos (hw_lb j i)) 2) (sq_nonneg _)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [← Finset.mul_sum] at hs
    have hsc := mul_le_mul_of_nonneg_left (hmin_avg.trans hs) (inv_nonneg.mpr hn_pos.le)
    refine hsc.trans_eq ?_; dsimp only [cu]; ring
  have hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
    have h1 : α ≤ 1 / (64 * (L : ℝ)) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hδ3_le1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      have hmul1 : μ * δ ^ 3 * w_min ≤ (L : ℝ) := by
        have : δ ^ 3 * w_min ≤ 1 := by nlinarith
        nlinarith [hμL, this, hμ]
      nlinarith [hn_ge1, hL_pos]
    refine h1.trans ?_
    rw [mul_comm ((L : ℝ) + μ)⁻¹, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hα_inv_mu : α ≤ μ⁻¹ := by
    have h1 : α ≤ 1 / (64 * μ) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hδ3_le1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      have hmuL2 : μ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      have : δ ^ 3 * w_min ≤ 1 := by nlinarith
      nlinarith [hmuL2, this, sq_nonneg μ, hn_ge1]
    refine h1.trans ?_
    rw [one_div, inv_le_inv₀ (by positivity) hμ]; linarith
  have hαL_le1 : (L : ℝ) * α ≤ 1 := by
    have hδ3_le1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
    have hd_w : δ ^ 3 * w_min ≤ 1 :=
      (mul_le_mul hδ3_le1 hw_le1 hw_pos.le zero_le_one).trans_eq (one_mul 1)
    have hα1 : α ≤ 1 / (64 * (L : ℝ)) := hα_ub.trans <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : μ * (δ ^ 3 * w_min) ≤ (L : ℝ) :=
        (mul_le_mul hμL hd_w (by positivity) hL_pos.le).trans_eq (mul_one _)
      have hden : (L : ℝ) ≤ (L : ℝ) * (1 + (Fintype.card V : ℝ)) :=
        le_mul_of_one_le_right hL_pos.le (by linarith only [hn_ge1])
      have hm := mul_le_mul_of_nonneg_left hnum (show (0 : ℝ) ≤ 64 * (L : ℝ) by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 64 * (L : ℝ) by positivity)
      linarith only [hm, hm2, show μ * (1 - ρ ^ 2) ^ 3 * w_min = μ * (δ ^ 3 * w_min) by ring]
    have h1 := mul_le_mul_of_nonneg_left hα1 hL_pos.le
    have h2 : (L : ℝ) * (1 / (64 * (L : ℝ))) = 1 / 64 := by field_simp [hL_pos.ne']
    linarith only [h1, h2]
  have hstep : ∀ j, Vlyap (j + 1) ≤ (1 - α * μ / 4) * Vlyap j := fun j ↦ by
    have he_next := push_diging_he_next hf hF hL hμ hμL hxStar hα_pos hα_ub_L hα_inv_mu hw_pos
      (w j) (z j) (z (j + 1)) (y j) (x j) (hw_lb j) (hx_def j) (havg_z j) (havg_y j)
    have hcu_next := push_diging_hcu_next hρ_nn hρ_lt (hcontr j)
      (w j) (w (j + 1)) (z j) (z (j + 1)) (y j) (hsum_w j) (hw_step j) (hz_step j) (havg_z j)
    have hcv_next := push_diging_hcv_next (hCol j) hρ_nn hρ_lt (hcontr j) hw_pos hα_pos hL hxStar
      hαL_le1 (w j) (w (j + 1)) (z j) (z (j + 1)) (y j) (y (j + 1)) (x j) (x (j + 1))
      (hsum_w j) (hw_lb j) (hw_lb (j + 1)) (hw_step j) (hy_step j)
      (hx_def j) (hx_def (j + 1)) (havg_z j) (havg_y j) hcu_next
    exact push_diging_lyap_combine hβ_pos.le hγ_pos.le (sq_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      he_next hcu_next hcv_next hc_e hc_u hc_v
  induction k with
  | zero => simp
  | succ k ih =>
    calc Vlyap (k + 1)
        ≤ (1 - α * μ / 4) * Vlyap k := hstep k
      _ ≤ (1 - α * μ / 4) * ((1 - α * μ / 4) ^ k * Vlyap 0) :=
          mul_le_mul_of_nonneg_left ih hq_nn
      _ = (1 - α * μ / 4) ^ (k + 1) * Vlyap 0 := by rw [pow_succ']; ring

end PushDIGingAndStochasticGT

end

end OptimizationDynamics.Convergence.Distributed
