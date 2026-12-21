/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Gradient Tracking / DIGing (`21.09`)

This module formalizes Distributed Gradient Tracking (also known as DIGing) over a connected
network with symmetric doubly stochastic mixing matrix `W` having spectral mixing gap
`ρ ∈ [0, 1)` over an arbitrary real Hilbert space `H`:
- `gradientTrackingStep`, `gradientTrackingTrajectory`: coupled primal-tracker iteration
  `x_{k+1} = W x_k - α y_k`, `y_{k+1} = W y_k + (∇F(x_{k+1}) - ∇F(x_k))`, initialized with
  `y_0 = ∇F(x_0)`.
- `gradient_tracking_linear_convergence` (`[qu2018]`): for `μ`-strongly convex, `L`-smooth local
  objectives and constant stepsize `0 < α ≤ μ (1 - ρ^2)^2 / (64 L^2)`, the three-term Lyapunov
  potential combining optimality error, state consensus energy, and gradient-tracking consensus
  energy contracts linearly at rate `(1 - α μ / 4)^k`, yielding exact linear convergence of all
  agents' iterates to `xStar` with zero steady-state heterogeneity bias.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open Filter OptimizationDynamics OptimizationDynamics.Distributed
open scoped Topology InnerProductSpace

private lemma gt_coeff_bounds {ρ μ L α : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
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
  have hδ_pos : 0 < δ := by dsimp only [δ]; nlinarith only [hρ_nn, hρ_lt]
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; nlinarith only [sq_nonneg ρ]
  have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le1]
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hmuL2 : μ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hL_pos)]
    exact pow_le_pow_left₀ hμ.le hμL 2
  have hα_ub' : α ≤ μ * δ ^ 2 / (64 * L ^ 2) := hα_ub
  have hLα_bd : L ^ 2 * α ^ 2 / δ ≤ μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) := by
    have hα_sq : α ^ 2 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hα_pos.le hα_ub' 2
    have hmul := mul_le_mul_of_nonneg_left hα_sq (show 0 ≤ L ^ 2 / δ by positivity)
    have halg : L ^ 2 / δ * (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 =
        μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) := by
      field_simp [hL_pos.ne', hδ_pos.ne']; ring
    have hlhs : L ^ 2 / δ * α ^ 2 = L ^ 2 * α ^ 2 / δ := by ring
    linarith only [hmul, halg, hlhs]
  have hrate_4 : α * μ / 4 ≤ δ / 8 := by
    calc
      α * μ / 4 = α * (μ / 4) := by ring
      _ ≤ (μ * δ ^ 2 / (64 * L ^ 2)) * (μ / 4) :=
          mul_le_mul_of_nonneg_right hα_ub' (by positivity)
      _ = (μ ^ 2 / L ^ 2) * (δ ^ 2 / 256) := by ring
      _ ≤ 1 * (δ ^ 2 / 256) :=
          mul_le_mul_of_nonneg_right hmuL2 (by positivity)
      _ = δ * δ / 256 := by ring
      _ ≤ δ * 1 / 256 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le) (by norm_num)
      _ ≤ δ / 8 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : γ * (8 * L ^ 4 * α ^ 2 / δ) =
        (1024 * (L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4))) * (α * μ) := by
      dsimp only [γ]; field_simp [hμ.ne', hδ_pos.ne']; ring
    have h4 : L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) ≤ 1 / 4096 := by
      have hα_sq : α ^ 2 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hα_pos.le hα_ub' 2
      have hα_4 : α ^ 4 ≤ (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg α) hα_sq 2
        linarith only [h1, show (α ^ 2) ^ 2 = α ^ 4 by ring,
          show ((μ * δ ^ 2 / (64 * L ^ 2)) ^ 2) ^ 2 = (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 by ring]
      have hmul := mul_le_mul_of_nonneg_left hα_4
        (show 0 ≤ L ^ 6 / (μ ^ 2 * δ ^ 4) by positivity)
      have halg : L ^ 6 / (μ ^ 2 * δ ^ 4) * (μ * δ ^ 2 / (64 * L ^ 2)) ^ 4 =
          (μ ^ 2 / L ^ 2) * (δ ^ 4 / 16777216) := by
        field_simp [hL_pos.ne', hμ.ne', hδ_pos.ne']; ring
      have hδ4 : δ ^ 4 ≤ 1 := by
        have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le1 4
        simpa only [one_pow] using h1
      have hbound : (μ ^ 2 / L ^ 2) * (δ ^ 4 / 16777216) ≤ 1 / 4096 := by
        have h1 := mul_le_mul hmuL2 (by linarith only [hδ4] : δ ^ 4 / 16777216 ≤ 1 / 4096)
          (by positivity) zero_le_one
        linarith only [h1]
      have hlhs : L ^ 6 / (μ ^ 2 * δ ^ 4) * α ^ 4 = L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4) := by ring
      linarith only [hmul, halg, hbound, hlhs]
    have hterm : γ * (8 * L ^ 4 * α ^ 2 / δ) ≤ α * μ / 4 := by
      rw [heq]
      have h1 : 1024 * (L ^ 6 * α ^ 4 / (μ ^ 2 * δ ^ 4)) ≤ 1 / 4 := by linarith only [h4]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hα_pos hμ).le
      linarith only [h2]
    linarith only [hterm]
  · have h1 : (3 * L ^ 2 / μ) * α = β * (3 / 16 * δ) := by
      dsimp only [β]; field_simp [hμ.ne', hδ_pos.ne']
    have h2 : γ * (24 * L ^ 2 / δ) ≤ β * (δ / 16) := by
      have heq : γ * (24 * L ^ 2 / δ) = β * (192 * (L ^ 2 * α ^ 2 / δ ^ 3)) := by
        dsimp only [β, γ]; field_simp [hμ.ne', hδ_pos.ne']; ring
      have hbound : 192 * (L ^ 2 * α ^ 2 / δ ^ 3) ≤ δ / 16 := by
        have hdiv := mul_le_mul_of_nonneg_right hLα_bd
          (show 0 ≤ 192 / δ ^ 2 by positivity)
        have hlhs : L ^ 2 * α ^ 2 / δ * (192 / δ ^ 2) =
            192 * (L ^ 2 * α ^ 2 / δ ^ 3) := by
          field_simp [hδ_pos.ne']
        have hrhs : μ ^ 2 * δ ^ 3 / (4096 * L ^ 2) * (192 / δ ^ 2) =
            (μ ^ 2 / L ^ 2) * (3 / 64 * δ) := by
          field_simp [hL_pos.ne', hδ_pos.ne']; ring
        have hmu_le : (μ ^ 2 / L ^ 2) * (3 / 64 * δ) ≤ 3 / 64 * δ :=
          mul_le_of_le_one_left (by positivity) hmuL2
        have h64_16 : 3 / 64 * δ ≤ δ / 16 := by linarith only [hδ_pos]
        linarith only [hdiv, hlhs, hrhs, hmu_le, h64_16]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hbound hβ_pos.le
    have hmid : (3 / 16 * δ + (1 + ρ ^ 2) / 2 + δ / 16) ≤ 1 - α * μ / 4 := by
      have hδ_def : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp only [δ]; ring
      have hcomb : 3 / 16 * δ + (1 - δ / 2) + δ / 16 = 1 - δ / 4 := by ring
      have h8_4 : δ / 8 ≤ δ / 4 := by linarith only [hδ_pos]
      linarith only [hδ_def, hcomb, hrate_4, h8_4]
    have hmul := mul_le_mul_of_nonneg_left hmid hβ_pos.le
    linarith only [h1, h2, hmul]
  · have h1 : β * (2 * α ^ 2 / δ) = γ * (δ / 4) := by
      dsimp only [β, γ]; field_simp [hμ.ne', hδ_pos.ne']; ring
    have hbound : 4 * L ^ 2 * α ^ 2 / δ ≤ δ / 8 := by
      calc
        4 * L ^ 2 * α ^ 2 / δ = 4 * (L ^ 2 * α ^ 2 / δ) := by ring
        _ ≤ 4 * (μ ^ 2 * δ ^ 3 / (4096 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left hLα_bd zero_le_four
        _ = (μ ^ 2 / L ^ 2) * (δ ^ 3 / 1024) := by ring
        _ ≤ 1 * (δ ^ 3 / 1024) :=
            mul_le_mul_of_nonneg_right hmuL2 (by positivity)
        _ = δ * δ ^ 2 / 1024 := by ring
        _ ≤ δ * 1 / 1024 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2_le1 hδ_pos.le) (by norm_num)
        _ ≤ δ / 8 := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by norm_num)
    have hmid : δ / 4 + ((1 + ρ ^ 2) / 2 + 4 * L ^ 2 * α ^ 2 / δ) ≤ 1 - α * μ / 4 := by
      have hδ_def : (1 + ρ ^ 2) / 2 = 1 - δ / 2 := by dsimp only [δ]; ring
      have hcomb : δ / 4 + (1 - δ / 2) + δ / 8 = 1 - δ / 8 := by ring
      linarith only [hδ_def, hcomb, hbound, hrate_4]
    have hmul := mul_le_mul_of_nonneg_left hmid hγ_pos.le
    linarith only [h1, hmul]
  · have h1 : δ / 8 ≤ 1 := by linarith only [hδ_le1]
    linarith only [hrate_4, h1]

section GradientTracking

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of Gradient Tracking (DIGing): update local states using the tracked gradient
estimate `y`, then update the gradient tracker `y` via mixing and local gradient difference. -/
def gradientTrackingStep (W : Matrix V V ℝ) (F : V → H → H) (α : ℝ)
    (state : (V → H) × (V → H)) : (V → H) × (V → H) :=
  let x := state.1
  let y := state.2
  let xNext : V → H := fun i ↦ mixVec W x i - α • y i
  let yNext : V → H := fun i ↦ mixVec W y i + (F i (xNext i) - F i (x i))
  (xNext, yNext)

/-- Trajectory generated by Gradient Tracking initialized with `y_0 i = F i (x₀ i)`. -/
def gradientTrackingTrajectory (W : Matrix V V ℝ) (F : V → H → H) (α : ℝ) (x₀ : V → H) :
    ℕ → (V → H) × (V → H)
  | 0 => (x₀, fun i ↦ F i (x₀ i))
  | k + 1 => gradientTrackingStep W F α (gradientTrackingTrajectory W F α x₀ k)

omit [Nonempty V] in
private lemma gradientTracking_tracker_avg {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) (F : V → H → H) (α : ℝ) (x₀ : V → H) (k : ℕ) :
    avgVec (gradientTrackingTrajectory W F α x₀ k).2 =
      avgVec (fun i ↦ F i ((gradientTrackingTrajectory W F α x₀ k).1 i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      let st := gradientTrackingTrajectory W F α x₀ k
      let xNext := (gradientTrackingTrajectory W F α x₀ (k + 1)).1
      have hy_eq : (gradientTrackingTrajectory W F α x₀ (k + 1)).2 =
          fun i ↦ mixVec W st.2 i + (F i (xNext i) - F i (st.1 i)) := rfl
      rw [hy_eq]
      have havg_sum : avgVec (fun i ↦ mixVec W st.2 i + (F i (xNext i) - F i (st.1 i))) =
          avgVec (mixVec W st.2) + avgVec (fun i ↦ F i (xNext i)) -
            avgVec (fun i ↦ F i (st.1 i)) := by
        simp only [avgVec, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
        abel
      rw [havg_sum, avgVec_mixVec hW.col_sum st.2, ih]
      abel

private lemma gt_avg_error_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2) (hα_inv_mu : α ≤ μ⁻¹)
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let stNext := gradientTrackingStep W F α (x₀, y₀)
    ‖avgVec stNext.1 - xStar‖ ^ 2 ≤
      (1 - α * μ / 2) * ‖avgVec x₀ - xStar‖ ^ 2 +
        (3 * (L : ℝ) ^ 2 / μ) * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) := by
  intro stNext
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_x : avgVec stNext.1 = avgVec x₀ - α • avgVec (fun i ↦ F i (x₀ i)) := by
    have hx_eq : stNext.1 = fun i ↦ mixVec W x₀ i - α • y₀ i := rfl
    rw [hx_eq]
    simp only [avgVec, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    have hmix : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, mixVec W x₀ i = avgVec x₀ := by
      simpa only [avgVec] using avgVec_mixVec hW.col_sum x₀
    rw [hmix, smul_comm]
    have hy_eq : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, y₀ i = avgVec y₀ := rfl
    rw [hy_eq, havg_y0]; rfl
  let g := avgVec (fun i ↦ F i (x₀ i))
  let gBar := FAvg F (avgVec x₀)
  have hsplit : avgVec stNext.1 - xStar =
      ((avgVec x₀ - α • gBar) - xStar) - α • (g - gBar) := by
    rw [havg_x]; dsimp only [g, gBar]; module
  have hη_pos : 0 < α * μ / 2 := by positivity
  have hy := young_sub_sq ((avgVec x₀ - α • gBar) - xStar) (α • (g - gBar)) hη_pos
  have hgrad_con := strongSmooth_grad_step_contraction (avg_strongConvexOn hf)
    (avg_hasFDerivAt hF) (avg_lipschitzWith hL) hμ hμL hxStar hα_pos.le hα_ub_L (avgVec x₀)
  have hg_bd := norm_avg_grad_sub_sq_le hL x₀
  have hnorm_b : ‖α • (g - gBar)‖ ^ 2 ≤
      α ^ 2 * ((L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀)) := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
    exact mul_le_mul_of_nonneg_left hg_bd (sq_nonneg α)
  have hcoeff1 : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
    have hsq_nn : 0 ≤ α ^ 2 * μ ^ 2 / 2 := by positivity
    linarith
  have hcoeff2 : (1 + (α * μ / 2)⁻¹) * α ^ 2 ≤ (3 / μ) * α := by
    have heq : (1 + (α * μ / 2)⁻¹) * α ^ 2 = α * (α + 2 / μ) := by
      field_simp [hα_pos.ne', hμ.ne']
    have hsum : α + 2 / μ ≤ 3 / μ := by
      have h1 : α ≤ 1 / μ := by simpa only [one_div] using hα_inv_mu
      have h3eq : (3 : ℝ) / μ = 1 / μ + 2 / μ := by ring
      linarith only [h1, h3eq]
    rw [heq, mul_comm (3 / μ) α]
    exact mul_le_mul_of_nonneg_left hsum hα_pos.le
  have h1_le : (1 + α * μ / 2) * ‖(avgVec x₀ - α • gBar) - xStar‖ ^ 2 ≤
      (1 - α * μ / 2) * ‖avgVec x₀ - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_con (by positivity : 0 ≤ 1 + α * μ / 2)
    exact hmul.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _))
  have h2_le : (1 + (α * μ / 2)⁻¹) * ‖α • (g - gBar)‖ ^ 2 ≤
      (3 * (L : ℝ) ^ 2 / μ) * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_b (by positivity : 0 ≤ 1 + (α * μ / 2)⁻¹)
    have hL2c_nn : 0 ≤ (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) :=
      mul_nonneg (sq_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hmul2 := mul_le_mul_of_nonneg_right hcoeff2 hL2c_nn
    calc
      (1 + (α * μ / 2)⁻¹) * ‖α • (g - gBar)‖ ^ 2
        ≤ (1 + (α * μ / 2)⁻¹) *
            (α ^ 2 * ((L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀))) := hmul
      _ = ((1 + (α * μ / 2)⁻¹) * α ^ 2) *
            ((L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀)) := by ring
      _ ≤ ((3 / μ) * α) * ((L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀)) := hmul2
      _ = (3 * (L : ℝ) ^ 2 / μ) * α * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) := by ring
  rw [hsplit]
  linarith only [hy, h1_le, h2_le]

private lemma gt_x_consensus_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) (F : V → H → H) {α : ℝ} (hα_pos : 0 < α)
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let δ := 1 - ρ ^ 2
    let stNext := gradientTrackingStep W F α (x₀, y₀)
    (Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.1 ≤
      ((1 + ρ ^ 2) / 2) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
        (2 * α ^ 2 / δ) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀) := by
  intro δ stNext
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp only [δ]; nlinarith
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := div_pos hδ_pos (by positivity)
  have hW_coeff : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
      dsimp only [δ]; field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [sq_nonneg (1 - ρ ^ 2)]
  have hd_coeff : 1 + (δ / (1 + ρ ^ 2))⁻¹ = 2 / δ := by
    have h2δ : 1 + ρ ^ 2 = 2 - δ := by dsimp only [δ]; ring
    rw [h2δ]
    field_simp [hδ_pos.ne', show 2 - δ ≠ 0 by dsimp only [δ]; nlinarith [sq_nonneg ρ]]
    ring
  have havg_x : avgVec stNext.1 = avgVec x₀ - α • avgVec y₀ := by
    have hx_eq : stNext.1 = fun i ↦ mixVec W x₀ i - α • y₀ i := rfl
    rw [hx_eq]
    simp only [avgVec, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    have hmix : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, mixVec W x₀ i = avgVec x₀ := by
      simpa only [avgVec] using avgVec_mixVec hW.col_sum x₀
    rw [hmix, smul_comm]; rfl
  let _ := havg_y0
  let zx : V → H := fun i ↦ x₀ i - avgVec x₀
  let zy : V → H := fun i ↦ y₀ i - avgVec y₀
  have hzx_sum : ∑ i : V, zx i = 0 := sum_sub_avgVec x₀
  have hdiff_eq : ∀ i : V, stNext.1 i - avgVec stNext.1 = mixVec W zx i - α • zy i := by
    intro i
    have hx_step : stNext.1 i = mixVec W x₀ i - α • y₀ i := rfl
    have hWz : mixVec W zx i = mixVec W x₀ i - avgVec x₀ := by
      have hconst : mixVec W (fun _ ↦ avgVec x₀) i = avgVec x₀ :=
        congrFun (mixVec_const hW.2.1 _) i
      have hsub : mixVec W zx i = mixVec W x₀ i - mixVec W (fun _ ↦ avgVec x₀) i := by
        have : zx = x₀ - fun _ ↦ avgVec x₀ := rfl
        rw [this, mixVec_sub, Pi.sub_apply]
      rw [hsub, hconst]
    rw [hx_step, havg_x]
    dsimp only [zy]
    rw [hWz, smul_sub]
    abel
  have hy_sum : consensusEnergy stNext.1 ≤
      (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zx i‖ ^ 2 +
        (1 + (δ / (1 + ρ ^ 2))⁻¹) * α ^ 2 * consensusEnergy y₀ := by
    have hterm : ∀ i : V, ‖stNext.1 i - avgVec stNext.1‖ ^ 2 ≤
        (1 + δ / (1 + ρ ^ 2)) * ‖mixVec W zx i‖ ^ 2 +
          (1 + (δ / (1 + ρ ^ 2))⁻¹) * (α ^ 2 * ‖zy i‖ ^ 2) := fun i ↦ by
      rw [hdiff_eq i]
      have hy := young_sub_sq (mixVec W zx i) (α • zy i) hη_pos
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at hy
      exact hy
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    calc
      consensusEnergy stNext.1 = ∑ i : V, ‖stNext.1 i - avgVec stNext.1‖ ^ 2 := rfl
      _ ≤ _ := hsum
      _ = (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zx i‖ ^ 2 +
            (1 + (δ / (1 + ρ ^ 2))⁻¹) * α ^ 2 * consensusEnergy y₀ := by
          change _ = (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zx i‖ ^ 2 +
            (1 + (δ / (1 + ρ ^ 2))⁻¹) * α ^ 2 * ∑ i : V, ‖zy i‖ ^ 2
          ring
  have hW_con := hW.hilbert_contraction hzx_sum
  have hz_en : ∑ i : V, ‖zx i‖ ^ 2 = consensusEnergy x₀ := rfl
  rw [hz_en] at hW_con
  have hW_term : (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zx i‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy x₀ := by
    have hmul := mul_le_mul_of_nonneg_left hW_con (by positivity : 0 ≤ 1 + δ / (1 + ρ ^ 2))
    have hmul2 := mul_le_mul_of_nonneg_right hW_coeff
      (Finset.sum_nonneg (s := Finset.univ) fun (i : V) _ ↦ sq_nonneg ‖x₀ i - avgVec x₀‖)
    have hcen : (∑ i : V, ‖x₀ i - avgVec x₀‖ ^ 2) = consensusEnergy x₀ := rfl
    rw [hcen] at hmul2
    linarith only [hmul, hmul2,
      show (1 + δ / (1 + ρ ^ 2)) * (ρ ^ 2 * consensusEnergy x₀) =
        (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 * consensusEnergy x₀ by ring]
  have hdiv := mul_le_mul_of_nonneg_left hy_sum (inv_nonneg.mpr hn_pos.le)
  rw [hd_coeff] at hdiv
  have hW_sc : (Fintype.card V : ℝ)⁻¹ *
        ((1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zx i‖ ^ 2) ≤
      ((1 + ρ ^ 2) / 2) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) := by
    have h := mul_le_mul_of_nonneg_left hW_term (inv_nonneg.mpr hn_pos.le)
    linarith only [h]
  rw [mul_add] at hdiv
  have hdn_eq : (Fintype.card V : ℝ)⁻¹ * ((2 / δ) * α ^ 2 * consensusEnergy y₀) =
      (2 * α ^ 2 / δ) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀) := by ring
  linarith only [hdiv, hW_sc, hdn_eq]

private lemma gt_y_consensus_step {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_L_le1 : (L : ℝ) ^ 2 * α ^ 2 ≤ 1)
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let δ := 1 - ρ ^ 2
    let stNext := gradientTrackingStep W F α (x₀, y₀)
    (Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.2 ≤
      ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) *
          ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀) +
        (24 * (L : ℝ) ^ 2 / δ) * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
        (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ‖avgVec x₀ - xStar‖ ^ 2 := by
  intro δ stNext
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp only [δ]; nlinarith
  have hη_pos : 0 < δ / (1 + ρ ^ 2) := div_pos hδ_pos (by positivity)
  have hW_coeff : (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    have h1 : 1 + δ / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) := by
      dsimp only [δ]; field_simp [show 1 + ρ ^ 2 ≠ 0 by positivity]; ring
    rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [sq_nonneg (1 - ρ ^ 2)]
  have hd_coeff : 1 + (δ / (1 + ρ ^ 2))⁻¹ = 2 / δ := by
    have h2δ : 1 + ρ ^ 2 = 2 - δ := by dsimp only [δ]; ring
    rw [h2δ]
    field_simp [hδ_pos.ne', show 2 - δ ≠ 0 by dsimp only [δ]; nlinarith [sq_nonneg ρ]]
    ring
  let ex := ‖avgVec x₀ - xStar‖ ^ 2
  let cx := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
  let dy := (Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀
  let zy : V → H := fun i ↦ y₀ i - avgVec y₀
  let gdiff : V → H := fun i ↦ F i (stNext.1 i) - F i (x₀ i)
  let dg : V → H := fun i ↦ gdiff i - avgVec gdiff
  have hzy_sum : ∑ i : V, zy i = 0 := sum_sub_avgVec y₀
  have hdiff_y : ∀ i : V, stNext.2 i - avgVec stNext.2 = mixVec W zy i + dg i := by
    intro i
    have hy_step : stNext.2 i = mixVec W y₀ i + gdiff i := rfl
    have havg_y' : avgVec stNext.2 = avgVec y₀ + avgVec gdiff := by
      have hy_fun : stNext.2 = fun j ↦ mixVec W y₀ j + gdiff j := rfl
      rw [hy_fun]
      simp only [avgVec, Finset.sum_add_distrib, smul_add]
      have hmix : (Fintype.card V : ℝ)⁻¹ • ∑ j : V, mixVec W y₀ j = avgVec y₀ := by
        simpa only [avgVec] using avgVec_mixVec hW.col_sum y₀
      rw [hmix]; rfl
    have hWz : mixVec W zy i = mixVec W y₀ i - avgVec y₀ := by
      have hconst : mixVec W (fun _ ↦ avgVec y₀) i = avgVec y₀ :=
        congrFun (mixVec_const hW.2.1 _) i
      have hsub : mixVec W zy i = mixVec W y₀ i - mixVec W (fun _ ↦ avgVec y₀) i := by
        have : zy = y₀ - fun _ ↦ avgVec y₀ := rfl
        rw [this, mixVec_sub, Pi.sub_apply]
      rw [hsub, hconst]
    rw [hy_step, havg_y']
    dsimp only [dg]
    rw [hWz]
    abel
  have hy_sum : consensusEnergy stNext.2 ≤
      (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zy i‖ ^ 2 +
        (1 + (δ / (1 + ρ ^ 2))⁻¹) * ∑ i : V, ‖dg i‖ ^ 2 := by
    have hterm : ∀ i : V, ‖stNext.2 i - avgVec stNext.2‖ ^ 2 ≤
        (1 + δ / (1 + ρ ^ 2)) * ‖mixVec W zy i‖ ^ 2 +
          (1 + (δ / (1 + ρ ^ 2))⁻¹) * ‖dg i‖ ^ 2 := fun i ↦ by
      rw [hdiff_y i]
      exact young_add_sq (mixVec W zy i) (dg i) hη_pos
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hW_con := hW.hilbert_contraction hzy_sum
  have hzy_en : ∑ i : V, ‖zy i‖ ^ 2 = consensusEnergy y₀ := rfl
  rw [hzy_en] at hW_con
  have hW_term : (1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zy i‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy y₀ := by
    have hmul := mul_le_mul_of_nonneg_left hW_con (by positivity : 0 ≤ 1 + δ / (1 + ρ ^ 2))
    have hmul2 := mul_le_mul_of_nonneg_right hW_coeff
      (Finset.sum_nonneg (s := Finset.univ) fun (i : V) _ ↦ sq_nonneg ‖y₀ i - avgVec y₀‖)
    have hcen : (∑ i : V, ‖y₀ i - avgVec y₀‖ ^ 2) = consensusEnergy y₀ := rfl
    rw [hcen] at hmul2
    linarith only [hmul, hmul2,
      show (1 + δ / (1 + ρ ^ 2)) * (ρ ^ 2 * consensusEnergy y₀) =
        (1 + δ / (1 + ρ ^ 2)) * ρ ^ 2 * consensusEnergy y₀ by ring]
  have hdg_le : ∑ i : V, ‖dg i‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2 := by
    have h1 : ∑ i : V, ‖dg i‖ ^ 2 ≤ ∑ i : V, ‖gdiff i‖ ^ 2 :=
      consensusEnergy_le_sum_norm_sq gdiff
    have h2 : ∑ i : V, ‖gdiff i‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlip : ‖F i (stNext.1 i) - F i (x₀ i)‖ ≤ (L : ℝ) * ‖stNext.1 i - x₀ i‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (stNext.1 i) (x₀ i)
      calc
        ‖gdiff i‖ ^ 2 ≤ ((L : ℝ) * ‖stNext.1 i - x₀ i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = (L : ℝ) ^ 2 * ‖stNext.1 i - x₀ i‖ ^ 2 := by ring
    exact h1.trans h2
  have hdx_sum : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2 ≤
      12 * cx + 2 * α ^ 2 * dy + 4 * (L : ℝ) ^ 2 * α ^ 2 * ex := by
    let zx : V → H := fun i ↦ x₀ i - avgVec x₀
    have hzx_sum : ∑ i : V, zx i = 0 := sum_sub_avgVec x₀
    have hstep_eq : ∀ i : V, stNext.1 i - x₀ i = (mixVec W zx i - zx i) - α • y₀ i := by
      intro i
      have hx_step : stNext.1 i = mixVec W x₀ i - α • y₀ i := rfl
      have hWz : mixVec W zx i = mixVec W x₀ i - avgVec x₀ := by
        have hconst : mixVec W (fun _ ↦ avgVec x₀) i = avgVec x₀ :=
          congrFun (mixVec_const hW.2.1 _) i
        have hsub : mixVec W zx i = mixVec W x₀ i - mixVec W (fun _ ↦ avgVec x₀) i := by
          have : zx = x₀ - fun _ ↦ avgVec x₀ := rfl
          rw [this, mixVec_sub, Pi.sub_apply]
        rw [hsub, hconst]
      rw [hx_step]
      dsimp only [zx]
      rw [hWz]
      abel
    have h1_sum : ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2 ≤
        2 * ∑ i : V, ‖mixVec W zx i - zx i‖ ^ 2 + 2 * α ^ 2 * ∑ i : V, ‖y₀ i‖ ^ 2 := by
      have hterm : ∀ i : V, ‖stNext.1 i - x₀ i‖ ^ 2 ≤
          2 * ‖mixVec W zx i - zx i‖ ^ 2 + 2 * (α ^ 2 * ‖y₀ i‖ ^ 2) := fun i ↦ by
        rw [hstep_eq i]
        have hy := young_sub_sq (mixVec W zx i - zx i) (α • y₀ i) one_pos
        rw [inv_one, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at hy
        linarith only [hy]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      linarith only [hs]
    have hmix_diff : ∑ i : V, ‖mixVec W zx i - zx i‖ ^ 2 ≤ 4 * consensusEnergy x₀ := by
      have hterm : ∀ i : V, ‖mixVec W zx i - zx i‖ ^ 2 ≤ 2 * ‖mixVec W zx i‖ ^ 2 + 2 * ‖zx i‖ ^ 2 :=
        fun i ↦ by
          have hy := young_sub_sq (mixVec W zx i) (zx i) one_pos
          rw [inv_one] at hy
          linarith only [hy]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hcon := hW.hilbert_contraction hzx_sum
      have hz_en : ∑ i : V, ‖zx i‖ ^ 2 = consensusEnergy x₀ := rfl
      rw [hz_en] at hcon
      have hρ2_le1 : ρ ^ 2 ≤ 1 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hρ2_le1
        (Finset.sum_nonneg (s := Finset.univ) fun (i : V) _ ↦ sq_nonneg ‖x₀ i - avgVec x₀‖)
      rw [hz_en] at hmul
      linarith only [hs, hcon, hmul, hz_en]
    have hy_norm : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖y₀ i‖ ^ 2 ≤
        dy + 2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex := by
      have hpyth := sum_norm_sub_eq_add y₀ 0
      simp only [sub_zero] at hpyth
      have havg_sq : ‖avgVec y₀‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex := by
        have hsplit : avgVec y₀ =
            (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀)) +
              (FAvg F (avgVec x₀) - FAvg F xStar) := by
          rw [havg_y0, hxStar, sub_zero]; abel
        have hy := young_add_sq (avgVec (fun i ↦ F i (x₀ i)) - FAvg F (avgVec x₀))
          (FAvg F (avgVec x₀) - FAvg F xStar) one_pos
        rw [inv_one, ← hsplit] at hy
        have hg1 := norm_avg_grad_sub_sq_le hL x₀
        have hg2 : ‖FAvg F (avgVec x₀) - FAvg F xStar‖ ^ 2 ≤ (L : ℝ) ^ 2 * ex := by
          have hlip : ‖FAvg F (avgVec x₀) - FAvg F xStar‖ ≤
              (L : ℝ) * ‖avgVec x₀ - xStar‖ := by
            simpa only [dist_eq_norm] using
              (avg_lipschitzWith hL).dist_le_mul (avgVec x₀) xStar
          calc
            ‖FAvg F (avgVec x₀) - FAvg F xStar‖ ^ 2
              ≤ ((L : ℝ) * ‖avgVec x₀ - xStar‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hlip 2
            _ = (L : ℝ) ^ 2 * ex := by dsimp only [ex]; ring
        have hc_eq : (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) =
            (L : ℝ) ^ 2 * cx := rfl
        rw [hc_eq] at hg1
        linarith only [hy, hg1, hg2]
      have hdiv := mul_le_mul_of_nonneg_left (le_of_eq hpyth) (inv_nonneg.mpr hn_pos.le)
      have hlhs : (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * ‖avgVec y₀‖ ^ 2 +
          consensusEnergy y₀) = ‖avgVec y₀‖ ^ 2 + dy := by
        dsimp only [dy]; field_simp [hn_pos.ne']
      linarith only [hdiv, hlhs, havg_sq]
    have hdiv1 := mul_le_mul_of_nonneg_left h1_sum (inv_nonneg.mpr hn_pos.le)
    have hdiv_mix := mul_le_mul_of_nonneg_left hmix_diff (inv_nonneg.mpr hn_pos.le)
    have hsc1 : (Fintype.card V : ℝ)⁻¹ * (2 * ∑ i : V, ‖mixVec W zx i - zx i‖ ^ 2) ≤ 8 * cx := by
      dsimp only [cx]; linarith only [hdiv_mix]
    have hsc2 : (Fintype.card V : ℝ)⁻¹ * (2 * α ^ 2 * ∑ i : V, ‖y₀ i‖ ^ 2) ≤
        2 * α ^ 2 * (dy + 2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex) := by
      have hmul := mul_le_mul_of_nonneg_left hy_norm (show (0 : ℝ) ≤ 2 * α ^ 2 by positivity)
      linarith only [hmul]
    have hc_nn : 0 ≤ cx :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hc_drop : 4 * (L : ℝ) ^ 2 * α ^ 2 * cx ≤ 4 * cx := by
      have hmul := mul_le_mul_of_nonneg_right hα_L_le1 (show (0 : ℝ) ≤ 4 * cx by positivity)
      linarith only [hmul]
    have hdist_dx : 2 * α ^ 2 * (dy + 2 * (L : ℝ) ^ 2 * cx + 2 * (L : ℝ) ^ 2 * ex) =
        2 * α ^ 2 * dy + 4 * (L : ℝ) ^ 2 * α ^ 2 * cx + 4 * (L : ℝ) ^ 2 * α ^ 2 * ex := by
      ring
    linarith only [hdiv1, hsc1, hsc2, hc_drop, hdist_dx]
  have hdiv := mul_le_mul_of_nonneg_left hy_sum (inv_nonneg.mpr hn_pos.le)
  rw [hd_coeff] at hdiv
  have hW_sc : (Fintype.card V : ℝ)⁻¹ *
        ((1 + δ / (1 + ρ ^ 2)) * ∑ i : V, ‖mixVec W zy i‖ ^ 2) ≤
      ((1 + ρ ^ 2) / 2) * dy := by
    have h := mul_le_mul_of_nonneg_left hW_term (inv_nonneg.mpr hn_pos.le)
    dsimp only [dy]; linarith only [h]
  have hdg_sc : (Fintype.card V : ℝ)⁻¹ * ((2 / δ) * ∑ i : V, ‖dg i‖ ^ 2) ≤
      (2 * (L : ℝ) ^ 2 / δ) * (12 * cx + 2 * α ^ 2 * dy + 4 * (L : ℝ) ^ 2 * α ^ 2 * ex) := by
    have h1 := mul_le_mul_of_nonneg_left hdg_le
      (show (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ * (2 / δ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hdx_sum
      (show (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2 / δ by positivity)
    have h1' : (Fintype.card V : ℝ)⁻¹ * (2 / δ) * ∑ i : V, ‖dg i‖ ^ 2 ≤
        (2 * (L : ℝ) ^ 2 / δ) * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2) := by
      have heq : (Fintype.card V : ℝ)⁻¹ * (2 / δ) *
            ((L : ℝ) ^ 2 * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2) =
          (2 * (L : ℝ) ^ 2 / δ) *
            ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖stNext.1 i - x₀ i‖ ^ 2) := by
        ring
      linarith only [h1, heq]
    linarith only [h1', h2]
  rw [mul_add] at hdiv
  have hdist_d :
      (2 * (L : ℝ) ^ 2 / δ) * (12 * cx + 2 * α ^ 2 * dy + 4 * (L : ℝ) ^ 2 * α ^ 2 * ex) =
        (24 * (L : ℝ) ^ 2 / δ) * cx + (4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * dy +
          (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex := by ring
  linarith only [hdiv, hW_sc, hdg_sc, hdist_d]

private lemma gt_one_step_lyapunov {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * (L : ℝ) ^ 2))
    (x₀ y₀ : V → H) (havg_y0 : avgVec y₀ = avgVec (fun i ↦ F i (x₀ i))) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let stNext := gradientTrackingStep W F α (x₀, y₀)
    ‖avgVec stNext.1 - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.1) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.2) ≤
      (1 - α * μ / 4) * (‖avgVec x₀ - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀)) := by
  intro δ β γ stNext
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hδ_pos : 0 < δ := by dsimp only [δ]; nlinarith
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hα_ub_L : α ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
    have hLp : 0 < (L : ℝ) + μ := by linarith
    have h1 : α ≤ 1 / (64 * (L : ℝ)) := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
      have h2 : μ * δ ^ 2 / (64 * (L : ℝ) ^ 2) ≤ 1 / (64 * (L : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hδ2 hμ.le]
      exact hα_ub.trans (by simpa only [δ] using h2)
    have h3 : 1 / (64 * (L : ℝ)) ≤ ((L : ℝ) + μ)⁻¹ * 2 := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hLp]
      have hmul : ((L : ℝ) + μ) * (64 * (L : ℝ))⁻¹ ≤ (2 * (L : ℝ)) * (64 * (L : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsimp : 2 * (L : ℝ) * (64 * (L : ℝ))⁻¹ = 1 / 32 := by field_simp [hL_pos.ne']; norm_num
      linarith
    exact h1.trans h3
  have hα_inv_mu : α ≤ μ⁻¹ := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have hmuL2 : μ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
    have h1 : α ≤ 1 / (64 * μ) := by
      have h2 : μ * δ ^ 2 / (64 * (L : ℝ) ^ 2) ≤ 1 / (64 * μ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hδ2 hμ.le]
      exact hα_ub.trans (by simpa only [δ] using h2)
    have h3 : 1 / (64 * μ) ≤ μ⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity) hμ]; linarith
    exact h1.trans h3
  have hα_L_le1 : (L : ℝ) ^ 2 * α ^ 2 ≤ 1 := by
    have h1 : (L : ℝ) * α ≤ 1 / 64 := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
      have h2 : α ≤ 1 / (64 * (L : ℝ)) := by
        have h3 : μ * δ ^ 2 / (64 * (L : ℝ) ^ 2) ≤ 1 / (64 * (L : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hδ2 hμ.le]
        exact hα_ub.trans (by simpa only [δ] using h3)
      have hmul := mul_le_mul_of_nonneg_left h2 hL_pos.le
      have hsimp : (L : ℝ) * (1 / (64 * (L : ℝ))) = 1 / 64 := by field_simp [hL_pos.ne']
      linarith
    have hsq : ((L : ℝ) * α) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith [show (L : ℝ) ^ 2 * α ^ 2 = ((L : ℝ) * α) ^ 2 by ring,
      show (1 / 64 : ℝ) ^ 2 ≤ 1 by norm_num]
  let ex := ‖avgVec x₀ - xStar‖ ^ 2
  let ex1 := ‖avgVec stNext.1 - xStar‖ ^ 2
  let cx := (Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀
  let cx1 := (Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.1
  let dy := (Fintype.card V : ℝ)⁻¹ * consensusEnergy y₀
  let dy1 := (Fintype.card V : ℝ)⁻¹ * consensusEnergy stNext.2
  have he_next : ex1 ≤ (1 - α * μ / 2) * ex + (3 * (L : ℝ) ^ 2 / μ) * α * cx :=
    gt_avg_error_step hW hf hF hL hμ hμL hxStar hα_pos hα_ub_L hα_inv_mu x₀ y₀ havg_y0
  have hc_next : cx1 ≤ ((1 + ρ ^ 2) / 2) * cx + (2 * α ^ 2 / δ) * dy :=
    gt_x_consensus_step hW F hα_pos x₀ y₀ havg_y0
  have hd_next : dy1 ≤
      ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * dy +
        (24 * (L : ℝ) ^ 2 / δ) * cx + (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex :=
    gt_y_consensus_step hW hL hxStar hα_pos hα_L_le1 x₀ y₀ havg_y0
  have he_nn : 0 ≤ ex := sq_nonneg _
  have hc_nn : 0 ≤ cx :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd_nn : 0 ≤ dy :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hce, hcc, hcd, _⟩ := gt_coeff_bounds hρ_nn hρ_lt hμ hμL hα_pos hα_ub
  have hV_comb : ex1 + β * cx1 + γ * dy1 ≤
      ((1 - α * μ / 2) + γ * (8 * (L : ℝ) ^ 4 * α ^ 2 / δ)) * ex +
        ((3 * (L : ℝ) ^ 2 / μ) * α + β * ((1 + ρ ^ 2) / 2) +
          γ * (24 * (L : ℝ) ^ 2 / δ)) * cx +
        (β * (2 * α ^ 2 / δ) +
          γ * ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ)) * dy := by
    have hbm := mul_le_mul_of_nonneg_left hc_next hβ_pos.le
    have hgm := mul_le_mul_of_nonneg_left hd_next hγ_pos.le
    have hdist_V :
        β * (((1 + ρ ^ 2) / 2) * cx + (2 * α ^ 2 / δ) * dy) +
          γ * (((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ) * dy +
            (24 * (L : ℝ) ^ 2 / δ) * cx + (8 * (L : ℝ) ^ 4 * α ^ 2 / δ) * ex) =
        (γ * (8 * (L : ℝ) ^ 4 * α ^ 2 / δ)) * ex +
          (β * ((1 + ρ ^ 2) / 2) + γ * (24 * (L : ℝ) ^ 2 / δ)) * cx +
          (β * (2 * α ^ 2 / δ) +
            γ * ((1 + ρ ^ 2) / 2 + 4 * (L : ℝ) ^ 2 * α ^ 2 / δ)) * dy := by ring
    linarith only [he_next, hbm, hgm, hdist_V]
  have hm1 := mul_le_mul_of_nonneg_right hce he_nn
  have hm2 := mul_le_mul_of_nonneg_right hcc hc_nn
  have hm3 := mul_le_mul_of_nonneg_right hcd hd_nn
  linarith only [hV_comb, hm1, hm2, hm3]

/-- **Gradient Tracking / DIGing exact linear convergence (`[qu2018]`, Theorem 1)**:
For `μ`-strongly convex, `L`-smooth local objectives over a network with symmetric doubly
stochastic mixing matrix `W` having spectral gap `ρ < 1`, constant-stepsize Gradient Tracking
with `0 < α ≤ μ (1 - ρ^2)^2 / (64 L^2)` achieves exact linear convergence to the global
minimizer `xStar` at geometric rate `(1 - α μ / 4)^k`. -/
@[main_result, cite qu2018 "Theorem 1, linear convergence of gradient tracking"
  (relation := exact),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Exact linear convergence (1 − αμ/4)ⁿ under constant stepsize")]
theorem gradient_tracking_linear_convergence {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_ub : α ≤ μ * (1 - ρ ^ 2) ^ 2 / (64 * (L : ℝ) ^ 2))
    (x₀ : V → H) (k : ℕ) :
    let δ := 1 - ρ ^ 2
    let β := 16 * (L : ℝ) ^ 2 * α / (μ * δ)
    let γ := 128 * (L : ℝ) ^ 2 * α ^ 3 / (μ * δ ^ 3)
    let x := fun n ↦ (gradientTrackingTrajectory W F α x₀ n).1
    let y := fun n ↦ (gradientTrackingTrajectory W F α x₀ n).2
    let V0 := ‖avgVec x₀ - xStar‖ ^ 2 +
      β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x₀) +
      γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (fun i ↦ F i (x₀ i)))
    ‖avgVec (x k) - xStar‖ ^ 2 +
        β * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (x k)) +
        γ * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy (y k)) ≤
      (1 - α * μ / 4) ^ k * V0 ∧
    ∑ i : V, ‖x k i - xStar‖ ^ 2 ≤
      (1 - α * μ / 4) ^ k * ((Fintype.card V : ℝ) * max 1 β⁻¹ * V0) := by
  intro δ β γ x y V0
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hδ_pos : 0 < δ := by dsimp only [δ]; nlinarith [hW.2.2.1, hW.2.2.2.1]
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let e : ℕ → ℝ := fun n ↦ ‖avgVec (x n) - xStar‖ ^ 2
  let c : ℕ → ℝ := fun n ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy (x n)
  let d : ℕ → ℝ := fun n ↦ (Fintype.card V : ℝ)⁻¹ * consensusEnergy (y n)
  let Vlyap : ℕ → ℝ := fun n ↦ e n + β * c n + γ * d n
  have hstep : ∀ n : ℕ, Vlyap (n + 1) ≤ (1 - α * μ / 4) * Vlyap n := fun n ↦
    gt_one_step_lyapunov hW hf hF hL hμ hμL hxStar hα_pos hα_ub (x n) (y n)
      (gradientTracking_tracker_avg hW F α x₀ n)
  obtain ⟨_, _, _, h1_nn⟩ := gt_coeff_bounds hW.2.2.1 hW.2.2.2.1 hμ hμL hα_pos hα_ub
  have hpow : Vlyap k ≤ (1 - α * μ / 4) ^ k * Vlyap 0 :=
    le_pow_mul_of_le_mul h1_nn hstep k
  have hV0_eq : Vlyap 0 = V0 := rfl
  rw [hV0_eq] at hpow
  refine ⟨hpow, ?_⟩
  have hpyth := sum_norm_sub_eq_add (x k) xStar
  have hec_le : e k + c k ≤ max 1 β⁻¹ * Vlyap k := by
    have h1 : e k ≤ max 1 β⁻¹ * e k :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_left 1 β⁻¹)
    have hc_nn : 0 ≤ c k :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : c k ≤ max 1 β⁻¹ * (β * c k) := by
      have hb1 : 1 ≤ max 1 β⁻¹ * β := by
        have := mul_le_mul_of_nonneg_right (le_max_right 1 β⁻¹) hβ_pos.le
        rwa [inv_mul_cancel₀ hβ_pos.ne'] at this
      have hmul := mul_le_mul_of_nonneg_right hb1 hc_nn
      linarith only [hmul]
    have hgd_nn : 0 ≤ max 1 β⁻¹ * (γ * d k) := by
      have hd_nn : 0 ≤ d k :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hm_nn : 0 ≤ max 1 β⁻¹ := le_trans zero_le_one (le_max_left 1 β⁻¹)
      exact mul_nonneg hm_nn (mul_nonneg hγ_pos.le hd_nn)
    dsimp only [Vlyap]
    linarith only [h1, h2, hgd_nn]
  have hnorm_eq : ∑ i : V, ‖x k i - xStar‖ ^ 2 = (Fintype.card V : ℝ) * (e k + c k) := by
    rw [hpyth]
    dsimp only [e, c]
    field_simp [hn_pos.ne']
  rw [hnorm_eq]
  have h1 := mul_le_mul_of_nonneg_left (hec_le.trans (mul_le_mul_of_nonneg_left hpow
    (le_trans zero_le_one (le_max_left 1 β⁻¹)))) hn_pos.le
  linarith only [h1]

end GradientTracking

end

end OptimizationDynamics.Convergence.Distributed
