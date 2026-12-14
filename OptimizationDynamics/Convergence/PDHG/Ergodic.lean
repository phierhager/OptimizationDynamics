/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.PDHG
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# The ergodic Chambolle–Pock estimate

The estimate holds against every feasible primal-dual comparator. The average
uses the accepted proximal iterates, excluding the initial point.
-/

public section

open Finset Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {K : X →L[ℝ] Y} {τ σ : ℝ}

variable {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
  {JG : X → X} {JH : Y → Y} {u : X} {v : Y}

variable [CompleteSpace X] [CompleteSpace Y]

private theorem saddle_gap_add_energy_le
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (hJG : (subdifferentialOn G s).IsResolvent τ JG)
    (hJH : (subdifferentialOn H t).IsResolvent σ JH) (hu : u ∈ s) (hv : v ∈ t)
    (x : X) (y : Y) (d : X) :
    let b := JH (y + σ • K (x + d))
    let a := JG (x - τ • K.adjoint b)
    primalDualSaddle K G H a v - primalDualSaddle K G H u b +
        pdhgStepEnergy K τ σ u v (a, b, a - x) ≤ pdhgStepEnergy K τ σ u v (x, y, d) := by
  dsimp only
  let b := JH (y + σ • K (x + d))
  let a := JG (x - τ • K.adjoint b)
  have h₁ : τ⁻¹ • (x - τ • K.adjoint b - a) ∈ subdifferentialOn G s a :=
    (SetValuedOperator.mem_resolvent_iff hτ.ne').mp (hJG (x - τ • K.adjoint b))
  have h₂ : σ⁻¹ • (y + σ • K (x + d) - b) ∈ subdifferentialOn H t b :=
    (SetValuedOperator.mem_resolvent_iff hσ.ne').mp (hJH (y + σ • K (x + d)))
  have hx := h₁.2 u hu
  have hy := h₂.2 v hv
  have hax : ⟪K.adjoint b, u - a⟫_ℝ = ⟪K u, b⟫_ℝ - ⟪K a, b⟫_ℝ := by
    rw [K.adjoint_inner_left, map_sub, inner_sub_right,
      real_inner_comm _ (K u), real_inner_comm _ (K a)]
  have hxneg : ⟪x - a, u - a⟫_ℝ = -⟪x - a, a - u⟫_ℝ := by
    rw [← neg_sub a u, inner_neg_right]
  rw [show τ⁻¹ • (x - τ • K.adjoint b - a) = τ⁻¹ • (x - a) - K.adjoint b by
    rw [show x - τ • K.adjoint b - a = (x - a) - τ • K.adjoint b by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul],
    inner_sub_left, real_inner_smul_left, hax, hxneg] at hx
  rw [show σ⁻¹ • (y + σ • K (x + d) - b) = σ⁻¹ • (y - b) + K (x + d) by
    rw [show y + σ • K (x + d) - b = (y - b) + σ • K (x + d) by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul],
    inner_add_left, real_inner_smul_left, ← neg_sub b v, inner_neg_right, inner_neg_right] at hy
  have hc := (le_abs_self ⟪K d, b - y⟫_ℝ).trans
    (abs_inner_apply_le_pdhg_weights hτ hσ hstep d (b - y))
  have hsq₁ : ‖x - u‖ ^ 2 = ‖a - x‖ ^ 2 + 2 * ⟪x - a, a - u⟫_ℝ + ‖a - u‖ ^ 2 := by
    rw [show x - u = (x - a) + (a - u) by abel, norm_add_sq_real, norm_sub_rev x a]
  have hsq₂ : ‖y - v‖ ^ 2 = ‖b - y‖ ^ 2 + 2 * ⟪y - b, b - v⟫_ℝ + ‖b - v‖ ^ 2 := by
    rw [show y - v = (y - b) + (b - v) by abel, norm_add_sq_real, norm_sub_rev y b]
  change primalDualSaddle K G H a v - primalDualSaddle K G H u b +
    pdhgStepEnergy K τ σ u v (a, b, a - x) ≤ pdhgStepEnergy K τ σ u v (x, y, d)
  simp only [pdhgStepEnergy, primalDualSaddle, map_sub, inner_sub_left, inner_sub_right]
  simp only [map_add, inner_add_left, inner_sub_right] at hy
  rw [inner_sub_right] at hc
  rw [inner_sub_right] at hsq₂
  nlinarith only [hx, hy, hc, congrArg (fun z ↦ τ⁻¹ * z / 2) hsq₁,
    congrArg (fun z ↦ σ⁻¹ * z / 2) hsq₂]

/-- **Chambolle–Pock ergodic bound.** Under the product stepsize restriction
`τ σ ‖K‖² < 1`, the saddle gap of the mean of the first `N` proximal
iterates against any feasible comparator is bounded by the initial weighted
squared distance to that comparator divided by `N`. This is the ergodic
estimate of [chambolle2011], with a fixed comparison pair and supplied prox
resolvents. -/
@[main_result, cite chambolle2011 "Theorem 1(b), restricted primal-dual gap"
    (relation := specializes),
  convergence (problem := convexConcave) (algorithm := chambollePock) (mode := ergodic)
    (rate := "O(1/N) saddle gap against a fixed comparator")]
theorem chambollePock_ergodic_saddle_gap_le
    (hG : ConvexOn ℝ s G) (hH : ConvexOn ℝ t H)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖K‖ ^ 2 < 1)
    (hJG : (subdifferentialOn G s).IsResolvent τ JG)
    (hJH : (subdifferentialOn H t).IsResolvent σ JH)
    (hu : u ∈ s) (hv : v ∈ t) (x₀ : X) (y₀ : Y) {N : ℕ} (hN : 0 < N) :
    let p := chambollePock K τ σ JG JH x₀ y₀
    let xAvg := ((N : ℝ)⁻¹) • ∑ n ∈ range N, (p (n + 1)).1
    let yAvg := ((N : ℝ)⁻¹) • ∑ n ∈ range N, (p (n + 1)).2.1
    primalDualSaddle K G H xAvg v - primalDualSaddle K G H u yAvg ≤
      (τ⁻¹ * ‖x₀ - u‖ ^ 2 / 2 + σ⁻¹ * ‖y₀ - v‖ ^ 2 / 2) / N := by
  dsimp only
  let p := chambollePock K τ σ JG JH x₀ y₀
  let E := fun n ↦ pdhgStepEnergy K τ σ u v (p n)
  let A := fun x ↦ primalDualSaddle K G H x v
  let B := fun y ↦ -primalDualSaddle K G H u y
  let gap := fun n ↦ A (p (n + 1)).1 + B (p (n + 1)).2.1
  have hdec (n : ℕ) : E (n + 1) ≤ E n - 1 * gap n := by
    have h := saddle_gap_add_energy_le hτ hσ hstep.le hJG hJH hu hv (p n).1 (p n).2.1 (p n).2.2
    change gap n + E (n + 1) ≤ E n at h
    linarith
  have hsum : ∑ n ∈ range N, gap n ≤ E 0 := by
    have h := mul_sum_range_le_sub_of_le_sub_mul hdec N
    have hnonneg : 0 ≤ E N :=
      (by positivity : 0 ≤ τ⁻¹ * ‖(p N).1 - u‖ ^ 2 / 2).trans
        (pdhgStepEnergy_primal_le hτ hσ hstep.le u v (p N))
    simpa only [one_mul] using h.trans (sub_le_self _ hnonneg)
  have hxc (n : ℕ) : (p (n + 1)).1 ∈ s :=
    ((SetValuedOperator.mem_resolvent_iff hτ.ne').mp (hJG _)).1
  have hyc (n : ℕ) : (p (n + 1)).2.1 ∈ t :=
    ((SetValuedOperator.mem_resolvent_iff hσ.ne').mp (hJH _)).1
  have hA : ConvexOn ℝ s A := by
    refine ⟨hG.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hG.2 hx hy ha hb hab
    simp only [A, primalDualSaddle, map_add, map_smul, inner_add_left, real_inner_smul_left,
      smul_eq_mul] at *
    nlinarith only [h, congrArg (· * H v) hab]
  have hB : ConvexOn ℝ t B := by
    refine ⟨hH.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hH.2 hx hy ha hb hab
    simp only [B, primalDualSaddle, inner_add_right, real_inner_smul_right, smul_eq_mul] at *
    nlinarith only [h, congrArg (· * G u) hab]
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : ∑ _n ∈ range N, (N : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hN0.ne']
  have hja := hA.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hN0.le) hw (fun i _ ↦ hxc i)
  have hjb := hB.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hN0.le) hw (fun i _ ↦ hyc i)
  have hj := add_le_add hja hjb
  simp only [← smul_sum, smul_eq_mul, ← sum_add_distrib, ← mul_add] at hj
  change A (((N : ℝ)⁻¹) • ∑ n ∈ range N, (p (n + 1)).1) +
    B (((N : ℝ)⁻¹) • ∑ n ∈ range N, (p (n + 1)).2.1) ≤ _
  refine hj.trans ?_
  have hinit : E 0 = τ⁻¹ * ‖x₀ - u‖ ^ 2 / 2 + σ⁻¹ * ‖y₀ - v‖ ^ 2 / 2 := by
    change pdhgStepEnergy K τ σ u v (x₀, y₀, 0) = _
    simp [pdhgStepEnergy]
  rw [← mul_sum, div_eq_inv_mul, ← hinit]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0.le)

alias pdhg_ergodic_saddle_gap_le := chambollePock_ergodic_saddle_gap_le

end OptimizationDynamics
