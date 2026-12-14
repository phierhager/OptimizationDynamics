/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.SaddlePoint
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Chambolle–Pock primal–dual hybrid gradient

For the bilinear saddle function `G x + ⟪K x, y⟫ - H y`, the algorithm takes
one dual and one primal proximal step. The saddle conditions are the two
subdifferential inclusions with the signs fixed by minimization in the primal
variable and maximization in the dual.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The saddle function for the Chambolle–Pock algorithm, with `H = F*` in
the notation of [chambolle2011]. -/
noncomputable def primalDualSaddle (K : X →L[ℝ] Y) (G : X → ℝ) (H : Y → ℝ) (x : X) (y : Y) : ℝ :=
  G x + ⟪K x, y⟫_ℝ - H y

variable {K : X →L[ℝ] Y} {τ σ : ℝ} in
/-- The product stepsize restriction bounds the absolute cross term in the PDHG metric. -/
theorem abs_inner_apply_le_pdhg_weights (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1) (a : X) (b : Y) :
    |⟪K a, b⟫_ℝ| ≤ τ⁻¹ * ‖a‖ ^ 2 / 2 + σ⁻¹ * ‖b‖ ^ 2 / 2 := by
  let r := Real.sqrt τ
  let s := Real.sqrt σ
  have hr : r ^ 2 = τ := Real.sq_sqrt hτ.le
  have hs : s ^ 2 = σ := Real.sq_sqrt hσ.le
  have hrpos : 0 < r := Real.sqrt_pos.mpr hτ
  have hspos : 0 < s := Real.sqrt_pos.mpr hσ
  have hnorm : r * s * ‖K‖ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    simpa only [mul_pow, hr, hs, one_pow] using hstep
  have h := mul_le_mul_of_nonneg_right hnorm
    (show 0 ≤ (‖a‖ / r) * (‖b‖ / s) by positivity)
  have hab : r * s * ‖K‖ * (‖a‖ / r * (‖b‖ / s)) = ‖K‖ * ‖a‖ * ‖b‖ := by
    field_simp [hrpos.ne', hspos.ne']
  have ha : (‖a‖ / r) ^ 2 = τ⁻¹ * ‖a‖ ^ 2 := by rw [div_pow, hr, div_eq_inv_mul]
  have hb : (‖b‖ / s) ^ 2 = σ⁻¹ * ‖b‖ ^ 2 := by rw [div_pow, hs, div_eq_inv_mul]
  have hYoung : ‖K‖ * ‖a‖ * ‖b‖ ≤ τ⁻¹ * ‖a‖ ^ 2 / 2 + σ⁻¹ * ‖b‖ ^ 2 / 2 := by
    rw [hab, one_mul] at h
    nlinarith only [h, ha, hb, sq_nonneg (‖a‖ / r - ‖b‖ / s)]
  exact (abs_real_inner_le_norm (K a) b).trans
    ((mul_le_mul_of_nonneg_right (K.le_opNorm a) (norm_nonneg _)).trans hYoung)

/-- PDHG energy with the extrapolation displacement stored in the third coordinate. -/
noncomputable def pdhgStepEnergy (K : X →L[ℝ] Y) (τ σ : ℝ) (u : X) (v : Y)
    (p : X × Y × X) : ℝ :=
  τ⁻¹ * ‖p.1 - u‖ ^ 2 / 2 + σ⁻¹ * ‖p.2.1 - v‖ ^ 2 / 2 +
    ⟪K p.2.2, p.2.1 - v⟫_ℝ + τ⁻¹ * ‖p.2.2‖ ^ 2 / 2

/-- The PDHG energy controls the primal distance under the product stepsize restriction. -/
theorem pdhgStepEnergy_primal_le {K : X →L[ℝ] Y} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1) (u : X) (v : Y) (p : X × Y × X) :
    τ⁻¹ * ‖p.1 - u‖ ^ 2 / 2 ≤ pdhgStepEnergy K τ σ u v p := by
  have h := (neg_le_abs (⟪K p.2.2, p.2.1 - v⟫_ℝ)).trans
    (abs_inner_apply_le_pdhg_weights hτ hσ hstep p.2.2 (p.2.1 - v))
  dsimp [pdhgStepEnergy]
  linarith

variable [CompleteSpace X] [CompleteSpace Y]

/-- A feasible saddle point satisfies the pair of convex subdifferential
conditions `−K* y ∈ ∂G(x)` and `K x ∈ ∂H(y)`.
These are the saddle optimality conditions of [chambolle2011]. -/
@[main_result, cite chambolle2011 "Saddle-point optimality conditions" (relation := exact)]
theorem isSaddlePointOn_primalDualSaddle_iff (K : X →L[ℝ] Y) {G : X → ℝ} {H : Y → ℝ}
    {s : Set X} {t : Set Y} {x : X} {y : Y} (hx : x ∈ s) (hy : y ∈ t) :
    IsSaddlePointOn s t (primalDualSaddle K G H) x y ↔
      -(K.adjoint y) ∈ subdifferentialOn G s x ∧ K x ∈ subdifferentialOn H t y := by
  have hK (u : X) : ⟪K.adjoint y, u - x⟫_ℝ = ⟪K u, y⟫_ℝ - ⟪K x, y⟫_ℝ := by
    rw [K.adjoint_inner_left, map_sub, inner_sub_right, real_inner_comm _ (K u),
      real_inner_comm _ (K x)]
  constructor
  · intro h
    refine ⟨⟨hx, fun u hu ↦ ?_⟩, ⟨hy, fun v hv ↦ ?_⟩⟩
    · have h₁ := h u hu y hy
      simp only [primalDualSaddle] at h₁
      rw [inner_neg_left, hK]
      linarith
    · have h₂ := h x hx v hv
      simp only [primalDualSaddle] at h₂
      rw [inner_sub_right]
      linarith
  · rintro ⟨⟨_, hG⟩, ⟨_, hH⟩⟩ u hu v hv
    have h₁ := hG u hu
    have h₂ := hH v hv
    rw [inner_neg_left, hK] at h₁
    rw [inner_sub_right] at h₂
    dsimp [primalDualSaddle]
    linarith

/-- One dual-first PDHG step, taking the stored extrapolation displacement as input. -/
noncomputable def chambollePockStep (K : X →L[ℝ] Y) (τ σ : ℝ) (JG : X → X) (JH : Y → Y)
    (p : X × Y × X) : X × Y × X :=
  let y := JH (p.2.1 + σ • K (p.1 + p.2.2))
  let x := JG (p.1 - τ • K.adjoint y)
  (x, y, x - p.1)

/-- Exact dual-first Chambolle–Pock iteration, with full extrapolation.
The three coordinates are the primal iterate, the dual iterate, and the
primal displacement. The extrapolated primal point is their primal sum. -/
noncomputable def chambollePock (K : X →L[ℝ] Y) (τ σ : ℝ) (JG : X → X) (JH : Y → Y)
    (x₀ : X) (y₀ : Y) : ℕ → X × Y × X
  | 0 => (x₀, y₀, 0)
  | n + 1 =>
    chambollePockStep K τ σ JG JH (chambollePock K τ σ JG JH x₀ y₀ n)

@[simp]
theorem chambollePock_zero (K : X →L[ℝ] Y) (τ σ : ℝ) (JG : X → X) (JH : Y → Y)
    (x₀ : X) (y₀ : Y) : chambollePock K τ σ JG JH x₀ y₀ 0 = (x₀, y₀, 0) := rfl

alias pdhgStep := chambollePockStep

alias pdhgIterate := chambollePock

alias pdhgIterate_zero := chambollePock_zero

alias pdhg_saddlePoint_iff_subdifferentialConditions := isSaddlePointOn_primalDualSaddle_iff

end OptimizationDynamics
