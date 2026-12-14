/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.PDHG
import OptimizationDynamics.Meta.Provenance

/-!
# Preconditioned proximal point form of PDHG

For the dual-first, fully extrapolated Chambolle–Pock algorithm the half-step state
(xₙ, yₙ₊₁) first updates the primal and then the extrapolated dual coordinate. The
displacement in this state, multiplied by the self-adjoint block preconditioner,
belongs to the ordinary saddle subdifferential with its skew linear coupling.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {K : X →L[ℝ] Y} {τ σ : ℝ}

/-- The squared PDHG metric of a pair of primal-dual displacements. -/
noncomputable def pdhgEnergy (K : X →L[ℝ] Y) (τ σ : ℝ) (x : X) (y : Y) : ℝ :=
  τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 - 2 * ⟪K x, y⟫_ℝ

theorem pdhgEnergy_nonneg (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1) (x : X) (y : Y) : 0 ≤ pdhgEnergy K τ σ x y := by
  have h := (le_abs_self ⟪K x, y⟫_ℝ).trans (abs_inner_apply_le_pdhg_weights hτ hσ hstep x y)
  dsimp [pdhgEnergy]
  linarith

theorem pdhgEnergy_le (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1) (x : X) (y : Y) :
    pdhgEnergy K τ σ x y ≤ 2 * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) := by
  have h := (neg_le_abs ⟪K x, y⟫_ℝ).trans (abs_inner_apply_le_pdhg_weights hτ hσ hstep x y)
  dsimp [pdhgEnergy]
  linarith

/-- Under the strict stepsize restriction the metric dominates the diagonal energy. -/
theorem exists_mul_diag_le_pdhgEnergy (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, ∀ y : Y,
      c * (τ⁻¹ * ‖x‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2) ≤ pdhgEnergy K τ σ x y := by
  let a := Real.sqrt (τ * σ * ‖K‖ ^ 2)
  have ha : a ^ 2 = τ * σ * ‖K‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := (sq_lt_sq₀ ha0 zero_le_one).mp (by rwa [ha, one_pow])
  let r := (1 + a) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have har : a ≤ r := by dsimp [r]; linarith
  refine ⟨1 - r, sub_pos.mpr hr1, fun x y ↦ ?_⟩
  have hs : (τ / r) * (σ / r) * ‖K‖ ^ 2 ≤ 1 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_one (mul_pos hr0 hr0), ← ha, ← pow_two]
    exact (sq_le_sq₀ ha0 hr0.le).mpr har
  have h := (le_abs_self ⟪K x, y⟫_ℝ).trans
    (abs_inner_apply_le_pdhg_weights (div_pos hτ hr0) (div_pos hσ hr0) hs x y)
  rw [inv_div, inv_div, div_eq_mul_inv r τ, div_eq_mul_inv r σ] at h
  dsimp [pdhgEnergy]
  nlinarith only [h]

variable [CompleteSpace X] [CompleteSpace Y]

/-- At the staggered state (xₙ, yₙ₊₁), exact PDHG is a preconditioned proximal-point
    step for the saddle operator. This differs from [he2012] by expressing the
    preconditioned inclusion on the existing dual-first trajectory, shifted by one half-step. -/
@[main_result, cite he2012 "Section 2, proximal point interpretation" (relation := adapted)]
theorem chambollePock_staggered_subgradients
    {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
    {JG : X → X} {JH : Y → Y}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hJG : (subdifferentialOn G s).IsResolvent τ JG)
    (hJH : (subdifferentialOn H t).IsResolvent σ JH) (x₀ : X) (y₀ : Y) (n : ℕ) :
    let p := chambollePock K τ σ JG JH x₀ y₀
    let x := (p n).1
    let y := (p (n + 1)).2.1
    let x' := (p (n + 1)).1
    let y' := (p (n + 2)).2.1
    (τ⁻¹ • (x - x') - K.adjoint y ∈ subdifferentialOn G s x') ∧
      (σ⁻¹ • (y - y') + K (x' + (x' - x)) ∈ subdifferentialOn H t y') := by
  let p := chambollePock K τ σ JG JH x₀ y₀
  let x := (p n).1
  let y := (p (n + 1)).2.1
  let x' := (p (n + 1)).1
  let y' := (p (n + 2)).2.1
  have hx : x' = JG (x - τ • K.adjoint y) := rfl
  have hy : y' = JH (y + σ • K (x' + (x' - x))) := rfl
  change (_ ∈ subdifferentialOn G s x') ∧ (_ ∈ subdifferentialOn H t y')
  constructor
  · have h := hJG.yosida_mem hτ.ne' (x - τ • K.adjoint y)
    rw [SetValuedOperator.yosida, ← hx] at h
    convert h using 1
    rw [show x - τ • K.adjoint y - x' = (x - x') - τ • K.adjoint y by abel]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rfl
  · have h := hJH.yosida_mem hσ.ne' (y + σ • K (x' + (x' - x)))
    rw [SetValuedOperator.yosida, ← hy] at h
    convert h using 1
    rw [show y + σ • K (x' + (x' - x)) - y' = (y - y') + σ • K (x' + (x' - x)) by abel]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    rfl

alias pdhg_staggered_subgradients := chambollePock_staggered_subgradients

end OptimizationDynamics
