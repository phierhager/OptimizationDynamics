/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.VI.NaturalResidual

/-!
# Projected-gradient contraction
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F P : H → H} {s : Set H} {L : NNReal} {μ γ : ℝ} {x y : H}

/-- The projected step's distance factor. The maximum also covers the
degenerate case of a feasible set consisting of just one point. -/
noncomputable def projectedGradientFactor (μ L γ : ℝ) : NNReal :=
  ⟨Real.sqrt (max (1 - 2 * γ * μ + (γ * L) ^ 2) 0), Real.sqrt_nonneg _⟩

/-- Strongly monotone variational inequalities have at most one solution. -/
theorem VI.IsVISolution.eq_of_stronglyMonotone
    (hx : IsVISolution (fun z ↦ innerSL ℝ (F z)) s x)
    (hy : IsVISolution (fun z ↦ innerSL ℝ (F z)) s y)
    (hF : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (F z)) s) (hμ : 0 < μ) : x = y := by
  have hm := isStronglyMonotoneOn_innerSL_iff.mp hF hx.1 hy.1
  have h₁ := hx.2 hy.1
  have h₂ := hy.2 hx.1
  rw [innerSL_apply_apply, ← neg_sub x y, inner_neg_right] at h₁
  rw [innerSL_apply_apply] at h₂
  rw [inner_sub_left] at hm
  have hn : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hμ
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))))

theorem norm_projectedGradient_sub_le (hP : IsMetricProjection s P)
    (hF : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (F z)) s)
    (hL : LipschitzOnWith L F s) (hγ : 0 ≤ γ) (hx : x ∈ s) (hy : y ∈ s) :
    ‖Splitting.projectedGradientStep γ F P x - Splitting.projectedGradientStep γ F P y‖ ≤
      (projectedGradientFactor μ L γ : ℝ) * ‖x - y‖ := by
  refine (hP.norm_sub_le (x - γ • F x) (y - γ • F y)).trans ?_
  rw [show x - γ • F x - (y - γ • F y) = (x - y) - γ • (F x - F y) by module]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h₁ := mul_le_mul_of_nonneg_left (isStronglyMonotoneOn_innerSL_iff.mp hF hx hy) hγ
  have hLip : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hLip 2) (sq_nonneg γ)
  have h₃ := mul_le_mul_of_nonneg_right
    (le_max_left (1 - 2 * γ * μ + (γ * (L : ℝ)) ^ 2) 0) (sq_nonneg ‖x - y‖)
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, real_inner_smul_right,
    real_inner_comm (F x - F y) (x - y), mul_pow, mul_pow]
  change _ ≤ (Real.sqrt (max (1 - 2 * γ * μ + (γ * (L : ℝ)) ^ 2) 0)) ^ 2 * ‖x - y‖ ^ 2
  rw [Real.sq_sqrt (le_max_right _ _)]
  nlinarith only [h₁, h₂, h₃]

theorem projectedGradientFactor_lt_one (hγ : 0 < γ) (hstep : γ * (L : ℝ) ^ 2 < 2 * μ) :
    projectedGradientFactor μ L γ < 1 := by
  change Real.sqrt _ < (1 : ℝ)
  have h : max (1 - 2 * γ * μ + (γ * (L : ℝ)) ^ 2) 0 < 1 :=
    max_lt (by nlinarith [mul_lt_mul_of_pos_left hstep hγ]) zero_lt_one
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (le_max_right _ _) h

/-- A fixed point of the projected step solves the variational inequality. -/
theorem Splitting.projectedGradientStep_eq_self_iff (hP : IsMetricProjection s P)
    (hγ : 0 < γ) :
    Splitting.projectedGradientStep γ F P x = x ↔ IsVISolution (fun z ↦ innerSL ℝ (F z)) s x := by
  rw [← naturalResidual_eq_zero_iff hP hγ]
  change _ ↔ ‖x - Splitting.projectedGradientStep γ F P x‖ = 0
  rw [norm_eq_zero, sub_eq_zero]
  exact eq_comm

/-- A natural-residual error bound on the feasible set for a contractive projected step. -/
theorem one_sub_factor_mul_norm_sub_le_naturalResidual (hP : IsMetricProjection s P)
    (hF : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (F z)) s)
    (hL : LipschitzOnWith L F s) (hγ : 0 < γ) (hx : x ∈ s)
    (hy : IsVISolution (fun z ↦ innerSL ℝ (F z)) s y) :
    (1 - (projectedGradientFactor μ L γ : ℝ)) * ‖x - y‖ ≤ naturalResidual P F γ x := by
  let T := Splitting.projectedGradientStep γ F P
  have hfix : T y = y := (Splitting.projectedGradientStep_eq_self_iff hP hγ).mpr hy
  have h := norm_projectedGradient_sub_le hP hF hL hγ.le hx hy.1
  change ‖T x - T y‖ ≤ _ at h
  rw [hfix] at h
  change _ ≤ ‖x - T x‖
  linarith [norm_sub_le_norm_sub_add_norm_sub x (T x) y]

namespace IsVISolution
export VI.IsVISolution (eq_of_stronglyMonotone)
end IsVISolution

end OptimizationDynamics
