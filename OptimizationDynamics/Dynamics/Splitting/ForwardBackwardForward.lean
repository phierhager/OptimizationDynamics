/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic

/-!
# Tseng's splitting step
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H} {F J : H → H} {γ : ℝ} {L : NNReal} {x p : H}

/-- The scaled corrected residual belongs to the sum at the forward–backward point. -/
theorem forwardBackwardForward_residual_mem (hJ : A.IsResolvent γ J) (hγ : 0 < γ) :
    γ⁻¹ • (x - forwardBackwardForwardStep γ F J x) ∈
      (A.add (SetValuedOperator.ofFunction F)) (forwardBackwardStep γ F J x) := by
  let y := forwardBackwardStep γ F J x
  have ha : γ⁻¹ • (x - γ • F x - y) ∈ A y :=
    (SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ (x - γ • F x))
  refine ⟨_, ha, F y, rfl, ?_⟩
  change γ⁻¹ • (x - γ • F x - y) + F y = γ⁻¹ • (x - (y + γ • (F x - F y)))
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  abel

/-- The squared-distance decrease in the exact Tseng splitting step. -/
theorem norm_forwardBackwardForward_sub_sq_add_le (hA : A.IsMonotone)
    (hJ : A.IsResolvent γ J) (hF : (SetValuedOperator.ofFunction F).IsMonotone)
    (hL : LipschitzWith L F) (hγ : 0 < γ)
    (hp : p ∈ (A.add (SetValuedOperator.ofFunction F)).zeros) :
    ‖forwardBackwardForwardStep γ F J x - p‖ ^ 2 +
        (1 - (γ * (L : ℝ)) ^ 2) * ‖x - forwardBackwardStep γ F J x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
  let y := forwardBackwardStep γ F J x
  let d := x - y
  let e := γ • (F x - F y)
  have hres : γ⁻¹ • (d - e) ∈ (A.add (SetValuedOperator.ofFunction F)) y := by
    rw [show d - e = x - forwardBackwardForwardStep γ F J x by
      change x - y - e = x - (y + e)
      abel]
    exact forwardBackwardForward_residual_mem hJ hγ
  obtain ⟨a, ha, b, hb, hab⟩ := hres
  obtain ⟨u, hu, v, hv, huv⟩ := hp
  have hinner : 0 ≤ ⟪d - e, y - p⟫_ℝ := by
    have h : 0 ≤ ⟪(a + b) - (u + v), y - p⟫_ℝ := by
      rw [add_sub_add_comm, inner_add_left]
      exact add_nonneg (hA ha hu) (hF hb hv)
    rw [hab, huv, sub_zero, real_inner_smul_left] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hγ)
  have he : ‖e‖ ≤ γ * (L : ℝ) * ‖d‖ := by
    have hd : ‖F x - F y‖ ≤ L * ‖d‖ := by
      simpa only [dist_eq_norm, d] using hL.dist_le_mul x y
    rw [show ‖e‖ = γ * ‖F x - F y‖ by rw [norm_smul, Real.norm_of_nonneg hγ.le]]
    exact (mul_le_mul_of_nonneg_left hd hγ.le).trans_eq (mul_assoc _ _ _).symm
  have hesq : ‖e‖ ^ 2 ≤ (γ * (L : ℝ)) ^ 2 * ‖d‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
  change ‖y + e - p‖ ^ 2 + (1 - (γ * (L : ℝ)) ^ 2) * ‖d‖ ^ 2 ≤ ‖x - p‖ ^ 2
  rw [show y + e - p = e + (y - p) by abel,
    show x - p = d + (y - p) by dsimp [d]; abel,
    norm_add_sq_real, norm_add_sq_real]
  rw [inner_sub_left] at hinner
  nlinarith only [hinner, hesq]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (forwardBackwardForward_residual_mem norm_forwardBackwardForward_sub_sq_add_le)

end OptimizationDynamics
