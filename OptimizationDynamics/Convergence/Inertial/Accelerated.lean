/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Inertial
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# The inverse-square objective estimate for the accelerated ODE

For the equation v' + (3/t) v + grad f(x) = 0, the energy combines the
objective error with the squared extrapolated distance. The Lyapunov
inequality at positive times extends to t = 0 by right continuity.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : H → H} {f : H → ℝ} {x v : ℝ → H} {p : H}

private noncomputable def acceleratedEnergy (f : H → ℝ) (x v : ℝ → H) (p : H) (t : ℝ) : ℝ :=
  t ^ 2 * (f (x t) - f p) + 2 * ‖x t + (t / 2) • v t - p‖ ^ 2

private theorem hasDerivWithinAt_acceleratedEnergy
    (h : IsInertialGradientFlowOn F (fun t ↦ 3 / t) (Ioi 0) x v)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (p : H) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (acceleratedEnergy f x v p)
      (2 * t * (f (x t) - f p - ⟪F (x t), x t - p⟫_ℝ)) (Ioi 0) t := by
  have hpos := h.position t ht
  have hv := h.velocity t ht
  have hd : HasDerivWithinAt (fun s ↦ x s + (s / 2) • v s - p)
      (-((t / 2) • F (x t))) (Ioi 0) t := by
    have h₁ := ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt (s := Ioi 0)
    convert (hpos.add (h₁.smul hv)).sub_const p using 1
    have hh : t / 2 * (3 / t) = (3 : ℝ) / 2 := by field_simp
    simp only [smul_sub, smul_neg, smul_smul, hh]
    module
  have hobj : HasDerivWithinAt (fun s ↦ f (x s) - f p) ⟪F (x t), v t⟫_ℝ (Ioi 0) t :=
    ((hF (x t)).comp_hasDerivWithinAt t hpos).sub_const (f p)
  have hpow : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Ioi 0) t := by
    have h := (hasDerivAt_id' t).pow 2
    rw [show (↑(2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 = 2 * t by norm_num] at h
    exact h.hasDerivWithinAt
  unfold acceleratedEnergy
  convert (hpow.mul hobj).add (hd.norm_sq.const_mul 2) using 1
  simp only [inner_neg_right, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_add_left, real_inner_smul_left, real_inner_comm (F (x t)) (x t),
    real_inner_comm (F (x t)) (v t), real_inner_comm (F (x t)) p]
  ring

/-- A classical solution of the accelerated gradient ODE satisfies the inverse-square objective
    estimate. This differs from [su2016] by allowing any comparator and assuming a solution
    with continuous initial position and velocity. -/
@[main_result, cite su2016 "Theorem 3, continuous-time convergence rate" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := acceleratedGradientFlow)
    (mode := lastIterate) (rate := "objective error ≤ 2 ‖x(0) − p‖² / t²")]
theorem acceleratedGradientFlow_objective_gap_le_inv_sq_time
    (h : IsInertialGradientFlowOn F (fun t ↦ 3 / t) (Ioi 0) x v)
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hx₀ : ContinuousWithinAt x (Ici 0) 0) (hv₀ : ContinuousWithinAt v (Ici 0) 0)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - f p ≤ 2 * ‖x 0 - p‖ ^ 2 / t ^ 2 := by
  have hcont0 : ContinuousWithinAt (acceleratedEnergy f x v p) (Ici 0) 0 := by
    have hId : ContinuousWithinAt (fun s : ℝ ↦ s) (Ici 0) 0 := continuousWithinAt_id
    have hobj := (hF (x 0)).continuousAt.comp_continuousWithinAt hx₀
    exact ((hId.pow 2).mul (hobj.sub_const _)).add
      ((((hx₀.add ((hId.div_const 2).smul hv₀)).sub_const p).norm.pow 2).const_mul 2)
  have hd (s : ℝ) (hs : 0 < s) := hasDerivWithinAt_acceleratedEnergy h hF p hs
  have hcont : ContinuousOn (acceleratedEnergy f x v p) (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with hzero | hpos
    · simpa only [← hzero] using hcont0
    · exact ((hd s hpos).hasDerivAt (Ioi_mem_nhds hpos)).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (acceleratedEnergy f x v p) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ 2 * s * (f (x s) - f p - ⟪F (x s), x s - p⟫_ℝ))
      (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      exact hd
    · intro s hs
      rw [interior_Ici] at hs
      have hlin := hf.fderiv_apply_sub_le (mem_univ (x s)) (mem_univ p) (hF (x s))
      rw [innerSL_apply_apply, ← neg_sub (x s) p, inner_neg_right] at hlin
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (show 0 ≤ s from le_of_lt hs)) (by linarith)
  have hE := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht.le
  simp only [acceleratedEnergy, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    zero_div, zero_smul, add_zero, zero_add] at hE
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [hE, sq_nonneg ‖x t + (t / 2) • v t - p‖]

@[deprecated (since := "2026-12-13")]
alias acceleratedGradientFlow_objective_sub_le :=
  acceleratedGradientFlow_objective_gap_le_inv_sq_time

@[deprecated (since := "2026-12-13")]
alias acceleratedGradientFlow_objectiveGap_le_invSqTime :=
  OptimizationDynamics.acceleratedGradientFlow_objective_gap_le_inv_sq_time

end OptimizationDynamics
