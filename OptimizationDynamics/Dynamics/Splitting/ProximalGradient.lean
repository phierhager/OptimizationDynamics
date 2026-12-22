/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Prox.Convex
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import OptimizationDynamics.Meta.Provenance

/-!
# Proximal gradient model inequality
-/

public section

open Function Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {F J : H → H} {s t : Set H} {L : NNReal} {γ : ℝ} {x u : H}

private theorem proximalGradient_three_point_aux (ht : Convex ℝ t) (hst : s ⊆ t)
    (hF : ∀ x ∈ t, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F t) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hx : x ∈ t) (hu : u ∈ s) {d : ℝ}
    (hm : ⟪F x, u - x⟫_ℝ + d ≤ f u - f x) :
    let y := forwardBackwardStep γ F J x
    γ * (f y + g y - (f u + g u) + d) ≤ (‖x - u‖ ^ 2 - ‖y - u‖ ^ 2) / 2 := by
  dsimp only
  let y := forwardBackwardStep γ F J x
  have hr : γ⁻¹ • (x - γ • F x - y) ∈ subdifferentialOn g s y :=
    (SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ (x - γ • F x))
  have hs : y ∈ s := hr.1
  have hl := descentLemma ht hx (hst hs) hF hL
  have hsub := hr.2 u hu
  have hscaled := mul_le_mul_of_nonneg_left hsub hγ.le
  have he : γ * ⟪γ⁻¹ • (x - γ • F x - y), u - y⟫_ℝ =
      ⟪x - y, u - y⟫_ℝ - γ * ⟪F x, u - y⟫_ℝ := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul,
      show x - γ • F x - y = (x - y) - γ • F x by abel,
      inner_sub_left, real_inner_smul_left]
  rw [mul_add, he] at hscaled
  have hmodel : f y + g y - (f u + g u) + d ≤
      ⟪F x, y - x⟫_ℝ - ⟪F x, u - x⟫_ℝ +
      (L : ℝ) * ‖y - x‖ ^ 2 / 2 + (g y - g u) := by linarith
  have hcancel : ⟪F x, y - x⟫_ℝ - ⟪F x, u - x⟫_ℝ = -⟪F x, u - y⟫_ℝ := by
    rw [← inner_sub_right, show y - x - (u - x) = -(u - y) by abel, inner_neg_right]
  rw [hcancel] at hmodel
  have hscale := mul_le_mul_of_nonneg_left hmodel hγ.le
  have hsq := mul_le_mul_of_nonneg_right hstep (sq_nonneg ‖y - x‖)
  have hnorm : ‖x - u‖ ^ 2 =
      ‖y - x‖ ^ 2 - 2 * ⟪x - y, u - y⟫_ℝ + ‖y - u‖ ^ 2 := by
    rw [show x - u = (x - y) - (u - y) by abel, norm_sub_sq_real,
      norm_sub_rev x y, norm_sub_rev u y]
  nlinarith only [hscaled, hscale, hsq, hnorm]

/-- **Proximal gradient three-point inequality.** The next objective value
against any feasible comparator is bounded by the decrease in squared distance
to that comparator. This is the scaled form of the proximal model inequality
in [beckt2009]. -/
@[main_result, cite beckt2009 "Lemma 2.3" (relation := specializes)]
theorem proximalGradient_three_point (hf : ConvexOn ℝ t f) (hst : s ⊆ t)
    (hF : ∀ x ∈ t, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F t) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hx : x ∈ t) (hu : u ∈ s) :
    let y := forwardBackwardStep γ F J x
    γ * (f y + g y - (f u + g u)) ≤ (‖x - u‖ ^ 2 - ‖y - u‖ ^ 2) / 2 := by
  have hm := hf.fderiv_apply_sub_le hx (hst hu) (hF x hx)
  simpa only [add_zero] using proximalGradient_three_point_aux hf.1 hst hF hL hJ hγ hstep hx hu
    (show ⟪F x, u - x⟫_ℝ + 0 ≤ f u - f x by simpa only [add_zero, innerSL_apply_apply] using hm)

/-- Proximal gradient three-point inequality including the strong-convexity
term of the smooth objective. -/
theorem proximalGradient_three_point_strong {μ : ℝ} (hf : StrongConvexOn t μ f) (hst : s ⊆ t)
    (hF : ∀ x ∈ t, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F t) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hx : x ∈ t) (hu : u ∈ s) :
    let y := forwardBackwardStep γ F J x
    γ * (f y + g y - (f u + g u) + μ / 2 * ‖u - x‖ ^ 2) ≤ (‖x - u‖ ^ 2 - ‖y - u‖ ^ 2) / 2 :=
  proximalGradient_three_point_aux hf.1 hst hF hL hJ hγ hstep hx hu
    (hf.inner_sub_add_sq_le hx (hst hu) (hF x hx))

/-- One constant-parameter accelerated proximal gradient step, with `x`
the accepted iterate and `v` the center of the estimate sequence. -/
@[expose]
noncomputable def acceleratedProximalGradientStep (γ μ : ℝ) (T : H → H) (p : H × H) : H × H :=
  let a := Real.sqrt (γ * μ)
  let y := (1 + a)⁻¹ • (p.1 + a • p.2)
  let x := T y
  let G := γ⁻¹ • (y - x)
  (x, (1 - a) • p.2 + a • y - (a / μ) • G)

/-- The accepted iterate and estimate-sequence center after `n` accelerated steps. -/
noncomputable abbrev acceleratedProximalGradientIterate (γ μ : ℝ) (T : H → H) (x₀ : H) (n : ℕ) :
    H × H := (acceleratedProximalGradientStep γ μ T)^[n] (x₀, x₀)

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (proximalGradient_three_point proximalGradient_three_point_strong
  acceleratedProximalGradientStep)

end OptimizationDynamics
