/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientFlow

public import OptimizationDynamics.Operator.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Gradient flows in Hilbert space

The flow equation is imposed on the nonnegative time axis. The chain rule gives
exact objective dissipation and the convex and strongly monotone estimates follow
from their time-dependent Lyapunov functions.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace IsGradientFlow

variable {F : H → H} {x : ℝ → H} {f : H → ℝ} {p : H} {t μ : ℝ}

private theorem antitoneOn_of_hasDerivWithinAt_nonpos_Ici {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' s) (Ici 0) s)
    (hg' : ∀ s ∈ Ici (0 : ℝ), g' s ≤ 0) : AntitoneOn g (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hg' s (interior_subset hs))

/-- **Convex gradient-flow objective rate.** At positive time the objective
gap is at most the initial squared distance divided by twice the elapsed time.
The comparator may be any point of the Hilbert space.
See [su2016] for the gradient-flow comparison. -/
@[main_result, cite su2016 "Introduction, ordinary gradient flow" (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "O(1/t) objective gap")]
theorem objective_gap_le_inv_time (h : IsGradientFlow F x) (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (ht : 0 < t) :
    f (x t) - f p ≤ ‖x 0 - p‖ ^ 2 / (2 * t) := by
  let V := fun s ↦ s * (f (x s) - f p) + ‖x s - p‖ ^ 2 / 2
  let D := fun s ↦ f (x s) - f p - s * ‖F (x s)‖ ^ 2 - ⟪F (x s), x s - p⟫_ℝ
  have hV (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt V (D s) (Ici 0) s := by
    convert (((hasDerivAt_id' s).hasDerivWithinAt.mul
      ((h.energy_dissipation hF hs).sub_const (f p))).add
      (h.hasDerivWithinAt_half_norm_sub_sq p hs)) using 1
    dsimp [D]
    ring
  have hD (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : D s ≤ 0 := by
    have hsub := hf.fderiv_apply_sub_le (mem_univ (x s)) (mem_univ p) (hF (x s))
    rw [innerSL_apply_apply, ← neg_sub (x s) p, inner_neg_right] at hsub
    dsimp [D]
    linarith [mul_nonneg hs (sq_nonneg ‖F (x s)‖)]
  have hdec := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hV hD
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht.le
  simp only [V, zero_mul, zero_add] at hdec
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hdec, sq_nonneg ‖x t - p‖]

/-- **Exponential distance estimate.** For a gradient field strongly monotone with modulus `μ`
with stationary point `p`, the squared distance decays by the factor `exp(-2 μ t)`.
In particular this applies to gradients of strongly convex functions.
See [ambrosio2008] for contraction of convex gradient flows. -/
@[main_result, cite ambrosio2008 "Chapter 1, contraction of convex gradient flows"
    (relation := specializes),
  convergence (problem := stronglyMonotone) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "Squared distance factor exp(−2 μ t)")]
theorem exponential_contraction (h : IsGradientFlow F x)
    (hF : IsStronglyMonotoneOn μ (fun y ↦ innerSL ℝ (F y)) univ)
    (hp : F p = 0) (ht : 0 ≤ t) :
    ‖x t - p‖ ^ 2 ≤ Real.exp (-2 * μ * t) * ‖x 0 - p‖ ^ 2 := by
  let V := fun s ↦ Real.exp (2 * μ * s) * ‖x s - p‖ ^ 2
  let D := fun s ↦ Real.exp (2 * μ * s) *
    (2 * μ * ‖x s - p‖ ^ 2 - 2 * ⟪F (x s), x s - p⟫_ℝ)
  have hV (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt V (D s) (Ici 0) s := by
    have hexp := ((hasDerivAt_id' s).const_mul (2 * μ)).exp
    have hnorm := ((h s hs).sub_const p).norm_sq
    convert hexp.hasDerivWithinAt.mul hnorm using 1
    simp only [D, mul_one, inner_neg_right, real_inner_comm _ (F (x s))]
    ring
  have hD (s : ℝ) (_ : s ∈ Ici (0 : ℝ)) : D s ≤ 0 := by
    have hmono := isStronglyMonotoneOn_innerSL_iff.mp hF (mem_univ (x s)) (mem_univ p)
    rw [hp, sub_zero] at hmono
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hdec := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hV hD
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [V, mul_zero, Real.exp_zero, one_mul] at hdec
  rw [show -2 * μ * t = -(2 * μ * t) by ring, Real.exp_neg, inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hdec

/-- Under the Polyak–Łojasiewicz inequality the gradient-flow objective gap is bounded by
`exp(-2 μ t)` times its initial value. This differs from [karimi2016] by applying their
objective-gradient inequality to continuous time through the exact dissipation identity. -/
@[main_result, cite karimi2016 "Section 2, the PL inequality" (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "Objective factor exp(−2 μ t)")]
theorem objective_gap_exponential_decay_of_pl {fmin : ℝ} (h : IsGradientFlow F x)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hPL : IsPolyakLojasiewicz μ f F fmin)
    (ht : 0 ≤ t) : f (x t) - fmin ≤ Real.exp (-2 * μ * t) * (f (x 0) - fmin) := by
  let V := fun s ↦ Real.exp (2 * μ * s) * (f (x s) - fmin)
  let D := fun s ↦ Real.exp (2 * μ * s) * (2 * μ * (f (x s) - fmin) - ‖F (x s)‖ ^ 2)
  have hV (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt V (D s) (Ici 0) s := by
    have he := ((hasDerivAt_id' s).const_mul (2 * μ)).exp
    convert he.hasDerivWithinAt.mul ((h.energy_dissipation hF hs).sub_const fmin) using 1
    simp only [D, mul_one]
    ring
  have hD (s : ℝ) (_ : s ∈ Ici (0 : ℝ)) : D s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hPL (x s)))
  have hdec := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hV hD
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [V, mul_zero, Real.exp_zero, one_mul] at hdec
  rw [show -2 * μ * t = -(2 * μ * t) by ring, Real.exp_neg, inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hdec

end IsGradientFlow
@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.sub_objective_le_div :=
  IsGradientFlow.objective_gap_le_inv_time

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.norm_sub_sq_le_exp :=
  IsGradientFlow.exponential_contraction

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.objective_sub_le_exp_of_polyakLojasiewicz :=
  OptimizationDynamics.IsGradientFlow.objective_gap_exponential_decay_of_pl

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.exponentialContraction :=
  OptimizationDynamics.IsGradientFlow.exponential_contraction

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.objectiveGap_exponentialDecay_of_PL :=
  OptimizationDynamics.IsGradientFlow.objective_gap_exponential_decay_of_pl

@[deprecated (since := "2026-12-13")]
alias IsGradientFlow.objectiveGap_le_invTime :=
  OptimizationDynamics.IsGradientFlow.objective_gap_le_inv_time

end OptimizationDynamics
