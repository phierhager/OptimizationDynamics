/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Gradient descent and the Polyak–Łojasiewicz inequality

The discrete update uses a Hilbert-space gradient represented by a vector.
The Polyak–Łojasiewicz inequality relates its squared norm to a lower bound
for the objective, with the normalization used in [karimi2016].
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unconstrained gradient step with constant step size `η`. -/
def gradientStep (η : ℝ) (F : H → H) (x : H) : H := x - η • F x

variable {f : H → ℝ} {F : H → H} {η μ fmin : ℝ} {x : H}

/-- A nonzero gradient step fixes exactly the critical points. -/
theorem gradientStep_eq_self_iff (hη : η ≠ 0) : gradientStep η F x = x ↔ F x = 0 := by
  simp [gradientStep, sub_eq_self, hη]

/-- The derivative of the gradient update is the identity minus the step size times
the derivative of the gradient field. Compare [lee2016], proof of Proposition 8. -/
@[main_result, cite lee2016 "Proof of Proposition 8, derivative of the gradient map"
  (relation := generalizes)]
theorem hasFDerivAt_gradientStep {D : H →L[ℝ] H} (hF : HasFDerivAt F D x) :
    HasFDerivAt (gradientStep η F) (ContinuousLinearMap.id ℝ H - η • D) x := by
  exact (hasFDerivAt_id x).sub (hF.const_smul η)

/-- A negative Hessian eigenvalue gives an expanding derivative direction of the gradient map.
This is the linearized strict-saddle step in [lee2016], proof of Proposition 8. -/
@[main_result, cite lee2016 "Proof of Proposition 8, negative Hessian eigenvalue"
    (relation := specializes)]
theorem strictSaddle_hasUnstableDirection {D : H →L[ℝ] H}
    (hF : HasFDerivAt F D x) {ρ : ℝ} (hρ : ρ < 0) (hη : 0 < η) {v : H} (hv : v ≠ 0)
    (heig : D v = ρ • v) : ‖fderiv ℝ (gradientStep η F) x v‖ > ‖v‖ := by
  rw [(hasFDerivAt_gradientStep hF).fderiv]
  have heq : (ContinuousLinearMap.id ℝ H - η • D) v = (1 - η * ρ) • v := by
    simp [heig, sub_smul, smul_smul]
  have h1 : 1 < 1 - η * ρ := by linarith only [mul_neg_of_pos_of_neg hη hρ]
  rw [heq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h1.le)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hv) h1

/-- The global Polyak–Łojasiewicz inequality with constant `μ` and objective floor `fmin`. -/
def IsPolyakLojasiewicz (μ : ℝ) (f : H → ℝ) (F : H → H) (fmin : ℝ) : Prop :=
  ∀ x, 2 * μ * (f x - fmin) ≤ ‖F x‖ ^ 2

/-- The descent lemma gives sufficient decrease for a gradient step, including for
nonconvex objectives. See [karimi2016], Equation (2). -/
@[main_result, cite karimi2016 "Equation (2), sufficient decrease" (relation := generalizes)]
theorem gradientStep_objective_le (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    {L : NNReal} (hL : LipschitzWith L F) :
    f (gradientStep η F x) ≤ f x - (η - (L : ℝ) * η ^ 2 / 2) * ‖F x‖ ^ 2 := by
  have h := descentLemma convex_univ
    (mem_univ x) (mem_univ (gradientStep η F x))
    (fun z _ ↦ hF z) hL.lipschitzOnWith
  rw [show gradientStep η F x - x = -(η • F x) by unfold gradientStep; abel,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- Strong convexity gives the PL inequality with any comparison objective value.
In particular one can take the minimum value. See [karimi2016], Appendix A. -/
@[main_result, cite karimi2016 "Appendix A, strong convexity implies PL" (relation := exact)]
theorem isPolyakLojasiewicz_of_strongConvexOn (hμ : 0 < μ)
    (hf : StrongConvexOn univ μ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (xmin : H) :
    IsPolyakLojasiewicz μ f F (f xmin) := by
  intro x
  have hd := (hF x).sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (μ / 2))
  have h := (strongConvexOn_iff_convex.mp hf).fderiv_apply_sub_le
    (mem_univ x) (mem_univ xmin) hd
  simp only [sub_apply, two_smul, add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply] at h
  have hlin : f x - f xmin ≤
      ⟪F x, x - xmin⟫_ℝ - μ * ‖x - xmin‖ ^ 2 / 2 := by
    rw [← neg_sub x xmin, inner_neg_right] at h
    simp only [inner_neg_right, inner_sub_right, real_inner_self_eq_norm_sq] at h
    rw [norm_sub_sq_real, inner_sub_right]
    nlinarith only [h]
  have hsq := sq_nonneg (‖F x‖ - μ * ‖x - xmin‖)
  have hcs := real_inner_le_norm (F x) (x - xmin)
  have hscaled := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * μ by positivity)
  have hcs' := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * μ by positivity)
  nlinarith only [hsq, hscaled, hcs']

@[deprecated (since := "2026-12-13")]
alias gradientStep_derivative_expands_of_negative_eigenvalue :=
  strictSaddle_hasUnstableDirection

end OptimizationDynamics
