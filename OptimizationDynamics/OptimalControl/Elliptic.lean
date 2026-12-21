/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Variational
public import OptimizationDynamics.OptimalControl.LinearQuadratic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Provenance

/-!
# Optimal control of coercive weak equations

For `a y v = (B u + f) v`, Lax–Milgram constructs the affine control-to-state
map. The observation cost uses the shared quadratic tracking objective. Its
derivative is evaluated through an actual transposed weak adjoint solution.
Positive regularization gives an attained unique global minimum over any
nonempty closed convex control set in a real Hilbert space.

This is the abstract coercive variational formulation of elliptic control.
No Sobolev realization, boundary trace, or concrete elliptic regularity is
asserted; those must instantiate the Hilbert space, form and load operator.
-/

@[expose] public section

noncomputable section

open Set
open OptimizationDynamics.PDE.Elliptic

namespace OptimizationDynamics.OptimalControl.Elliptic

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (B : U →L[ℝ] StrongDual ℝ V)

/-- The linear response to the control-dependent part of the load. -/
def controlToState : U →L[ℝ] V := (solutionOperator a ha).comp B

/-- The constructed weak state for control `u` and fixed forcing `f`. -/
def state (f : StrongDual ℝ V) (u : U) : V := solutionOperator a ha (B u + f)

/-- Every control has an actual state satisfying all weak test equations. -/
theorem state_spec (f : StrongDual ℝ V) (u : U) (v : V) :
    a (state a ha B f u) v = (B u + f) v := solutionOperator_spec a ha _ v

/-- The control-to-state map is affine with the constructed linear part. -/
theorem state_eq (f : StrongDual ℝ V) (u : U) :
    state a ha B f u = controlToState a ha B u + solutionOperator a ha f := map_add _ _ _

/-- State differentiation follows from the actual affine solution operator. -/
@[main_result, folklore]
theorem hasFDerivAt_state (f : StrongDual ℝ V) (u : U) :
    HasFDerivAt (state a ha B f) (controlToState a ha B) u := by
  have heq : state a ha B f = fun z ↦ controlToState a ha B z + solutionOperator a ha f :=
    funext (state_eq a ha B f)
  rw [heq]
  exact (controlToState a ha B).hasFDerivAt.add_const _

/-- The norm of a control perturbation bounds the resulting state perturbation. -/
theorem state_stability {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (f : StrongDual ℝ V) (u v : U) :
    ‖state a ha B f u - state a ha B f v‖ ≤ (‖B‖ / c) * ‖u - v‖ := by
  have h := solutionOperator_stability a ha hc hco (B u + f) (B v + f)
  have hh : B u + f - (B v + f) = B (u - v) := by rw [map_sub]; abel
  rw [hh] at h
  apply h.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (B.le_opNorm _) hc.le

variable [CompleteSpace U] [CompleteSpace H]
  (f : StrongDual ℝ V) (C : V →L[ℝ] H) (yd : H) (α : ℝ)

/-- Reduced cost, using the existing quadratic tracking objective with shifted target. -/
def reducedObjective : U → ℝ :=
  trackingObjective (C.comp (controlToState a ha B)) (yd - C (solutionOperator a ha f)) α

omit [CompleteSpace U] [CompleteSpace H] in
/-- The shifted tracking residual is the error of the actual weak state. -/
theorem residual_eq (u : U) :
    (C.comp (controlToState a ha B)) u - (yd - C (solutionOperator a ha f)) =
      C (state a ha B f u) - yd := by
  rw [state_eq, map_add, ContinuousLinearMap.comp_apply]
  abel

omit [CompleteSpace U] [CompleteSpace H] in
/-- The reduced cost is exactly the state-observation and control cost. -/
theorem reducedObjective_eq (u : U) : reducedObjective a ha B f C yd α u =
    (1 / 2 : ℝ) * ‖C (state a ha B f u) - yd‖ ^ 2 + α / 2 * ‖u‖ ^ 2 := by
  simp only [reducedObjective, trackingObjective, residual_eq]

/-- The actual adjoint associated with the observation residual of a control. -/
def adjointState (u : U) : V :=
  adjointSolutionOperator a ha ((innerSL ℝ (C (state a ha B f u) - yd)).comp C)

omit [CompleteSpace U] [CompleteSpace H] in
/-- The constructed adjoint satisfies the transposed weak observation equation. -/
theorem adjointState_spec (u : U) (v : V) :
    a v (adjointState a ha B f C yd u) = inner ℝ (C (state a ha B f u) - yd) (C v) :=
  adjointSolutionOperator_spec a ha _ v

/-- State–adjoint duality identifies the derivative with the load action on
the actual adjoint; this formula also holds for nonsymmetric weak forms. -/
theorem tracking_derivative_eq_adjoint (u : U) :
    innerSL ℝ (trackingGradient (C.comp (controlToState a ha B))
      (yd - C (solutionOperator a ha f)) α u) =
      B.flip (adjointState a ha B f C yd u) + α • innerSL ℝ u := by
  ext h
  simp only [trackingGradient, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, residual_eq,
    add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  congr 1
  exact (solutionOperator_adjoint_pairing a ha (B h)
    ((innerSL ℝ (C (state a ha B f u) - yd)).comp C)).symm

/-- A machine-checked reduced derivative obtained from the constructed state
and weak adjoint, rather than from an assumed differentiability certificate. -/
@[main_result, folklore]
theorem hasFDerivAt_reducedObjective (u : U) :
    HasFDerivAt (reducedObjective a ha B f C yd α)
      (B.flip (adjointState a ha B f C yd u) + α • innerSL ℝ u) u := by
  rw [← tracking_derivative_eq_adjoint]
  exact hasFDerivAt_trackingObjective _ _ _ u

/-- The state–adjoint variational inequality is necessary and sufficient for
a global optimum on a convex admissible control set. -/
@[main_result, folklore]
theorem isMinOn_reducedObjective_iff {K : Set U} (hK : Convex ℝ K)
    (hα : 0 ≤ α) {u : U} (hu : u ∈ K) :
    IsMinOn (reducedObjective a ha B f C yd α) K u ↔
      ∀ v ∈ K, 0 ≤ (B (v - u)) (adjointState a ha B f C yd u) + α * inner ℝ u (v - u) := by
  rw [reducedObjective, isMinOn_trackingObjective_iff _ _ _ hK hα hu]
  change (u ∈ K ∧ ∀ v ∈ K, 0 ≤ _) ↔ _
  simp only [hu, true_and, tracking_derivative_eq_adjoint, add_apply,
    ContinuousLinearMap.flip_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]

/-- Positive regularization constructs a unique optimal control for the
coercive weak equation on every nonempty closed convex admissible set. -/
@[main_result, folklore]
theorem existsUnique_optimal_control {K : Set U} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hα : 0 < α) :
    ∃! u, u ∈ K ∧ IsMinOn (reducedObjective a ha B f C yd α) K u :=
  existsUnique_tracking_minimizer _ _ _ hconv hclosed hne hα

end OptimizationDynamics.OptimalControl.Elliptic
