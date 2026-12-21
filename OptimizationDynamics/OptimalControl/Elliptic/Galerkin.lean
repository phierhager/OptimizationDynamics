/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LinearQuadratic
public import OptimizationDynamics.PDE.Elliptic.Galerkin

/-!
# Actual Galerkin tracking-control data and uniform constants

The existing coercive Galerkin solver supplies each affine state, its control
response, observation operator and shifted tracking target. The original weak
form and norms of the fixed load and observation maps derive common bounds,
with no trial-space parameter in the Lipschitz and initial-error constants.
-/

@[expose] public section

noncomputable section
open Set OptimizationDynamics.PDE.Elliptic
namespace OptimizationDynamics.OptimalControl.Elliptic
variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (W : Submodule ℝ V) [CompleteSpace W]
  (B : U →L[ℝ] StrongDual ℝ V)

/-- The actual affine weak Galerkin state for control u and original forcing f. -/
def galerkinState (f : StrongDual ℝ V) (u : U) : W := galerkinSolutionOperator a ha W (B u + f)

/-- The linear control-dependent part of the actual weak Galerkin state. -/
def galerkinControlToState : U →L[ℝ] W := (galerkinSolutionOperator a ha W).comp B

variable (C : V →L[ℝ] H)

/-- The actual linear control-to-observation map through the constructed Galerkin solver. -/
def galerkinObservationMap : U →L[ℝ] H := C.comp (W.subtypeL.comp (galerkinControlToState a ha W B))

/-- Original forcing shifts the tracking target by its actual Galerkin observation. -/
def galerkinTarget (f : StrongDual ℝ V) (yd : H) : H :=
  yd - C (galerkinSolutionOperator a ha W f : V)

/-- The actual reduced regularized tracking objective for the constructed Galerkin state. -/
def galerkinReducedObjective (f : StrongDual ℝ V) (yd : H) (α : ℝ) : U → ℝ :=
  trackingObjective (galerkinObservationMap a ha W B C) (galerkinTarget a ha W C f yd) α

omit [CompleteSpace U] [CompleteSpace H] in
/-- Every actual control state satisfies the original weak equation on every trial test. -/
theorem galerkinState_spec (f : StrongDual ℝ V) (u : U) (w : W) :
    a (galerkinState a ha W B f u) w = (B u + f) w :=
  galerkinSolutionOperator_spec a ha W _ w

omit [CompleteSpace U] [CompleteSpace H] in
/-- The original affine state splits into its actual linear response and forcing state. -/
theorem galerkinState_eq (f : StrongDual ℝ V) (u : U) :
    galerkinState a ha W B f u = galerkinControlToState a ha W B u +
      galerkinSolutionOperator a ha W f := map_add _ _ _

omit [CompleteSpace U] [CompleteSpace H] in
/-- The actual observation residual equals the computed linear-map residual. -/
theorem galerkinResidual_eq (f : StrongDual ℝ V) (yd : H) (u : U) :
    C (galerkinState a ha W B f u : V) - yd =
      galerkinObservationMap a ha W B C u - galerkinTarget a ha W C f yd := by
  rw [galerkinState_eq]
  simp only [Submodule.coe_add, map_add, galerkinObservationMap,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, galerkinTarget]
  abel

omit [CompleteSpace U] [CompleteSpace H] in
/-- The reduced objective is the original squared weak-state observation residual
plus the original positive or signed control regularization term. -/
theorem galerkinReducedObjective_eq (f : StrongDual ℝ V) (yd : H) (α : ℝ) (u : U) :
    galerkinReducedObjective a ha W B C f yd α u =
      (1 / 2 : ℝ) * ‖C (galerkinState a ha W B f u : V) - yd‖ ^ 2 + α / 2 * ‖u‖ ^ 2 := by
  rw [galerkinResidual_eq]
  rfl

omit [CompleteSpace U] [CompleteSpace H] in
/-- Original coercivity gives a control-to-observation bound uniform in every
complete trial subspace. No Galerkin optimizer or state inverse is supplied. -/
theorem galerkinObservationMap_norm_le {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) :
    ‖galerkinObservationMap a ha W B C‖ ≤ ‖C‖ * ‖B‖ / c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let y := galerkinSolutionOperator a ha W (B u)
  have hyb : ‖y‖ ≤ (‖B‖ / c) * ‖u‖ := by
    calc
      _ ≤ ‖B u‖ / c := galerkinSolutionOperator_norm_le a ha W hc hco _
      _ ≤ (‖B‖ * ‖u‖) / c := div_le_div_of_nonneg_right (B.le_opNorm u) hc.le
      _ = _ := by ring
  calc
    ‖galerkinObservationMap a ha W B C u‖ = ‖C (y : V)‖ := rfl
    _ ≤ ‖C‖ * ‖y‖ := C.le_opNorm _
    _ ≤ ‖C‖ * ((‖B‖ / c) * ‖u‖) := mul_le_mul_of_nonneg_left hyb (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace U] [CompleteSpace H] in
/-- Original forcing and observation norms bound every actual shifted target uniformly. -/
theorem galerkinTarget_norm_le {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (f : StrongDual ℝ V) (yd : H) :
    ‖galerkinTarget a ha W C f yd‖ ≤ ‖yd‖ + ‖C‖ * ‖f‖ / c := by
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  exact ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (galerkinSolutionOperator_norm_le a ha W hc hco f) (norm_nonneg C))).trans_eq (by ring)

/-- A common tracking-gradient Lipschitz upper bound computed entirely from the
original load, observation, coercivity and regularization data; it has no trial-space argument. -/
def galerkinGradientLipschitz (c α : ℝ) : NNReal := Real.toNNReal ((‖C‖ * ‖B‖ / c) ^ 2 + α)

/-- A common initial-error bound from original data and a fixed feasible anchor.
Its definition contains no trial-space or optimizer parameter. -/
def galerkinControlErrorBound (f : StrongDual ℝ V) (yd : H) (c α : ℝ) (u₀ v : U) : ℝ :=
  ‖u₀ - v‖ + α⁻¹ * ((‖C‖ * ‖B‖ / c) *
    ((‖C‖ * ‖B‖ / c) * ‖v‖ + (‖yd‖ + ‖C‖ * ‖f‖ / c)) + α * ‖v‖)

end OptimizationDynamics.OptimalControl.Elliptic
