/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OptimizationDynamics.PDE.Elliptic.MixedVariational
import OptimizationDynamics.Meta.Provenance

/-!
# Mixed Saddle-Point Formulation of Elliptic Optimal Control and Boundary Multipliers

This module applies the Babuška–Brezzi saddle-point theory from `MixedVariational.lean`
([brezzi1974], [boffi2013], [ern2004]) to two canonical PDE-constrained optimization and
essential boundary-condition problems:

1. **Lagrange-multiplier saddle-point formulation of linear-quadratic elliptic optimal control**:
   Given complete real Hilbert spaces `Y` (state), `U` (control), and `Z` (observation), a
   well-posed weak PDE form `e : Y →L[ℝ] Y →L[ℝ] ℝ` satisfying `SatisfiesInfSup e.flip α_e`, a
   control-to-load operator `C : U →L[ℝ] StrongDual ℝ Y`, an observation operator `D : Y →L[ℝ] Z`,
   target `y_d : Z`, and Tikhonov weight `ν > 0`:
   - The tracking form `a_ctrl ((y₁, u₁), (y₂, u₂)) = ⟪D y₁, D y₂⟫ + ν ⟪u₁, u₂⟫` is **not**
     coercive on `Y × U`, yet is coercive on the PDE constraint kernel `ker b_ctrl` with explicit
     constant `ν / (1 + (‖C‖ / α_e)²)`.
   - The constraint form `b_ctrl ((y, u), q) = e y q - C u q` satisfies
     `SatisfiesInfSup b_ctrl.flip α_e`.
   - `elliptic_control_saddle_point_well_posed` applies `brezzi_saddle_point_of_coercive` to
     establish unique existence of `(y, u, p)` solving the full KKT system (state, adjoint, and
     gradient equations) with sharp simultaneous stability bounds.
   - `elliptic_control_is_minimizer` proves `(y, u)` globally minimizes the tracking cost
     `(1 / 2) * ‖D y - y_d‖ ^ 2 + (ν / 2) * ‖u‖ ^ 2` subject to the weak state equation.
   - `elliptic_control_galerkin_error_le` yields discrete mixed Galerkin quasi-optimality via
     `brezzi_galerkin_error_le`.
2. **Dirichlet-boundary Lagrange-multiplier saddle-point formulation** ([babuska1971],
   [brezzi1974]):
   For a bulk form `a_bulk : V →L[ℝ] V →L[ℝ] ℝ` coercive on `ker γ` and a trace operator
   `γ : V →L[ℝ] Q` satisfying the boundary inf-sup condition `β ‖q‖ ≤ ‖γ* q‖`, the multiplier
   enforcement of essential boundary conditions `γ u = g` is well-posed with explicit `(u, λ)`
   stability estimates.
-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

section EllipticControlSaddlePoint

variable {Y U Z : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Hilbert product space `Y × U` carrying the `ℓ²` norm `‖(y, u)‖² = ‖y‖² + ‖u‖²`. -/
abbrev ControlStateSpace (Y U : Type*) := WithLp 2 (Y × U)

omit [InnerProductSpace ℝ Y] [InnerProductSpace ℝ U] [CompleteSpace Y] [CompleteSpace U] in
lemma norm_sq_controlStateSpace (x : ControlStateSpace Y U) :
    ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
  simpa using (WithLp.prod_norm_sq_eq_of_L2 x)

/-- Projection onto the state component `Y` of `ControlStateSpace Y U`. -/
def ctrlStateProj : ControlStateSpace Y U →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      have hsq : ‖x.ofLp.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_controlStateSpace]
        linarith [sq_nonneg ‖x.ofLp.2‖]
      change ‖x.ofLp.1‖ ≤ 1 * ‖x‖
      rw [one_mul]
      nlinarith [norm_nonneg x.ofLp.1, norm_nonneg x])

/-- Projection onto the control component `U` of `ControlStateSpace Y U`. -/
def ctrlInputProj : ControlStateSpace Y U →L[ℝ] U :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      have hsq : ‖x.ofLp.2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_controlStateSpace]
        linarith [sq_nonneg ‖x.ofLp.1‖]
      change ‖x.ofLp.2‖ ≤ 1 * ‖x‖
      rw [one_mul]
      nlinarith [norm_nonneg x.ofLp.2, norm_nonneg x])

omit [CompleteSpace Y] [CompleteSpace U] in
@[simp]
lemma ctrlStateProj_apply (x : ControlStateSpace Y U) : ctrlStateProj x = x.ofLp.1 := rfl

omit [CompleteSpace Y] [CompleteSpace U] in
@[simp]
lemma ctrlInputProj_apply (x : ControlStateSpace Y U) : ctrlInputProj x = x.ofLp.2 := rfl

/-- Quadratic tracking-plus-regularization bilinear form on `Y × U`:
`a_ctrl ((y₁, u₁), (y₂, u₂)) = ⟪D y₁, D y₂⟫_ℝ + ν * ⟪u₁, u₂⟫_ℝ`. -/
def controlTrackingForm (D : Y →L[ℝ] Z) (ν : ℝ) :
    ControlStateSpace Y U →L[ℝ] ControlStateSpace Y U →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ (ControlStateSpace Y U) Z ℝ).flip
      (D.comp ctrlStateProj)).comp (innerSL ℝ)).comp (D.comp ctrlStateProj) +
  ν • ((((ContinuousLinearMap.compL ℝ (ControlStateSpace Y U) U ℝ).flip
      ctrlInputProj).comp (innerSL ℝ)).comp ctrlInputProj)

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
@[simp]
lemma controlTrackingForm_apply (D : Y →L[ℝ] Z) (ν : ℝ)
    (x₁ x₂ : ControlStateSpace Y U) :
    controlTrackingForm D ν x₁ x₂ =
      inner ℝ (D x₁.ofLp.1) (D x₂.ofLp.1) + ν * inner ℝ x₁.ofLp.2 x₂.ofLp.2 := by
  simp [controlTrackingForm]

/-- Weak PDE constraint bilinear form on `(Y × U) × Y`:
`b_ctrl ((y, u), q) = e y q - C u q`. -/
def controlConstraintForm (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) :
    ControlStateSpace Y U →L[ℝ] Y →L[ℝ] ℝ :=
  e.comp ctrlStateProj - C.comp ctrlInputProj

omit [CompleteSpace Y] [CompleteSpace U] in
@[simp]
lemma controlConstraintForm_apply (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y)
    (x : ControlStateSpace Y U) (q : Y) :
    controlConstraintForm e C x q = e x.ofLp.1 q - C x.ofLp.2 q := by
  simp [controlConstraintForm, sub_apply]

/-- Target observation dual functional `(y, u) ↦ ⟪y_d, D y⟫_ℝ`. -/
def controlTargetDual (D : Y →L[ℝ] Z) (yd : Z) :
    StrongDual ℝ (ControlStateSpace Y U) :=
  (innerSL ℝ yd).comp (D.comp ctrlStateProj)

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
@[simp]
lemma controlTargetDual_apply (D : Y →L[ℝ] Z) (yd : Z) (x : ControlStateSpace Y U) :
    controlTargetDual D yd x = inner ℝ yd (D x.ofLp.1) := rfl

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
/-- The PDE constraint form inherits the inf-sup constant of the adjoint state operator `e.flip`:
`SatisfiesInfSup e.flip αe → SatisfiesInfSup (controlConstraintForm e C).flip αe`. -/
theorem controlConstraintForm_infSup
    (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) {αe : ℝ}
    (he : SatisfiesInfSup e.flip αe) :
    SatisfiesInfSup (controlConstraintForm e C).flip αe := by
  refine ⟨he.1, fun q ↦ ?_⟩
  refine (he.2 q).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let x : ControlStateSpace Y U := WithLp.toLp 2 (y, (0 : U))
  have hx_norm : ‖x‖ = ‖y‖ := by
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_controlStateSpace]; simp [x]
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hval : (controlConstraintForm e C).flip q x = e.flip q y := by
    change controlConstraintForm e C x q = e y q
    rw [controlConstraintForm_apply]
    simp [x]
  calc ‖e.flip q y‖ = ‖(controlConstraintForm e C).flip q x‖ := by rw [hval]
    _ ≤ ‖(controlConstraintForm e C).flip q‖ * ‖x‖ :=
        ((controlConstraintForm e C).flip q).le_opNorm x
    _ = ‖(controlConstraintForm e C).flip q‖ * ‖y‖ := by rw [hx_norm]

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
/-- Tikhonov regularization (`ν > 0`) together with state stability (`SatisfiesInfSup e αe`)
renders `controlTrackingForm D ν` coercive on `bilinKer (controlConstraintForm e C)` with
explicit constant `ν / (1 + (‖C‖ / αe) ^ 2)`, even when `D` has no lower bound. -/
theorem controlTrackingForm_coercive_on_ker
    (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) (D : Y →L[ℝ] Z)
    {αe ν : ℝ} (he : SatisfiesInfSup e αe) (hν : 0 < ν) :
    ∀ x : ControlStateSpace Y U, x ∈ bilinKer (controlConstraintForm e C) →
      (ν / (1 + (‖C‖ / αe) ^ 2)) * ‖x‖ * ‖x‖ ≤ controlTrackingForm D ν x x := by
  intro x hx
  have hker : e x.ofLp.1 = C x.ofLp.2 := by
    ext q
    have h := (mem_bilinKer_iff (controlConstraintForm e C) x).mp hx q
    rw [controlConstraintForm_apply] at h
    linarith
  have hy_le : ‖x.ofLp.1‖ ≤ (‖C‖ / αe) * ‖x.ofLp.2‖ := by
    have h1 : αe * ‖x.ofLp.1‖ ≤ ‖e x.ofLp.1‖ := he.2 x.ofLp.1
    rw [hker] at h1
    have h2 : ‖C x.ofLp.2‖ ≤ ‖C‖ * ‖x.ofLp.2‖ := C.le_opNorm x.ofLp.2
    rw [div_mul_eq_mul_div, le_div_iff₀ he.1]
    linarith
  have hnorm_le : ‖x‖ ^ 2 ≤ (1 + (‖C‖ / αe) ^ 2) * ‖x.ofLp.2‖ ^ 2 := by
    rw [norm_sq_controlStateSpace]
    have hsq : ‖x.ofLp.1‖ ^ 2 ≤ ((‖C‖ / αe) * ‖x.ofLp.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy_le 2
    nlinarith
  have hden_pos : 0 < 1 + (‖C‖ / αe) ^ 2 := by positivity
  rw [controlTrackingForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcore : (ν / (1 + (‖C‖ / αe) ^ 2)) * ‖x‖ ^ 2 ≤ ν * ‖x.ofLp.2‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith
  linarith [mul_assoc (ν / (1 + (‖C‖ / αe) ^ 2)) ‖x‖ ‖x‖, sq ‖x‖, sq_nonneg ‖D x.ofLp.1‖]

omit [CompleteSpace Z] in
/-- **Well-posedness of the saddle-point KKT system for linear-quadratic elliptic optimal
control** ([brezzi1974], [boffi2013], [ern2004]).
Applies `brezzi_saddle_point_of_coercive` directly to establish unique existence of `(y, u, p)`
satisfying the state equation, adjoint equation, and optimality condition with explicit Brezzi
stability bounds. -/
@[main_result, cite brezzi1974
  "Theorem 1.1 (application to saddle-point elliptic optimal control)"]
theorem elliptic_control_saddle_point_well_posed
    (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) (D : Y →L[ℝ] Z)
    {αe ν : ℝ} (he : SatisfiesInfSup e αe) (he_flip : SatisfiesInfSup e.flip αe) (hν : 0 < ν)
    (yd : Z) (g : StrongDual ℝ Y) :
    let aCtrl := controlTrackingForm (U := U) D ν
    let bCtrl := controlConstraintForm e C
    let fCtrl := controlTargetDual (U := U) D yd
    let αK := ν / (1 + (‖C‖ / αe) ^ 2)
    ∃! xp : ControlStateSpace Y U × Y,
      (∀ v : ControlStateSpace Y U, aCtrl xp.1 v + bCtrl v xp.2 = fCtrl v) ∧
      (∀ q : Y, bCtrl xp.1 q = g q) ∧
      ‖xp.1‖ ≤ (1 / αK) * ‖fCtrl‖ + (1 / αe) * (1 + ‖aCtrl‖ / αK) * ‖g‖ ∧
      ‖xp.2‖ ≤ (1 / αe) * (1 + ‖aCtrl‖ / αK) * ‖fCtrl‖ +
        (‖aCtrl‖ / αe ^ 2) * (1 + ‖aCtrl‖ / αK) * ‖g‖ := by
  have hαK_pos : 0 < ν / (1 + (‖C‖ / αe) ^ 2) := by positivity [he.1]
  exact brezzi_saddle_point_of_coercive
    (controlTrackingForm (U := U) D ν)
    (controlConstraintForm e C)
    hαK_pos
    (controlTrackingForm_coercive_on_ker e C D he hν)
    (controlConstraintForm_infSup e C he_flip)
    (controlTargetDual (U := U) D yd) g

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
/-- Every Brezzi saddle-point `(y*, u*, p*)` solves the decoupled state, adjoint, and control
gradient equations and globally minimizes the tracking cost `(1/2)‖D y - y_d‖² + (ν/2)‖u‖²`
subject to the weak PDE constraint `∀ q, e y q = C u q + g q`. -/
theorem elliptic_control_is_minimizer
    (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) (D : Y →L[ℝ] Z)
    {ν : ℝ} (hν : 0 ≤ ν) (yd : Z) (g : StrongDual ℝ Y)
    {x : ControlStateSpace Y U} {p : Y}
    (h1 : ∀ v : ControlStateSpace Y U,
      controlTrackingForm D ν x v + controlConstraintForm e C v p = controlTargetDual D yd v)
    (h2 : ∀ q : Y, controlConstraintForm e C x q = g q) :
    (∀ q : Y, e x.ofLp.1 q = C x.ofLp.2 q + g q) ∧
    (∀ w : Y, e w p = -(inner ℝ (D x.ofLp.1 - yd) (D w))) ∧
    (∀ u : U, ν * inner ℝ x.ofLp.2 u = C u p) ∧
    (∀ y : ControlStateSpace Y U, (∀ q : Y, e y.ofLp.1 q = C y.ofLp.2 q + g q) →
      (1 / 2 : ℝ) * ‖D x.ofLp.1 - yd‖ ^ 2 + (ν / 2) * ‖x.ofLp.2‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖D y.ofLp.1 - yd‖ ^ 2 + (ν / 2) * ‖y.ofLp.2‖ ^ 2) := by
  have hstate : ∀ q : Y, e x.ofLp.1 q = C x.ofLp.2 q + g q := fun q ↦ by
    have h := h2 q; rw [controlConstraintForm_apply] at h; linarith
  have hadj : ∀ w : Y, e w p = -(inner ℝ (D x.ofLp.1 - yd) (D w)) := fun w ↦ by
    have h := h1 (WithLp.toLp 2 (w, (0 : U)))
    simp only [controlTrackingForm_apply, controlConstraintForm_apply, controlTargetDual_apply,
      map_zero, zero_apply, inner_zero_right, mul_zero, add_zero, sub_zero] at h
    rw [inner_sub_left]
    linarith
  have hgrad : ∀ u : U, ν * inner ℝ x.ofLp.2 u = C u p := fun u ↦ by
    have h := h1 (WithLp.toLp 2 ((0 : Y), u))
    simp only [controlTrackingForm_apply, controlConstraintForm_apply, controlTargetDual_apply,
      map_zero, zero_apply, inner_zero_right, zero_add, zero_sub] at h
    linarith
  have hmin : ∀ y : ControlStateSpace Y U, (∀ q : Y, e y.ofLp.1 q = C y.ofLp.2 q + g q) →
      (1 / 2 : ℝ) * ‖D x.ofLp.1 - yd‖ ^ 2 + (ν / 2) * ‖x.ofLp.2‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖D y.ofLp.1 - yd‖ ^ 2 + (ν / 2) * ‖y.ofLp.2‖ ^ 2 := by
    intro y hy
    have hb_zero : controlConstraintForm e C (y - x) p = 0 := by
      rw [controlConstraintForm_apply]
      have hsub_y := hy p
      have hsub_x := hstate p
      change e (y.ofLp.1 - x.ofLp.1) p - C (y.ofLp.2 - x.ofLp.2) p = 0
      simp only [map_sub, sub_apply]
      linarith
    have hopt : inner ℝ (D x.ofLp.1 - yd) (D (y.ofLp.1 - x.ofLp.1)) +
        ν * inner ℝ x.ofLp.2 (y.ofLp.2 - x.ofLp.2) = 0 := by
      have h := h1 (y - x)
      rw [hb_zero, add_zero, controlTrackingForm_apply, controlTargetDual_apply] at h
      have h1' : (y - x).ofLp.1 = y.ofLp.1 - x.ofLp.1 := rfl
      have h2' : (y - x).ofLp.2 = y.ofLp.2 - x.ofLp.2 := rfl
      rw [h1', h2'] at h
      rw [inner_sub_left]
      linarith
    have hD_exp : ‖D y.ofLp.1 - yd‖ ^ 2 =
        ‖D x.ofLp.1 - yd‖ ^ 2 + 2 * inner ℝ (D x.ofLp.1 - yd) (D (y.ofLp.1 - x.ofLp.1)) +
          ‖D (y.ofLp.1 - x.ofLp.1)‖ ^ 2 := by
      have hsplit : D y.ofLp.1 - yd = (D x.ofLp.1 - yd) + D (y.ofLp.1 - x.ofLp.1) := by
        rw [map_sub]; abel
      rw [hsplit, norm_add_sq_real]
    have hU_exp : ‖y.ofLp.2‖ ^ 2 =
        ‖x.ofLp.2‖ ^ 2 + 2 * inner ℝ x.ofLp.2 (y.ofLp.2 - x.ofLp.2) +
          ‖y.ofLp.2 - x.ofLp.2‖ ^ 2 := by
      have hsplit : y.ofLp.2 = x.ofLp.2 + (y.ofLp.2 - x.ofLp.2) := by abel
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real]
    have hnn1 : 0 ≤ ‖D (y.ofLp.1 - x.ofLp.1)‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ν * ‖y.ofLp.2 - x.ofLp.2‖ ^ 2 := mul_nonneg hν (sq_nonneg _)
    nlinarith [hopt, hD_exp, hU_exp, hnn1, hnn2]
  exact ⟨hstate, hadj, hgrad, hmin⟩

omit [CompleteSpace Y] [CompleteSpace U] [CompleteSpace Z] in
/-- **Discrete mixed Galerkin error estimate for elliptic optimal control** ([boffi2013]).
Direct specialization of `brezzi_galerkin_error_le`. -/
@[main_result, cite boffi2013 "Theorem 5.2.1 (mixed Galerkin optimal control error)"]
theorem elliptic_control_galerkin_error_le
    (e : Y →L[ℝ] Y →L[ℝ] ℝ) (C : U →L[ℝ] StrongDual ℝ Y) (D : Y →L[ℝ] Z)
    {ν αh βh : ℝ} {yd : Z} {g : StrongDual ℝ Y}
    {Vh : Submodule ℝ (ControlStateSpace Y U)} {Qh : Submodule ℝ Y}
    [CompleteSpace Vh] [CompleteSpace Qh]
    (hah : SatisfiesInfSup (restrictedForm (restrictedBilin (controlTrackingForm D ν) Vh Vh)
      (bilinKer (restrictedBilin (controlConstraintForm e C) Vh Qh))) αh)
    (hbh : SatisfiesInfSup (restrictedBilin (controlConstraintForm e C) Vh Qh).flip βh)
    {x : ControlStateSpace Y U} {p : Y} {xh : Vh} {ph : Qh}
    (hx1 : ∀ v : ControlStateSpace Y U,
      controlTrackingForm D ν x v + controlConstraintForm e C v p = controlTargetDual D yd v)
    (hx2 : ∀ q : Y, controlConstraintForm e C x q = g q)
    (hxh1 : ∀ vh : Vh,
      controlTrackingForm D ν (xh : ControlStateSpace Y U) (vh : ControlStateSpace Y U) +
        controlConstraintForm e C (vh : ControlStateSpace Y U) (ph : Y) =
        controlTargetDual D yd (vh : ControlStateSpace Y U))
    (hxh2 : ∀ qh : Qh, controlConstraintForm e C (xh : ControlStateSpace Y U) (qh : Y) = g qh)
    (vh : Vh) (qh : Qh) :
    ‖x - (xh : ControlStateSpace Y U)‖ ≤
      (1 + ‖controlTrackingForm (U := U) D ν‖ / αh) *
        (1 + ‖controlConstraintForm e C‖ / βh) * ‖x - (vh : ControlStateSpace Y U)‖ +
        (‖controlConstraintForm e C‖ / αh) * ‖p - (qh : Y)‖ ∧
    ‖p - (ph : Y)‖ ≤
      (1 + ‖controlConstraintForm e C‖ / βh) * ‖p - (qh : Y)‖ +
        (‖controlTrackingForm (U := U) D ν‖ / βh) * ‖x - (xh : ControlStateSpace Y U)‖ :=
  brezzi_galerkin_error_le (V := ControlStateSpace Y U) (Q := Y)
    (controlTrackingForm (U := U) D ν) (controlConstraintForm e C)
    hah hbh hx1 hx2 hxh1 hxh2 vh qh

end EllipticControlSaddlePoint

section BoundaryMultiplier

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Boundary trace bilinear form `b_γ (v, q) = ⟪γ v, q⟫_ℝ` enforcing essential boundary
conditions `γ u = g` via a Lagrange multiplier `λ ∈ Q`. -/
def traceBilin (γ : V →L[ℝ] Q) : V →L[ℝ] Q →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ Q Q ℝ).flip (ContinuousLinearMap.id ℝ Q)).comp
    (innerSL ℝ)).comp γ

omit [CompleteSpace V] [CompleteSpace Q] in
@[simp]
lemma traceBilin_apply (γ : V →L[ℝ] Q) (v : V) (q : Q) :
    traceBilin γ v q = inner ℝ (γ v) q := rfl

/-- **Babuška–Brezzi Dirichlet boundary multiplier theorem** ([babuska1971], [brezzi1974]).
Given a bounded bilinear form `aBulk : V →L[ℝ] V →L[ℝ] ℝ` coercive on `ker γ` with constant
`α > 0`, and a bounded linear trace operator `γ : V →L[ℝ] Q` satisfying the boundary inf-sup
condition `β ‖q‖ ≤ ‖γ* q‖` (`β > 0`), the saddle-point system enforcing `γ u = g` via a
boundary Lagrange multiplier `λ ∈ Q` has a unique solution `(u, λ)` with sharp Brezzi bounds. -/
@[main_result, cite brezzi1974
  "Theorem 1.1 (Dirichlet boundary enforcement by Lagrange multipliers)"]
theorem dirichlet_boundary_multiplier_well_posed
    (aBulk : V →L[ℝ] V →L[ℝ] ℝ) (γ : V →L[ℝ] Q) {α β : ℝ}
    (hα : 0 < α) (hco : ∀ v : V, γ v = 0 → α * ‖v‖ * ‖v‖ ≤ aBulk v v)
    (hβ : 0 < β) (hγ : ∀ q : Q, β * ‖q‖ ≤ ‖γ.adjoint q‖)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! ul : V × Q,
      (∀ v : V, aBulk ul.1 v + inner ℝ (γ v) ul.2 = f v) ∧
      (∀ q : Q, inner ℝ (γ ul.1) q = g q) ∧
      ‖ul.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖aBulk‖ / α) * ‖g‖ ∧
      ‖ul.2‖ ≤ (1 / β) * (1 + ‖aBulk‖ / α) * ‖f‖ +
        (‖aBulk‖ / β ^ 2) * (1 + ‖aBulk‖ / α) * ‖g‖ := by
  have hcoK : ∀ v : V, v ∈ bilinKer (traceBilin γ) → α * ‖v‖ * ‖v‖ ≤ aBulk v v := by
    intro v hv
    have h0 : γ v = 0 := by
      have h := (mem_bilinKer_iff (traceBilin γ) v).mp hv (γ v)
      rw [traceBilin_apply, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (γ v)])
    exact hco v h0
  have hb : SatisfiesInfSup (traceBilin γ).flip β := by
    refine ⟨hβ, fun q ↦ ?_⟩
    have heq : (traceBilin γ).flip q = toDual ℝ V (γ.adjoint q) := by
      ext v
      change inner ℝ (γ v) q = inner ℝ (γ.adjoint q) v
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact hγ q
  exact brezzi_saddle_point_of_coercive aBulk (traceBilin γ) hα hcoK hb f g

end BoundaryMultiplier

end OptimizationDynamics.PDE.Elliptic
