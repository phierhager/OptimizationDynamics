/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.P1FEM
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.OptimalControl.Galerkin

/-!
# Optimal `O(h²)` P1 FEM Control Error and Uniform Dyadic Projected-Gradient Convergence

On a 1D bounded interval `(α₀, β₀)`, we couple the coercive Dirichlet elliptic PDE
`-κ_c y'' + c₀ y = f + B u` with `H¹₀(α₀, β₀)` weak states and P1 nodal finite element
subspaces `p1Space α₀ β₀ hαβ N` (`OptimizationDynamics.PDE.Elliptic.P1FEM`).

Main contributions:
- Continuous and P1-discrete reduced quadratic tracking objectives, explicit PDE adjoint
  characterizations of their Riesz gradients, and well-posedness on closed convex sets.
- `p1_optimal_control_l2_error_le`: optimal `O(h²)` optimal-control error bound
  `‖u* - u_N*‖ ≤ C_ctrl h_N²` via `tracking_minimizer_perturbation` and the
  Aubin–Nitsche `L²` Galerkin error estimate `p1_galerkin_l2_error_le`.
- `p1_dyadic_projected_gradient_uniform_convergence`: mesh-independent geometric
  contraction factor `ρ < 1` and combined iteration-plus-discretization error bound
  `‖x_k n - u*‖ ≤ ρ^n E₀ + C_ctrl h_k²` on the nested dyadic P1 hierarchy.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamics.OptimalControl.Elliptic

section OperatorAndTargetMaps

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Canonical 1D `H¹₀` coercivity constant `κ_c / (1 + (β₀ - α₀)²)` for
`p1DirichletForm`. -/
def p1CoercivityConst (α₀ β₀ κ_c : ℝ) : ℝ :=
  κ_c / (1 + (β₀ - α₀) ^ 2)

lemma p1CoercivityConst_pos {α₀ β₀ κ_c : ℝ} (hκ : 0 < κ_c) :
    0 < p1CoercivityConst α₀ β₀ κ_c := by
  unfold p1CoercivityConst; positivity

/-- Dual embedding of a 1D `L²` source into `StrongDual ℝ (BoxH1Zero1D α₀ β₀)`. -/
def p1DualForcing (α₀ β₀ : ℝ)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
  h1ZeroL2Dual (const1 α₀) (const1 β₀) f

/-- Dual control-to-forcing operator `B* : U → StrongDual ℝ (BoxH1Zero1D α₀ β₀)`. -/
def p1ControlDualMap (α₀ β₀ : ℝ)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    U →L[ℝ] StrongDual ℝ (BoxH1Zero1D α₀ β₀) :=
  (h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B

lemma h1ZeroVal1D_norm_le (α₀ β₀ : ℝ) (v : BoxH1Zero1D α₀ β₀) :
    ‖h1ZeroVal1D α₀ β₀ v‖ ≤ ‖v‖ := by
  have hb := boxH1Zero_norm_sq (a := const1 α₀) (b := const1 β₀) v
  rw [Fin.sum_univ_one, ← h1ZeroVal1D_norm, ← h1ZeroDeriv1D_norm] at hb
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [sq_nonneg ‖h1ZeroDeriv1D α₀ β₀ v‖])

lemma h1ZeroVal1D_opNorm_le_one (α₀ β₀ : ℝ) :
    ‖(h1ZeroVal1D α₀ β₀ :
      BoxH1Zero1D α₀ β₀ →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using h1ZeroVal1D_norm_le α₀ β₀ v

lemma h1ZeroL2Dual_norm_le (α₀ β₀ : ℝ)
    (g : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    ‖h1ZeroL2Dual (const1 α₀) (const1 β₀) g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
  intro v
  rw [h1ZeroL2Dual_apply]
  have hcs : |⟪g, h1ZeroVal (const1 α₀) (const1 β₀) v⟫_ℝ| ≤
      ‖g‖ * ‖h1ZeroVal (const1 α₀) (const1 β₀) v‖ :=
    abs_real_inner_le_norm _ _
  have hv : ‖h1ZeroVal (const1 α₀) (const1 β₀) v‖ ≤ ‖v‖ := by
    rw [← h1ZeroVal1D_norm]; exact h1ZeroVal1D_norm_le α₀ β₀ v
  exact hcs.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg g))

lemma p1ControlDualMap_norm_le (α₀ β₀ : ℝ)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    ‖p1ControlDualMap α₀ β₀ B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro u
  exact (h1ZeroL2Dual_norm_le α₀ β₀ (B u)).trans (B.le_opNorm u)

/-- Continuous weak state `y(u) ∈ H¹₀(α₀, β₀)` solving `-κ_c y'' + c₀ y = f + B u`. -/
def p1ContinuousState (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (u : U) :
    BoxH1Zero1D α₀ β₀ :=
  solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1ControlDualMap α₀ β₀ B u + p1DualForcing α₀ β₀ f)

/-- Continuous linear control-to-`L²`-observation map `u ↦ y_0(u)`. -/
def p1ContinuousObs (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀) :=
  (h1ZeroVal1D α₀ β₀).comp
    ((solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)).comp
      (p1ControlDualMap α₀ β₀ B))

/-- Shifted continuous tracking target `y_d - S(f)`. -/
def p1ContinuousTarget (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    Lp ℝ 2 (intervalMeasure α₀ β₀) :=
  yd - h1ZeroVal1D α₀ β₀
    (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1DualForcing α₀ β₀ f))

/-- Continuous reduced quadratic tracking objective
`J(u) = ½ ‖y(u) - y_d‖² + α/2 ‖u‖²`. -/
def p1ContinuousObjective (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) : U → ℝ :=
  trackingObjective (p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
    (p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd) α

lemma p1ContinuousObjective_eq (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (u : U) :
    p1ContinuousObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α u =
      (1 / 2 : ℝ) *
        ‖h1ZeroVal1D α₀ β₀ (p1ContinuousState α₀ β₀ κ_c c₀
            hαβ hκ hc₀ B f u) - yd‖ ^ 2 +
        α / 2 * ‖u‖ ^ 2 := by
  have hres : p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u -
      p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd =
      h1ZeroVal1D α₀ β₀ (p1ContinuousState α₀ β₀ κ_c c₀
        hαβ hκ hc₀ B f u) - yd := by
    simp only [p1ContinuousState, p1ContinuousObs, p1ContinuousTarget, map_add,
      ContinuousLinearMap.comp_apply]
    abel
  simp only [p1ContinuousObjective, trackingObjective, hres]

/-- P1 discrete Galerkin weak state `y_N(u) ∈ V_h`. -/
def p1DiscreteState (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (N : ℕ) (u : U) :
    p1Space α₀ β₀ hαβ N :=
  galerkinState (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (p1DualForcing α₀ β₀ f) u

/-- P1 discrete linear control-to-`L²`-observation map `T_N : U →L[ℝ] L²(α₀, β₀)`. -/
def p1DiscreteObs (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (N : ℕ) :
    U →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀) :=
  galerkinObservationMap (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)

/-- P1 discrete shifted tracking target `y_d - S_N(f)`. -/
def p1DiscreteTarget (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (N : ℕ) :
    Lp ℝ 2 (intervalMeasure α₀ β₀) :=
  galerkinTarget (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (h1ZeroVal1D α₀ β₀) (p1DualForcing α₀ β₀ f) yd

/-- P1 discrete reduced quadratic tracking objective `J_N(u)`. -/
def p1DiscreteObjective (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (N : ℕ) : U → ℝ :=
  galerkinReducedObjective (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)
    (p1DualForcing α₀ β₀ f) yd α

lemma p1ContinuousObs_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) :
    ‖p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B‖ ≤
      ‖B‖ / p1CoercivityConst α₀ β₀ κ_c := by
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg B) hcmin.le)
  intro u
  have hsol : ‖solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1ControlDualMap α₀ β₀ B u)‖ ≤
      ‖p1ControlDualMap α₀ β₀ B u‖ / cmin :=
    solutionOperator_norm_le _ _ hcmin
      (p1DirichletForm_coercive_explicit hαβ hκ hc₀) _
  have hval := h1ZeroVal1D_norm_le α₀ β₀
    (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1ControlDualMap α₀ β₀ B u))
  have hb : ‖p1ControlDualMap α₀ β₀ B u‖ ≤ ‖B‖ * ‖u‖ :=
    (h1ZeroL2Dual_norm_le α₀ β₀ (B u)).trans (B.le_opNorm u)
  calc ‖p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u‖
      ≤ ‖solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
          (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
          (p1ControlDualMap α₀ β₀ B u)‖ := hval
    _ ≤ ‖p1ControlDualMap α₀ β₀ B u‖ / cmin := hsol
    _ ≤ (‖B‖ * ‖u‖) / cmin := div_le_div_of_nonneg_right hb hcmin.le
    _ = (‖B‖ / cmin) * ‖u‖ := by ring

lemma p1ContinuousTarget_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    ‖p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd‖ ≤
      ‖yd‖ + ‖f‖ / p1CoercivityConst α₀ β₀ κ_c := by
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  have hval := h1ZeroVal1D_norm_le α₀ β₀
    (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1DualForcing α₀ β₀ f))
  have hsol : ‖solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1DualForcing α₀ β₀ f)‖ ≤
      ‖p1DualForcing α₀ β₀ f‖ / cmin :=
    solutionOperator_norm_le _ _ hcmin
      (p1DirichletForm_coercive_explicit hαβ hκ hc₀) _
  exact hval.trans (hsol.trans
    (div_le_div_of_nonneg_right (h1ZeroL2Dual_norm_le α₀ β₀ f) hcmin.le))

lemma p1DiscreteObs_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (N : ℕ) :
    ‖p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N‖ ≤
      ‖B‖ / p1CoercivityConst α₀ β₀ κ_c := by
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
  have hobs := galerkinObservationMap_norm_le
    (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)
    hcmin (p1DirichletForm_coercive_explicit hαβ hκ hc₀)
  refine hobs.trans ?_
  have h1 : ‖(h1ZeroVal1D α₀ β₀ :
      BoxH1Zero1D α₀ β₀ →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))‖ *
      ‖p1ControlDualMap α₀ β₀ B‖ ≤ 1 * ‖B‖ :=
    mul_le_mul (h1ZeroVal1D_opNorm_le_one α₀ β₀) (p1ControlDualMap_norm_le α₀ β₀ B)
      (norm_nonneg _) zero_le_one
  rw [one_mul] at h1
  exact div_le_div_of_nonneg_right h1 hcmin.le

lemma p1DiscreteTarget_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (N : ℕ) :
    ‖p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N‖ ≤
      ‖yd‖ + ‖f‖ / p1CoercivityConst α₀ β₀ κ_c := by
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
  have htgt := galerkinTarget_norm_le
    (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (h1ZeroVal1D α₀ β₀) hcmin
    (p1DirichletForm_coercive_explicit hαβ hκ hc₀) (p1DualForcing α₀ β₀ f) yd
  refine htgt.trans (add_le_add le_rfl ?_)
  have h1 : ‖(h1ZeroVal1D α₀ β₀ :
      BoxH1Zero1D α₀ β₀ →L[ℝ] Lp ℝ 2 (intervalMeasure α₀ β₀))‖ *
      ‖p1DualForcing α₀ β₀ f‖ ≤ 1 * ‖f‖ :=
    mul_le_mul (h1ZeroVal1D_opNorm_le_one α₀ β₀) (h1ZeroL2Dual_norm_le α₀ β₀ f)
      (norm_nonneg _) zero_le_one
  rw [one_mul] at h1
  exact div_le_div_of_nonneg_right h1 hcmin.le

end OperatorAndTargetMaps

section AdjointPDE

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Continuous adjoint state `p(u) ∈ H¹₀(α₀, β₀)` solving
`-κ_c p'' + c₀ p = y(u) - y_d`. -/
def p1ContinuousAdjointState (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (u : U) :
    BoxH1Zero1D α₀ β₀ :=
  solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm
        (h1ZeroVal1D α₀ β₀ (p1ContinuousState α₀ β₀ κ_c c₀
          hαβ hκ hc₀ B f u) - yd)))

/-- P1 discrete adjoint state `p_N(u) ∈ V_h` solving
`a(p_N(u), w) = ⟪y_N(u) - y_d, w⟫_{L²}` for all `w ∈ V_h`. -/
def p1DiscreteAdjointState (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (N : ℕ) (u : U) :
    p1Space α₀ β₀ hαβ N :=
  galerkinSolutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀)
      ((boxToIntervalL2 α₀ β₀).symm
        (h1ZeroVal1D α₀ β₀ (p1DiscreteState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f N u :
          BoxH1Zero1D α₀ β₀) - yd)))

/-- The adjoint of `p1ContinuousObs` applies `B*` to the continuous weak adjoint state. -/
theorem p1ContinuousObs_adjoint_apply {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (q : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    (p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).adjoint q =
      B.adjoint (h1ZeroVal (const1 α₀) (const1 β₀)
        (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
          (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀)
            ((boxToIntervalL2 α₀ β₀).symm q)))) := by
  apply ext_inner_right ℝ
  intro w
  let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
  let hco := p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀
  let yw := solutionOperator a hco (p1ControlDualMap α₀ β₀ B w)
  let pq := solutionOperator a hco
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm q))
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  change ⟪q, h1ZeroVal1D α₀ β₀ yw⟫_ℝ =
    ⟪h1ZeroVal (const1 α₀) (const1 β₀) pq, B w⟫_ℝ
  have h1 : ⟪q, h1ZeroVal1D α₀ β₀ yw⟫_ℝ =
      ⟪(boxToIntervalL2 α₀ β₀).symm q,
        h1ZeroVal (const1 α₀) (const1 β₀) yw⟫_ℝ := by
    simpa [h1ZeroVal1D] using
      ((boxToIntervalL2 α₀ β₀).symm.inner_map_map q
        (boxToIntervalL2 α₀ β₀ (h1ZeroVal (const1 α₀) (const1 β₀) yw))).symm
  rw [h1, ← h1ZeroL2Dual_apply, ← solutionOperator_spec a hco _ yw,
    p1DirichletForm_symm hκ hc₀ pq yw, solutionOperator_spec a hco _ pq,
    p1ControlDualMap, ContinuousLinearMap.comp_apply, h1ZeroL2Dual_apply, real_inner_comm]

/-- **Continuous PDE Adjoint Gradient**: `∇J(u) = B* p(u) + α u`. -/
@[main_result, folklore]
theorem p1ContinuousGradient_eq_adjoint {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (u : U) :
    trackingGradient (p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B)
        (p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd) α u =
      B.adjoint (h1ZeroVal (const1 α₀) (const1 β₀)
        (p1ContinuousAdjointState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd u)) + α • u := by
  have hres : p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u -
      p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd =
      h1ZeroVal1D α₀ β₀ (p1ContinuousState α₀ β₀ κ_c c₀
        hαβ hκ hc₀ B f u) - yd := by
    simp only [p1ContinuousState, p1ContinuousObs, p1ContinuousTarget, map_add,
      ContinuousLinearMap.comp_apply]
    abel
  unfold trackingGradient
  rw [hres, p1ContinuousObs_adjoint_apply]
  rfl

/-- **Discrete P1 FEM Adjoint Gradient**: `∇J_N(u) = B* p_N(u) + α u`. -/
@[main_result, folklore]
theorem p1DiscreteGradient_eq_adjoint {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (N : ℕ) (u : U) :
    trackingGradient (p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N)
        (p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N) α u =
      B.adjoint (h1ZeroVal (const1 α₀) (const1 β₀)
        (p1DiscreteAdjointState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd N u :
          BoxH1Zero1D α₀ β₀)) + α • u := by
  unfold trackingGradient
  have hres : p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N u -
      p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N =
      h1ZeroVal1D α₀ β₀
        (p1DiscreteState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f N u :
          BoxH1Zero1D α₀ β₀) - yd :=
    (galerkinResidual_eq (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
      (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
      (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)
      (p1DualForcing α₀ β₀ f) yd u).symm
  rw [hres]
  congr 1
  apply ext_inner_right ℝ
  intro w
  let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
  let hco := p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀
  let W := p1Space α₀ β₀ hαβ N
  let yw := galerkinSolutionOperator a hco W (p1ControlDualMap α₀ β₀ B w)
  let pu := p1DiscreteAdjointState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd N u
  let q := h1ZeroVal1D α₀ β₀
    (p1DiscreteState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f N u : BoxH1Zero1D α₀ β₀) - yd
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  change ⟪q, h1ZeroVal1D α₀ β₀ (yw : BoxH1Zero1D α₀ β₀)⟫_ℝ =
    ⟪h1ZeroVal (const1 α₀) (const1 β₀) (pu : BoxH1Zero1D α₀ β₀), B w⟫_ℝ
  have h1 : ⟪q, h1ZeroVal1D α₀ β₀ (yw : BoxH1Zero1D α₀ β₀)⟫_ℝ =
      ⟪(boxToIntervalL2 α₀ β₀).symm q,
        h1ZeroVal (const1 α₀) (const1 β₀) (yw : BoxH1Zero1D α₀ β₀)⟫_ℝ := by
    have h2 := ((boxToIntervalL2 α₀ β₀).symm.inner_map_map q
      (boxToIntervalL2 α₀ β₀
        (h1ZeroVal (const1 α₀) (const1 β₀) (yw : BoxH1Zero1D α₀ β₀)))).symm
    rw [LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2
  rw [h1, ← h1ZeroL2Dual_apply, ← galerkinSolutionOperator_spec a hco W _ yw]
  have hsym : a (pu : BoxH1Zero1D α₀ β₀) (yw : BoxH1Zero1D α₀ β₀) =
      a (yw : BoxH1Zero1D α₀ β₀) (pu : BoxH1Zero1D α₀ β₀) :=
    p1DirichletForm_symm hκ hc₀ (pu : BoxH1Zero1D α₀ β₀) (yw : BoxH1Zero1D α₀ β₀)
  change a (pu : BoxH1Zero1D α₀ β₀) (yw : BoxH1Zero1D α₀ β₀) = _
  rw [hsym, galerkinSolutionOperator_spec a hco W _ pu,
    p1ControlDualMap, ContinuousLinearMap.comp_apply, h1ZeroL2Dual_apply, real_inner_comm]

end AdjointPDE

section OptimalControlErrorRates

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
lemma p1DiscreteObs_sub_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (N : ℕ) (u : U) :
    ‖p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u -
        p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N u‖ ≤
      p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ * p1MeshSize α₀ β₀ N ^ 2 * ‖u‖ := by
  have hl2 := p1_galerkin_l2_error_le hαβ hκ hc₀ N (B u)
  dsimp only at hl2
  have heq : p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B u -
      p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N u =
      h1ZeroVal1D α₀ β₀
        (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
            (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
            (h1ZeroL2Dual (const1 α₀) (const1 β₀) (B u)) -
          (galerkinSolutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
            (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
            (p1Space α₀ β₀ hαβ N)
            (h1ZeroL2Dual (const1 α₀) (const1 β₀) (B u)) : BoxH1Zero1D α₀ β₀)) := by
    simp only [p1ContinuousObs, p1DiscreteObs, galerkinObservationMap, galerkinControlToState,
      p1ControlDualMap, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sub]
  rw [heq]
  have hC : 0 ≤ p1L2ErrorConst α₀ β₀ κ_c c₀ := p1L2ErrorConst_nonneg hκ hc₀
  calc ‖h1ZeroVal1D α₀ β₀ _‖
      ≤ p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 * ‖B u‖ := hl2
    _ ≤ p1L2ErrorConst α₀ β₀ κ_c c₀ *
          p1MeshSize α₀ β₀ N ^ 2 * (‖B‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm u) (mul_nonneg hC (sq_nonneg _))
    _ = p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ *
          p1MeshSize α₀ β₀ N ^ 2 * ‖u‖ := by ring

lemma p1DiscreteTarget_sub_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (N : ℕ) :
    ‖p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd -
        p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N‖ ≤
      p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖f‖ * p1MeshSize α₀ β₀ N ^ 2 := by
  have hl2 := p1_galerkin_l2_error_le hαβ hκ hc₀ N f
  dsimp only at hl2
  have heq : p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd -
      p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N =
      -(h1ZeroVal1D α₀ β₀
        (solutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
            (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
            (h1ZeroL2Dual (const1 α₀) (const1 β₀) f) -
          (galerkinSolutionOperator (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
            (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
            (p1Space α₀ β₀ hαβ N)
            (h1ZeroL2Dual (const1 α₀) (const1 β₀) f) : BoxH1Zero1D α₀ β₀))) := by
    simp only [p1ContinuousTarget, p1DiscreteTarget, galerkinTarget, p1DualForcing, map_sub]
    abel
  rw [heq, norm_neg]
  exact hl2.trans_eq (by ring)

lemma p1DiscreteObs_adjoint_sub_norm_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀))) (N : ℕ)
    (q : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    ‖(p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).adjoint q -
        (p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N).adjoint q‖ ≤
      p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ * p1MeshSize α₀ β₀ N ^ 2 * ‖q‖ := by
  let x := (p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).adjoint q -
    (p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N).adjoint q
  have hsq : ‖x‖ ^ 2 ≤
      (p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ *
        p1MeshSize α₀ β₀ N ^ 2 * ‖q‖) * ‖x‖ := by
    have hin : ‖x‖ ^ 2 =
        ⟪q, p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B x -
          p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪x, x⟫_ℝ
          = ⟪(p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).adjoint q -
              (p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N).adjoint q, x⟫_ℝ := rfl
        _ = ⟪(p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B).adjoint q, x⟫_ℝ -
              ⟪(p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N).adjoint q, x⟫_ℝ :=
            inner_sub_left _ _ _
        _ = ⟪q, p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B x⟫_ℝ -
              ⟪q, p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N x⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪q, p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B x -
              p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N x⟫_ℝ :=
            (inner_sub_right _ _ _).symm
    calc ‖x‖ ^ 2
        ≤ |⟪q, p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B x -
              p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N x⟫_ℝ| :=
            hin ▸ le_abs_self _
      _ ≤ ‖q‖ * ‖p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B x -
            p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖q‖ * (p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ *
            p1MeshSize α₀ β₀ N ^ 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (p1DiscreteObs_sub_norm_le hαβ hκ hc₀ B N x)
            (norm_nonneg q)
      _ = (p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ *
            p1MeshSize α₀ β₀ N ^ 2 * ‖q‖) * ‖x‖ := by ring
  by_cases hx : ‖x‖ = 0
  · change ‖x‖ ≤ _
    rw [hx]
    have hC := p1L2ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
    positivity
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [pow_two] at hsq
    exact le_of_mul_le_mul_right hsq hx_pos

/-- Mesh-independent uniform bound on discrete optimal controls `‖u_N*‖` relative to
anchor `v₀ ∈ K`. -/
def p1ControlAnchorRadius (α₀ β₀ κ_c : ℝ)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (v₀ : U) : ℝ :=
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  ‖v₀‖ + α⁻¹ * ((‖B‖ / cmin) *
    ((‖B‖ / cmin) * ‖v₀‖ + (‖yd‖ + ‖f‖ / cmin)) + α * ‖v₀‖)

/-- Explicit mesh-independent `O(h²)` optimal-control error constant `C_ctrl`. -/
def p1ControlErrorConst (α₀ β₀ κ_c c₀ : ℝ)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (v₀ : U) : ℝ :=
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  let M_u := p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀
  let M_res := (‖B‖ / cmin) * M_u + (‖yd‖ + ‖f‖ / cmin)
  α⁻¹ * p1L2ErrorConst α₀ β₀ κ_c c₀ *
    ((‖B‖ / cmin) * (‖B‖ * M_u + ‖f‖) + ‖B‖ * M_res)

omit [CompleteSpace U] in
lemma p1ControlAnchorRadius_nonneg {α₀ β₀ κ_c : ℝ} (hκ : 0 < κ_c)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) {α : ℝ} (hα : 0 < α) (v₀ : U) :
    0 ≤ p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ := by
  unfold p1ControlAnchorRadius
  have hcmin := p1CoercivityConst_pos (α₀ := α₀) (β₀ := β₀) hκ
  positivity

omit [CompleteSpace U] in
lemma p1ControlErrorConst_nonneg {α₀ β₀ κ_c c₀ : ℝ} (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) {α : ℝ} (hα : 0 < α) (v₀ : U) :
    0 ≤ p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀ := by
  unfold p1ControlErrorConst
  have hcmin := p1CoercivityConst_pos (α₀ := α₀) (β₀ := β₀) hκ
  have hC := p1L2ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  have hMu := p1ControlAnchorRadius_nonneg hκ B f yd hα v₀
  positivity

/-- **Well-posedness of continuous and P1 discrete optimal control problems**: for any
nonempty closed convex admissible set `K ⊆ U` and `α > 0`, both `p1ContinuousObjective`
and `p1DiscreteObjective` admit unique minimizers in `K`. -/
@[main_result, folklore]
theorem p1_optimal_control_existence_uniqueness {α₀ β₀ κ_c c₀ : ℝ}
    (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {K : Set U} (hconv : Convex ℝ K) (hclosed : IsClosed K) (hne : K.Nonempty)
    {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (∃! u, u ∈ K ∧
      IsMinOn (p1ContinuousObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α) K u) ∧
    (∃! uN, uN ∈ K ∧
      IsMinOn (p1DiscreteObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α N) K uN) :=
  ⟨existsUnique_tracking_minimizer _ _ α hconv hclosed hne hα,
    existsUnique_tracking_minimizer _ _ α hconv hclosed hne hα⟩

/-- **Optimal `O(h²)` P1 FEM optimal-control error bound**: for the unique continuous
optimal control `u* ∈ K` and discrete P1 optimal control `u_N* ∈ K`,
`‖u* - u_N*‖ ≤ C_ctrl h_N²`, with `C_ctrl` independent of the mesh `N`. -/
@[main_result, folklore]
theorem p1_optimal_control_l2_error_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {K : Set U} (hconv : Convex ℝ K) {v₀ : U} (hv₀ : v₀ ∈ K)
    {α : ℝ} (hα : 0 < α) (N : ℕ) {uStar uN : U}
    (huStar : uStar ∈ K) (huN : uN ∈ K)
    (hminStar : IsMinOn (p1ContinuousObjective α₀ β₀ κ_c c₀
      hαβ hκ hc₀ B f yd α) K uStar)
    (hminN : IsMinOn (p1DiscreteObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α N) K uN) :
    ‖uStar - uN‖ ≤
      p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀ * p1MeshSize α₀ β₀ N ^ 2 := by
  let T := p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B
  let d := p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd
  let TN := p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N
  let dN := p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N
  have hpert := tracking_minimizer_perturbation T d α TN dN hconv hα huStar huN
    hminStar hminN
  have hanc := tracking_minimizer_anchor_error TN dN α hconv huN hv₀ hα hminN
  let cmin := p1CoercivityConst α₀ β₀ κ_c
  have hcmin : 0 < cmin := p1CoercivityConst_pos hκ
  have hTN_norm := p1DiscreteObs_norm_le hαβ hκ hc₀ B N
  have hdN_norm := p1DiscreteTarget_norm_le hαβ hκ hc₀ f yd N
  have hgrad_v₀ : ‖trackingGradient TN dN α v₀‖ ≤
      (‖B‖ / cmin) * ((‖B‖ / cmin) * ‖v₀‖ + (‖yd‖ + ‖f‖ / cmin)) +
        α * ‖v₀‖ :=
    trackingGradient_norm_le TN dN α hα.le hTN_norm hdN_norm v₀
  have huN_bnd : ‖uN‖ ≤ p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ := by
    have h1 : ‖uN‖ ≤ ‖v₀‖ + ‖uN - v₀‖ := by
      simpa using norm_add_le v₀ (uN - v₀)
    have h2 : ‖uN - v₀‖ ≤ α⁻¹ * ‖trackingGradient TN dN α v₀‖ := by
      simpa only [norm_sub_rev] using hanc
    have h3 : ‖uN - v₀‖ ≤ α⁻¹ * ((‖B‖ / cmin) *
        ((‖B‖ / cmin) * ‖v₀‖ + (‖yd‖ + ‖f‖ / cmin)) + α * ‖v₀‖) :=
      h2.trans (mul_le_mul_of_nonneg_left hgrad_v₀ (inv_nonneg.mpr hα.le))
    exact h1.trans (add_le_add le_rfl h3)
  have hgrad_diff :
      ‖trackingGradient T d α uN - trackingGradient TN dN α uN‖ ≤
        p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
          ((‖B‖ / cmin) * (‖B‖ * ‖uN‖ + ‖f‖) +
            ‖B‖ * ‖TN uN - dN‖) := by
    have hsplit : trackingGradient T d α uN - trackingGradient TN dN α uN =
        T.adjoint ((T uN - TN uN) - (d - dN)) +
          (T.adjoint (TN uN - dN) - TN.adjoint (TN uN - dN)) := by
      simp only [trackingGradient, map_sub]
      abel
    rw [hsplit]
    have hC := p1L2ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
    have h1 : ‖T.adjoint ((T uN - TN uN) - (d - dN))‖ ≤
        (‖B‖ / cmin) * (p1L2ErrorConst α₀ β₀ κ_c c₀ *
          p1MeshSize α₀ β₀ N ^ 2 * (‖B‖ * ‖uN‖ + ‖f‖)) := by
      have hadj : ‖T.adjoint ((T uN - TN uN) - (d - dN))‖ ≤
          ‖T‖ * ‖(T uN - TN uN) - (d - dN)‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using
          (T.adjoint.le_opNorm ((T uN - TN uN) - (d - dN))).trans
            (mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.adjoint.norm_map T).le (norm_nonneg _))
      have hsub : ‖(T uN - TN uN) - (d - dN)‖ ≤
          p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
            (‖B‖ * ‖uN‖ + ‖f‖) := by
        have ht1 := p1DiscreteObs_sub_norm_le hαβ hκ hc₀ B N uN
        have ht2 := p1DiscreteTarget_sub_norm_le hαβ hκ hc₀ f yd N
        calc ‖(T uN - TN uN) - (d - dN)‖
            ≤ ‖T uN - TN uN‖ + ‖d - dN‖ := norm_sub_le _ _
          _ ≤ p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ *
                p1MeshSize α₀ β₀ N ^ 2 * ‖uN‖ +
              p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖f‖ * p1MeshSize α₀ β₀ N ^ 2 :=
              add_le_add ht1 ht2
          _ = p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
                (‖B‖ * ‖uN‖ + ‖f‖) := by ring
      exact hadj.trans (mul_le_mul (p1ContinuousObs_norm_le hαβ hκ hc₀ B) hsub
        (norm_nonneg _) (div_nonneg (norm_nonneg B) hcmin.le))
    have h2 : ‖T.adjoint (TN uN - dN) - TN.adjoint (TN uN - dN)‖ ≤
        p1L2ErrorConst α₀ β₀ κ_c c₀ * ‖B‖ * p1MeshSize α₀ β₀ N ^ 2 *
          ‖TN uN - dN‖ :=
      p1DiscreteObs_adjoint_sub_norm_le hαβ hκ hc₀ B N (TN uN - dN)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hres_bnd : ‖TN uN - dN‖ ≤
      (‖B‖ / cmin) * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ +
        (‖yd‖ + ‖f‖ / cmin) := by
    calc ‖TN uN - dN‖
        ≤ ‖TN uN‖ + ‖dN‖ := norm_sub_le _ _
      _ ≤ ‖TN‖ * ‖uN‖ + ‖dN‖ := add_le_add (TN.le_opNorm uN) le_rfl
      _ ≤ (‖B‖ / cmin) * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ +
            (‖yd‖ + ‖f‖ / cmin) :=
          add_le_add
            (mul_le_mul hTN_norm huN_bnd (norm_nonneg uN)
              (div_nonneg (norm_nonneg B) hcmin.le))
            hdN_norm
  have hC := p1L2ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  have hh_sq : 0 ≤ p1MeshSize α₀ β₀ N ^ 2 := sq_nonneg _
  have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  calc ‖uStar - uN‖
      ≤ α⁻¹ * ‖trackingGradient T d α uN - trackingGradient TN dN α uN‖ := hpert
    _ ≤ α⁻¹ * (p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
          ((‖B‖ / cmin) * (‖B‖ * ‖uN‖ + ‖f‖) + ‖B‖ * ‖TN uN - dN‖)) :=
        mul_le_mul_of_nonneg_left hgrad_diff hinv
    _ ≤ α⁻¹ * (p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
          ((‖B‖ / cmin) *
              (‖B‖ * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ + ‖f‖) +
            ‖B‖ * ((‖B‖ / cmin) * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ +
              (‖yd‖ + ‖f‖ / cmin)))) := by
        gcongr
    _ = p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀ *
          p1MeshSize α₀ β₀ N ^ 2 := by
        unfold p1ControlErrorConst; ring

/-- **Optimal `O(h²)` `L²` optimal-state error bound**:
`‖y*(u*) - y_N*(u_N*)‖_{L²} ≤ C_state h_N²`. -/
@[main_result, folklore]
theorem p1_optimal_state_l2_error_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {K : Set U} (hconv : Convex ℝ K) {v₀ : U} (hv₀ : v₀ ∈ K)
    {α : ℝ} (hα : 0 < α) (N : ℕ) {uStar uN : U}
    (huStar : uStar ∈ K) (huN : uN ∈ K)
    (hminStar : IsMinOn (p1ContinuousObjective α₀ β₀ κ_c c₀
      hαβ hκ hc₀ B f yd α) K uStar)
    (hminN : IsMinOn (p1DiscreteObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f yd α N) K uN) :
    ‖h1ZeroVal1D α₀ β₀ (p1ContinuousState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f uStar) -
        h1ZeroVal1D α₀ β₀ (p1DiscreteState α₀ β₀ κ_c c₀
          hαβ hκ hc₀ B f N uN : BoxH1Zero1D α₀ β₀)‖ ≤
      ((‖B‖ / p1CoercivityConst α₀ β₀ κ_c) *
          p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀ +
        p1L2ErrorConst α₀ β₀ κ_c c₀ *
          (‖B‖ * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ + ‖f‖)) *
        p1MeshSize α₀ β₀ N ^ 2 := by
  let yStar := p1ContinuousState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f uStar
  let yN := p1DiscreteState α₀ β₀ κ_c c₀ hαβ hκ hc₀ B f N uN
  let T := p1ContinuousObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B
  let TN := p1DiscreteObs α₀ β₀ κ_c c₀ hαβ hκ hc₀ B N
  let d := p1ContinuousTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd
  let dN := p1DiscreteTarget α₀ β₀ κ_c c₀ hαβ hκ hc₀ f yd N
  have hsplit : h1ZeroVal1D α₀ β₀ yStar -
      h1ZeroVal1D α₀ β₀ (yN : BoxH1Zero1D α₀ β₀) =
      T (uStar - uN) + ((T uN - TN uN) - (d - dN)) := by
    have h1 : h1ZeroVal1D α₀ β₀ yStar = T uStar + (yd - d) := by
      simp only [yStar, p1ContinuousState, T, p1ContinuousObs, d, p1ContinuousTarget,
        map_add, ContinuousLinearMap.comp_apply]
      abel
    have h2 : h1ZeroVal1D α₀ β₀ (yN : BoxH1Zero1D α₀ β₀) = TN uN + (yd - dN) := by
      have hr := galerkinResidual_eq (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
        (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
        (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)
        (p1DualForcing α₀ β₀ f) yd uN
      change h1ZeroVal1D α₀ β₀ (yN : BoxH1Zero1D α₀ β₀) - yd = TN uN - dN at hr
      calc h1ZeroVal1D α₀ β₀ (yN : BoxH1Zero1D α₀ β₀)
          = (h1ZeroVal1D α₀ β₀ (yN : BoxH1Zero1D α₀ β₀) - yd) + yd := by abel
        _ = (TN uN - dN) + yd := by rw [hr]
        _ = TN uN + (yd - dN) := by abel
    rw [h1, h2, map_sub]
    abel
  have hC := p1L2ErrorConst_nonneg (α₀ := α₀) (β₀ := β₀) hκ hc₀
  have hcmin := p1CoercivityConst_pos (α₀ := α₀) (β₀ := β₀) hκ
  have huN_bnd : ‖uN‖ ≤ p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ := by
    have hanc := tracking_minimizer_anchor_error TN dN α hconv huN hv₀ hα hminN
    have hg : ‖trackingGradient TN dN α v₀‖ ≤
        (‖B‖ / p1CoercivityConst α₀ β₀ κ_c) *
            ((‖B‖ / p1CoercivityConst α₀ β₀ κ_c) * ‖v₀‖ +
              (‖yd‖ + ‖f‖ / p1CoercivityConst α₀ β₀ κ_c)) +
          α * ‖v₀‖ :=
      trackingGradient_norm_le TN dN α hα.le
        (p1DiscreteObs_norm_le hαβ hκ hc₀ B N)
        (p1DiscreteTarget_norm_le hαβ hκ hc₀ f yd N) v₀
    have h1 : ‖uN‖ ≤ ‖v₀‖ + ‖uN - v₀‖ := by
      simpa using norm_add_le v₀ (uN - v₀)
    have h2 : ‖uN - v₀‖ ≤ α⁻¹ * ‖trackingGradient TN dN α v₀‖ := by
      simpa only [norm_sub_rev] using hanc
    exact h1.trans (add_le_add le_rfl
      (h2.trans (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hα.le))))
  have hctrl := p1_optimal_control_l2_error_le hαβ hκ hc₀ B f yd hconv hv₀ hα N
    huStar huN hminStar hminN
  have ht1 : ‖T (uStar - uN)‖ ≤
      (‖B‖ / p1CoercivityConst α₀ β₀ κ_c) *
        (p1ControlErrorConst α₀ β₀ κ_c c₀ B f yd α v₀ * p1MeshSize α₀ β₀ N ^ 2) :=
    (T.le_opNorm (uStar - uN)).trans (mul_le_mul (p1ContinuousObs_norm_le hαβ hκ hc₀ B) hctrl
      (norm_nonneg _) (div_nonneg (norm_nonneg B) hcmin.le))
  have ht2 : ‖(T uN - TN uN) - (d - dN)‖ ≤
      p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
        (‖B‖ * p1ControlAnchorRadius α₀ β₀ κ_c B f yd α v₀ + ‖f‖) := by
    have ha := p1DiscreteObs_sub_norm_le hαβ hκ hc₀ B N uN
    have hb := p1DiscreteTarget_sub_norm_le hαβ hκ hc₀ f yd N
    have hc : ‖T uN - TN uN‖ + ‖d - dN‖ ≤
        p1L2ErrorConst α₀ β₀ κ_c c₀ * p1MeshSize α₀ β₀ N ^ 2 *
          (‖B‖ * ‖uN‖ + ‖f‖) :=
      (add_le_add ha hb).trans_eq (by ring)
    refine (norm_sub_le _ _).trans (hc.trans ?_)
    gcongr
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

end OptimalControlErrorRates

section DyadicProjectedGradient

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Projected-gradient iterates for the P1 FEM optimal control problem on
`p1Space α₀ β₀ hαβ N`. -/
def p1ProjectedGradient (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (α : ℝ) (K : Set U) (γ : ℝ) (u₀ : U)
    (N : ℕ) : ℕ → U :=
  galerkinProjectedGradient (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀)
    (p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀)
    (p1Space α₀ β₀ hαβ N) (p1ControlDualMap α₀ β₀ B) (h1ZeroVal1D α₀ β₀)
    (p1DualForcing α₀ β₀ f) yd α K γ u₀

end DyadicProjectedGradient

end OptimizationDynamics.OptimalControl.Elliptic
