/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.SobolevElliptic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Regression Checks for Sobolev Box Theory, Semilinear PDEs, and Bounded-Domain Optimal Control

Exercises concrete bounded-domain `(0, 1)` instances for:
- Linear Dirichlet `L²` optimal control (`dirichletState`, `dirichletAdjoint`, VI & existence)
- Linear Robin boundary trace optimal control (`robinBoundaryState`, `robinBoundaryAdjoint`)
- Monotone 1D semilinear elliptic optimal control with `φ(y) = y³` on `[-1, 1]`
- Axiom-hygiene `#print axioms` checks for all `@[main_result]` theorems in `BoxSobolev`,
  `BoxSobolev1D`, `Semilinear`, and `SobolevElliptic`.
-/

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.SobolevElliptic

namespace OptimizationDynamicsTest.SobolevEllipticControl

private lemma hαβ01 : (0 : ℝ) < 1 := zero_lt_one

private lemma boxHab : ∀ j : Fin 1, const1 (0 : ℝ) j < const1 (1 : ℝ) j := fun _ ↦ hαβ01

private def fFun : BoxSpace 0 → ℝ := fun x ↦ x 0

private lemma fFun_cont : Continuous fFun :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private def fBox : Lp ℝ 2 (boxMeasure (const1 (0 : ℝ)) (const1 (1 : ℝ))) :=
  (memLp_box_of_continuous (const1 0) (const1 1) fFun_cont).toLp fFun

private def ydInt : Lp ℝ 2 (intervalMeasure (0 : ℝ) (1 : ℝ)) :=
  (memLp_interval_of_continuous 0 1 continuous_id).toLp id

private lemma fBox_ne_zero : fBox ≠ 0 := by
  intro h0
  have hnorm0 : ‖boxToIntervalL2 0 1 fBox‖ ^ 2 = 0 := by
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
  have heq : boxToIntervalL2 0 1 fBox =
      (memLp_interval_of_continuous 0 1 (fFun_cont.comp continuous_pt1D)).toLp
        (fFun ∘ pt1D) :=
    boxToIntervalL2_toLp 0 1 fFun_cont
  rw [heq, interval_norm_sq_eq_integral 0 1 zero_le_one
    (fFun_cont.comp continuous_pt1D)] at hnorm0
  have hint : ∫ s in (0 : ℝ)..1, (fFun ∘ pt1D) s ^ 2 = (1 / 3 : ℝ) := by
    have hs : (fun s : ℝ ↦ (fFun ∘ pt1D) s ^ 2) = fun s : ℝ ↦ s ^ 2 := rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ s ^ 3 / 3)
      (fun s _ ↦ (hasDerivAt_pow 3 s |>.div_const 3).congr_deriv (by ring))
      ((continuous_pow 2).intervalIntegrable 0 1)
    rw [hs, hftc]
    norm_num
  linarith

private def actBox : ℝ →L[ℝ] Lp ℝ 2 (boxMeasure (const1 (0 : ℝ)) (const1 (1 : ℝ))) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight fBox

/-- The nonconstant distributed load `fBox` is genuinely nonzero. -/
example : fBox ≠ 0 := fBox_ne_zero

/-- Concrete Dirichlet adjoint PDE pairing and first-order VI optimality on `Icc 0 1`. -/
example (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (v : BoxH1Zero1D 0 1) :
    ellipticDirichletForm (const1 0) (const1 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_le_one zero_le_one
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun _ ↦ by norm_num)
        (dirichletAdjoint (const1 0) (const1 1) boxHab (fun _ _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one zero_le_one
          zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
          (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
          (Eventually.of_forall fun _ ↦ zero_le_one)
          (Eventually.of_forall fun _ ↦ by norm_num)
          actBox fBox fBox u) v =
      ⟪h1ZeroVal (const1 0) (const1 1) (dirichletState (const1 0) (const1 1) boxHab
        (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
        aestronglyMeasurable_const zero_lt_one zero_le_one zero_le_one
        (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ by norm_num)
        actBox fBox u) - fBox, h1ZeroVal (const1 0) (const1 1) v⟫_ℝ ∧
    (IsMinOn (dirichletL2Objective (const1 0) (const1 1) boxHab (fun _ _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one zero_le_one
        zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ by norm_num)
        actBox fBox fBox 1) (Icc 0 1) u ↔
      ∀ w ∈ Icc (0 : ℝ) 1, 0 ≤ ⟪actBox (w - u), h1ZeroVal (const1 0) (const1 1)
          (dirichletAdjoint (const1 0) (const1 1) boxHab (fun _ _ ↦ 1) (fun _ ↦ 1)
            (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one
            zero_le_one zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
            (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
            (Eventually.of_forall fun _ ↦ zero_le_one)
            (Eventually.of_forall fun _ ↦ by norm_num)
            actBox fBox fBox u)⟫_ℝ +
        1 * ⟪u, w - u⟫_ℝ) :=
  ⟨dirichlet_adjoint_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u v,
    isMinOn_dirichlet_optimal_control_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (convex_Icc 0 1) zero_le_one hu⟩

/-- Existence and uniqueness of optimal controls for Dirichlet `L²`, Robin boundary, and
1D monotone cubic semilinear tracking problems on `K = Icc 0 1` / `Icc (-1) 1`. -/
example :
    (∃! u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ IsMinOn
      (dirichletL2Objective (const1 0) (const1 1) boxHab (fun _ _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one zero_le_one
        zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ by norm_num)
        actBox fBox fBox 1) (Icc 0 1) u) ∧
    (∃! u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ IsMinOn
      (robinBoundaryObjective (const1 0) (const1 1) boxHab (fun _ _ ↦ 1) (fun _ ↦ 1)
        zero_lt_one zero_le_one (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
        zero_lt_one zero_le_one zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
        (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ by norm_num)
        0 0 fBox fBox 1) (Icc 0 1) u) ∧
    (∃ u ∈ Icc (-1 : ℝ) 1, IsMinOn
      (semilinear1DObjective 0 1 1 0 hαβ01 zero_lt_one le_rfl (fun y ↦ y ^ 3)
        (contDiff_id.pow 3)
        (fun t ↦ by
          have hd : deriv (fun y : ℝ ↦ y ^ 3) t = 3 * t ^ 2 := by simp
          rw [hd]; positivity)
        actBox fBox ydInt 1) (Icc (-1) 1) u) := by
  refine ⟨?_, ?_, ?_⟩
  · exact exists_unique_dirichlet_optimal_control (const1 0) (const1 1) boxHab (fun _ _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one
      zero_le_one zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ by norm_num)
      actBox fBox fBox 1 (convex_Icc 0 1) isClosed_Icc
        ⟨0, le_rfl, zero_le_one⟩ zero_lt_one
  · exact exists_unique_robin_boundary_optimal_control (const1 0) (const1 1) boxHab
      (fun _ _ ↦ 1) (fun _ ↦ 1) zero_lt_one zero_le_one (fun _ ↦ aestronglyMeasurable_const)
      aestronglyMeasurable_const zero_lt_one zero_le_one zero_le_one
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ by norm_num)
      0 0 fBox fBox 1 (convex_Icc 0 1) isClosed_Icc
        ⟨0, le_rfl, zero_le_one⟩ zero_lt_one
  · exact exists_semilinear1D_optimal_control 0 1 1 0 hαβ01 zero_lt_one le_rfl (fun y ↦ y ^ 3)
      (contDiff_id.pow 3)
      (fun t ↦ by
        have hd : deriv (fun y : ℝ ↦ y ^ 3) t = 3 * t ^ 2 := by simp
        rw [hd]; positivity)
      actBox fBox ydInt 1 (convex_Icc (-1) 1) isClosed_Icc
      ⟨0, by norm_num, by norm_num⟩ zero_lt_one

-- Axiom hygiene checks for all @[main_result] theorems in BoxSobolev, BoxSobolev1D, Semilinear,
-- and SobolevElliptic.
#print axioms OptimizationDynamics.PDE.Elliptic.poincare_boxH1Zero
#print axioms OptimizationDynamics.PDE.Elliptic.trace_boxH1Zero_eq_zero
#print axioms OptimizationDynamics.PDE.Elliptic.boxH1_green_identity
#print axioms OptimizationDynamics.PDE.Elliptic.friedrichs_trace_poincare
#print axioms OptimizationDynamics.PDE.Elliptic.ellipticDirichletForm_isCoercive
#print axioms OptimizationDynamics.PDE.Elliptic.ellipticRobinForm_isCoercive
#print axioms OptimizationDynamics.PDE.Elliptic.contRep1D_abs_le
#print axioms OptimizationDynamics.PDE.Elliptic.boxH1Zero1D_compact_embedding
#print axioms OptimizationDynamics.PDE.Elliptic.du_bois_reymond_1d
#print axioms OptimizationDynamics.PDE.Elliptic.dirichlet1D_h2_regularity
#print axioms OptimizationDynamics.PDE.Elliptic.mem_boxH1Zero1D_of_piecewiseAntideriv
#print axioms OptimizationDynamics.PDE.Elliptic.semilinearSolution_spec
#print axioms OptimizationDynamics.PDE.Elliptic.hasFDerivAt_semilinearSolution
#print axioms OptimizationDynamics.PDE.Elliptic.boxSemilinearDirichletSolution_spec
#print axioms OptimizationDynamics.PDE.Elliptic.box1DSemilinearSolution_spec
#print axioms OptimizationDynamics.PDE.Elliptic.hasFDerivAt_nemytskii1DDual
#print axioms OptimizationDynamics.PDE.Elliptic.hasFDerivAt_box1DSemilinearSolution
#print axioms OptimizationDynamics.OptimalControl.SobolevElliptic.dirichlet_adjoint_spec
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.exists_unique_dirichlet_optimal_control
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.isMinOn_dirichlet_optimal_control_iff
#print axioms OptimizationDynamics.OptimalControl.SobolevElliptic.robin_boundary_adjoint_spec
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.exists_unique_robin_boundary_optimal_control
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.isMinOn_robin_boundary_optimal_control_iff
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.hasFDerivAt_semilinear1DObjective
#print axioms OptimizationDynamics.OptimalControl.SobolevElliptic.semilinear1D_optimal_control_vi
#print axioms
  OptimizationDynamics.OptimalControl.SobolevElliptic.exists_semilinear1D_optimal_control

end OptimizationDynamicsTest.SobolevEllipticControl
