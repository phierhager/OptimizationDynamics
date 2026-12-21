/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.Semilinear
import OptimizationDynamics.OptimalControl.SobolevEvolution
import OptimizationDynamics.OptimalControl.PointwiseStateConstrainedPDE
import Mathlib.Tactic.NormNum

/-!
# Regression Checks for Semilinear Parabolic, Sobolev Evolution, and Pointwise State Constraints

Exercises concrete `(0, 1)` instances for:
- Semilinear parabolic mild/weak equivalence and uniqueness (`PDE.Parabolic.Semilinear`)
- Bounded-domain Dirichlet and Robin heat/wave optimal control (`OptimalControl.SobolevEvolution`)
- Linear 1D pointwise state-constrained optimal control existence on `(0, 1)`
  (`OptimalControl.PointwiseStateConstrainedPDE`)
- Axiom-hygiene `#print axioms` checks for all 17 `@[main_result]` theorems in those 3 modules.
-/

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped BoundedContinuousFunction
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.OptimalControl.SobolevEvolution
open OptimizationDynamics.OptimalControl.PointwiseStateConstrained

namespace OptimizationDynamicsTest.PDEEvolutionAndPointwise

private lemma h01 : (0 : ℝ) < 1 := zero_lt_one

private lemma boxHab01 : ∀ j : Fin 1, const1 (0 : ℝ) j < const1 (1 : ℝ) j := fun _ ↦ h01

private def actInt01 : ℝ →L[ℝ] Lp ℝ 2 (intervalMeasure (0 : ℝ) (1 : ℝ)) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((memLp_interval_of_continuous 0 1 continuous_id).toLp id)

/-- Concrete Dirichlet heat optimal control existence and uniqueness on `(0, 1)` with `T = 1`. -/
example :
    let form := ellipticDirichletForm (const1 0) (const1 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_le_one zero_le_one
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ by norm_num)
    let hco := ellipticDirichletForm_isCoercive (const1 0) (const1 1) boxHab01 (fun _ _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const zero_lt_one
      zero_le_one zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ by norm_num)
    let H := Lp ℝ 2 (boxMeasure (const1 (0 : ℝ)) (const1 (1 : ℝ)))
    let I := volume.restrict (Icc (0 : ℝ) 1)
    let C := ContinuousLinearMap.id ℝ (Lp H 2 I)
    let CT := ContinuousLinearMap.id ℝ H
    ∃! u, u ∈ (univ : Set (Lp H 2 I)) ∧ IsMinOn
      (OptimizationDynamics.OptimalControl.Parabolic.reducedObjective
        (h1ZeroVal (const1 0) (const1 1)) form
        (denseRange_h1ZeroVal (const1 0) (const1 1) boxHab01) hco
        zero_le_one (ContinuousLinearMap.id ℝ (Lp H 2 I))
        0 0 C 0 CT 0 1) univ u :=
  existsUnique_boxDirichletHeat_optimal_control (const1 0) (const1 1) boxHab01
    (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const
    zero_lt_one zero_le_one zero_le_one (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ by norm_num)
    zero_le_one (ContinuousLinearMap.id ℝ _) 0 0 (ContinuousLinearMap.id ℝ _) 0
    (ContinuousLinearMap.id ℝ _) 0 1 convex_univ isClosed_univ univ_nonempty zero_lt_one

/-- Concrete existence and uniqueness for a 1D pointwise state-constrained elliptic control problem
on `(0, 1)` with upper obstacle `ψ ≡ 1` and feasible control `u = 0`. -/
example :
    let ψ : Icc (0 : ℝ) 1 →ᵇ ℝ := BoundedContinuousFunction.const (Icc (0 : ℝ) 1) 1
    let K : Set ℝ := Icc 0 1
    let adm := upperPointwiseAdmissible 0 1 1 0 h01 zero_lt_one le_rfl actInt01 0 K ψ
    ∃! u, u ∈ adm ∧ IsMinOn (linear1DObjective 0 1 1 0 h01 zero_lt_one le_rfl actInt01 0 0 1)
      adm u := by
  have hmem0 : (0 : ℝ) ∈ upperPointwiseAdmissible 0 1 1 0 h01 zero_lt_one le_rfl actInt01 0
      (Icc 0 1) (BoundedContinuousFunction.const (Icc (0 : ℝ) 1) 1) := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x ↦ ?_⟩
    have hy0 : linear1DState 0 1 1 0 h01 zero_lt_one le_rfl actInt01 0 0 = 0 := by
      simp [linear1DState]
    rw [hy0]
    have hc0 : contRep1D 0 1 (0 : BoxH1Zero1D 0 1) x.1 = 0 := by
      have h := contRep1D_abs_le 0 1 zero_le_one (0 : BoxH1Zero1D 0 1) x.2
      simp only [map_zero, norm_zero, mul_zero, abs_nonpos_iff] at h
      exact h
    change contRep1D 0 1 (0 : BoxH1Zero1D 0 1) x.1 ≤ 1
    rw [hc0]; norm_num
  exact existsUnique_linear1D_pointwise_optimal_control 0 1 1 0 h01 zero_lt_one le_rfl actInt01 0 0
    1 (convex_Icc 0 1) isClosed_Icc _ ⟨0, hmem0⟩ zero_lt_one

-- Axiom hygiene checks for all 17 @[main_result] theorems across Semilinear, SobolevEvolution,
-- and PointwiseStateConstrainedPDE.
#print axioms OptimizationDynamics.PDE.Parabolic.semilinearMildSolution_isWeakParabolicSolution
#print axioms OptimizationDynamics.PDE.Parabolic.semilinearMildSolution_unique
#print axioms OptimizationDynamics.PDE.Parabolic.semilinear_linearized_adjoint_duality
#print axioms OptimizationDynamics.PDE.Parabolic.hasFDerivAt_semilinearStateBCF
#print axioms OptimizationDynamics.OptimalControl.SobolevEvolution.denseRange_h1ZeroVal
#print axioms OptimizationDynamics.OptimalControl.SobolevEvolution.h1Val_injective
#print axioms
  OptimizationDynamics.OptimalControl.SobolevEvolution.existsUnique_boxDirichletHeat_optimal_control
#print axioms OptimizationDynamics.OptimalControl.SobolevEvolution.isMinOn_boxDirichletHeat_iff
#print axioms
  OptimizationDynamics.OptimalControl.SobolevEvolution.existsUnique_boxDirichletWave_optimal_control
#print axioms boxSemilinearDirichletHeat_isWeakParabolicSolution
#print axioms
  OptimizationDynamics.OptimalControl.SobolevEvolution.existsUnique_boxRobinHeat_optimal_control
#print axioms
  OptimizationDynamics.OptimalControl.SobolevEvolution.existsUnique_boxRobinWave_optimal_control
#print axioms
  OptimizationDynamics.OptimalControl.PointwiseStateConstrained.exists_radonMultiplier_slater
#print axioms existsUnique_linear1D_pointwise_optimal_control
#print axioms
  OptimizationDynamics.OptimalControl.PointwiseStateConstrained.exists_linear1D_pointwise_radon_kkt
#print axioms
  OptimizationDynamics.OptimalControl.PointwiseStateConstrained.exists_linear1D_bilateral_radon_kkt
#print axioms exists_semilinear1D_pointwise_radon_kkt

end OptimizationDynamicsTest.PDEEvolutionAndPointwise
