/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OptimalControl.P1FEM
import Mathlib.Tactic.NormNum

/-!
# Regression Checks for 1D P1 FEM and Uniform Dyadic Optimal-Control Convergence

Exercises concrete `(0, 1)` P1 finite element instances (`N_k = 2^(k+1) - 1`),
checks dyadic nestedness (`p1Space ... 1 ≤ p1Space ... 3`), nontrivial hat functions,
`O(h)` `H¹` and `O(h²)` Aubin–Nitsche `L²` Galerkin errors, `O(h²)` optimal-control
errors, uniform dyadic projected-gradient convergence, and `#print axioms` hygiene.
-/

noncomputable section

open MeasureTheory Set Filter Topology OptimizationDynamics
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.Elliptic

namespace OptimizationDynamicsTest.P1FEMControl

private lemma h01 : (0 : ℝ) < 1 := zero_lt_one

private def fFun : BoxSpace 0 → ℝ := fun x ↦ x 0

private lemma fFun_cont : Continuous fFun :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private def fBox : Lp ℝ 2 (boxMeasure (const1 (0 : ℝ)) (const1 (1 : ℝ))) :=
  (memLp_box_of_continuous (const1 0) (const1 1) fFun_cont).toLp fFun

private def actBox : ℝ →L[ℝ] Lp ℝ 2 (boxMeasure (const1 (0 : ℝ)) (const1 (1 : ℝ))) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight fBox

private def ydInt : Lp ℝ 2 (intervalMeasure (0 : ℝ) (1 : ℝ)) :=
  (memLp_interval_of_continuous 0 1 continuous_id).toLp id

/-- Dyadic P1 mesh size halves across levels (`h_0 = 1/2`, `h_1 = 1/4`) and spaces nest. -/
example :
    p1MeshSize (0 : ℝ) 1 (2 ^ (0 + 1) - 1) = (1 / 2 : ℝ) ∧
    p1MeshSize (0 : ℝ) 1 (2 ^ (1 + 1) - 1) = (1 / 4 : ℝ) ∧
    p1Space (0 : ℝ) 1 h01 1 ≤ p1Space (0 : ℝ) 1 h01 3 := by
  refine ⟨?_, ?_, p1Space_dyadic_nested h01 0⟩
  · norm_num [p1MeshSize]
  · norm_num [p1MeshSize]

/-- The midpoint hat function `φ_0 ∈ p1Space 0 1 h01 1` is genuinely nonzero
(`φ_0(1/2) = 1`). -/
example : p1Hat (0 : ℝ) 1 h01 1 0 ≠ 0 := by
  intro h0
  have hval := congrArg (fun u ↦ contRep1D 0 1 u (p1Node 0 1 1 1)) h0
  have hrep := p1Hat_contRep h01 1 0 (p1Node_mem_Icc h01 1 1 (by norm_num))
  have hnd := p1HatFun_node h01 1 0 1
  have hzero : contRep1D 0 1 (0 : BoxH1Zero1D 0 1) (p1Node 0 1 1 1) = 0 := by
    have hz : (0 : BoxH1Zero1D 0 1) = (0 : ℝ) • p1Hat 0 1 h01 1 0 := (zero_smul ℝ _).symm
    rw [hz, contRep1D_smul, zero_mul]
  rw [hrep, hnd] at hval
  simp only [hzero] at hval
  norm_num at hval

/-- Concrete `O(h²)` Aubin–Nitsche `L²` PDE error, `O(h²)` optimal-control error, and uniform
dyadic projected-gradient convergence with explicit contractive step size `γ`. -/
example :
    let L := galerkinGradientLipschitz (p1ControlDualMap 0 1 actBox) (h1ZeroVal1D 0 1)
      (p1CoercivityConst 0 1 1) 1
    let γ : ℝ := (1 : ℝ) / ((L : ℝ) ^ 2 + 1)
    let ρ := projectedGradientFactor 1 L γ
    (ρ < 1) ∧
    (∃! uStar : ℝ, uStar ∈ Icc (0 : ℝ) 1 ∧
      IsMinOn (p1ContinuousObjective 0 1 1 1 h01 zero_lt_one zero_le_one actBox fBox ydInt 1)
        (Icc 0 1) uStar ∧
      ∀ k : ℕ,
        let N := 2 ^ (k + 1) - 1
        let x := p1ProjectedGradient 0 1 1 1 h01 zero_lt_one zero_le_one
          actBox fBox ydInt 1 (Icc 0 1) γ 0 N
        ∃ p, p ∈ Icc (0 : ℝ) 1 ∧
          IsMinOn (p1DiscreteObjective 0 1 1 1 h01 zero_lt_one zero_le_one
            actBox fBox ydInt 1 N) (Icc 0 1) p ∧
          Tendsto x atTop (𝓝 p) ∧
          (∀ n : ℕ, ‖x n - p‖ ≤
            (ρ : ℝ) ^ n * galerkinControlErrorBound (p1ControlDualMap 0 1 actBox)
              (h1ZeroVal1D 0 1) (p1DualForcing 0 1 fBox) ydInt
              (p1CoercivityConst 0 1 1) 1 0 0) ∧
          (∀ n : ℕ, ‖x n - uStar‖ ≤
            (ρ : ℝ) ^ n * galerkinControlErrorBound (p1ControlDualMap 0 1 actBox)
              (h1ZeroVal1D 0 1) (p1DualForcing 0 1 fBox) ydInt
              (p1CoercivityConst 0 1 1) 1 0 0 +
            p1ControlErrorConst 0 1 1 1 actBox fBox ydInt 1 0 * p1MeshSize 0 1 N ^ 2)) := by
  intro L γ ρ
  have hγ : 0 < γ := div_pos zero_lt_one (by positivity)
  have hstep : γ * (L : ℝ) ^ 2 < 2 * 1 := by
    have hlt : (L : ℝ) ^ 2 / ((L : ℝ) ^ 2 + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc γ * (L : ℝ) ^ 2 = (L : ℝ) ^ 2 / ((L : ℝ) ^ 2 + 1) := by ring
      _ < 1 := hlt
      _ < 2 * 1 := by norm_num
  have hconv := p1_dyadic_projected_gradient_uniform_convergence h01 zero_lt_one zero_le_one
    actBox fBox ydInt isClosed_Icc (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ zero_lt_one hγ hstep
  rcases hconv with ⟨hlt, -, huniq⟩
  exact ⟨hlt, huniq⟩

#print axioms OptimizationDynamics.PDE.Elliptic.p1Space_dyadic_nested
#print axioms OptimizationDynamics.PDE.Elliptic.p1Interpolant_deriv_err_le
#print axioms OptimizationDynamics.PDE.Elliptic.p1Interpolant_val_err_le
#print axioms OptimizationDynamics.PDE.Elliptic.p1Interpolant_h1_err_le
#print axioms OptimizationDynamics.PDE.Elliptic.p1_galerkin_h1_error_le
#print axioms OptimizationDynamics.PDE.Elliptic.p1_galerkin_l2_error_le
#print axioms OptimizationDynamics.OptimalControl.Elliptic.p1ContinuousGradient_eq_adjoint
#print axioms OptimizationDynamics.OptimalControl.Elliptic.p1DiscreteGradient_eq_adjoint
#print axioms OptimizationDynamics.OptimalControl.Elliptic.p1_optimal_control_existence_uniqueness
#print axioms OptimizationDynamics.OptimalControl.Elliptic.p1_optimal_control_l2_error_le
#print axioms OptimizationDynamics.OptimalControl.Elliptic.p1_optimal_state_l2_error_le
#print axioms
  OptimizationDynamics.OptimalControl.Elliptic.p1_dyadic_projected_gradient_uniform_convergence

end OptimizationDynamicsTest.P1FEMControl
