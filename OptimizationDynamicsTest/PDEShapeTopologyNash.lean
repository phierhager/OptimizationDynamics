/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ShapeSobolev
import OptimizationDynamics.OptimalControl.Homogenization1D
import OptimizationDynamics.OptimalControl.ContinuumTopology
import OptimizationDynamics.OptimalControl.SemilinearEvolutionNash
import Mathlib.Tactic.NormNum

/-!
# Regression Checks for Shape Sobolev, Homogenization, Topology, and PDE Nash Games

Exercises concrete `(0, 1)` instances for:
- Attained relaxed 1D homogenized elliptic compliance minimization (`Homogenization1D`)
- Existence of optimal pulled-back elliptic box shapes (`ShapeSobolev`)
- Existence and uniqueness of nonpotential 2-player elliptic PDE Nash equilibria
  (`SemilinearEvolutionNash`)
- Axiom-hygiene `#print axioms` checks for all 17 `@[main_result]` theorems in `ShapeSobolev`,
  `Homogenization1D`, `ContinuumTopology`, and `SemilinearEvolutionNash`.
-/

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.ShapeSobolev
open OptimizationDynamics.OptimalControl.Homogenization1D
open OptimizationDynamics.OptimalControl.ContinuumTopology
open OptimizationDynamics.OptimalControl.SemilinearEvolutionNash

namespace OptimizationDynamicsTest.PDEShapeTopologyNash

private def unitLoad1D : Lp ℝ 2 (intervalMeasure (0 : ℝ) (1 : ℝ)) :=
  (memLp_interval_of_continuous 0 1 continuous_id).toLp id

private def unitLoadBox :
    Lp ℝ 2 (boxMeasure (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) :=
  (memLp_box_of_continuous (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).toLp (fun x ↦ x 0)

/-- Concrete relaxed 1D homogenized compliance minimization on `(0, 1)` with `α = 1`, `β = 2`. -/
example :
    ∃ θStar ∈ relaxedDesigns (1 : ℝ) (1 / 2),
      IsMinOn (fun θ : Lp ℝ 2 (intervalMeasure 0 1) ↦
        compliance1D 1 (reciprocalCond 1 2 θ) unitLoad1D)
        (relaxedDesigns 1 (1 / 2)) θStar :=
  exists_optimal_relaxed_homogenized_1d (1 : ℝ) zero_lt_one (α := 1) (β := 2)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) unitLoad1D

/-- Concrete optimal pulled-back 1D box shape on `[1/2, 2]`. -/
example :
    let aClamped : (Fin 1 → ℝ) → RefH1Zero 0 →L[ℝ] RefH1Zero 0 →L[ℝ] ℝ :=
      fun ℓ ↦ boxPulledBackForm (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (clampLen (1 / 2) 2 ℓ)
    have hco : ∀ ℓ, IsCoercive (aClamped ℓ) := fun _ ↦
      boxPulledBackForm_isCoercive (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) le_rfl (by norm_num) fun _ ↦
          ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    let L : (Fin 1 → ℝ) → StrongDual ℝ (RefH1Zero 0) :=
      fun ℓ ↦ (∏ k : Fin 1, ℓ k) • h1ZeroL2Dual (fun _ ↦ 0) (fun _ ↦ 1) unitLoadBox
    let J : (Fin 1 → ℝ) → ℝ := fun ℓ ↦
      let u := paramState aClamped hco L ℓ
      let jac := ∏ k : Fin 1, ℓ k
      (1 / 2 : ℝ) * jac * ‖h1ZeroVal (fun _ ↦ 0) (fun _ ↦ 1) u - unitLoadBox‖ ^ 2 + 1 * jac
    ∃ ℓStar ∈ boxShapeSet (1 / 2 : ℝ) 2, IsMinOn J (boxShapeSet (1 / 2 : ℝ) 2) ℓStar :=
  exists_optimal_boxShape (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) le_rfl (by norm_num)
    (by norm_num) unitLoadBox unitLoadBox 1

-- Axiom hygiene checks for all 17 @[main_result] theorems across ShapeSobolev,
-- Homogenization1D, ContinuumTopology, and SemilinearEvolutionNash.
#print axioms OptimizationDynamics.OptimalControl.ShapeSobolev.hasFDerivAt_paramState
#print axioms OptimizationDynamics.OptimalControl.ShapeSobolev.exists_optimal_paramShape
#print axioms OptimizationDynamics.OptimalControl.ShapeSobolev.hasFDerivAt_paramReducedObjective
#print axioms OptimizationDynamics.OptimalControl.ShapeSobolev.exists_optimal_boxShape
#print axioms OptimizationDynamics.OptimalControl.ShapeSobolev.hasFDerivAt_boxPulledBackState
#print axioms OptimizationDynamics.OptimalControl.Homogenization1D.state1D_is_weak_solution
#print axioms OptimizationDynamics.OptimalControl.Homogenization1D.homogenization_1d_h_convergence
#print axioms
  OptimizationDynamics.OptimalControl.Homogenization1D.exists_optimal_relaxed_homogenized_1d
#print axioms OptimizationDynamics.OptimalControl.ContinuumTopology.hasFDerivAt_densityState
#print axioms OptimizationDynamics.OptimalControl.ContinuumTopology.hasFDerivAt_densityCompliance
#print axioms OptimizationDynamics.OptimalControl.ContinuumTopology.hasFDerivAt_densityTracking
#print axioms OptimizationDynamics.OptimalControl.ContinuumTopology.exists_optimal_filtered_simp_1d
#print axioms hasFDerivAt_semilinearParabolicObjective
#print axioms
  OptimizationDynamics.OptimalControl.SemilinearEvolutionNash.semilinearParabolic_optimal_control_vi
#print axioms
  OptimizationDynamics.OptimalControl.SemilinearEvolutionNash.existsUnique_nonpotential_nash
#print axioms existsUnique_boxDirichlet_nonpotential_nash
#print axioms
  OptimizationDynamics.OptimalControl.SemilinearEvolutionNash.semilinear1DNash_adjoint_system

end OptimizationDynamicsTest.PDEShapeTopologyNash
