/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.HadamardShape

/-!
# Regression tests for Hadamard shape derivatives and topological derivatives

Exercises `perturbMap_bijective`, `hasDerivAt_det_one_add_smul`,
`topological_derivative_volume_integral`, and `topological_derivative_nonneg_of_min`.
-/

open OptimizationDynamics.OptimalControl.HadamardShape MeasureTheory Set Filter Topology
open scoped Matrix

section HadamardShapeTests

/-- Concrete identity perturbation `T_t(x) = x + t * (2 * x)` on `ℝ`:
bijective for `|t| < 1 / 2`. -/
example : Function.Bijective (perturbMap (fun x : ℝ ↦ (2 : ℝ) * x) (1 / 4)) := by
  have hlip : LipschitzWith 2 (fun x : ℝ ↦ (2 : ℝ) * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [Real.dist_eq, ← mul_sub, abs_mul]
  exact perturbMap_bijective hlip (by norm_num)

/-- Concrete `2 × 2` Jacobian determinant derivative: `(d/dt)|₀ det(I + t A) = 1 + 4 = 5`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![3, 4]]
    HasDerivAt (fun t : ℝ ↦ (1 + t • A).det) 5 0 := by
  intro A
  have h := hasDerivAt_det_one_add_smul A
  have htr : Matrix.trace A = 5 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, A]
    norm_num
  rwa [htr] at h

/-- Concrete topological derivative of `J(S) = ∫ x in S, x^2` at `x₀ = 1 ∈ Ioo 0 2`:
equals `-1`. -/
example :
    HasTopologicalDerivative (volume : Measure ℝ) (fun S ↦ ∫ x in S, x ^ 2)
      (Ioo (0 : ℝ) 2) 1 (-1) := by
  have h := topological_derivative_volume_integral (volume : Measure ℝ) isOpen_Ioo
    (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
    (by
      exact (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (continuous_pow 2).continuousAt
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.closedBall_eq_Icc, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      linarith)
  norm_num at h
  exact h

end HadamardShapeTests
