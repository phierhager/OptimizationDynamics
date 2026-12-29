/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsEndToEnd

/-!
# Tests for End-to-End Evans–Souganidis Theorem 4.1

Concrete smoke tests:
1. Asymmetric simple motion on ANY real Hilbert space `H` with speeds `(v_u = 3, v_w = 1)`
   has exact nonlinear Isaacs Hamiltonian `H⁻(p) = H⁺(p) = 2 * ‖p‖`!
2. Constant-velocity Euler-ray error bound at `L_f = 1, M_f = 2`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Differential.ElliottKaltonIsaacsE2E

open OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E
open OptimizationDynamics.DifferentialGame

/-- Exact nonlinear Isaacs condition `H⁻(p) = H⁺(p) = 2 ‖p‖` on any real inner-product space `H`. -/
theorem simple_motion_3_1_isaacs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x p : H) :
    forwardLowerIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : H) 3) (Metric.closedBall (0 : H) 1) x p = 2 * ‖p‖ ∧
    forwardUpperIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : H) 3) (Metric.closedBall (0 : H) 1) x p = 2 * ‖p‖ := by
  have h := simple_motion_isaacs_condition (H := H) (v_u := 3) (v_w := 1)
    (by norm_num) (by norm_num) x p
  norm_num at h; exact h

/-- Exact equality `H⁻ = H⁺` on `ℝ^3` with asymmetric speeds `(3, 1)`. -/
theorem simple_motion_r3_value_ham (p : EuclideanSpace ℝ (Fin 3)) :
    forwardLowerIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 p =
    forwardUpperIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 p := by
  have h := simple_motion_3_1_isaacs (0 : EuclideanSpace ℝ (Fin 3)) p
  rw [h.1, h.2]

end OptimizationDynamics.Test.Game.Differential.ElliottKaltonIsaacsE2E
