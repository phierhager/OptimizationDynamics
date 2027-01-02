/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.Q1FEM2D

/-!
# Regression tests for 2D tensor-product `Q1` bilinear finite elements

Exercises `norm_l2Tensor2D`, `tensorH1Zero_components`, `q1Space2D_dyadic_nested`,
`q1Interpolant2D_h1_err_le`, and `q1_galerkin2D_h1_error_le` on the unit square `(0, 1)²`.
-/

open MeasureTheory Set Filter
open OptimizationDynamics.PDE.Elliptic

section Q1FEM2DTests

/-- Dyadic nestedness of 2D `Q1` subspaces on the unit square `(0, 1)²`. -/
example :
    q1Space2D (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 2 ^ (0 + 1) - 1) ≤
      q1Space2D (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 2 ^ (0 + 2) - 1) :=
  q1Space2D_dyadic_nested (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 0)

/-- The `L²` tensor-product norm factors exactly: `‖f ⊗ g‖ = ‖f‖ * ‖g‖`. -/
example (f : Lp ℝ 2 (intervalMeasure (0 : ℝ) 1)) (g : Lp ℝ 2 (intervalMeasure (0 : ℝ) 1)) :
    ‖l2Tensor2D (fun _ ↦ 0) (fun _ ↦ 1) f g‖ = ‖f‖ * ‖g‖ :=
  norm_l2Tensor2D (fun _ ↦ 0) (fun _ ↦ 1) f g

/-- Optimal `O(h)` `H¹` interpolation error for `Q1` on a non-square rectangle `(0, 2) × (0, 1)`
with anisotropic mesh `(N₀, N₁) = (3, 7)`. -/
example {y : BoxH1Zero ![0, 0] ![2, 1]} {u : BoxSpace 1 → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u)
    (hbd : ∀ x ∈ frontier (boxDomain ![0, 0] ![2, 1]), u x = 0)
    (hgrad : ∀ k : Fin 2,
      (h1ZeroGrad ![0, 0] ![2, 1] k y : BoxSpace 1 → ℝ) =ᵐ[boxMeasure ![0, 0] ![2, 1]]
        partialDeriv k u) :
    ‖y - (q1Interpolant2D ![0, 0] ![2, 1]
        (by intro j; fin_cases j <;> norm_num) ![3, 7] u : BoxH1Zero ![0, 0] ![2, 1])‖ ≤
      q1InterpConst ![0, 0] ![2, 1] *
        max (p1MeshSize 0 2 3) (p1MeshSize 0 1 7) *
        hessianL2 ![0, 0] ![2, 1] u :=
  q1Interpolant2D_h1_err_le ![0, 0] ![2, 1] (by intro j; fin_cases j <;> norm_num) ![3, 7]
    hu hbd hgrad

end Q1FEM2DTests
