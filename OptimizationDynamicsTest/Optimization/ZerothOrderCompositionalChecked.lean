/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.CompositionalSGDStrong
import OptimizationDynamics.Convergence.StochasticOptimization.ZerothOrder

/-!
# Regression checks for Section 8 zeroth-order (`8.21`) and compositional (`8.22`) optimization

Concrete non-vacuous witnesses and `#print axioms` checks for all 15 `@[main_result]` theorems
and core structural results across `ZerothOrderGaussian`, `ZerothOrder`, `CompositionalSGD`,
and `CompositionalSGDStrong`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamicsTest.ZerothOrderCompositionalChecked

open OptimizationDynamics OptimizationDynamics.StochasticOptimization

/-- Concrete `stdGaussianVec 3` isotropic smoothing witness (`C₂ = 5`, `M₄ = 15`, `M₆ = 105`). -/
example : IsotropicSmoothing (stdGaussianVec 3)
    ((3 : ℝ) * Real.sqrt ((3 : ℝ) + 2))
    ((3 : ℝ) * ((3 : ℝ) + 2))
    ((3 : ℝ) * ((3 : ℝ) + 2) * ((3 : ℝ) + 4))
    ((3 : ℝ) + 2) :=
  isotropicSmoothing_stdGaussianVec 3

/-- Concrete smoothing accuracy witness on `ℝ^2` for a constant smooth objective. -/
example (μ : ℝ) (x : Euc 2) :
    |smoothedObj (stdGaussianVec 2) (fun _ ↦ (1 : ℝ)) μ x - 1| ≤
      (μ ^ 2 * (0 : ℝ≥0) / 2) * (2 : ℝ) := by
  refine zo_smoothed_approx_le (isotropicSmoothing_stdGaussianVec 2)
    (F := fun _ ↦ 0) (L := 0) (fun z ↦ ?_) (LipschitzWith.const' 0) μ x
  simpa using hasFDerivAt_const (1 : ℝ) z

/-- Concrete dimension-free directional smoothing bias witness on `ℝ^2`. -/
example :
    |(((fun _ : Euc 2 ↦ (0 : ℝ)) (0 + (1 : ℝ) • EuclideanSpace.single 0 1) -
        (fun _ : Euc 2 ↦ (0 : ℝ)) (0 - (1 : ℝ) • EuclideanSpace.single 0 1)) / (2 * 1)) -
      ⟪(0 : Euc 2), EuclideanSpace.single 0 1⟫_ℝ| ≤ |(1 : ℝ)| * (0 : ℝ≥0) / 2 := by
  refine zo_directional_bias_le (f := fun _ : Euc 2 ↦ (0 : ℝ)) (F := fun _ ↦ 0) (L := 0)
    (fun z ↦ by simpa using hasFDerivAt_const (0 : ℝ) z)
    (LipschitzWith.const' 0) one_ne_zero 0 (EuclideanSpace.single 0 1) ?_
  simp

/-- Concrete Hilbert-space SCGD composition witness (`g = id`, `f = 0`). -/
example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∀ x : H, HasFDerivAt (fun z : H ↦ (fun _ : H ↦ (0 : ℝ)) (id z))
      (innerSL ℝ ((ContinuousLinearMap.id ℝ H).adjoint 0)) x := by
  have h := scgd_smooth_composition_lipschitz (E₁ := H) (E₂ := H)
    (g := id) (Dg := fun _ ↦ ContinuousLinearMap.id ℝ H)
    (f := fun _ ↦ (0 : ℝ)) (gradf := fun _ ↦ 0)
    (Cg := 1) (Cf := 0) (Lg := 0) (Lf := 0) zero_le_one le_rfl
    (fun x ↦ hasFDerivAt_id x)
    (fun _ ↦ ContinuousLinearMap.norm_id_le)
    (LipschitzWith.const' _)
    (fun y ↦ by simpa using hasFDerivAt_const (0 : ℝ) y)
    (fun _ ↦ by simp)
    (LipschitzWith.const' 0)
  exact h.1

/-! ### Axiom audit for all 15 `@[main_result]` theorems and 3 structural builders -/

#print axioms isotropicSmoothing_stdGaussianVec

#print axioms isotropicSmoothing_of_scaled_sphere

#print axioms scgd_smooth_composition_lipschitz

#print axioms zo_gaussian_stein_unbiased

#print axioms zo_smoothed_approx_le

#print axioms zo_directional_bias_le

#print axioms zo_two_point_bias_le

#print axioms zo_two_point_second_moment_le

#print axioms zo_nonconvex_expected_gradient_sq_le

#print axioms zo_nonconvex_noisy_expected_gradient_sq_le

#print axioms zo_convex_ergodic_expected_objective_gap_le

#print axioms scgd_tracking_error_one_step_le

#print axioms scgd_nonconvex_expected_gradient_sq_le

#print axioms scgd_nonconvex_inv_fourth_root_expected_gradient_sq_le

#print axioms scgd_convex_ergodic_expected_objective_gap_le

#print axioms scgd_convex_inv_fourth_root_expected_objective_gap_le

#print axioms scgd_strongly_convex_const_step_mean_square_le

#print axioms scgd_strongly_convex_diminishing_mean_square_le

end OptimizationDynamicsTest.ZerothOrderCompositionalChecked
