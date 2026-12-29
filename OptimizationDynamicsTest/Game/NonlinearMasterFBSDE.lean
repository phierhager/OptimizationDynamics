/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.NonlinearMasterFBSDE

/-!
# Tests for Genuinely Nonlinear (Non-LQ) Monotone Master FBSDE

Concrete smoke tests:
1. `satSin x = x + (1/2) * sin x` is strictly non-affine (genuinely non-LQ).
2. Unconditional existence & uniqueness of the 2D, 3-Brownian nonlinear master FBSDE starting at
   constant `x₀` on canonical Wiener space!
-/

@[expose] public section

namespace OptimizationDynamics.Test.NonlinearMasterFBSDE

open OptimizationDynamics.NonlinearMasterFBSDE
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open scoped NNReal

/-- `satSin` is genuinely non-affine (not LQ). -/
theorem test_satSin_non_lq : ¬ ∃ a b : ℝ, ∀ x : ℝ, satSin x = a * x + b :=
  satSin_not_affine

/-- Unconditional existence of the 2D nonlinear coupled master FBSDE driven by 3D Brownian motion
starting from any constant vector `c : MultiState 2`. -/
theorem nonlinear_2d_3bm_exists (T : ℝ≥0) (c : MultiState 2) :
    let D := nonlinearMasterData 3 2 T
    ∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener 3)
        T D.b D.f D.σ D.g (fun _ ↦ c) X Y Z bP fP σP Y₀ :=
  (nonlinearMaster_existsUnique_multiWiener 3 2 (T := T)
    MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c)).1

end OptimizationDynamics.Test.NonlinearMasterFBSDE
