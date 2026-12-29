/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.OttoVillaniMeasureHWI

/-!
# Tests for Real `d`-D Measure-Space Otto–Villani HWI, Gross LSI, Talagrand `T₂`, and Poincaré

Concrete smoke tests:
1. Simultaneous exact equality of HWI, Gross LSI, and Talagrand `T₂` on 3D shifted Gaussian.
2. Strict pointwise Gibbs inequality: `t * log t - t + 1 > 0` at `t = 2`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.OttoVillaniMeasureHWI

open OptimizationDynamics.OttoVillaniMeasureHWI

/-- Exact simultaneous tightness on `N(m, I_3)` vs. `N(0, I_3)`. -/
theorem gauss_3d_tightness (m : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) * ‖m‖ ^ 2 =
      Real.sqrt (‖m‖ ^ 2) * Real.sqrt (‖m‖ ^ 2) - (1 / 2 : ℝ) * ‖m‖ ^ 2 ∧
    (1 / 2 : ℝ) * ‖m‖ ^ 2 = (1 / (2 * 1 : ℝ)) * ‖m‖ ^ 2 :=
  ⟨(gaussian_d_simultaneous_tightness m).1, (gaussian_d_simultaneous_tightness m).2.1⟩

/-- Strict pointwise Gibbs inequality at `t = 2`. -/
theorem kl_two_pos : 0 < (2 : ℝ) * Real.log 2 - 2 + 1 := by
  have hnn := kl_pointwise_nonneg (t := 2) (by norm_num)
  have hne : (2 : ℝ) * Real.log 2 - 2 + 1 ≠ 0 := by
    intro h0
    have h2 : (2 : ℝ) = 1 := (kl_pointwise_eq_zero_iff (t := 2) (by norm_num)).mp h0
    norm_num at h2
  exact lt_of_le_of_ne hnn (Ne.symm hne)

end OptimizationDynamics.Test.OttoVillaniMeasureHWI
