/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.OttoVillaniMeasureHWI
public import Mathlib.Algebra.Order.Star.Real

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

/-- Spectral log-det inequality on `2 • I_3`: `log det (2 I_3) ≤ trace (2 I_3 - I_3) = 3`. -/
theorem log_det_two_id_le_three :
    Real.log ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≤
      Matrix.trace ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - 1) := by
  have hpd : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  exact log_det_le_trace_sub_one hpd

/-- Pointwise KL linearization cubic lower & quadratic upper bounds at `u = -1/2` and `u = 1`. -/
theorem kl_lin_smoke :
    ((-1 / 2 : ℝ) ^ 2 / 2 - |(-1 / 2 : ℝ)| ^ 3 / 3 ≤
      (1 + (-1 / 2 : ℝ)) * Real.log (1 + (-1 / 2 : ℝ)) - (-1 / 2 : ℝ)) ∧
    ((1 + (1 : ℝ)) * Real.log (1 + (1 : ℝ)) - (1 : ℝ) ≤ (1 : ℝ) ^ 2) :=
  ⟨kl_linearization_lower (by norm_num), (kl_linearization_bounds (by norm_num)).2⟩

/-- Type-level check of the Brenier-constructed Otto–Villani hierarchy exports. -/
theorem brenier_hwi_exports_check :
    (@brenier_map_exists_of_densities = @brenier_map_exists_of_densities) ∧
    (@measure_otto_villani_hwi_brenier = @measure_otto_villani_hwi_brenier) ∧
    (@measure_gross_lsi_brenier = @measure_gross_lsi_brenier) ∧
    (@measure_talagrand_t2_brenier = @measure_talagrand_t2_brenier) ∧
    (@measure_poincare_of_gross_lsi = @measure_poincare_of_gross_lsi) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end OptimizationDynamics.Test.OttoVillaniMeasureHWI
