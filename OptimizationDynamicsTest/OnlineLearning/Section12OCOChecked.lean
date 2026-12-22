/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.OnlineConvexOpt
import OptimizationDynamics.Convergence.OnlineLearning.DynamicRegret
import OptimizationDynamics.Convergence.OnlineLearning.AdaptiveRegret

/-!
# Verification and Axiom Checks for `12.01`, `12.02`, and `12.03`

Concrete instantiations and `#print axioms` checks for all 13 `@[main_result]` declarations in
`OnlineConvexOpt`, `DynamicRegret`, and `AdaptiveRegret`.
-/

namespace OptimizationDynamicsTest.Section12OCOChecked

open Finset OptimizationDynamics.OnlineLearning

/-! ## Concrete instantiations -/

/-- `pathLength` of a constant sequence vanishes identically. -/
example : pathLength (fun _ : ℕ ↦ (3 : ℝ)) 10 = 0 :=
  pathLength_const 3 10

/-- Concrete strongly convex dynamic tracking bound on `ℝ` (`ρ = 1/2`, `L = 1`, `u = 0`). -/
example :
    ∑ t ∈ range 5, ((((1 / 2 : ℝ) ^ t) : ℝ) - 0) ≤
      (1 / (1 - (1 / 2 : ℝ))) * (‖(1 : ℝ) - 0‖ + pathLength (fun _ ↦ (0 : ℝ)) 5) :=
  ogd_strongly_convex_dynamic_regret_le (f := fun _ x ↦ x)
    (x := fun t ↦ (1 / 2 : ℝ) ^ t) (u := fun _ ↦ 0)
    (ρ := 1 / 2) (L := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ by
      simp only [sub_zero, pow_succ', Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
      rw [abs_of_nonneg (by positivity)])
    (fun t ↦ by
      simp only [sub_zero, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
      exact le_rfl)
    5

/-- Harmonic sum check at `T = 4`. -/
example : ∑ t ∈ range 4, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log 4 :=
  harmonic_sum_le_one_add_log (by decide)

/-! ## Axiom checks for all 13 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.OnlineLearning.ogd_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ogd_sqrt_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ogd_strongly_convex_log_regret_le
#print axioms OptimizationDynamics.OnlineLearning.omd_regret_le
#print axioms OptimizationDynamics.OnlineLearning.omd_sqrt_regret_le

#print axioms OptimizationDynamics.OnlineLearning.ogd_dynamic_regret_le
#print axioms OptimizationDynamics.OnlineLearning.ogd_dynamic_regret_sqrt_le
#print axioms OptimizationDynamics.OnlineLearning.ogd_strongly_convex_dynamic_regret_le
#print axioms OptimizationDynamics.OnlineLearning.omd_dynamic_regret_le

#print axioms OptimizationDynamics.OnlineLearning.flh_adaptive_regret_le
#print axioms OptimizationDynamics.OnlineLearning.flh_adaptive_regret_sqrt_le
#print axioms OptimizationDynamics.OnlineLearning.flh_ogd_hilbert_adaptive_regret_le
#print axioms OptimizationDynamics.OnlineLearning.strongly_adaptive_interval_regret_of_partition

end OptimizationDynamicsTest.Section12OCOChecked
