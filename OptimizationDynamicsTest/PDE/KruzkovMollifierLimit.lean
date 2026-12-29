/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit

/-!
# Regression tests for the Kružkov mollifier limit and time-cutoff passage

Exercises `hasDerivAt_biweightBump`, `integral_biweightBump_eq_one`, `integral_mollifier_eq_one`,
`doubled_test_time_deriv_add`, `doubled_test_space_deriv_add`,
`integral_neg_smoothRampDeriv_eq_one`, and `linear_advection_cone_contraction_check`.
-/

open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovMollifierLimitTests

/-- Exact unit mass of `mollifier (1 / 4)` on `[-1 / 4, 1 / 4]` and of `-smoothRampDeriv (1 / 2)`
on `[0, 1 / 2]`. -/
example :
    ∫ r in (-(1 / 4 : ℝ))..(1 / 4), mollifier (1 / 4) r = 1 ∧
    ∫ s in (0 : ℝ)..(1 / 2), (-smoothRampDeriv (1 / 2) s) = 1 :=
  ⟨integral_mollifier_eq_one (by norm_num), integral_neg_smoothRampDeriv_eq_one (by norm_num)⟩

/-- Exact linear-advection cone cancellation for `f(u) = -5 u` (`L = 5`). -/
example (t x u v : ℝ) :
    let a := x - 0 - 1 - |(-5 : ℝ)| * (2 - t)
    let b := 0 - x - 1 - |(-5 : ℝ)| * (2 - t)
    let βt := |(-5 : ℝ)| * smoothRampDeriv 1 a * smoothRamp 1 b +
      |(-5 : ℝ)| * smoothRamp 1 a * smoothRampDeriv 1 b
    let βx := smoothRampDeriv 1 a * smoothRamp 1 b -
      smoothRamp 1 a * smoothRampDeriv 1 b
    kruzkovEntropy v u * βt + kruzkovEntropyFlux (fun z ↦ -5 * z) v u * βx ≤ 0 :=
  (linear_advection_cone_contraction_check (-5) 0 1 2 1 t x u v one_pos).2

end KruzkovMollifierLimitTests
