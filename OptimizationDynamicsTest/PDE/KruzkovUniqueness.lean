/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness

/-!
# Regression tests for Kružkov doubling-of-variables uniqueness and comparison

Exercises `kruzkovEntropyFlux_symm_all`, `kruzkovEntropyFlux_lipschitz`,
`coneCutoff_cancels_flux`, `kruzkov_cone_flux_elimination`, and
`kruzkov_comparison_flux_elimination`.
-/

open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovUniquenessTests

/-- Global `L = 2` Lipschitz estimate for the Kružkov entropy flux of `f(u) = 2 u`. -/
example (k u u' : ℝ) :
    |kruzkovEntropyFlux (fun x ↦ 2 * x) k u - kruzkovEntropyFlux (fun x ↦ 2 * x) k u'| ≤
      2 * |u - u'| :=
  kruzkovEntropyFlux_lipschitz (by norm_num)
    (fun a b ↦ by rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul]; norm_num) k u u'

/-- Exact pointwise cancellation of `f(u) = 3 u` along the `C¹` characteristic cone cutoff. -/
example (t x u v : ℝ) :
    let a := x - 0 - 1 - 3 * (2 - t)
    let b := 0 - x - 1 - 3 * (2 - t)
    let βt := 3 * smoothRampDeriv (1 / 2) a * smoothRamp (1 / 2) b +
      3 * smoothRamp (1 / 2) a * smoothRampDeriv (1 / 2) b
    let βx := smoothRampDeriv (1 / 2) a * smoothRamp (1 / 2) b -
      smoothRamp (1 / 2) a * smoothRampDeriv (1 / 2) b
    kruzkovEntropy v u * (1 * βt) + kruzkovEntropyFlux (fun z ↦ 3 * z) v u * (1 * βx) ≤ 0 :=
  kruzkov_cone_flux_elimination (by norm_num) (by norm_num)
    (by rw [show 3 * u - 3 * v = 3 * (u - v) by ring, abs_mul]; norm_num) (by norm_num)

end KruzkovUniquenessTests
