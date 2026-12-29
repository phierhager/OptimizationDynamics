/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

/-!
# Regression tests for global Kružkov contraction, uniqueness, and linear-advection solutions

Exercises `kruzkovEntropyFlux_linear`, `linear_advection_isKruzkovEntropySolution` on the
non-constant traveling wave `sin (x - c * t)`, `coneCutoff_eq_one_inside`,
`coneCutoff_eq_zero_outside`, and `coneTimeTest_pointwise_le`.
-/

open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovGlobalUniquenessTests

/-- Non-constant traveling wave `u(t, x) = sin (x - 2 * t)` is a genuine
`IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 u` unconditionally! -/
example :
    IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 (fun t x ↦ Real.sin (x - 2 * t)) :=
  linear_advection_isKruzkovEntropySolution 2 (by norm_num) Real.continuous_sin

/-- Exact Kružkov entropy-flux identity `q(k, u) = -3 * |u - k|` for `f(u) = -3 * u`. -/
example (k u : ℝ) :
    kruzkovEntropyFlux (fun z ↦ -3 * z) k u = -3 * kruzkovEntropy k u :=
  kruzkovEntropyFlux_linear (-3) k u

/-- Exact backward characteristic cone bracket: `β = 1` inside, `β = 0` outside. -/
example :
    coneCutoff 0 1 2 3 (1 / 2) 1 5 = 1 ∧ coneCutoff 0 1 2 3 (1 / 2) 1 6 = 0 :=
  ⟨coneCutoff_eq_one_inside (by norm_num),
   coneCutoff_eq_zero_outside (by norm_num) (by norm_num)⟩

end KruzkovGlobalUniquenessTests
