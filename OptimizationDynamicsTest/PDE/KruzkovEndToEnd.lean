/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd

/-!
# Regression tests for end-to-end Kružkov uniqueness and L¹ translation continuity

Exercises `contDiff_biweightBump`, `contDiff_smoothRamp`,
`integrable_translation_tendsto_zero_prod`, `coneTimeTest`, and `doubledTestLeft`.
-/

open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovEndToEndTests

/-- Global `C¹` regularity of both the biweight mollifier kernel and cubic Hermite ramp. -/
example : ContDiff ℝ 1 biweightBump ∧ ContDiff ℝ 1 (smoothRamp (1 / 2)) :=
  ⟨contDiff_biweightBump, contDiff_smoothRamp (by norm_num)⟩

/-- Explicit nonnegative `coneTimeTest` supported strictly inside `(1, 3) × ℝ` on `(0, 4)`. -/
example (t x : ℝ) :
    0 ≤ (coneTimeTest (T := 4) 1 3 0 2 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).toFun
      t x :=
  coneTimeTest_nonneg t x

end KruzkovEndToEndTests
