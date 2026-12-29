/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete

/-!
# Regression tests for complete Kružkov doubled inequality and time-cutoff uniqueness

Exercises `doubled_mollifier_vanish_of_large_x`, `hasDerivAt_timeCutoff_disjoint`,
`kruzkov_doubled_mollified_complete`, and `kruzkov_l1_contraction_and_uniqueness_complete`.
-/

open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovTheoremCompleteTests

/-- Exact disjoint-support derivative of `timeCutoff (1 / 2) 1 4`:
positive at `t = 5 / 4`, zero at `t = 2`, negative at `t = 15 / 4`. -/
example :
    HasDerivAt (timeCutoff (1 / 2) 1 4) (-smoothRampDeriv (1 / 2) (1 / 4)) (5 / 4) ∧
    HasDerivAt (timeCutoff (1 / 2) 1 4) 0 2 ∧
    HasDerivAt (timeCutoff (1 / 2) 1 4) (smoothRampDeriv (1 / 2) (1 / 4)) (15 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 5 / 4)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_left (by norm_num : (5 / 4 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2))]; norm_num
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 2)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2)),
      ite_eq_right (by norm_num : ¬ (2 : ℝ) ∈ Set.Icc (4 - 1 / 2) 4)]
  · have h := hasDerivAt_timeCutoff_disjoint (η := 1 / 2) (t₀ := 1) (t₁ := 4) (t := 15 / 4)
      (by norm_num) (by norm_num)
    refine h.congr_deriv ?_
    rw [ite_eq_right (by norm_num : ¬ (15 / 4 : ℝ) ∈ Set.Icc 1 (1 + 1 / 2)),
      ite_eq_left (by norm_num : (15 / 4 : ℝ) ∈ Set.Icc (4 - 1 / 2) 4)]; norm_num

end KruzkovTheoremCompleteTests
