/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.OrderedProx
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! An actual two-pool inversion, repair, and certified objective-error bound. -/

open OptimizationDynamics Precision OrderedSimplex

example : logitGap (13 / 50) (13 / 32) + logitGap (3 / 10) (13 / 32) ≤ 65 / 8192 := by
  have h := orderedProx_logit_error_le (ι := Fin 2) (fun _ ↦ 1)
    ![13 / 50, 3 / 10] ![1 / 2, 5 / 16] ![13 / 32, 13 / 32] ![1, 4]
    (by intro i; norm_num)
    (by intro i; fin_cases i <;> norm_num [bitScale])
    (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two, bitScale] at h ⊢
  exact h
