/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.OnlineLearning.ExpertComparisons
import Mathlib.Order.Fin.Basic

/-! Opposite tie endpoints and the actual counterfactual unit-window cut. -/

open OptimizationDynamics.ExpertComparisons

example (d : ℤ) : pairOrder (fun _ : Fin 2 ↦ (0 : ℝ)) 0 1 d ↔ d < 1 := by
  apply integer_cut
  · norm_num [pairOrder, Prod.Lex.toLex_lt_toLex]
  · norm_num [pairOrder, Prod.Lex.toLex_lt_toLex]

example (d : ℤ) : pairOrder (fun _ : Fin 2 ↦ (0 : ℝ)) 1 0 d ↔ d < 0 := by
  apply integer_cut
  · norm_num [pairOrder, Prod.Lex.toLex_lt_toLex]
  · norm_num [pairOrder, Prod.Lex.toLex_lt_toLex]

example (D : Fin 2 → ℤ) :
    score (fun _ ↦ 0) D 1 < score (fun _ ↦ 0) D 0 ↔ D 1 - D 0 < 0 := by
  have h := cut_of_unit_window (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 0)
    (a := 1) (j := 1) (k := 0) (v := -1) (by decide)
    (by norm_num [score, Prod.Lex.toLex_le_toLex])
    (by norm_num [score, Prod.Lex.toLex_le_toLex])
    (by norm_num [score, Prod.Lex.toLex_lt_toLex]) D
  simpa using h
