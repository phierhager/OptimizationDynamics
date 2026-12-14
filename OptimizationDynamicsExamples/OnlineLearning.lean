/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OnlineLearning

/-! # Hedge keeps equal weights on two equally performing experts -/

open OptimizationDynamics OptimizationDynamics.OnlineLearning

example (n : ℕ) (i : Fin 2) : hedgeIterate 1 (fun _ _ ↦ 0) n i = 1 / 2 := by
  norm_num [hedgeIterate, hedge, hedgeWeight, Fin.sum_univ_two]

example (n : ℕ) : hedgeIterate 1 (fun _ (_ : Fin 2) ↦ 0) n ∈ simplex (Fin 2) :=
  hedge_mem_simplex 1 (fun _ _ ↦ 0) n
