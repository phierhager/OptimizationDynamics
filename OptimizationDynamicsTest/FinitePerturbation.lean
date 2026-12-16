/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation
import Mathlib.Data.Fin.VecNotation

/-! Concrete weighted executions and an impossible average-regret promise. -/

open OptimizationDynamics OptimizationDynamics.ScalarPerturbation

example : expectedRegret (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0) 1
    [-(1 / 4), -(1 / 4), 1, -1] = 5 / 4 := by
  norm_num [expectedRegret, expectedLossFrom, roundLoss, cdf, leftTotal, rightTotal,
    Fin.sum_univ_succ]

example : expectedRegret (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ![-1, 1] 1
    [-(1 / 2), -(1 / 2), -(1 / 2), 1, -1, 1, -1, 0] = 7 / 4 := by
  norm_num [expectedRegret, expectedLossFrom, roundLoss, cdf, leftTotal, rightTotal,
    Fin.sum_univ_two]

example {η : ℝ} (hη : 0 < η) :
    ∃ ds : List ℝ, ds.length = 4 ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (1 / 3 : ℝ) ≤ expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) η ds := by
  have hw : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ simplex (Fin 1) := by
    constructor
    · intro i; norm_num
    · norm_num [Fin.sum_univ_succ]
  have h := finite_law_expectedRegret_lower_bound (fun _ : Fin 1 ↦ (1 : ℝ))
    (fun _ ↦ 0) hw hη (k := 1) (by omega)
  norm_num at h
  exact h

example
    (hbound : ∀ ds : List ℝ, ds.length = 4 → (∀ d ∈ ds, |d| ≤ 1) →
      expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 ds ≤ (1 / 4 : ℝ)) : False := by
  have hw : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ simplex (Fin 1) := by
    constructor
    · intro i; norm_num
    · norm_num [Fin.sum_univ_succ]
  have h := support_size_lower_bound (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0) hw
    (η := 1) (by norm_num) (k := 1) (by omega) (ε := (1 / 16 : ℝ)) (by norm_num)
    (by
      intro ds hlen hb
      norm_num at hlen ⊢
      exact hbound ds hlen hb)
  norm_num at h
