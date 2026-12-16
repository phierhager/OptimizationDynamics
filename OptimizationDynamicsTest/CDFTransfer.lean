/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.CDFTransfer

/-! Concrete sharp transfer and actual finite-law regret regression examples. -/

public section

open Finset
open scoped BigOperators
open OptimizationDynamics
open CDFTransfer

namespace OptimizationDynamicsTest.CDFTransferExamples

noncomputable def p (i : ℕ) : ℝ := if i = 0 ∨ i = 2 then 1 / 2 else 0
noncomputable def q (i : ℕ) : ℝ := if i = 1 then 1 else 0
noncomputable def g (i : ℕ) : ℝ := if i = 1 then 0 else 1

example :
    |(∑ i ∈ range 3, p i * g i) - (∑ i ∈ range 3, q i * g i)| ≤
      (1 / 2) * spatialVariation g 2 := by
  apply abs_expectedLoss_sub_le p q g 2 (1 / 2)
  · norm_num [p, q, sum_range_succ]
  · intro i hi
    cases i with
    | zero => norm_num [cumulativeMass, p, q, sum_range_succ]
    | succ i =>
      cases i with
      | zero => norm_num [cumulativeMass, p, q, sum_range_succ]
      | succ i =>
        exact (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))).elim

/-- The spatial-variation constant one is attained already on three actions. -/
example :
    |(∑ i ∈ range 3, p i * g i) - (∑ i ∈ range 3, q i * g i)| =
      (1 / 2) * spatialVariation g 2 := by
  norm_num [p, q, g, spatialVariation, sum_range_succ]

open ScalarPerturbation

example :
    |expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 [1] -
      expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 2) 1 [1]| ≤
        1 * (([1] : List ℝ).map fun d ↦ |d|).sum := by
  apply abs_expectedRegret_sub_le
  intro r
  simp only [cdf, Fin.sum_univ_one]
  split_ifs <;> norm_num

example :
    |expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) 1 [1] -
      expectedRegret (fun _ : Fin 1 ↦ 1) (fun _ ↦ 2) 1 [1]| = 1 := by
  norm_num [expectedRegret, expectedLossFrom, roundLoss, cdf, leftTotal, rightTotal]

end OptimizationDynamicsTest.CDFTransferExamples
