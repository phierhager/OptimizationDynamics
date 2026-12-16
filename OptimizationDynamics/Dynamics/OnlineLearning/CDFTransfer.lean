/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarPerturbation
import Mathlib.Algebra.BigOperators.Module

/-!
# Finite CDF error and spatial variation

This is the classical summation-by-parts/discrepancy bound, not a new
minimax theorem. It supplies a formal precision-transfer component for the
ordered scalar learner. No density or absence-of-atoms assumption is used.

The general action-space theorem applies to any two equal-mass vectors on
`n+1` ordered actions. The final theorem also compares the actual recursive
finite-law expected regret in the two-action scalar-FPL model.
The spectral upper regret guarantee and the Python programs are not thereby
formally verified; see `docs/research/external_arithmetic.md`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.CDFTransfer

/-- Cumulative mass through ordered action `k`, including ties. -/
noncomputable def cumulativeMass (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), a i

/-- Spatial variation on the first `n+1` ordered action losses. -/
noncomputable def spatialVariation (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, |g i - g (i + 1)|

/-- Classical finite discrepancy/variation transfer. Probability normalization
is a special case of equal total mass. Nonnegativity is not needed for this
stronger algebraic statement. -/
theorem abs_expectedLoss_sub_le (p q g : ℕ → ℝ) (n : ℕ) (D : ℝ)
    (hmass : (∑ i ∈ range (n + 1), p i) = ∑ i ∈ range (n + 1), q i)
    (hCDF : ∀ i < n, |cumulativeMass p i - cumulativeMass q i| ≤ D) :
    |(∑ i ∈ range (n + 1), p i * g i) - (∑ i ∈ range (n + 1), q i * g i)| ≤
      D * spatialVariation g n := by
  let a := fun i ↦ p i - q i
  have ha : (∑ i ∈ range (n + 1), a i) = 0 := by
    simp only [a, sum_sub_distrib, hmass, sub_self]
  have hparts := Finset.sum_range_by_parts' a g (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul, ha, zero_mul, zero_sub] at hparts
  have hdiff :
      (∑ i ∈ range (n + 1), p i * g i) - (∑ i ∈ range (n + 1), q i * g i) =
        ∑ i ∈ range (n + 1), a i * g i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [a]
    ring
  rw [hdiff, hparts, abs_neg]
  calc
    |∑ i ∈ range n, (∑ j ∈ range (i + 1), a j) * (g (i + 1) - g i)| ≤
        ∑ i ∈ range n, |(∑ j ∈ range (i + 1), a j) * (g (i + 1) - g i)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range n, |∑ j ∈ range (i + 1), a j| * |g (i + 1) - g i| := by
      simp_rw [abs_mul]
    _ ≤ ∑ i ∈ range n, D * |g (i + 1) - g i| := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa [a, cumulativeMass, sum_sub_distrib] using hCDF i (mem_range.mp hi)
    _ = D * spatialVariation g n := by simp_rw [spatialVariation, mul_sum, abs_sub_comm]

/-- The same comparator cancels in a regret comparison. This finite-time form
allows a different CDF error budget and spatial variation in every round. -/
theorem abs_cumulativeLoss_sub_le {τ : Type*} [Fintype τ]
    (p q g : τ → ℕ → ℝ) (n : ℕ) (D : τ → ℝ)
    (hmass : ∀ t, (∑ i ∈ range (n + 1), p t i) = ∑ i ∈ range (n + 1), q t i)
    (hCDF : ∀ t i, i < n → |cumulativeMass (p t) i - cumulativeMass (q t) i| ≤ D t) :
    |(∑ t, ∑ i ∈ range (n + 1), p t i * g t i) -
      (∑ t, ∑ i ∈ range (n + 1), q t i * g t i)| ≤
        ∑ t, D t * spatialVariation (g t) n := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun t _ ↦ abs_expectedLoss_sub_le (p t) (q t) (g t) n (D t)
    (hmass t) (hCDF t)

open ScalarPerturbation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem endpoint_difference (d : ℝ) : max (-d) 0 - max d 0 = -d := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd, max_eq_right (by linarith : -d ≤ 0)]
    ring
  · rw [max_eq_right (le_of_not_ge hd), max_eq_left (by linarith : 0 ≤ -d)]
    ring

/-- A CDF discrepancy bound controls actual one-round finite-law loss. -/
theorem abs_roundLoss_sub_le (w z : ι → ℝ) (v u : κ → ℝ) (D η s d : ℝ)
    (hCDF : ∀ r, |cdf w z r - cdf v u r| ≤ D) :
    |roundLoss w z η s d - roundLoss v u η s d| ≤ D * |d| := by
  have hid : roundLoss w z η s d - roundLoss v u η s d =
      (cdf w z (η * s) - cdf v u (η * s)) * (max (-d) 0 - max d 0) := by
    unfold roundLoss
    ring
  rw [hid, endpoint_difference, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right (hCDF _) (abs_nonneg _)

/-- Uniform scalar-law CDF error transfers through the actual recursive
finite-law regret model on any oblivious signed loss list. -/
theorem abs_expectedRegret_sub_le (w z : ι → ℝ) (v u : κ → ℝ) (D η : ℝ)
    (hCDF : ∀ r, |cdf w z r - cdf v u r| ≤ D) (ds : List ℝ) :
    |expectedRegret w z η ds - expectedRegret v u η ds| ≤
      D * (ds.map fun d ↦ |d|).sum := by
  have h (s : ℝ) (as : List ℝ) :
      |expectedLossFrom w z η s as - expectedLossFrom v u η s as| ≤
        D * (as.map fun d ↦ |d|).sum := by
    induction as generalizing s with
    | nil => simp [expectedLossFrom]
    | cons d as ih =>
      simp only [expectedLossFrom, List.map_cons, List.sum_cons]
      calc
        |roundLoss w z η s d + expectedLossFrom w z η (s + d) as -
          (roundLoss v u η s d + expectedLossFrom v u η (s + d) as)| =
            |(roundLoss w z η s d - roundLoss v u η s d) +
              (expectedLossFrom w z η (s + d) as - expectedLossFrom v u η (s + d) as)| := by
          congr 1
          ring
        _ ≤ |roundLoss w z η s d - roundLoss v u η s d| +
            |expectedLossFrom w z η (s + d) as - expectedLossFrom v u η (s + d) as| :=
          abs_add_le _ _
        _ ≤ D * |d| + D * (as.map fun d ↦ |d|).sum :=
          add_le_add (abs_roundLoss_sub_le w z v u D η s d hCDF) (ih _)
        _ = D * (|d| + (as.map fun d ↦ |d|).sum) := by ring
  unfold expectedRegret
  simpa only [sub_sub_sub_cancel_right] using h 0 ds

end OptimizationDynamics.CDFTransfer
