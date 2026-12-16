/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarPerturbation

/-!
# One perturbation reused on an oblivious loss sequence

The pathwise model draws a scalar once and reuses it at every round. On a
fixed full-information loss sequence, its weighted expected loss is exactly
the marginal-CDF model. This is the classical linearity-of-expectation
argument for one-time FPL; it requires neither fresh randomness nor independent
actions. The list of losses here is fixed independently of the sampled site.
The statement does not extend to an adaptively selected loss list.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

/-- Cumulative loss with a single scalar perturbation, from signed state `s`. -/
noncomputable def pathLossFrom (z η : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | s, d :: ds =>
      (if z ≤ η * s then max (-d) 0 else max d 0) + pathLossFrom z η (s + d) ds

/-- External regret of the trajectory determined by one sampled scalar. -/
noncomputable def pathRegret (z η : ℝ) (ds : List ℝ) : ℝ :=
  pathLossFrom z η 0 ds - min (leftTotal ds) (rightTotal ds)

/-- Exact two-endpoint comparator accounting from the actual total loss mass. -/
theorem pathRegret_eq_loss_abs (z η : ℝ) (ds : List ℝ) (mass : ℝ)
    (hmass : leftTotal ds + rightTotal ds = mass) :
    pathRegret z η ds = pathLossFrom z η 0 ds - mass / 2 + |ds.sum| / 2 := by
  have hd := rightTotal_sub_leftTotal ds
  by_cases hle : leftTotal ds ≤ rightTotal ds
  · have hs : 0 ≤ ds.sum := by linarith
    simp only [pathRegret, min_eq_left hle, abs_of_nonneg hs]
    linarith
  · have hs : ds.sum ≤ 0 := by linarith
    simp only [pathRegret, min_eq_right (le_of_not_ge hle), abs_of_nonpos hs]
    linarith

/-- A fixed sequence has the same expected loss with fresh or shared draws. -/
theorem expectedLossFrom_eq_sum_pathLossFrom (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (η s : ℝ) (ds : List ℝ) :
    expectedLossFrom w z η s ds = ∑ i, w i * pathLossFrom (z i) η s ds := by
  induction ds generalizing s with
  | nil => simp [expectedLossFrom, pathLossFrom]
  | cons d ds ih =>
    simp only [expectedLossFrom, pathLossFrom, mul_add, sum_add_distrib]
    rw [roundLoss_eq_sum w z hw, ih]

/-- In particular, reusing a single draw preserves expected external regret. -/
theorem expectedRegret_eq_sum_pathRegret (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (η : ℝ) (ds : List ℝ) :
    expectedRegret w z η ds = ∑ i, w i * pathRegret (z i) η ds := by
  simp only [expectedRegret, pathRegret, mul_sub, sum_sub_distrib,
    ← sum_mul, hw.2, one_mul]
  rw [expectedLossFrom_eq_sum_pathLossFrom w z hw]

end OptimizationDynamics.ScalarPerturbation
