/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Binary log partition and logit error

The ordered-simplex spectral prox uses the binary log partition in each
isotonic block. Its Bregman error is bounded by one eighth of squared logit
error. This is the standard smoothness bound, reused rather than attributed
as new mathematics. The spectral application is in `docs/research/ordered_prox.md`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OrderedSimplex

/-- Binary log partition in natural-log units. -/
noncomputable def logPartition (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

/-- The sigmoid written without a negative exponential. -/
theorem sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid, Real.exp_neg]
  field_simp
  ring

/-- The derivative of the binary log partition is the sigmoid. -/
theorem hasDerivAt_logPartition (x : ℝ) :
    HasDerivAt logPartition (Real.sigmoid x) x := by
  have h := ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  change HasDerivAt (fun y : ℝ ↦ Real.log (1 + Real.exp y)) (Real.sigmoid x) x
  rw [sigmoid_eq_exp_div]
  exact h

/-- Sigmoid has the sharp global Lipschitz constant `1/4`. -/
theorem lipschitzWith_sigmoid_quarter : LipschitzWith (1 / 4) Real.sigmoid := by
  apply lipschitzWith_of_nnnorm_deriv_le differentiable_sigmoid
  intro x
  change ‖deriv Real.sigmoid x‖ ≤ (1 / 4 : ℝ)
  rw [Real.deriv_sigmoid, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
  nlinarith [sq_nonneg (Real.sigmoid x - (1 / 2 : ℝ))]

/-- Binary Fenchel error when the reference score is `truth` and the selected
probability is the sigmoid of `approx`. It equals a Bernoulli KL divergence. -/
noncomputable def logitGap (truth approx : ℝ) : ℝ :=
  logPartition truth - logPartition approx - Real.sigmoid approx * (truth - approx)

/-- Standard smoothness bounds the logit error independently of the size of
either score. This avoids an artificial bounded-score assumption. -/
theorem logitGap_le_sq (truth approx : ℝ) :
    logitGap truth approx ≤ (truth - approx) ^ 2 / 8 := by
  have hF (x : ℝ) (_hx : x ∈ (univ : Set ℝ)) :
      HasFDerivAt logPartition (innerSL ℝ (Real.sigmoid x)) x := by
    apply hasFDerivAt_iff_hasDerivAt.mpr
    simpa using hasDerivAt_logPartition x
  have h := descentLemma (f := logPartition) (F := Real.sigmoid) (L := (1 / 4 : NNReal))
    convex_univ (mem_univ approx) (mem_univ truth) hF
    lipschitzWith_sigmoid_quarter.lipschitzOnWith
  simp only [Real.norm_eq_abs, sq_abs] at h
  unfold logitGap
  norm_num at h
  nlinarith

end OptimizationDynamics.OrderedSimplex
