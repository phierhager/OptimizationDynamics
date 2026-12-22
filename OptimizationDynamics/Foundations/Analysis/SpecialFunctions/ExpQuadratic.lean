/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A quadratic bound for the exponential
-/

public section

namespace OptimizationDynamics

/-- The second-order upper bound for `exp(-t)` on the nonnegative axis. -/
theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let q := fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hq (s : ℝ) : HasDerivAt q (-1 + s + Real.exp (-s)) s := by
    convert ((((hasDerivAt_id' s).const_sub 1).add
      ((hasDerivAt_pow 2 s).div_const 2)).sub (hasDerivAt_id' s).neg.exp) using 1
    norm_num
  have hm := monotone_of_deriv_nonneg (fun s ↦ (hq s).differentiableAt) fun s ↦ by
    rw [(hq s).deriv]
    linarith [Real.add_one_le_exp (-s)]
  have h := hm ht
  norm_num [q] at h
  linarith

end OptimizationDynamics
