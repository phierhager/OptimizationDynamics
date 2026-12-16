/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Additive coordinate and edge-precision budgets

The placed-tensor applications are motivated by [openai2026a] and
[openai2026b]. These references concern the geometric model.

This is generic certificate composition. Mean-width stability under paired
coordinate errors and convex-path enumeration are proved in the research note,
not imported as formal geometric theorems here.
-/

@[expose] public section

namespace OptimizationDynamics.MeanWidthBudget

/-- A simultaneous coordinate error `delta` and polygon edge margin `gamma`
turn an integer-path certificate into an additive approximation. -/
@[main_result, folklore]
theorem coordinate_selection_certificate {ι : Type*} (truth rounded : ι → ℝ)
    (lower delta gamma epsilon : ℝ) (chosen : ι)
    (hcoordinate : ∀ i, |truth i - rounded i| ≤ delta)
    (hdual : ∀ i, lower ≤ rounded i)
    (hchosen : rounded chosen ≤ lower + gamma)
    (hbudget : 2 * delta + gamma ≤ epsilon) (competitor : ι) :
    truth chosen ≤ truth competitor + epsilon := by
  have hu := (abs_le.mp (hcoordinate chosen)).2
  have hl := (abs_le.mp (hcoordinate competitor)).1
  have hd := hdual competitor
  linarith

/-- The resulting interval for an optimum has the requested absolute width. -/
@[folklore]
theorem coordinate_interval_width (lower delta gamma epsilon : ℝ)
    (hbudget : 2 * delta + gamma ≤ epsilon) :
    (lower + gamma + delta) - (lower - delta) ≤ epsilon := by
  linarith

end OptimizationDynamics.MeanWidthBudget
