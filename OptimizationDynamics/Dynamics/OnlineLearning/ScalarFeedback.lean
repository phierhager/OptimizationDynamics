/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.SharedPerturbation

/-!
# Two-round scalar FPL with causal action feedback

The first signed loss is fixed before the first action. The second signed
loss has one value after observing left and another after observing right.
The same scalar is used in both rounds. The definition evaluates the actual
path for each scalar before taking its weighted expectation. It does not
apply a fixed-list marginal identity to an adaptive loss list.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

/-- Actual expected learner loss of a two-round causal strategy. The second
choice depends only on the first action, with the usual left tie rule. -/
noncomputable def feedbackPairLoss (w z : ι → ℝ) (η s first afterLeft afterRight : ℝ) : ℝ :=
  ∑ i, w i * pathLossFrom (z i) η s
    [first, if z i ≤ η * s then afterLeft else afterRight]

end OptimizationDynamics.ScalarPerturbation
