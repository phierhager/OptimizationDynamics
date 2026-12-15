/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSum
import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Shapley value iteration

Convergence and a computable residual error bound for finite discounted mixed-action
zero-sum stochastic games. The target is the constructed unique Shapley fixed point.
-/

public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteZeroSumGame

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (G : FiniteZeroSumGame S A B)

/-- Shapley value iteration converges to the unique discounted fixed point. See [shapley1953],
specialized to finite state and action types and a constant discount factor. -/
@[main_result, cite shapley1953 "Successive approximation of the stochastic-game value"
  (relation := specializes),
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "geometric with factor discount")]
theorem shapley_last_iterate_convergence (v : S → ℝ) :
    Tendsto (fun n ↦ G.shapleyOperator^[n] v) atTop (𝓝 G.value) :=
  G.shapleyOperator_contracting.tendsto_iterate_fixedPoint v

/-- A Shapley residual bounds the supremum-norm error to the unique game fixed point. -/
@[folklore,
  convergence (problem := discountedStochasticGame) (algorithm := valueIteration)
    (mode := lastIterate) (rate := "Bellman residual / (1 - discount)")]
theorem shapley_error_le_residual (v : S → ℝ) :
    ‖v - G.value‖ ≤ ‖v - G.shapleyOperator v‖ / (1 - G.jointModel.discount) := by
  simpa only [dist_eq_norm, value] using G.shapleyOperator_contracting.dist_fixedPoint_le v

end OptimizationDynamics.FiniteZeroSumGame
