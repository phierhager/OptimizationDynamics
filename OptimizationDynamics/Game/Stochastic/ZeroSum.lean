/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MatrixValue
import OptimizationDynamics.DecisionProcess.Finite.Optimality
public import OptimizationDynamics.DecisionProcess.Finite.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted finite zero-sum stochastic games

The controlled process sees joint actions. The minimizing row player pays the common cost,
and the maximizing column player receives it. Mixed actions are independent within each
state. The Shapley operator solves the actual mixed matrix game at each state; it does not
replace mixed minimax by pure min-max or assume a supplied game value.
-/

@[expose] public section

namespace OptimizationDynamics

variable (S A B : Type*) [Fintype S]

/-- One-stage data of a finite discounted zero-sum stochastic game. -/
structure FiniteZeroSumGame where
  /-- Joint-action transition and cost data; central minimization is not used. -/
  jointModel : FiniteMDP S (fun _ ↦ A × B)

namespace FiniteZeroSumGame

variable {S A B} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (G : FiniteZeroSumGame S A B)

/-- Matrix of one-step costs with the supplied continuation vector. -/
def actionMatrix (v : S → ℝ) (s : S) (a : A) (b : B) : ℝ :=
  G.jointModel.actionValue v s (a, b)

/-- Shapley's mixed minimax operator. -/
noncomputable def shapleyOperator (v : S → ℝ) : S → ℝ :=
  fun s ↦ Game.matrixValue (G.actionMatrix v s)

theorem shapleyOperator_mono : Monotone G.shapleyOperator :=
  fun _ _ h s ↦ Game.matrixValue_mono (fun a b ↦ G.jointModel.actionValue_mono h s (a, b))

/-- Shapley's operator contracts by the discount factor. See [shapley1953], the discounted
finite stochastic-game operator, with the minimizing player's cost convention. -/
@[main_result, cite shapley1953 "Discounted stochastic-game operator" (relation := specializes)]
theorem shapleyOperator_contracting :
    ContractingWith G.jointModel.discount G.shapleyOperator := by
  refine ⟨G.jointModel.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg G.jointModel.discount.coe_nonneg (norm_nonneg _))).2
  intro s
  change |Game.matrixValue (G.actionMatrix v s) - Game.matrixValue (G.actionMatrix w s)| ≤ _
  exact Game.abs_matrixValue_sub_le (fun a b ↦ G.jointModel.abs_actionValue_sub_le v w s (a, b))

/-- The unique solution of the discounted Shapley equation. -/
noncomputable def value : S → ℝ :=
  G.shapleyOperator_contracting.fixedPoint G.shapleyOperator

theorem value_fixed : G.shapleyOperator G.value = G.value :=
  G.shapleyOperator_contracting.fixedPoint_isFixedPt

theorem value_unique {v : S → ℝ} (h : G.shapleyOperator v = v) : v = G.value :=
  G.shapleyOperator_contracting.fixedPoint_unique h

/-- A mixed saddle pair of the continuation game at every state. -/
noncomputable def stationarySaddle (s : S) : Game.MatrixSaddle (G.actionMatrix G.value s) :=
  Game.matrixSaddle (G.actionMatrix G.value s)

theorem stationarySaddle_payoff (s : S) :
    Game.matrixPayoff (G.actionMatrix G.value s)
      (G.stationarySaddle s).row.1 (G.stationarySaddle s).col.1 = G.value s := by
  change G.shapleyOperator G.value s = G.value s
  exact congrFun G.value_fixed s

/-- Every state admits minimizing and maximizing mixed actions that verify the Shapley value.
This is the stationary Bellman certificate in [shapley1953]; trajectory-level minimax
against history-dependent opponents is a separate statement. -/
@[main_result, cite shapley1953 "Stationary discounted optimality equations"
  (relation := specializes)]
theorem exists_stationary_bellman_saddle :
    ∃ (p : StationaryPolicy S (fun _ ↦ A)) (q : StationaryPolicy S (fun _ ↦ B)),
      ∀ s, Game.matrixPayoff (G.actionMatrix G.value s) (p s).1 (q s).1 = G.value s ∧
        IsSaddlePointOn (simplex A) (simplex B) (Game.matrixPayoff (G.actionMatrix G.value s))
          (p s).1 (q s).1 := by
  exact ⟨fun s ↦ (G.stationarySaddle s).row, fun s ↦ (G.stationarySaddle s).col,
    fun s ↦ ⟨G.stationarySaddle_payoff s, (G.stationarySaddle s).isSaddle⟩⟩

/-- Independent stationary strategies induce a joint-action Markov policy. -/
def jointPolicy (p : StationaryPolicy S (fun _ ↦ A)) (q : StationaryPolicy S (fun _ ↦ B)) :
    StationaryPolicy S (fun _ ↦ A × B) := fun s ↦ ⟨fun ab ↦ (p s).1 ab.1 * (q s).1 ab.2, by
  refine ⟨fun ab ↦ mul_nonneg ((p s).2.1 ab.1) ((q s).2.1 ab.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, (q s).2.2, mul_one, (p s).2.2]⟩

/-- Discounted cost under a pair of stationary randomized strategies. -/
noncomputable def policyValue (p : StationaryPolicy S (fun _ ↦ A))
    (q : StationaryPolicy S (fun _ ↦ B)) : S → ℝ :=
  G.jointModel.policyValue (jointPolicy p q)

omit [Nonempty A] [Nonempty B] in
theorem policyOperator_jointPolicy (p : StationaryPolicy S (fun _ ↦ A))
    (q : StationaryPolicy S (fun _ ↦ B)) (v : S → ℝ) (s : S) :
    G.jointModel.policyOperator (jointPolicy p q) v s =
      Game.matrixPayoff (G.actionMatrix v s) (p s).1 (q s).1 := by
  simp only [FiniteMDP.policyOperator, jointPolicy, FiniteProbability.expectation,
    Game.matrixPayoff, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, actionMatrix]

/-- Minimizing stationary strategy selected from the Shapley fixed point. -/
noncomputable def minimizingPolicy : StationaryPolicy S (fun _ ↦ A) :=
  fun s ↦ (G.stationarySaddle s).row

/-- Maximizing stationary strategy selected from the Shapley fixed point. -/
noncomputable def maximizingPolicy : StationaryPolicy S (fun _ ↦ B) :=
  fun s ↦ (G.stationarySaddle s).col

/-- The stationary saddle pair attains the constructed Shapley value. -/
theorem policyValue_stationarySaddle :
    G.policyValue G.minimizingPolicy G.maximizingPolicy = G.value := by
  apply (G.jointModel.policyValue_unique _ ?_).symm
  funext s
  rw [G.policyOperator_jointPolicy]
  exact G.stationarySaddle_payoff s

/-- The minimizing stationary strategy guarantees cost at most the Shapley value. -/
theorem policyValue_minimizingPolicy_le (q : StationaryPolicy S (fun _ ↦ B)) :
    G.policyValue G.minimizingPolicy q ≤ G.value := by
  apply G.jointModel.policyValue_le_of_supersolution
  intro s
  rw [G.policyOperator_jointPolicy]
  exact ((G.stationarySaddle s).isSaddle (G.stationarySaddle s).row.1
    (G.stationarySaddle s).row.2 (q s).1 (q s).2).trans_eq (G.stationarySaddle_payoff s)

/-- The maximizing stationary strategy guarantees cost at least the Shapley value. -/
theorem le_policyValue_maximizingPolicy (p : StationaryPolicy S (fun _ ↦ A)) :
    G.value ≤ G.policyValue p G.maximizingPolicy := by
  apply G.jointModel.le_policyValue_of_subsolution
  intro s
  rw [G.policyOperator_jointPolicy, ← G.stationarySaddle_payoff s]
  exact (G.stationarySaddle s).isSaddle (p s).1 (p s).2
    (G.stationarySaddle s).col.1 (G.stationarySaddle s).col.2

/-- Finite discounted zero-sum games admit a stationary randomized saddle, with value equal
to the constructed Shapley fixed point. This specializes [shapley1953] to comparisons
against stationary randomized opponents at every initial state. -/
@[main_result, cite shapley1953 "Stationary optimal strategies in discounted stochastic games"
  (relation := specializes)]
theorem exists_stationary_saddle :
    ∃ (p : StationaryPolicy S (fun _ ↦ A)) (q : StationaryPolicy S (fun _ ↦ B)),
      G.policyValue p q = G.value ∧
      ∀ p' q', G.policyValue p q' ≤ G.policyValue p' q := by
  refine ⟨G.minimizingPolicy, G.maximizingPolicy, G.policyValue_stationarySaddle, ?_⟩
  intro p' q'
  exact (G.policyValue_minimizingPolicy_le q').trans (G.le_policyValue_maximizingPolicy p')

end FiniteZeroSumGame

end OptimizationDynamics
