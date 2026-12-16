/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSum
public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
import OptimizationDynamics.DecisionProcess.Finite.HistoryVerification
import OptimizationDynamics.Meta.Provenance

/-!
# Zero-sum stochastic games against full-history strategies

Both players observe the entire past sampled state-action history. At each history they
randomize independently over their current actions. Their joint policy induces the finite
history laws already constructed for controlled processes, so the discounted payoff has an
actual probability law rather than a supplied Bellman certificate.

The stationary strategies selected from the Shapley fixed point guarantee the value against
every opposing full-history behavioral strategy, for every initial distribution. Conditional
matrix saddle inequalities and discounted Bellman verification establish these guarantees.
-/

@[expose] public section

namespace OptimizationDynamics.FiniteZeroSumGame

/-- A player's randomized strategy on the complete past joint-action history and present
state. The action type `C` is `A` for the minimizing player and `B` for the maximizing player. -/
abbrev HistoryStrategy (S A B C : Type*) [Fintype C] :=
  (n : ℕ) → ActionHistory (fun _ : S ↦ A × B) n → StationaryPolicy S (fun _ ↦ C)

/-- A stationary strategy as a full-history strategy ignoring the sampled past. -/
def stationaryHistoryStrategy {S A B C : Type*} [Fintype C]
    (π : StationaryPolicy S (fun _ ↦ C)) : HistoryStrategy S A B C := fun _ _ ↦ π

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Independent action draws given the shared full history form a joint controlled policy. -/
def jointHistoryPolicy (p : HistoryStrategy S A B A) (q : HistoryStrategy S A B B) :
    FullHistoryPolicy (fun _ : S ↦ A × B) := fun n h ↦ jointPolicy (p n h) (q n h)

variable (G : FiniteZeroSumGame S A B)

/-- Expected discounted cost under the constructed laws of two full-history strategies. -/
noncomputable def historyValue (p : HistoryStrategy S A B A) (q : HistoryStrategy S A B B)
    (μ : S → ℝ) : ℝ := G.jointModel.historyReturn (jointHistoryPolicy p q) μ

/-- Embedding stationary strategies preserves their policy value. -/
theorem historyValue_stationary (p : StationaryPolicy S (fun _ ↦ A))
    (q : StationaryPolicy S (fun _ ↦ B)) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.historyValue (stationaryHistoryStrategy p) (stationaryHistoryStrategy q) μ =
      FiniteProbability.expectation μ (G.policyValue p q) :=
  G.jointModel.historyReturn_stationary (jointPolicy p q) hμ

variable [Nonempty A] [Nonempty B]

/-- Shapley's minimizing stationary strategy bounds the cost against every opposing
randomized strategy based on the full sampled history. -/
theorem historyValue_minimizingPolicy_le (q : HistoryStrategy S A B B)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.historyValue (stationaryHistoryStrategy G.minimizingPolicy) q μ ≤
      FiniteProbability.expectation μ G.value := by
  apply G.jointModel.historyReturn_le_of_policyOperator_le _ hμ G.value
  intro n h s
  change G.jointModel.policyOperator (jointPolicy G.minimizingPolicy (q n h)) G.value s ≤ _
  rw [G.policyOperator_jointPolicy]
  exact ((G.stationarySaddle s).isSaddle (G.stationarySaddle s).row.1
    (G.stationarySaddle s).row.2 (q n h s).1 (q n h s).2).trans_eq
      (G.stationarySaddle_payoff s)

/-- Shapley's maximizing stationary strategy bounds the cost from below against every
opposing full-history randomized strategy. -/
theorem le_historyValue_maximizingPolicy (p : HistoryStrategy S A B A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    FiniteProbability.expectation μ G.value ≤
      G.historyValue p (stationaryHistoryStrategy G.maximizingPolicy) μ := by
  apply G.jointModel.le_historyReturn_of_le_policyOperator _ hμ G.value
  intro n h s
  change G.value s ≤ G.jointModel.policyOperator (jointPolicy (p n h) G.maximizingPolicy) G.value s
  rw [G.policyOperator_jointPolicy, ← G.stationarySaddle_payoff s]
  exact (G.stationarySaddle s).isSaddle (p n h s).1 (p n h s).2
    (G.stationarySaddle s).col.1 (G.stationarySaddle s).col.2

/-- The constructed stationary Shapley strategies attain the game value and guarantee
opposite bounds against all full-history behavioral opponents [shapley1953]. -/
@[main_result, cite shapley1953 "Optimal strategies in finite discounted stochastic games"
  (relation := specializes)]
theorem exists_stationary_saddle_against_history_policies :
    ∃ (p : StationaryPolicy S (fun _ ↦ A)) (q : StationaryPolicy S (fun _ ↦ B)),
      ∀ μ ∈ simplex S,
        G.historyValue (stationaryHistoryStrategy p) (stationaryHistoryStrategy q) μ =
          FiniteProbability.expectation μ G.value ∧
        (∀ q' : HistoryStrategy S A B B,
          G.historyValue (stationaryHistoryStrategy p) q' μ ≤
            FiniteProbability.expectation μ G.value) ∧
        ∀ p' : HistoryStrategy S A B A, FiniteProbability.expectation μ G.value ≤
          G.historyValue p' (stationaryHistoryStrategy q) μ := by
  refine ⟨G.minimizingPolicy, G.maximizingPolicy, fun μ hμ ↦ ?_⟩
  refine ⟨?_, fun q' ↦ G.historyValue_minimizingPolicy_le q' hμ,
    fun p' ↦ G.le_historyValue_maximizingPolicy p' hμ⟩
  rw [G.historyValue_stationary _ _ hμ, G.policyValue_stationarySaddle]

end OptimizationDynamics.FiniteZeroSumGame
