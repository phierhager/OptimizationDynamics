/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.MeanField.FiniteOccupancy
import OptimizationDynamics.Game.MeanField.FiniteExistence

/-!
# Full-history representative-agent guarantees

A consistent discounted occupancy is a best response to its own frozen population. Its
stationary realization has exactly the frozen MDP's expected discounted policy value.
Comparing against the constructed frozen Bellman optimum then extends optimality to every
randomized policy using the complete state-action history. Population consistency still
refers to the discounted occupancy of the prescribed initial distribution.
-/

@[expose] public section

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (G : FiniteMeanFieldGame S A)

/-- The frozen occupancy objective is the representative agent's actual discounted return. -/
theorem objective_occupancy_eq_policyValue (m : S → ℝ) (π : StationaryPolicy S A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.objective m (G.base.occupancy π μ) =
      FiniteProbability.expectation μ ((G.frozenMDP m).policyValue π) := by
  rw [G.objective_eq_occupancyCost]
  exact (G.frozenMDP m).occupancyCost_eq_policyValue π hμ


/-- At a consistent equilibrium, no full-history randomized deviation improves the
representative agent's expected discounted return while the population is held fixed. -/
@[main_result, folklore]
theorem IsEquilibrium.historyReturn_le {μ : S → ℝ} {π : StationaryPolicy S A}
    (hπ : G.IsEquilibrium μ (G.base.occupancy π μ)) (hμ : μ ∈ simplex S)
    (σ : FullHistoryPolicy A) :
    (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
      (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ := by
  let : ∀ s, Nonempty (A s) := fun s ↦ nonempty_of_mem_simplex (π s).property
  let m := population (G.base.occupancy π μ)
  let M := G.frozenMDP m
  have hopt := hπ.2 (G.base.occupancy M.optimalPolicy μ)
    (G.base.occupancy_feasible M.optimalPolicy hμ)
  rw [G.objective_occupancy_eq_policyValue _ _ hμ,
    G.objective_occupancy_eq_policyValue _ _ hμ, M.policyValue_optimalPolicy] at hopt
  rw [M.historyReturn_stationary π hμ]
  exact hopt.trans (M.optimalValue_le_historyReturn σ hμ)

variable [∀ s, Nonempty (A s)]

/-- Continuous coupling admits a consistent stationary policy whose actual discounted return
is minimal among every representative-agent policy using the complete sampled history. -/
@[main_result, folklore]
theorem exists_equilibrium_against_history (hc : Continuous G.coupling)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ π : StationaryPolicy S A,
      G.IsEquilibrium μ (G.base.occupancy π μ) ∧ ∀ σ : FullHistoryPolicy A,
        (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
          (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ := by
  obtain ⟨π, hπ⟩ := G.exists_equilibrium_policy hc hμ
  exact ⟨π, hπ, fun σ ↦ hπ.historyReturn_le G hμ σ⟩

end OptimizationDynamics.FiniteMeanFieldGame
