/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.MeanField.FiniteExistence
public import OptimizationDynamics.VI.Gap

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


/-- A frozen occupancy-objective gap bounds actual discounted return against every
full-history representative-agent deviation. The frozen Bellman optimum supplies
the comparator; a full-history bound is not an input. -/
theorem historyReturn_le_add_of_frozen_objective_gap (m : S → ℝ)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {π : StationaryPolicy S A} {ε : ℝ}
    (hgap : ∀ y, G.base.IsOccupancy μ y →
      G.objective m (G.base.occupancy π μ) - G.objective m y ≤ ε)
    (σ : FullHistoryPolicy A) :
    (G.frozenMDP m).historyReturn (fun _ _ ↦ π) μ ≤
      (G.frozenMDP m).historyReturn σ μ + ε := by
  let : ∀ s, Nonempty (A s) := fun s ↦ nonempty_of_mem_simplex (π s).property
  let M := G.frozenMDP m
  have hopt := hgap (G.base.occupancy M.optimalPolicy μ)
    (G.base.occupancy_feasible M.optimalPolicy hμ)
  rw [G.objective_occupancy_eq_policyValue _ _ hμ,
    G.objective_occupancy_eq_policyValue _ _ hμ, M.policyValue_optimalPolicy] at hopt
  rw [M.historyReturn_stationary π hμ]
  have hb := M.optimalValue_le_historyReturn σ hμ
  linarith

/-- The actual occupancy VI gap gives the same full-history deviation bound when
the population is the realized policy's own discounted population. -/
theorem historyReturn_le_add_of_gapLE {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {π : StationaryPolicy S A} {ε : ℝ}
    (hgap : VI.GapLE (fun x ↦ G.objectiveFunctional (population x))
      {x | G.base.IsOccupancy μ x} (G.base.occupancy π μ) ε) (σ : FullHistoryPolicy A) :
    (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
      (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ + ε := by
  apply G.historyReturn_le_add_of_frozen_objective_gap _ hμ (σ := σ)
  intro y hy
  have h := hgap hy
  change G.objectiveFunctional (population (G.base.occupancy π μ))
    (G.base.occupancy π μ - y) ≤ ε at h
  rw [map_sub, G.objectiveFunctional_apply, G.objectiveFunctional_apply] at h
  exact h

/-- At a consistent equilibrium, no full-history randomized deviation improves the
representative agent's expected discounted return while the population is held fixed. -/
@[main_result, folklore]
theorem IsEquilibrium.historyReturn_le {μ : S → ℝ} {π : StationaryPolicy S A}
    (hπ : G.IsEquilibrium μ (G.base.occupancy π μ)) (hμ : μ ∈ simplex S)
    (σ : FullHistoryPolicy A) :
    (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
      (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ := by
  apply (G.historyReturn_le_add_of_frozen_objective_gap _ hμ (ε := 0) ?_ σ).trans
    (by rw [add_zero])
  intro y hy
  exact sub_nonpos.mpr (hπ.2 y hy)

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
