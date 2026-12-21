/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.MeanField.FinitePotential
import OptimizationDynamics.Game.MeanField.FiniteHistory
public import OptimizationDynamics.Game.MeanField.FiniteExistence
public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
public import OptimizationDynamics.Dynamics.FrankWolfe
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
public import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.DecisionProcess.Finite.Optimality

/-!
# Constructed weighted discounted mean-field fictitious play

Each frozen-population best response is constructed on the actual compact
occupancy polytope. Its policy realization defeats arbitrary full-history
deviations. Canonical Frank–Wolfe weights 2/(n+2) give an actual weighted occupancy
and population average, preserving discounted mass and producing an actual
realizing stationary policy. This is a finite discounted model with
population-independent transitions, not a continuous-state PDE or finite-agent game.
-/

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace OptimizationDynamics.FiniteMeanFieldGame
variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (G : FiniteMeanFieldGame S A) {μ : S → ℝ}

/-- An actual discounted occupancy from the original MDP makes the response domain nonempty. -/
theorem fictitiousPlay_domain_nonempty (hμ : μ ∈ simplex S) :
    {x | G.base.IsOccupancy μ x}.Nonempty :=
  ⟨G.base.occupancy G.base.optimalPolicy μ, G.base.occupancy_feasible _ hμ⟩

/-- An actual discounted occupancy best response to the frozen population,
constructed by compact linear minimization on the original occupancy polytope. -/
def fictitiousPlayResponse (hμ : μ ∈ simplex S) (m : S → ℝ) : (s : S) → A s → ℝ :=
  frankWolfeAtom (by exact G.base.isCompact_setOf_isOccupancy μ)
    (fictitiousPlay_domain_nonempty G hμ)
    (G.objectiveFunctional m)

/-- The constructed response is feasible and minimizes the original frozen
representative-agent cost against every feasible occupancy. -/
theorem fictitiousPlayResponse_isBestResponse (hμ : μ ∈ simplex S) (m : S → ℝ) :
    G.base.IsOccupancy μ (fictitiousPlayResponse G hμ m) ∧ ∀ y, G.base.IsOccupancy μ y →
      G.objective m (fictitiousPlayResponse G hμ m) ≤ G.objective m y := by
  refine ⟨frankWolfeAtom_mem (G.base.isCompact_setOf_isOccupancy μ)
    (fictitiousPlay_domain_nonempty G hμ) (G.objectiveFunctional m), ?_⟩
  intro y hy
  have h := frankWolfeAtom_isMinOn (G.base.isCompact_setOf_isOccupancy μ)
    (fictitiousPlay_domain_nonempty G hμ) (G.objectiveFunctional m) hy
  change G.objectiveFunctional m (fictitiousPlayResponse G hμ m) ≤ G.objectiveFunctional m y at h
  simpa only [G.objectiveFunctional_apply] using h

/-- Weighted fictitious play on actual discounted occupancies. The population is
frozen at each current marginal; canonical weights are exactly 2/(n+2). -/
def fictitiousPlay (hμ : μ ∈ simplex S) (x₀ : (s : S) → A s → ℝ) : ℕ → (s : S) → A s → ℝ :=
  frankWolfe (by exact G.base.isCompact_setOf_isOccupancy μ)
    (fictitiousPlay_domain_nonempty G hμ)
    (fun x ↦ G.objectiveFunctional (population x)) x₀

/-- Every actual weighted average stays in the original discounted occupancy polytope. -/
theorem fictitiousPlay_feasible (hμ : μ ∈ simplex S) {x₀ : (s : S) → A s → ℝ}
    (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) : G.base.IsOccupancy μ (fictitiousPlay G hμ x₀ n) :=
  frankWolfe_mem (G.base.isCompact_setOf_isOccupancy μ) (fictitiousPlay_domain_nonempty G hμ)
    (G.base.convex_setOf_isOccupancy μ) _ hx₀ n

/-- Each actual update averages the current occupancy with a proved frozen-population
best response using the canonical weight 2/(n+2). -/
theorem fictitiousPlay_succ (hμ : μ ∈ simplex S) (x₀ : (s : S) → A s → ℝ) (n : ℕ) :
    fictitiousPlay G hμ x₀ (n+1) = (1 - frankWolfeStepSize n) • fictitiousPlay G hμ x₀ n +
      frankWolfeStepSize n •
        fictitiousPlayResponse G hμ (population (fictitiousPlay G hμ x₀ n)) := rfl

/-- The actual occupancy sequence starts at the prescribed feasible or infeasible vector. -/
@[simp]
theorem fictitiousPlay_zero (hμ : μ ∈ simplex S) (x₀ : (s : S) → A s → ℝ) :
    G.fictitiousPlay hμ x₀ 0 = x₀ := rfl

/-- Population marginalization commutes with the actual weighted response average. -/
theorem fictitiousPlay_population_succ (hμ : μ ∈ simplex S)
    (x₀ : (s : S) → A s → ℝ) (n : ℕ) :
    population (G.fictitiousPlay hμ x₀ (n + 1)) =
      (1 - frankWolfeStepSize n) • population (G.fictitiousPlay hμ x₀ n) +
        frankWolfeStepSize n • population
          (G.fictitiousPlayResponse hμ (population (G.fictitiousPlay hμ x₀ n))) := by
  rw [G.fictitiousPlay_succ]
  simp only [← populationLinearMap_apply, map_add, map_smul]

/-- Every actual population has discounted mass 1/(1-discount), not unit mass. -/
theorem fictitiousPlay_population_mass (hμ : μ ∈ simplex S)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) :
    (∑ s, population (G.fictitiousPlay hμ x₀ n) s) = 1 / (1 - G.base.discount) := by
  simpa only [population, hμ.2] using (G.fictitiousPlay_feasible hμ hx₀ n).total_mass G.base

/-- The stationary policy realizing an actual averaged discounted occupancy.
Policy probabilities are reconstructed from that occupancy, not averaged directly. -/
def fictitiousPlayPolicy (hμ : μ ∈ simplex S) {x₀ : (s : S) → A s → ℝ}
    (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) : StationaryPolicy S A :=
  G.base.policyOfOccupancy (G.fictitiousPlay_feasible hμ hx₀ n)

/-- The constructed policy has exactly the actual fictitious-play occupancy. -/
theorem fictitiousPlayPolicy_occupancy (hμ : μ ∈ simplex S)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) :
    G.base.occupancy (G.fictitiousPlayPolicy hμ hx₀ n) μ = G.fictitiousPlay hμ x₀ n :=
  G.base.occupancy_policyOfOccupancy hμ (G.fictitiousPlay_feasible hμ hx₀ n)

/-- A stationary policy realizing the constructed frozen-population response. -/
def fictitiousPlayResponsePolicy (hμ : μ ∈ simplex S) (m : S → ℝ) : StationaryPolicy S A :=
  G.base.policyOfOccupancy (G.fictitiousPlayResponse_isBestResponse hμ m).1

/-- The response policy's occupancy is exactly the constructed frozen response. -/
theorem fictitiousPlayResponsePolicy_occupancy (hμ : μ ∈ simplex S) (m : S → ℝ) :
    G.base.occupancy (G.fictitiousPlayResponsePolicy hμ m) μ = G.fictitiousPlayResponse hμ m :=
  G.base.occupancy_policyOfOccupancy hμ (G.fictitiousPlayResponse_isBestResponse hμ m).1

/-- The actual response policy defeats every full-history deviation in the original
frozen population; this is a representative-agent statement. -/
theorem fictitiousPlayResponsePolicy_historyReturn_le (hμ : μ ∈ simplex S) (m : S → ℝ)
    (σ : FullHistoryPolicy A) :
    (G.frozenMDP m).historyReturn (fun _ _ ↦ G.fictitiousPlayResponsePolicy hμ m) μ ≤
      (G.frozenMDP m).historyReturn σ μ := by
  apply (G.historyReturn_le_add_of_frozen_objective_gap m hμ (ε := 0) ?_ σ).trans
    (by rw [add_zero])
  intro y hy
  rw [G.fictitiousPlayResponsePolicy_occupancy]
  exact sub_nonpos.mpr ((G.fictitiousPlayResponse_isBestResponse hμ m).2 y hy)

end OptimizationDynamics.FiniteMeanFieldGame
