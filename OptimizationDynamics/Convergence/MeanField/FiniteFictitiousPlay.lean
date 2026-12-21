/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MeanField.FiniteFictitiousPlay
public import OptimizationDynamics.Game.MeanField.FinitePotential
import OptimizationDynamics.Convergence.FrankWolfe.Basic
import OptimizationDynamics.Game.MeanField.FiniteHistory
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Potential and full-history gap rates for actual discounted mean-field fictitious play

The existing actual Frank–Wolfe rates apply to the previously computed scalar
mean-field potential derivative. The policy realization and frozen Bellman
comparison turn its VI gap into a genuine full-history deviation bound. No
optimizer, oracle or path is assumed. The canonical weights are 2/(n+2).
-/

@[expose] public section

noncomputable section
open Set Filter Topology
namespace OptimizationDynamics.FiniteMeanFieldGame
variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (G : FiniteMeanFieldGame S A) {μ : S → ℝ}

/-- The actual weighted fictitious-play potential error is O(1/n) against every
original feasible comparator for a convex potential with Lipschitz frozen derivative. -/
@[main_result, folklore,
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Potential error at most 2 L diam(C)^2/(n+2) for actual discounted occupancies")]
theorem fictitiousPlay_objective_le (hμ : μ ∈ simplex S) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : NNReal} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {x₀ z : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀)
    (hz : G.base.IsOccupancy μ z) {n : ℕ} (hn : 1 ≤ n) :
    G.potentialObjective Φ (fictitiousPlay G hμ x₀ n) - G.potentialObjective Φ z ≤
      2 * ((L : ℝ) * Metric.diam {x | G.base.IsOccupancy μ x} ^ 2) / ((n : ℝ) + 2) :=
  frankWolfe_objective_le (G.base.isCompact_setOf_isOccupancy μ)
    (G.fictitiousPlay_domain_nonempty hμ)
    hc (fun x hx ↦ G.hasFDerivAt_potentialObjective x (hΦ x hx)) hLip hx₀ hz hn

/-- Some actual iterate in [K,2K] has a realized stationary policy whose original
frozen-population return is within O(1/K) of every full-history representative-agent
deviation. The mean-field population is exactly that policy's discounted population. -/
@[main_result, folklore,
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := bestIterate)
    (rate := "Full-history representative-agent deviation gap at most 9 L diam(C)^2/(2(K+1))")]
theorem fictitiousPlay_exists_history_return_le_add (hμ : μ ∈ simplex S) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : NNReal} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), ∃ π : StationaryPolicy S A,
      G.base.occupancy π μ = fictitiousPlay G hμ x₀ k ∧ ∀ σ : FullHistoryPolicy A,
        (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
          (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ +
            9 * ((L : ℝ) * Metric.diam {x | G.base.IsOccupancy μ x} ^ 2) /
              (2 * ((K : ℝ) + 1)) := by
  obtain ⟨k, hk, hgap⟩ := frankWolfe_exists_gap_le (G.base.isCompact_setOf_isOccupancy μ)
    (G.fictitiousPlay_domain_nonempty hμ) hc
    (fun x hx ↦ G.hasFDerivAt_potentialObjective x (hΦ x hx))
    hLip hx₀ hK
  have hx := fictitiousPlay_feasible G hμ hx₀ k
  let π := G.base.policyOfOccupancy hx
  have hπ : G.base.occupancy π μ = fictitiousPlay G hμ x₀ k :=
    G.base.occupancy_policyOfOccupancy hμ hx
  refine ⟨k, hk, π, hπ, ?_⟩
  intro σ
  apply historyReturn_le_add_of_gapLE G hμ (σ := σ)
  rwa [hπ]

/-- Compactness constructs an actual potential-minimizing mean-field equilibrium;
the actual weighted fictitious-play objective values converge to its value. This
asserts objective convergence, not convergence of every occupancy or policy. -/
@[main_result, folklore,
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Actual potential values converge to a constructed mean-field equilibrium value")]
theorem fictitiousPlay_exists_equilibrium_objective_limit
    (hμ : μ ∈ simplex S) {Φ : (S → ℝ) → ℝ}
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hc : ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ))
    {L : NNReal} (hLip : LipschitzOnWith L
      (fun x ↦ G.objectiveFunctional (population x)) {x | G.base.IsOccupancy μ x})
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) :
    ∃ z, G.IsEquilibrium μ z ∧
      Tendsto (fun n ↦ G.potentialObjective Φ (fictitiousPlay G hμ x₀ n)) atTop
        (𝓝 (G.potentialObjective Φ z)) := by
  obtain ⟨z, hz, hmin, ht⟩ := frankWolfe_exists_minimum_tendsto
    (G.base.isCompact_setOf_isOccupancy μ) (G.fictitiousPlay_domain_nonempty hμ) hc
    (fun x hx ↦ G.hasFDerivAt_potentialObjective x (hΦ x hx)) hLip hx₀
  exact ⟨z, G.isEquilibrium_of_isMinOn_potentialObjective hz (hΦ z hz) hmin, ht⟩

end OptimizationDynamics.FiniteMeanFieldGame
