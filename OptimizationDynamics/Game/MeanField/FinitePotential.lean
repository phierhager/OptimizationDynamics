/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.MeanField.FiniteHistory
public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Game.MeanField.FiniteExistence
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import OptimizationDynamics.Meta.Provenance

/-!
# Finite discounted potential mean-field games

The potential is the base occupancy cost plus an actual scalar function of the
population marginal. Its derivative is the existing frozen-cost functional when
the scalar derivative equals the population coupling. Global potential minima
therefore give mean-field equilibria, and convexity gives the converse.
Compact occupancy geometry constructs a minimizing occupancy and an actual
stationary policy, with optimality against every frozen full-history deviation.

The population remains unnormalized, of total mass `1/(1-discount)`. The results
concern finite state/action spaces, additive state costs and population-independent
transitions; no continuous-state or PDE mean-field theorem is asserted.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Population marginalization as a bounded linear map on finite occupancy vectors. -/
def populationLinearMap : ((s : S) → A s → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun s ↦ ∑ a,
    (ContinuousLinearMap.proj a : (A s → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj s : ((s : S) → A s → ℝ) →L[ℝ] (A s → ℝ))

omit [Fintype S] in
/-- The linear marginal map is the existing population marginal. -/
theorem populationLinearMap_apply (x : (s : S) → A s → ℝ) :
    populationLinearMap x = population x := by
  ext s
  simp [populationLinearMap, population]

variable (G : FiniteMeanFieldGame S A)

/-- The continuous-dual population functional defined by the running-cost coupling. -/
def couplingFunctional (m : S → ℝ) : StrongDual ℝ (S → ℝ) :=
  ∑ s, G.coupling m s • (ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ)

omit [∀ s, Fintype (A s)] in
/-- Applying the population cost functional gives the finite population pairing. -/
theorem couplingFunctional_apply (m h : S → ℝ) :
    G.couplingFunctional m h = ∑ s, G.coupling m s * h s := by
  simp [couplingFunctional]

/-- The finite discounted mean-field potential associated with a scalar population energy. -/
def potentialObjective (Φ : (S → ℝ) → ℝ) (x : (s : S) → A s → ℝ) : ℝ :=
  G.base.occupancyCost x + Φ (population x)

/-- Differentiating the actual scalar population potential gives the existing
representative-agent frozen-cost functional on occupancies. -/
@[main_result, folklore]
theorem hasFDerivAt_potentialObjective {Φ : (S → ℝ) → ℝ} (x : (s : S) → A s → ℝ)
    (hΦ : HasFDerivAt Φ (G.couplingFunctional (population x)) (population x)) :
    HasFDerivAt (G.potentialObjective Φ) (G.objectiveFunctional (population x)) x := by
  let c : ((s : S) → A s → ℝ) →L[ℝ] ℝ := ∑ s, ∑ a, G.base.cost s a •
    ((ContinuousLinearMap.proj a : (A s → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj s : ((s : S) → A s → ℝ) →L[ℝ] (A s → ℝ)))
  have hc : (c : ((s : S) → A s → ℝ) → ℝ) = G.base.occupancyCost := by
    ext z
    simp [c, FiniteMDP.occupancyCost, mul_comm]
  have hbase : HasFDerivAt G.base.occupancyCost c x := by rw [← hc]; exact c.hasFDerivAt
  have hpopEq : (populationLinearMap : ((s : S) → A s → ℝ) → S → ℝ) = population :=
    funext populationLinearMap_apply
  have hpop : HasFDerivAt population populationLinearMap x := by
    rw [← hpopEq]
    exact populationLinearMap.hasFDerivAt
  convert! hbase.add (hΦ.comp x hpop) using 1
  ext h
  simp [c, couplingFunctional_apply, populationLinearMap_apply, objectiveFunctional_apply,
    objective, FiniteMDP.occupancyCost, population, sum_mul, mul_comm]

/-- Convexity of the population energy on a domain containing the feasible
marginals gives convexity of the actual occupancy potential. -/
theorem convexOn_potentialObjective {Φ : (S → ℝ) → ℝ} {μ : S → ℝ} {D : Set (S → ℝ)}
    (hΦ : ConvexOn ℝ D Φ) (hD : ∀ x, G.base.IsOccupancy μ x → population x ∈ D) :
    ConvexOn ℝ {x | G.base.IsOccupancy μ x} (G.potentialObjective Φ) := by
  refine ⟨G.base.convex_setOf_isOccupancy μ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hφ := hΦ.2 (hD x hx) (hD y hy) ha hb hab
  have hp : population (a • x + b • y) = a • population x + b • population y := by
    simp only [← populationLinearMap_apply, map_add, map_smul]
  have hc : G.base.occupancyCost (a • x + b • y) =
      a * G.base.occupancyCost x + b * G.base.occupancyCost y := by
    simp only [FiniteMDP.occupancyCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  change G.base.occupancyCost (a • x + b • y) + Φ (population (a • x + b • y)) ≤ _
  rw [hp, hc]
  simp only [smul_eq_mul] at hφ ⊢
  dsimp only [potentialObjective]
  nlinarith only [hφ]

/-- Every global potential minimum is an equilibrium, without convexity of the
potential and without assuming continuity of its gradient. -/
@[main_result, folklore]
theorem isEquilibrium_of_isMinOn_potentialObjective {Φ : (S → ℝ) → ℝ} {μ : S → ℝ}
    {x : (s : S) → A s → ℝ} (hx : G.base.IsOccupancy μ x)
    (hΦ : HasFDerivAt Φ (G.couplingFunctional (population x)) (population x))
    (hmin : IsMinOn (G.potentialObjective Φ) {y | G.base.IsOccupancy μ y} x) :
    G.IsEquilibrium μ x := by
  apply G.isEquilibrium_iff_isVISolution.mpr
  exact ⟨hx, fun y hy ↦ hmin.fderiv_apply_sub_nonneg (G.base.convex_setOf_isOccupancy μ)
    hx hy (G.hasFDerivAt_potentialObjective x hΦ)⟩

/-- For a convex occupancy potential, equilibrium is equivalent to global
potential minimization on the actual discounted occupancy polytope. -/
@[main_result, folklore]
theorem isEquilibrium_iff_isMinOn_potentialObjective {Φ : (S → ℝ) → ℝ} {μ : S → ℝ}
    {x : (s : S) → A s → ℝ} (hx : G.base.IsOccupancy μ x)
    (hconv : ConvexOn ℝ {y | G.base.IsOccupancy μ y} (G.potentialObjective Φ))
    (hΦ : HasFDerivAt Φ (G.couplingFunctional (population x)) (population x)) :
    G.IsEquilibrium μ x ↔ IsMinOn (G.potentialObjective Φ) {y | G.base.IsOccupancy μ y} x := by
  rw [G.isEquilibrium_iff_isVISolution]
  change (x ∈ {y | G.base.IsOccupancy μ y} ∧ ∀ y ∈ _, 0 ≤ _) ↔ _
  rw [hconv.isMinOn_iff_fderiv_apply_sub_nonneg hx (G.hasFDerivAt_potentialObjective x hΦ)]
  simp only [mem_ofPred_eq, hx, true_and]

omit [∀ s, Fintype (A s)] in
/-- A convex population potential gives the non-strict Lasry–Lions pairing
inequality at any two points of its domain with the stated derivatives. -/
@[main_result, folklore]
theorem coupling_pairing_nonneg_of_convex_potential {Φ : (S → ℝ) → ℝ}
    {D : Set (S → ℝ)} (hconv : ConvexOn ℝ D Φ) {m n : S → ℝ} (hm : m ∈ D) (hn : n ∈ D)
    (hmΦ : HasFDerivAt Φ (G.couplingFunctional m) m)
    (hnΦ : HasFDerivAt Φ (G.couplingFunctional n) n) :
    0 ≤ ∑ s, (G.coupling m s - G.coupling n s) * (m s - n s) := by
  have h₁ := hconv.fderiv_apply_sub_le hm hn hmΦ
  have h₂ := hconv.fderiv_apply_sub_le hn hm hnΦ
  simp only [couplingFunctional_apply, Pi.sub_apply] at h₁ h₂
  have heq : (∑ s, (G.coupling m s - G.coupling n s) * (m s - n s)) =
      -(∑ s, G.coupling m s * (n s - m s)) - ∑ s, G.coupling n s * (m s - n s) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [heq]
  linarith

variable [∀ s, Nonempty (A s)]

/-- Compactness constructs an actual potential-minimizing stationary policy
which is a consistent mean-field equilibrium and defeats every randomized
full-history representative-agent deviation in its own frozen population.
Neither convexity of the potential nor continuity of the coupling is assumed. -/
@[main_result, folklore]
theorem exists_potential_equilibrium_policy {Φ : (S → ℝ) → ℝ} {μ : S → ℝ}
    (hμ : μ ∈ simplex S)
    (hΦ : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt Φ (G.couplingFunctional (population x)) (population x)) :
    ∃ π : StationaryPolicy S A,
      IsMinOn (G.potentialObjective Φ) {y | G.base.IsOccupancy μ y} (G.base.occupancy π μ) ∧
      G.IsEquilibrium μ (G.base.occupancy π μ) ∧ ∀ σ : FullHistoryPolicy A,
        (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn (fun _ _ ↦ π) μ ≤
          (G.frozenMDP (population (G.base.occupancy π μ))).historyReturn σ μ := by
  let π₀ : StationaryPolicy S A := fun s ↦
    ⟨simplexBarycenter (A s), simplexBarycenter_mem_simplex⟩
  have hne : {x | G.base.IsOccupancy μ x}.Nonempty :=
    ⟨G.base.occupancy π₀ μ, G.base.occupancy_feasible π₀ hμ⟩
  have hc : ContinuousOn (G.potentialObjective Φ) {x | G.base.IsOccupancy μ x} :=
    fun x hx ↦ (G.hasFDerivAt_potentialObjective x (hΦ x hx)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hmin⟩ := (G.base.isCompact_setOf_isOccupancy μ).exists_isMinOn hne hc
  have heq := G.isEquilibrium_of_isMinOn_potentialObjective hx (hΦ x hx) hmin
  let π := G.base.policyOfOccupancy hx
  have hπ : G.base.occupancy π μ = x := G.base.occupancy_policyOfOccupancy hμ hx
  refine ⟨π, ?_, ?_, ?_⟩
  · rwa [hπ]
  · rwa [hπ]
  · intro σ
    exact (hπ.symm ▸ heq).historyReturn_le G hμ σ

end OptimizationDynamics.FiniteMeanFieldGame
