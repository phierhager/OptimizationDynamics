/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FiniteOccupancy
public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.VI.Existence
import OptimizationDynamics.Meta.Provenance

/-!
# Finite discounted mean-field equilibrium existence

Feasible discounted occupancies form a nonempty compact convex polytope. The representative
agent's frozen objective is linear in occupancy. Continuous population coupling therefore
gives a continuous variational inequality on this polytope, whose solution is a consistent
mean-field equilibrium. Occupancy reconstruction supplies an actual stationary randomized
policy, including at zero-mass state rows. Strict Lasry–Lions monotonicity then gives a unique
equilibrium population, without asserting uniqueness of the realizing policies.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (G : FiniteMeanFieldGame S A)

/-- The frozen representative-agent objective as a continuous linear functional. -/
noncomputable def objectiveFunctional (m : S → ℝ) : ((s : S) → A s → ℝ) →L[ℝ] ℝ :=
  ∑ s, ∑ a, (G.base.cost s a + G.coupling m s) •
    ((ContinuousLinearMap.proj a : (A s → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj s : ((s : S) → A s → ℝ) →L[ℝ] (A s → ℝ)))

theorem objectiveFunctional_apply (m : S → ℝ) (x : (s : S) → A s → ℝ) :
    G.objectiveFunctional m x = G.objective m x := by
  simp [objectiveFunctional, objective, FiniteMDP.occupancyCost, population,
    mul_add, sum_add_distrib, sum_mul, mul_comm]

omit [Fintype S] in
/-- Population marginalization is continuous in the occupancy coordinates. -/
theorem continuous_population : Continuous (population (S := S) (A := A)) := by
  unfold population
  fun_prop

/-- Continuous population costs give a continuous frozen-objective functional. -/
theorem continuous_objectiveFunctional (hc : Continuous G.coupling) :
    Continuous G.objectiveFunctional := by
  unfold objectiveFunctional
  exact continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun a _ ↦
    (continuous_const.add ((continuous_apply s).comp hc)).smul continuous_const

/-- A finite discounted mean-field equilibrium is exactly a variational-inequality solution
on the discounted occupancy polytope, with its own population in the linear cost functional. -/
@[main_result, folklore]
theorem isEquilibrium_iff_isVISolution {μ : S → ℝ} {x : (s : S) → A s → ℝ} :
    G.IsEquilibrium μ x ↔ VI.IsVISolution
      (fun z ↦ G.objectiveFunctional (population z)) {y | G.base.IsOccupancy μ y} x := by
  constructor
  · intro hx
    refine ⟨hx.1, fun y hy ↦ ?_⟩
    rw [map_sub, G.objectiveFunctional_apply, G.objectiveFunctional_apply]
    exact sub_nonneg.mpr (hx.2 y hy)
  · intro hx
    refine ⟨hx.1, fun y hy ↦ ?_⟩
    have h := hx.2 hy
    rw [map_sub, G.objectiveFunctional_apply, G.objectiveFunctional_apply] at h
    exact sub_nonneg.mp h

/-- Consistent population mass is the initial probability mass accumulated over discounting. -/
theorem IsEquilibrium.population_total_mass {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : G.IsEquilibrium μ x) (hμ : μ ∈ simplex S) :
    (∑ s, population x s) = 1 / (1 - G.base.discount) := by
  simpa only [population, hμ.2] using hx.1.total_mass G.base

variable [∀ s, Nonempty (A s)]

/-- A continuous population coupling admits a consistent discounted mean-field equilibrium.
This differs from [lasry2007] by proving existence in the finite occupancy model with
population-independent transitions and additive state costs, rather than a PDE system. -/
@[main_result, cite lasry2007 "Mean-field equilibrium existence" (relation := adapted)]
theorem exists_isEquilibrium (hc : Continuous G.coupling) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ x, G.IsEquilibrium μ x := by
  let π : StationaryPolicy S A := fun s ↦
    ⟨simplexBarycenter (A s), simplexBarycenter_mem_simplex⟩
  have hne : {x | G.base.IsOccupancy μ x}.Nonempty :=
    ⟨G.base.occupancy π μ, G.base.occupancy_feasible _ hμ⟩
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_continuousOn
    (G.base.convex_setOf_isOccupancy μ) (G.base.isCompact_setOf_isOccupancy μ) hne
    ((G.continuous_objectiveFunctional hc).comp continuous_population).continuousOn
  exact ⟨x, G.isEquilibrium_iff_isVISolution.mpr hx⟩

/-- A consistent equilibrium is realized by an actual stationary randomized policy. -/
theorem exists_equilibrium_policy (hc : Continuous G.coupling) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) : ∃ π : StationaryPolicy S A,
      G.IsEquilibrium μ (G.base.occupancy π μ) := by
  obtain ⟨x, hx⟩ := G.exists_isEquilibrium hc hμ
  refine ⟨G.base.policyOfOccupancy hx.1, ?_⟩
  rwa [G.base.occupancy_policyOfOccupancy hμ hx.1]

/-- Continuous strictly Lasry–Lions-monotone coupling yields a unique equilibrium population.
This differs from [lasry2007] by using finite discounted occupancies; policies realizing that
population need not be unique. -/
@[main_result, cite lasry2007 "Monotonicity and uniqueness of mean-field equilibria"
  (relation := adapted)]
theorem exists_unique_equilibrium_population (hc : Continuous G.coupling)
    (hmono : G.IsStrictLasryLionsMonotone) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃! m : S → ℝ, ∃ x, G.IsEquilibrium μ x ∧ population x = m := by
  obtain ⟨x, hx⟩ := G.exists_isEquilibrium hc hμ
  refine ⟨population x, ⟨x, hx, rfl⟩, ?_⟩
  rintro m ⟨y, hy, rfl⟩
  exact G.equilibrium_population_unique hmono hy hx

end OptimizationDynamics.FiniteMeanFieldGame
