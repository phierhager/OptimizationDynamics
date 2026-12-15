/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Field.Power

/-!
# Finite discounted mean-field games in occupancy form

The representative agent has a finite discounted MDP. Its running cost is the base cost plus
a state cost depending on the aggregate discounted state occupancy. An equilibrium is an
optimal feasible occupancy for its own population marginal. The population has total mass
`1/(1-discount)`, not one; this unnormalized convention agrees with the MDP occupancy API.

Every frozen population has an optimal response, constructed by the MDP linear program.
Strict Lasry–Lions monotonicity gives uniqueness of equilibrium population marginals.
The separate `Game.MeanField.FiniteExistence` module constructs consistent equilibria for
continuous coupling. Continuous-state games and the HJB–Fokker–Planck system require further
developments; population uniqueness does not imply uniqueness of policies.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable (S : Type*) (A : S → Type*) [Fintype S]

/-- A finite discounted mean-field control problem with additive state coupling. -/
structure FiniteMeanFieldGame where
  /-- Population-independent dynamics and base costs. -/
  base : FiniteMDP S A
  /-- Population coupling in the representative agent's running cost. -/
  coupling : (S → ℝ) → S → ℝ

namespace FiniteMeanFieldGame

variable {S A} [∀ s, Fintype (A s)] (G : FiniteMeanFieldGame S A)

/-- State marginal of an unnormalized state-action occupation vector. -/
def population (x : (s : S) → A s → ℝ) : S → ℝ := fun s ↦ ∑ a, x s a

/-- The representative-agent MDP with the population frozen at `m`. -/
def frozenMDP (m : S → ℝ) : FiniteMDP S A :=
  { G.base with cost := fun s a ↦ G.base.cost s a + G.coupling m s }

/-- Objective of a representative agent's occupation vector at a frozen population. -/
def objective (m : S → ℝ) (x : (s : S) → A s → ℝ) : ℝ :=
  G.base.occupancyCost x + ∑ s, population x s * G.coupling m s

theorem objective_eq_occupancyCost (m : S → ℝ) (x : (s : S) → A s → ℝ) :
    G.objective m x = (G.frozenMDP m).occupancyCost x := by
  simp only [objective, FiniteMDP.occupancyCost, frozenMDP, population,
    mul_add, sum_add_distrib, sum_mul]

/-- Consistency and representative-agent optimality in discounted occupancy form. -/
def IsEquilibrium (μ : S → ℝ) (x : (s : S) → A s → ℝ) : Prop :=
  G.base.IsOccupancy μ x ∧ ∀ y, G.base.IsOccupancy μ y →
    G.objective (population x) x ≤ G.objective (population x) y

/-- Strict Lasry–Lions monotonicity of the population cost on finite state vectors. -/
def IsStrictLasryLionsMonotone : Prop :=
  ∀ m n : S → ℝ, m ≠ n →
    0 < ∑ s, (G.coupling m s - G.coupling n s) * (m s - n s)

/-- Opposite optimality inequalities force the Lasry–Lions pairing to be nonpositive. -/
theorem IsEquilibrium.coupling_pairing_nonpos {μ : S → ℝ}
    {x y : (s : S) → A s → ℝ} (hx : G.IsEquilibrium μ x) (hy : G.IsEquilibrium μ y) :
    (∑ s, (G.coupling (population x) s - G.coupling (population y) s) *
      (population x s - population y s)) ≤ 0 := by
  have hxy := hx.2 y hy.1
  have hyx := hy.2 x hx.1
  have heq : (∑ s, (G.coupling (population x) s - G.coupling (population y) s) *
      (population x s - population y s)) =
      (G.objective (population x) x - G.objective (population x) y) +
        (G.objective (population y) y - G.objective (population y) x) := by
    simp only [objective, sub_mul, mul_sub, sum_sub_distrib]
    rw [sum_congr rfl (fun s _ ↦ mul_comm _ _)]
    simp only [mul_comm]
    ring
  rw [heq]
  linarith

/-- Strict Lasry–Lions monotonicity makes the equilibrium population unique. The statement
differs from [lasry2007] by treating a finite discounted occupancy model with additive state
coupling and proving population uniqueness, rather than a continuous-state PDE theorem. -/
@[main_result, cite lasry2007 "Monotonicity and uniqueness of mean-field equilibria"
  (relation := adapted)]
theorem equilibrium_population_unique (hmono : G.IsStrictLasryLionsMonotone)
    {μ : S → ℝ} {x y : (s : S) → A s → ℝ}
    (hx : G.IsEquilibrium μ x) (hy : G.IsEquilibrium μ y) : population x = population y := by
  by_contra hne
  exact (not_lt_of_ge (hx.coupling_pairing_nonpos G hy)) (hmono _ _ hne)

variable [∀ s, Nonempty (A s)]

/-- Every frozen population admits an optimal representative-agent occupancy. -/
theorem exists_best_response {μ : S → ℝ} (hμ : μ ∈ simplex S) (m : S → ℝ) :
    ∃ x, G.base.IsOccupancy μ x ∧
      ∀ y, G.base.IsOccupancy μ y → G.objective m x ≤ G.objective m y := by
  obtain ⟨x, hx, _, hopt⟩ := (G.frozenMDP m).occupancy_linear_program hμ
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  rw [G.objective_eq_occupancyCost, G.objective_eq_occupancyCost]
  exact hopt y hy

end FiniteMeanFieldGame

end OptimizationDynamics
