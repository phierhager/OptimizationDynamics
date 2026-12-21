/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.FiniteControl
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.NormNum

/-!
# Potential games and planner externalities

The initial population is concentrated at `false`; an action selects the next
state and discounting has factor one half. Coupling costs are `m false` and
`3/2`. The equilibrium population `(3/2,1/2)` minimizes the potential, while
social planning chooses `(1,1)` and lowers social cost from `3` to `5/2`.
The marginal-cost correction doubles the congested state's individual cost.
-/

noncomputable section

open Finset Set OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame

namespace OptimizationDynamicsTest.MeanFieldPotential

private def game : FiniteMeanFieldGame Bool (fun _ ↦ Bool) where
  base := {
    transition _ a := Pi.single a 1
    transition_mem _ a := single_mem_simplex a
    cost _ _ := 0
    discount := 1 / 2
    discount_lt_one := by norm_num }
  coupling m s := if s then 3 / 2 else m false

private def initial (s : Bool) : ℝ := if s then 0 else 1
private def eqOcc (s a : Bool) : ℝ :=
  if s then (if a then 1 / 2 else 0) else (if a then 1 / 2 else 1)
private def planOcc (_ a : Bool) : ℝ := if a then 1 else 0

private lemma initial_mem : initial ∈ simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]

private lemma eqOcc_feasible : game.base.IsOccupancy initial eqOcc := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [eqOcc]
  · intro s
    cases s <;> norm_num [game, initial, eqOcc, Pi.single_apply]

private lemma planOcc_feasible : game.base.IsOccupancy initial planOcc := by
  constructor
  · intro s a
    cases a <;> norm_num [planOcc]
  · intro s
    cases s <;> norm_num [game, initial, planOcc, Pi.single_apply]

private lemma eqOcc_equilibrium : game.IsEquilibrium initial eqOcc := by
  refine ⟨eqOcc_feasible, fun y hy ↦ ?_⟩
  have hm := hy.total_mass game.base
  norm_num [game, initial, eqOcc, objective, population, FiniteMDP.occupancyCost] at hm ⊢
  linarith

private def potential (m : Bool → ℝ) : ℝ := (1 / 2) * (m false) ^ 2 + (3 / 2) * m true

private lemma potential_derivative (m : Bool → ℝ) :
    HasFDerivAt potential (game.couplingFunctional m) m := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) false m).pow 2).const_mul (1 / 2)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) true m).const_mul (3 / 2))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [couplingFunctional_apply, game]
  ring

private lemma potential_convex : ConvexOn ℝ univ potential := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (1 / 2) * (a * x false + b * y false) ^ 2 + (3 / 2) * (a * x true + b * y true) ≤
    a * ((1 / 2) * (x false) ^ 2 + (3 / 2) * x true) +
      b * ((1 / 2) * (y false) ^ 2 + (3 / 2) * y true)
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x false - y false))
  obtain rfl := eq_sub_of_add_eq hab
  nlinarith only [hh]

private lemma eqOcc_potential_min :
    IsMinOn (game.potentialObjective potential) {x | game.base.IsOccupancy initial x} eqOcc :=
  (game.isEquilibrium_iff_isMinOn_potentialObjective eqOcc_feasible
    (game.convexOn_potentialObjective potential_convex (fun _ _ ↦ mem_univ _))
    (potential_derivative _)).mp eqOcc_equilibrium

-- The construction produces a policy with the independently calculated sharp
-- potential value and the actual full-history representative-agent guarantee.
example : ∃ π : StationaryPolicy Bool (fun _ ↦ Bool),
    game.IsEquilibrium initial (game.base.occupancy π initial) ∧
      game.potentialObjective potential (game.base.occupancy π initial) = 15 / 8 ∧
      ∀ σ : FullHistoryPolicy (fun _ : Bool ↦ Bool),
        (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn
          (fun _ _ ↦ π) initial ≤
        (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn σ initial := by
  obtain ⟨π, hmin, heq, hhist⟩ := game.exists_potential_equilibrium_policy initial_mem
    (fun x _ ↦ potential_derivative (population x))
  refine ⟨π, heq, ?_, hhist⟩
  have hv : game.potentialObjective potential (game.base.occupancy π initial) =
      game.potentialObjective potential eqOcc := le_antisymm (hmin eqOcc_feasible)
        (eqOcc_potential_min (game.base.occupancy_feasible π initial_mem))
  norm_num [potentialObjective, potential, FiniteMDP.occupancyCost, game, eqOcc, population] at hv ⊢
  exact hv

-- Convex potential gives only non-strict monotonicity in general. Distinct
-- populations differing in the unused coordinate have zero coupling pairing.
example : ¬game.IsStrictLasryLionsMonotone := by
  intro h
  have hne : (0 : Bool → ℝ) ≠ Pi.single true 1 := by
    intro heq
    have hv := congrArg (fun m : Bool → ℝ ↦ m true) heq
    norm_num at hv
  have hh := h 0 (Pi.single true 1) hne
  norm_num [game, Pi.single_apply] at hh

private def couplingDerivative : (Bool → ℝ) →L[ℝ] (Bool → ℝ) :=
  ContinuousLinearMap.pi fun s ↦ if s then 0 else ContinuousLinearMap.proj false

private lemma coupling_derivative (m : Bool → ℝ) :
    HasFDerivAt game.coupling couplingDerivative m := by
  refine hasFDerivAt_pi.mpr fun s ↦ ?_
  cases s
  · simpa [game, couplingDerivative] using
      (hasFDerivAt_apply (𝕜 := ℝ) false m)
  · simpa [game, couplingDerivative] using
      (hasFDerivAt_const (𝕜 := ℝ) (3 / 2 : ℝ) m)

-- The original equilibrium is not a planner optimum: an explicitly feasible
-- competitor has lower actual social cost, not just lower potential.
example : game.socialObjective eqOcc = 3 ∧ game.socialObjective planOcc = 5 / 2 ∧
    ¬IsMinOn game.socialObjective {x | game.base.IsOccupancy initial x} eqOcc := by
  have heq : game.socialObjective eqOcc = 3 := by
    norm_num [socialObjective, objective, game, eqOcc, population, FiniteMDP.occupancyCost]
  have hplan : game.socialObjective planOcc = 5 / 2 := by
    norm_num [socialObjective, objective, game, planOcc, population, FiniteMDP.occupancyCost]
  refine ⟨heq, hplan, fun hmin ↦ ?_⟩
  have hh : game.socialObjective eqOcc ≤ game.socialObjective planOcc := hmin planOcc_feasible
  rw [heq, hplan] at hh
  norm_num at hh

example (m : Bool → ℝ) :
    (game.marginalCostGame (fun _ ↦ couplingDerivative)).coupling m false = 2 * m false ∧
    (game.marginalCostGame (fun _ ↦ couplingDerivative)).coupling m true = 3 / 2 := by
  constructor <;> rw [marginalCostGame_coupling] <;>
    simp [game, couplingDerivative, two_mul]

private lemma planOcc_social_min :
    IsMinOn game.socialObjective {x | game.base.IsOccupancy initial x} planOcc := by
  intro x hx
  have hm := hx.total_mass game.base
  have hf := hx.2 false
  have hnn := hx.1 false false
  have hnn' := hx.1 true false
  norm_num [game, initial, population] at hm hf
  change game.socialObjective planOcc ≤ game.socialObjective x
  norm_num [socialObjective, objective, game, planOcc, population, FiniteMDP.occupancyCost]
  nlinarith [sq_nonneg ((x false false + x false true) - 1)]

example : ∃ π : StationaryPolicy Bool (fun _ ↦ Bool),
    game.socialObjective (game.base.occupancy π initial) = 5 / 2 ∧
      (game.marginalCostGame (fun _ ↦ couplingDerivative)).IsEquilibrium initial
        (game.base.occupancy π initial) := by
  obtain ⟨π, hmin, heq⟩ := game.exists_social_minimizer_policy (fun _ ↦ couplingDerivative)
    initial_mem (fun x _ ↦ coupling_derivative (population x))
  refine ⟨π, ?_, heq⟩
  have hv : game.socialObjective (game.base.occupancy π initial) = game.socialObjective planOcc :=
    le_antisymm (hmin planOcc_feasible)
      (planOcc_social_min (game.base.occupancy_feasible π initial_mem))
  norm_num [socialObjective, objective, game, planOcc, population, FiniteMDP.occupancyCost] at hv ⊢
  exact hv

private lemma social_population_convex : ConvexOn ℝ univ game.socialPopulationCost := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x false - y false))
  norm_num [socialPopulationCost, game]
  obtain rfl := eq_sub_of_add_eq hab
  nlinarith only [hh]

-- The planner optimum is an equilibrium of the marginal-cost game, and is
-- not an equilibrium for the original individual costs.
example : (game.marginalCostGame (fun _ ↦ couplingDerivative)).IsEquilibrium initial planOcc ∧
    ¬game.IsEquilibrium initial planOcc := by
  have hc : ConvexOn ℝ {x | game.base.IsOccupancy initial x} game.socialObjective := by
    have hh := (game.marginalCostGame (fun _ ↦ couplingDerivative)).convexOn_potentialObjective
      (μ := initial) social_population_convex (fun _ _ ↦ mem_univ _)
    convert! hh using 1
  constructor
  · exact (game.isMinOn_socialObjective_iff_equilibrium_marginalCostGame
      (fun _ ↦ couplingDerivative) planOcc_feasible hc
      (coupling_derivative _)).mp planOcc_social_min
  · intro heq
    have hh : game.objective (population planOcc) planOcc ≤
        game.objective (population planOcc) eqOcc := heq.2 eqOcc eqOcc_feasible
    norm_num [objective, game, planOcc, eqOcc, population, FiniteMDP.occupancyCost] at hh

private def negativeGame : FiniteMeanFieldGame Bool (fun _ ↦ Bool) :=
  { game with coupling := fun m ↦ -m }
private def negativePotential (m : Bool → ℝ) : ℝ :=
  -((1 / 2) * ((m false) ^ 2 + (m true) ^ 2))
private def uniform (_ : Bool) : ℝ := 1 / 2
private def balanced (_ _ : Bool) : ℝ := 1 / 2
private def extreme (s a : Bool) : ℝ := if a then 0 else (if s then 1 / 2 else 3 / 2)

private lemma uniform_mem : uniform ∈ OptimizationDynamics.simplex Bool := by
  norm_num [uniform, OptimizationDynamics.simplex, Bool.forall_bool]

private lemma balanced_feasible : negativeGame.base.IsOccupancy uniform balanced := by
  constructor
  · intro s a
    norm_num [balanced]
  · intro s
    cases s <;> norm_num [negativeGame, game, uniform, balanced, Pi.single_apply]

private lemma extreme_feasible : negativeGame.base.IsOccupancy uniform extreme := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [extreme]
  · intro s
    cases s <;> norm_num [negativeGame, game, uniform, extreme, Pi.single_apply]

private lemma negative_derivative (m : Bool → ℝ) :
    HasFDerivAt negativePotential (negativeGame.couplingFunctional m) m := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) false m).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) true m).pow 2)).const_mul (1 / 2)).neg
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [couplingFunctional_apply, negativeGame]
  ring

-- Nonconvexity permits an equilibrium with a strictly worse potential value.
example : negativeGame.IsEquilibrium uniform balanced ∧
    ¬IsMinOn (negativeGame.potentialObjective negativePotential)
      {x | negativeGame.base.IsOccupancy uniform x} balanced := by
  constructor
  · refine ⟨balanced_feasible, fun y hy ↦ ?_⟩
    have hm := hy.total_mass negativeGame.base
    norm_num [negativeGame, game, uniform, balanced, objective, population,
      FiniteMDP.occupancyCost] at hm ⊢
    linarith
  · intro hmin
    have hh : negativeGame.potentialObjective negativePotential balanced ≤
        negativeGame.potentialObjective negativePotential extreme := hmin extreme_feasible
    norm_num [potentialObjective, negativePotential, negativeGame, game, balanced, extreme,
      population, FiniteMDP.occupancyCost] at hh

-- Nevertheless the nonconvex potential construction still produces an actual
-- minimizing policy; the stronger existence theorem requires no convexity.
example : ∃ π : StationaryPolicy Bool (fun _ ↦ Bool),
    IsMinOn (negativeGame.potentialObjective negativePotential)
      {x | negativeGame.base.IsOccupancy uniform x} (negativeGame.base.occupancy π uniform) ∧
      negativeGame.IsEquilibrium uniform (negativeGame.base.occupancy π uniform) := by
  obtain ⟨π, hmin, heq, _⟩ := negativeGame.exists_potential_equilibrium_policy uniform_mem
    (fun x _ ↦ negative_derivative (population x))
  exact ⟨π, hmin, heq⟩

end OptimizationDynamicsTest.MeanFieldPotential
