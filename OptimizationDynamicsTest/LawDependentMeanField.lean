/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.LawDependent
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Original population-dependent transition regressions

Both the costs and transition probabilities depend on the probability law. Two
explicit policies have the same normalized discounted equilibrium population,
while their actual time-one laws differ from each other and from that population.
Constant pure policies supply self-consistent populations which fail optimality.
-/

noncomputable section
open Finset Set OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame.LawDependent
namespace OptimizationDynamicsTest.LawDependentMeanField

private def capped (q : Bool → ℝ) : ℝ := max 0 (min 1 (q true))
private lemma capped_bounds (q : Bool → ℝ) : 0 ≤ capped q ∧ capped q ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private def game (q : Bool → ℝ) : FiniteMDP Bool (fun _ ↦ Bool) where
  transition _ a t :=
    let r := (capped q + if a then 1 else 0) / 2
    if t then r else 1 - r
  transition_mem _ a := by
    have hb := capped_bounds q
    constructor
    · intro t
      cases a <;> cases t <;> dsimp <;> linarith
    · cases a <;> simp
  cost s _ := if s then q true else 1 / 4
  discount := 1 / 2
  discount_lt_one := by norm_num

private def initial (s : Bool) : ℝ := if s then 0 else 1
private lemma initial_mem : initial ∈ OptimizationDynamics.simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]
private lemma continuous_cost (s a : Bool) : Continuous (fun q ↦ (game q).cost s a) := by
  cases s <;> dsimp [game] <;> fun_prop
private lemma continuous_transition (s a t : Bool) :
    Continuous (fun q ↦ (game q).transition s a t) := by
  cases t <;> dsimp [game, capped] <;> fun_prop

-- The general theorem takes just these original data, not a continuity or optimizer certificate.
example : ∃ (q : Bool → ℝ), q ∈ OptimizationDynamics.simplex Bool ∧
    ∃ π : StationaryPolicy Bool (fun _ ↦ Bool),
    normalizedPopulation (1 / 2) ((game q).occupancy π initial) = q ∧
      ∀ σ : FullHistoryPolicy (fun _ : Bool ↦ Bool),
        (game q).historyReturn (fun _ _ ↦ π) initial ≤ (game q).historyReturn σ initial :=
  exists_equilibrium_policy game (1 / 2) (fun _ ↦ rfl)
    continuous_cost continuous_transition initial_mem

private def eqLaw (s : Bool) : ℝ := if s then 1 / 4 else 3 / 4
private def mixed : StationaryPolicy Bool (fun _ ↦ Bool) := fun _ ↦
  ⟨fun a ↦ if a then 3 / 4 else 1 / 4, by norm_num [OptimizationDynamics.simplex, Bool.forall_bool]⟩
private def switching : StationaryPolicy Bool (fun _ ↦ Bool) :=
  FiniteControlledProcess.purePolicy (fun s ↦ !s)
private def mixedOcc (s a : Bool) : ℝ :=
  if s then (if a then 3 / 8 else 1 / 8) else (if a then 9 / 8 else 3 / 8)
private def switchingOcc (s a : Bool) : ℝ :=
  if s then (if a then 0 else 1 / 2) else (if a then 3 / 2 else 0)

private lemma mixed_feasible : (game eqLaw).IsOccupancy initial mixedOcc := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [mixedOcc]
  · intro t
    cases t <;> norm_num [game, capped, eqLaw, initial, mixedOcc]
private lemma switching_feasible : (game eqLaw).IsOccupancy initial switchingOcc := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [switchingOcc]
  · intro t
    cases t <;> norm_num [game, capped, eqLaw, initial, switchingOcc]
private lemma mixed_actual : (game eqLaw).occupancy mixed initial = mixedOcc := by
  apply mixed_feasible.eq_occupancy _ initial_mem
  intro s a
  cases s <;> cases a <;> norm_num [mixedOcc, mixed]
private lemma switching_actual : (game eqLaw).occupancy switching initial = switchingOcc := by
  apply switching_feasible.eq_occupancy _ initial_mem
  intro s a
  cases s <;> cases a <;>
    norm_num [switchingOcc, switching, FiniteControlledProcess.purePolicy, Pi.single_apply]

private lemma mixed_population : normalizedPopulation (1 / 2) mixedOcc = eqLaw := by
  ext s
  cases s <;> norm_num [normalizedPopulation, FiniteMeanFieldGame.population, mixedOcc, eqLaw]
private lemma switching_population : normalizedPopulation (1 / 2) switchingOcc = eqLaw := by
  ext s
  cases s <;> norm_num [normalizedPopulation, FiniteMeanFieldGame.population, switchingOcc, eqLaw]
private lemma cost_at_equilibrium {x : Bool → Bool → ℝ}
    (hx : (game eqLaw).IsOccupancy initial x) : (game eqLaw).occupancyCost x = 1 / 2 := by
  have hm : (∑ s, ∑ a, x s a) = 2 := by
    have h := hx.total_mass (game eqLaw)
    norm_num [game, initial] at h
    simpa using h
  have hc (s a : Bool) : (game eqLaw).cost s a = 1 / 4 := by
    cases s <;> norm_num [game, eqLaw]
  simp only [FiniteMDP.occupancyCost, hc, ← sum_mul]
  rw [hm]
  norm_num
private lemma equilibrium_of_feasible {x : Bool → Bool → ℝ}
    (hx : (game eqLaw).IsOccupancy initial x)
    (hp : normalizedPopulation (1 / 2) x = eqLaw) : IsEquilibrium game (1 / 2) initial x := by
  dsimp only [IsEquilibrium]
  rw [hp]
  refine ⟨hx, fun y hy ↦ ?_⟩
  change (game eqLaw).occupancyCost x ≤ (game eqLaw).occupancyCost y
  rw [cost_at_equilibrium hx, cost_at_equilibrium hy]

example : IsEquilibrium game (1 / 2) initial mixedOcc :=
  equilibrium_of_feasible mixed_feasible mixed_population
example : IsEquilibrium game (1 / 2) initial switchingOcc :=
  equilibrium_of_feasible switching_feasible switching_population

example (σ : FullHistoryPolicy (fun _ : Bool ↦ Bool)) :
    (game eqLaw).historyReturn (fun _ _ ↦ mixed) initial ≤
      (game eqLaw).historyReturn σ initial := by
  have h := (equilibrium_of_feasible mixed_feasible mixed_population).historyReturn_le
    game (1 / 2) initial_mem mixed (by simpa only [mixed_population] using mixed_actual) σ
  simpa only [mixed_population] using h

-- Actual next-state laws are not the normalized discounted occupation law.
example : (game eqLaw).nextDistribution mixed initial true = 1 / 2 := by
  norm_num [FiniteControlledProcess.nextDistribution, FiniteControlledProcess.policyTransition,
    FiniteProbability.mix, game, capped, eqLaw, initial, mixed]
example : (game eqLaw).nextDistribution switching initial true = 5 / 8 := by
  norm_num [FiniteControlledProcess.nextDistribution, FiniteControlledProcess.policyTransition,
    FiniteProbability.mix, game, capped, eqLaw, initial, switching,
    FiniteControlledProcess.purePolicy, Pi.single_apply]
example : (game (fun _ ↦ 0)).transition false false true = 0 ∧
    (game eqLaw).transition false false true = 1 / 8 := by
  norm_num [game, capped, eqLaw]

private def pure (a : Bool) : StationaryPolicy Bool (fun _ ↦ Bool) :=
  FiniteControlledProcess.purePolicy (fun _ ↦ a)
private def pureValue (q : Bool → ℝ) (a s : Bool) : ℝ :=
  let r := (capped q + if a then 1 else 0) / 2
  (if s then q true else 1 / 4) + (1 - r) * (1 / 4) + r * q true
private lemma pure_value (q : Bool → ℝ) (a : Bool) :
    (game q).policyValue (pure a) = pureValue q a := by
  apply ((game q).policyValue_unique (pure a) ?_).symm
  ext s
  rw [FiniteMDP.policyOperator, pure, FiniteControlledProcess.expectation_purePolicy]
  cases s <;> simp [FiniteMDP.actionValue, FiniteProbability.expectation, game, pureValue] <;> ring
private lemma pure_return (q : Bool → ℝ) (a : Bool) :
    (game q).historyReturn (fun _ _ ↦ pure a) initial = pureValue q a false := by
  rw [(game q).historyReturn_stationary _ initial_mem, pure_value]
  simp [FiniteProbability.expectation, initial]

private def zeroLaw (s : Bool) : ℝ := if s then 0 else 1
private def oneLaw (s : Bool) : ℝ := if s then 1 / 3 else 2 / 3
private def zeroOcc (s a : Bool) : ℝ := if s then 0 else (if a then 0 else 2)
private def oneOcc (s a : Bool) : ℝ := if a then (if s then 2 / 3 else 4 / 3) else 0

private lemma zero_actual : (game zeroLaw).occupancy (pure false) initial = zeroOcc := by
  have hx : (game zeroLaw).IsOccupancy initial zeroOcc := by
    constructor
    · intro s a
      cases s <;> cases a <;> norm_num [zeroOcc]
    · intro t
      cases t <;> norm_num [game, capped, zeroLaw, initial, zeroOcc]
  apply hx.eq_occupancy _ initial_mem
  intro s a
  cases s <;> cases a <;>
    norm_num [zeroOcc, pure, FiniteControlledProcess.purePolicy, Pi.single_apply]
private lemma one_actual : (game oneLaw).occupancy (pure true) initial = oneOcc := by
  have hx : (game oneLaw).IsOccupancy initial oneOcc := by
    constructor
    · intro s a
      cases s <;> cases a <;> norm_num [oneOcc]
    · intro t
      cases t <;> norm_num [game, capped, oneLaw, initial, oneOcc]
  apply hx.eq_occupancy _ initial_mem
  intro s a
  cases s <;> cases a <;>
    norm_num [oneOcc, pure, FiniteControlledProcess.purePolicy, Pi.single_apply]

-- Consistency alone does not imply representative-agent optimality.
example : normalizedPopulation (1 / 2) ((game zeroLaw).occupancy (pure false) initial) =
    zeroLaw := by
  rw [zero_actual]
  ext s
  cases s <;> norm_num [normalizedPopulation, FiniteMeanFieldGame.population, zeroOcc, zeroLaw]
example : normalizedPopulation (1 / 2) ((game oneLaw).occupancy (pure true) initial) =
    oneLaw := by
  rw [one_actual]
  ext s
  cases s <;> norm_num [normalizedPopulation, FiniteMeanFieldGame.population, oneOcc, oneLaw]
example : (game zeroLaw).historyReturn (fun _ _ ↦ pure false) initial = 1 / 2 ∧
    (game zeroLaw).historyReturn (fun _ _ ↦ pure true) initial = 3 / 8 := by
  rw [pure_return, pure_return]
  norm_num [pureValue, zeroLaw, capped]
example : (game oneLaw).historyReturn (fun _ _ ↦ pure true) initial = 5 / 9 ∧
    (game oneLaw).historyReturn (fun _ _ ↦ pure false) initial = 37 / 72 := by
  rw [pure_return, pure_return]
  norm_num [pureValue, oneLaw, capped]

-- Stochastic rows and continuous costs alone do not ensure consistency.
-- This discontinuous transition switches away from exactly zero population.
private def discontinuousGame (q : Bool → ℝ) : FiniteMDP Bool (fun _ ↦ PUnit) where
  transition _ _ t := if q true = 0 then (if t then 1 else 0) else (if t then 0 else 1)
  transition_mem _ _ := by
    by_cases h : q true = 0 <;>
      norm_num [h, OptimizationDynamics.simplex, Bool.forall_bool]
  cost _ _ := 0
  discount := 1 / 2
  discount_lt_one := by norm_num

example : ¬ ∃ x, IsEquilibrium discontinuousGame (1 / 2) initial x := by
  rintro ⟨x, hx, _⟩
  have hm := hx.total_mass (discontinuousGame (normalizedPopulation (1 / 2) x))
  norm_num [discontinuousGame, initial] at hm
  have hp : normalizedPopulation (1 / 2) x true = (1 / 2) * x true PUnit.unit := by
    norm_num [normalizedPopulation, FiniteMeanFieldGame.population]
  have hf := hx.2 true
  by_cases hz : normalizedPopulation (1 / 2) x true = 0
  · norm_num [discontinuousGame, initial, hz] at hf
    rw [hp] at hz
    linarith
  · norm_num [discontinuousGame, initial, hz] at hf
    exact hz (by rw [hp, hf]; ring)

end OptimizationDynamicsTest.LawDependentMeanField
