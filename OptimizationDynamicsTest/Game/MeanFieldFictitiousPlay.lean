/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MeanField.FiniteFictitiousPlay
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.NormNum

/-!
# Actual discounted fictitious play in a congestion game

Two states and action-selected transitions give a population-dependent congestion
cost and an independently known equilibrium potential 15/8. Actual response
optimality forces successive populations (2,0), then (4/3,2/3). A derived affine
continuous-linear frozen field supplies the smoothness bound for actual learning
rates and potential convergence. The actual second policy still admits a precise
full-history-admissible improvement of 1/9; its potential gap is 1/72.
-/

noncomputable section
open Finset Set Filter Topology OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame
namespace OptimizationDynamicsTest.MeanFieldFictitiousPlay

private def game : FiniteMeanFieldGame Bool (fun _ ↦ Bool) where
  base := {
    transition _ a := Pi.single a 1
    transition_mem _ a := single_mem_simplex a
    cost _ _ := 0
    discount := 1 / 2
    discount_lt_one := by norm_num }
  coupling m s := if s then 3 / 2 else m false

private def initial (s : Bool) : ℝ := if s then 0 else 1
private def start (_ a : Bool) : ℝ := if a then 1 else 0
private def extreme (s a : Bool) : ℝ := if a then 0 else (if s then 0 else 2)
private def eqOcc (s a : Bool) : ℝ :=
  if s then (if a then 1 / 2 else 0) else (if a then 1 / 2 else 1)

private lemma initial_mem : initial ∈ OptimizationDynamics.simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]
private lemma start_feasible : game.base.IsOccupancy initial start := by
  constructor
  · intro s a
    cases a <;> norm_num [start]
  · intro s
    cases s <;> norm_num [game, initial, start, Pi.single_apply]
private lemma extreme_feasible : game.base.IsOccupancy initial extreme := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [extreme]
  · intro s
    cases s <;> norm_num [game, initial, extreme, Pi.single_apply]

private lemma mass {x : Bool → Bool → ℝ} (hx : game.base.IsOccupancy initial x) :
    population x false + population x true = 2 := by
  have hm := hx.total_mass game.base
  norm_num [game, initial, population] at hm ⊢
  linarith
private lemma bounds {x : Bool → Bool → ℝ} (hx : game.base.IsOccupancy initial x) :
    1 ≤ population x false ∧ population x false ≤ 2 := by
  have hf := hx.2 false
  have hnn := hx.1 false false
  have hnn' := hx.1 true false
  have ht : 0 ≤ population x true := Finset.sum_nonneg (fun a _ ↦ hx.1 true a)
  have hm := mass hx
  norm_num [game, initial, population, Pi.single_apply] at hf
  constructor
  · norm_num [population]
    linarith
  · linarith

private lemma objective_formula (m : Bool → ℝ) (x : Bool → Bool → ℝ) :
    game.objective m x = population x false * m false + population x true * (3 / 2) := by
  simp [objective, game, FiniteMDP.occupancyCost]
  ring
private lemma start_population : population start = fun _ : Bool ↦ (1 : ℝ) := by
  ext s
  cases s <;> norm_num [population, start]
private lemma extreme_population :
    population extreme = fun s : Bool ↦ if s then 0 else (2 : ℝ) := by
  ext s
  cases s <;> norm_num [population, extreme]

private lemma first_response : population (game.fictitiousPlayResponse initial_mem
    (population start)) = fun s : Bool ↦ if s then 0 else (2 : ℝ) := by
  let y := game.fictitiousPlayResponse initial_mem (population start)
  have hy := game.fictitiousPlayResponse_isBestResponse initial_mem (population start)
  have hb := bounds hy.1
  have hm := mass hy.1
  have hh := hy.2 extreme extreme_feasible
  rw [objective_formula, objective_formula,
    show population start false = 1 from congrFun start_population false, extreme_population] at hh
  norm_num at hh
  have hf : population y false = 2 := by dsimp only [y]; linarith
  have ht : population y true = 0 := by dsimp only [y]; linarith
  ext s
  cases s
  · exact hf
  · exact ht

private lemma first_iterate : population (game.fictitiousPlay initial_mem start 1) =
    fun s : Bool ↦ if s then 0 else (2 : ℝ) := by
  have heq : game.fictitiousPlay initial_mem start 1 =
      game.fictitiousPlayResponse initial_mem (population start) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, game.fictitiousPlay_succ,
      game.fictitiousPlay_zero, frankWolfeStepSize_zero]
    simp
  rw [heq]
  exact first_response

private lemma second_response : population (game.fictitiousPlayResponse initial_mem
    (population (game.fictitiousPlay initial_mem start 1))) = fun _ : Bool ↦ (1 : ℝ) := by
  let y := game.fictitiousPlayResponse initial_mem
    (population (game.fictitiousPlay initial_mem start 1))
  have hy := game.fictitiousPlayResponse_isBestResponse initial_mem
    (population (game.fictitiousPlay initial_mem start 1))
  have hb := bounds hy.1
  have hm := mass hy.1
  have hh := hy.2 start start_feasible
  rw [objective_formula, objective_formula,
    show population (game.fictitiousPlay initial_mem start 1) false = 2 from
      congrFun first_iterate false] at hh
  rw [start_population] at hh
  norm_num at hh
  have hf : population y false = 1 := by dsimp only [y]; linarith
  have ht : population y true = 1 := by dsimp only [y]; linarith
  ext s
  cases s
  · exact hf
  · exact ht

private lemma second_iterate : population (game.fictitiousPlay initial_mem start 2) =
    fun s : Bool ↦ if s then (2 / 3 : ℝ) else 4 / 3 := by
  change population (game.fictitiousPlay initial_mem start (1 + 1)) = _
  rw [game.fictitiousPlay_population_succ, second_response, first_iterate]
  ext s
  cases s <;> norm_num [frankWolfeStepSize]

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

private def coordinateSum : (Bool → Bool → ℝ) →L[ℝ] ℝ :=
  ∑ a : Bool, (ContinuousLinearMap.proj a : (Bool → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj false : (Bool → Bool → ℝ) →L[ℝ] (Bool → ℝ))
private lemma coordinateSum_apply (x : Bool → Bool → ℝ) : coordinateSum x = population x false := by
  simp [coordinateSum, population]
private def fieldLinear : (Bool → Bool → ℝ) →L[ℝ] StrongDual ℝ (Bool → Bool → ℝ) :=
  coordinateSum.smulRight coordinateSum
private lemma field_affine (x : Bool → Bool → ℝ) :
    game.objectiveFunctional (population x) = fieldLinear x + game.objectiveFunctional 0 := by
  ext h
  simp only [add_apply, objectiveFunctional_apply, fieldLinear,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, coordinateSum_apply,
    objective_formula, Pi.zero_apply]
  ring
private lemma field_lipschitz : LipschitzWith ‖fieldLinear‖₊
    (fun x : Bool → Bool → ℝ ↦ game.objectiveFunctional (population x)) := by
  rw [show (fun x : Bool → Bool → ℝ ↦ game.objectiveFunctional (population x)) =
      (fun x ↦ fieldLinear x + game.objectiveFunctional 0) from funext field_affine]
  intro x y
  simpa only [edist_add_right] using fieldLinear.lipschitzWith x y

example {K : ℕ} (hK : 1 ≤ K) : ∃ k ∈ Finset.Icc K (2 * K), ∃ π : StationaryPolicy Bool
    (fun _ ↦ Bool), game.base.occupancy π initial = game.fictitiousPlay initial_mem start k ∧
      ∀ σ : FullHistoryPolicy (fun _ : Bool ↦ Bool),
        (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn
          (fun _ _ ↦ π) initial ≤
        (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn σ initial +
          9 * ((‖fieldLinear‖₊ : ℝ) * Metric.diam {x | game.base.IsOccupancy initial x} ^ 2) /
            (2 * ((K : ℝ) + 1)) := by
  exact game.fictitiousPlay_exists_history_return_le_add initial_mem
    (fun x _ ↦ potential_derivative (population x))
    (game.convexOn_potentialObjective potential_convex (fun _ _ ↦ mem_univ _))
    field_lipschitz.lipschitzOnWith start_feasible hK

private lemma base_cost_zero (x : Bool → Bool → ℝ) : game.base.occupancyCost x = 0 := by
  simp [FiniteMDP.occupancyCost, game]

example : game.potentialObjective potential (game.fictitiousPlay initial_mem start 2) - 15 / 8 =
    1 / 72 := by
  unfold potentialObjective
  rw [base_cost_zero, zero_add, second_iterate]
  norm_num [potential]

private lemma eqOcc_feasible : game.base.IsOccupancy initial eqOcc := by
  constructor
  · intro s a
    cases s <;> cases a <;> norm_num [eqOcc]
  · intro s
    cases s <;> norm_num [game, initial, eqOcc, Pi.single_apply]

private lemma eqOcc_equilibrium : game.IsEquilibrium initial eqOcc := by
  refine ⟨eqOcc_feasible, fun y hy ↦ ?_⟩
  have hm := hy.total_mass game.base
  norm_num [game, initial, eqOcc, objective, population, FiniteMDP.occupancyCost] at hm ⊢
  linarith

example : Tendsto (fun n ↦ game.potentialObjective potential
    (game.fictitiousPlay initial_mem start n)) atTop (𝓝 (15 / 8)) := by
  have hc := game.convexOn_potentialObjective (μ := initial) potential_convex
    (fun _ _ ↦ mem_univ _)
  obtain ⟨z, hz, ht⟩ := game.fictitiousPlay_exists_equilibrium_objective_limit initial_mem
    (fun x _ ↦ potential_derivative (population x)) hc
    field_lipschitz.lipschitzOnWith start_feasible
  have hzmin := (game.isEquilibrium_iff_isMinOn_potentialObjective hz.1 hc
    (potential_derivative (population z))).mp hz
  have heqmin := (game.isEquilibrium_iff_isMinOn_potentialObjective eqOcc_feasible hc
    (potential_derivative (population eqOcc))).mp eqOcc_equilibrium
  have hv : game.potentialObjective potential z = game.potentialObjective potential eqOcc :=
    le_antisymm (hzmin eqOcc_feasible) (heqmin hz.1)
  have heqval : game.potentialObjective potential eqOcc = 15 / 8 := by
    norm_num [potentialObjective, potential, FiniteMDP.occupancyCost, game, eqOcc, population]
  simpa only [hv, heqval] using ht

private lemma history_formula (m : Bool → ℝ) (π : StationaryPolicy Bool (fun _ ↦ Bool)) :
    (game.frozenMDP m).historyReturn (fun _ _ ↦ π) initial =
      game.objective m (game.base.occupancy π initial) := by
  rw [(game.frozenMDP m).historyReturn_stationary π initial_mem,
    game.objective_occupancy_eq_policyValue m π initial_mem]

-- The actual second policy is not yet a Nash response to its own population:
-- an explicit stationary (hence full-history-admissible) deviation improves by 1/9.
example : let π := game.fictitiousPlayPolicy initial_mem start_feasible 2
    let σ := game.base.policyOfOccupancy extreme_feasible
    (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn
        (fun _ _ ↦ π) initial -
      (game.frozenMDP (population (game.base.occupancy π initial))).historyReturn
        (fun _ _ ↦ σ) initial = 1 / 9 := by
  dsimp only
  rw [history_formula, history_formula, game.fictitiousPlayPolicy_occupancy,
    game.base.occupancy_policyOfOccupancy initial_mem extreme_feasible,
    objective_formula, objective_formula, second_iterate, extreme_population]
  norm_num

end OptimizationDynamicsTest.MeanFieldFictitiousPlay
