/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
import OptimizationDynamics.DecisionProcess.Finite.PolicyGradient
import OptimizationDynamics.DecisionProcess.Finite.PolicyGradientDomination
import OptimizationDynamics.Convergence.DecisionProcess.QIteration
import OptimizationDynamics.Game.Stochastic.ZeroSum
import OptimizationDynamics.Game.Stochastic.History
import OptimizationDynamics.Game.Stochastic.Approximate
import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Probability.StateActionProcess
import OptimizationDynamics.OptimalControl.FiniteHorizon
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Independent numerical checks for decision-process and control APIs

A two-state control problem checks the cost sign, transitions, policy values, and occupancy
LP optimum. Matching pennies checks that the matrix value uses genuinely mixed actions.
A terminal reward checks backward control induction, and a zero-discount instance checks
the discount boundary. All checks are ordinary kernel-checked proofs.
-/

open Finset OptimizationDynamics

namespace OptimizationDynamicsTest.DecisionProcesses

private noncomputable def twoState : FiniteMDP Bool (fun _ ↦ Bool) where
  toFiniteControlledProcess := FiniteControlledProcess.deterministic (fun _ a ↦ a)
  cost s _ := if s then 2 else 0
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

private def optimum (s : Bool) : ℝ := if s then 2 else 0
private def expensiveValue (s : Bool) : ℝ := if s then 4 else 2

private theorem twoState_discount : (twoState.discount : ℝ) = 1 / 2 := rfl

private theorem actionValue_twoState (v : Bool → ℝ) (s a : Bool) :
    twoState.actionValue v s a = (if s then 2 else 0) + 1 / 2 * v a := by
  rw [FiniteMDP.actionValue, twoState_discount]
  simp [twoState, FiniteControlledProcess.deterministic, FiniteProbability.expectation]

private theorem optimalValue_twoState : twoState.optimalValue = optimum := by
  apply (twoState.optimalValue_unique ?_).symm
  funext s
  apply le_antisymm
  · have h := twoState.bellmanOperator_le_actionValue optimum s false
    simpa [actionValue_twoState, optimum] using h
  · apply twoState.le_bellmanOperator
    intro a
    cases a <;> simp [actionValue_twoState, optimum]

example : twoState.optimalValue false = 0 ∧ twoState.optimalValue true = 2 := by
  rw [optimalValue_twoState]
  exact ⟨rfl, rfl⟩

example : twoState.optimalQ false true = 1 := by
  rw [twoState.optimalQ_eq_actionValue, optimalValue_twoState, actionValue_twoState]
  norm_num [optimum]

private noncomputable def expensivePolicy : StationaryPolicy Bool (fun _ ↦ Bool) :=
  FiniteControlledProcess.purePolicy (fun _ ↦ true)

private theorem policyValue_expensive : twoState.policyValue expensivePolicy = expensiveValue := by
  apply (twoState.policyValue_unique expensivePolicy ?_).symm
  funext s
  rw [FiniteMDP.policyOperator, expensivePolicy,
    FiniteControlledProcess.expectation_purePolicy, actionValue_twoState]
  cases s <;> norm_num [expensiveValue]

example : twoState.policyValue expensivePolicy false = 2 := by
  rw [policyValue_expensive]
  rfl

private def initial : Bool → ℝ := fun s ↦ if s then 0 else 1

private theorem initial_mem : initial ∈ simplex Bool := by
  constructor
  · intro s
    cases s <;> norm_num [initial]
  · simp [initial]

example : ∃ x, twoState.IsOccupancy initial x ∧ twoState.occupancyCost x = 0 ∧
    ∀ y, twoState.IsOccupancy initial y → 0 ≤ twoState.occupancyCost y := by
  obtain ⟨x, hx, hc, hopt⟩ := twoState.occupancy_linear_program initial_mem
  have hz : FiniteProbability.expectation initial twoState.optimalValue = 0 := by
    rw [optimalValue_twoState]
    simp [FiniteProbability.expectation, initial, optimum]
  exact ⟨x, hx, hc.trans hz, fun y hy ↦ by simpa [hc, hz] using hopt y hy⟩

example : (∑ s, ∑ a, twoState.occupancy expensivePolicy initial s a) = 2 := by
  calc
    (∑ s, ∑ a, twoState.occupancy expensivePolicy initial s a) =
        (∑ s, initial s) / (1 - twoState.discount) :=
      (twoState.occupancy_feasible expensivePolicy initial_mem).total_mass twoState
    _ = 2 := by rw [initial_mem.2, twoState_discount]; norm_num

example : twoState.occupancyCost (twoState.occupancy expensivePolicy initial) = 2 := by
  rw [twoState.occupancyCost_eq_policyValue _ initial_mem, policyValue_expensive]
  norm_num [FiniteProbability.expectation, initial, expensiveValue]

example : (∫ t, optimum t ∂twoState.toFiniteControlledProcess.toControlledMarkovProcess.transition
    (false, true)) = 2 := by
  rw [FiniteControlledProcess.integral_toControlledMarkovProcess]
  norm_num [twoState, FiniteControlledProcess.deterministic, FiniteProbability.expectation, optimum]

private noncomputable def zeroDiscount : FiniteMDP Bool (fun _ ↦ Bool) :=
  { twoState with discount := 0, discount_lt_one := by norm_num }

example : zeroDiscount.optimalValue = optimum := by
  apply (zeroDiscount.optimalValue_unique ?_).symm
  funext s
  apply le_antisymm
  · have h := zeroDiscount.bellmanOperator_le_actionValue optimum s false
    simpa [FiniteMDP.actionValue, zeroDiscount, twoState, optimum] using h
  · apply zeroDiscount.le_bellmanOperator
    intro a
    simp [FiniteMDP.actionValue, zeroDiscount, twoState, optimum]

example : zeroDiscount.optimalQ = zeroDiscount.cost := by
  rw [zeroDiscount.optimalQ_eq_actionValue]
  funext s a
  simp [FiniteMDP.actionValue, zeroDiscount]

private def pennies (a b : Bool) : ℝ := if a = b then 1 else -1
private noncomputable def half : Bool → ℝ := fun _ ↦ 1 / 2

private theorem half_mem : half ∈ simplex Bool := by
  norm_num [simplex, half, Bool.forall_bool]

private noncomputable def halfPolicy : StationaryPolicy Bool (fun _ ↦ Bool) :=
  fun _ ↦ ⟨half, half_mem⟩

private def halfValue (s : Bool) : ℝ := if s then 3 else 1

private theorem policyValue_half : twoState.policyValue halfPolicy = halfValue := by
  apply (twoState.policyValue_unique halfPolicy ?_).symm
  funext s
  change FiniteProbability.expectation half (fun a ↦ twoState.actionValue halfValue s a) =
    halfValue s
  simp only [actionValue_twoState]
  cases s <;> norm_num [FiniteProbability.expectation, half, halfValue]

private theorem half_stateOccupancy_mass :
    (∑ s, twoState.stateOccupancy halfPolicy initial s) = 2 := by
  have hrow (s : Bool) : (∑ a, twoState.occupancy halfPolicy initial s a) =
      twoState.stateOccupancy halfPolicy initial s := by
    simp only [FiniteMDP.occupancy, ← mul_sum, (halfPolicy s).2.2, mul_one]
  calc
    _ = ∑ s, ∑ a, twoState.occupancy halfPolicy initial s a :=
      sum_congr rfl fun s _ ↦ (hrow s).symm
    _ = (∑ s, initial s) / (1 - twoState.discount) :=
      (twoState.occupancy_feasible halfPolicy initial_mem).total_mass twoState
    _ = 2 := by rw [initial_mem.2, twoState_discount]; norm_num

private def increaseTrue (_s a : Bool) : ℝ := if a then 1 else -1

example : twoState.policyGradient halfPolicy initial increaseTrue = 2 := by
  rw [twoState.policy_gradient_formula halfPolicy initial_mem]
  have hQ (s : Bool) :
      (∑ a, increaseTrue s a * twoState.actionValue (twoState.policyValue halfPolicy) s a) = 1 := by
    rw [policyValue_half]
    cases s <;> norm_num [actionValue_twoState, increaseTrue, halfValue]
  simpa only [hQ, mul_one] using half_stateOccupancy_mass

private theorem bellman_half (s : Bool) :
    twoState.bellmanOperator (twoState.policyValue halfPolicy) s = halfValue s - 1 / 2 := by
  rw [policyValue_half]
  apply le_antisymm
  · calc
      _ ≤ twoState.actionValue halfValue s false :=
        twoState.bellmanOperator_le_actionValue halfValue s false
      _ = _ := by cases s <;> norm_num [actionValue_twoState, halfValue]
  · apply twoState.le_bellmanOperator
    intro a
    cases s <;> cases a <;> norm_num [actionValue_twoState, halfValue]

example : twoState.policyImprovementGap halfPolicy initial = 1 := by
  rw [twoState.policyImprovementGap_eq halfPolicy initial_mem]
  have hr (s : Bool) : twoState.policyValue halfPolicy s -
      twoState.bellmanOperator (twoState.policyValue halfPolicy) s = 1 / 2 := by
    rw [bellman_half, policyValue_half]
    ring
  simp only [hr, ← sum_mul, half_stateOccupancy_mass]
  norm_num

/-- At time two the current state is always false, but the action remembers the first
sampled action, which was a fair coin. Thus the policy cannot be replaced by a deterministic
function of only the present state without changing the state-action law. -/
private noncomputable def rememberFirstAction : FullHistoryPolicy (fun _ : Bool ↦ Bool)
  | 0, _ => fun _ ↦ ⟨half, half_mem⟩
  | 1, _ => FiniteControlledProcess.purePolicy (fun _ ↦ false)
  | 2, h => FiniteControlledProcess.purePolicy (fun _ ↦ h.1.2.2)
  | _ + 3, _ => FiniteControlledProcess.purePolicy (fun _ ↦ false)

example : twoState.historyJointLaw rememberFirstAction initial 2 false true = 1 / 2 := by
  change (∑ h : (ActionHistory (fun _ : Bool ↦ Bool) 0 × (Σ _ : Bool, Bool)) ×
      (Σ _ : Bool, Bool), twoState.historyStateLaw rememberFirstAction initial 2 h false *
        (rememberFirstAction 2 h false).1 true) = 1 / 2
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_unique]
  norm_num [FiniteControlledProcess.historyStateLaw, rememberFirstAction,
    FiniteControlledProcess.purePolicy, twoState, FiniteControlledProcess.deterministic,
    initial, half]

example : ∃ σ : StationaryPolicy Bool (fun _ ↦ Bool),
    twoState.occupancy σ initial =
      twoState.marginalOccupancy (twoState.historyJointLaw rememberFirstAction initial) ∧
    FiniteProbability.expectation initial (twoState.policyValue σ) =
      twoState.historyReturn rememberFirstAction initial :=
  twoState.stationary_realization_of_history_policy rememberFirstAction initial_mem

example : 0 ≤ twoState.historyReturn rememberFirstAction initial := by
  have h := twoState.optimalValue_le_historyReturn rememberFirstAction initial_mem
  simpa [optimalValue_twoState, FiniteProbability.expectation, initial, optimum] using h

private def zeroRowOccupancy (s a : Bool) : ℝ := if s then 0 else if a then 0 else 2

private theorem zeroRowOccupancy_feasible : twoState.IsOccupancy initial zeroRowOccupancy := by
  norm_num [FiniteMDP.IsOccupancy, twoState, zeroRowOccupancy, initial,
    FiniteControlledProcess.deterministic, Bool.forall_bool]
  change (2 : ℝ) = 1 + (1 / 2 : ℝ) * 2
  norm_num

example : (twoState.policyOfOccupancy zeroRowOccupancy_feasible true).1 true = 1 / 2 := by
  norm_num [FiniteMDP.policyOfOccupancy, zeroRowOccupancy, simplexBarycenter]

example : twoState.occupancy (twoState.policyOfOccupancy zeroRowOccupancy_feasible) initial =
    zeroRowOccupancy :=
  twoState.occupancy_policyOfOccupancy initial_mem zeroRowOccupancy_feasible

private noncomputable def pairPolicy :
    ControlledMarkovProcess.StateActionPolicy (S := Bool) (A := Bool) where
  initial := ProbabilityTheory.Kernel.deterministic (fun _ ↦ true) measurable_const
  continuation _ := ProbabilityTheory.Kernel.deterministic (fun _ ↦ false) measurable_const

private instance : ProbabilityTheory.IsMarkovKernel pairPolicy.initial := by
  dsimp [pairPolicy]
  infer_instance

private instance (n : ℕ) : ProbabilityTheory.IsMarkovKernel (pairPolicy.continuation n) := by
  dsimp [pairPolicy]
  infer_instance

example :
    (twoState.toFiniteControlledProcess.toControlledMarkovProcess.stateActionTrajectoryMeasure
      pairPolicy (MeasureTheory.Measure.dirac false)).map (fun x ↦ x 0) =
        MeasureTheory.Measure.dirac (false, true) := by
  rw [ControlledMarkovProcess.stateActionTrajectoryMeasure_map_zero]
  simp [ControlledMarkovProcess.initialStateActionLaw, pairPolicy,
    MeasureTheory.Measure.compProd_deterministic]

private theorem pennies_half_left (q : Bool → ℝ) : Game.matrixPayoff pennies half q = 0 := by
  simp [Game.matrixPayoff, FiniteProbability.expectation, pennies, half]
  ring

private theorem pennies_half_right (p : Bool → ℝ) : Game.matrixPayoff pennies p half = 0 := by
  simp [Game.matrixPayoff, FiniteProbability.expectation, pennies, half]

private theorem pennies_value : Game.matrixValue pennies = 0 := by
  let z : Game.MatrixSaddle pennies := {
    row := ⟨half, half_mem⟩
    col := ⟨half, half_mem⟩
    isSaddle := fun p _ q _ ↦ by rw [pennies_half_left, pennies_half_right] }
  exact z.payoff_eq_value.symm.trans (pennies_half_left half)

private noncomputable def repeatedPennies : FiniteZeroSumGame PUnit.{1} Bool Bool where
  jointModel := {
    toFiniteControlledProcess := FiniteControlledProcess.deterministic (fun _ _ ↦ PUnit.unit)
    cost := fun _ ab ↦ 1 + pennies ab.1 ab.2
    discount := ⟨1 / 2, by norm_num⟩
    discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num }

private theorem repeatedPennies_actionMatrix (s : PUnit) :
    repeatedPennies.actionMatrix (fun _ ↦ 2) s = fun a b ↦ pennies a b + 2 := by
  funext a b
  rw [FiniteZeroSumGame.actionMatrix, FiniteMDP.actionValue,
    FiniteProbability.expectation_const (repeatedPennies.jointModel.transition_mem s (a, b))]
  change 1 + pennies a b + (1 / 2 : ℝ) * 2 = pennies a b + 2
  ring

private theorem repeatedPennies_value : repeatedPennies.value = fun _ ↦ 2 := by
  apply (repeatedPennies.value_unique ?_).symm
  funext s
  rw [FiniteZeroSumGame.shapleyOperator, repeatedPennies_actionMatrix,
    Game.matrixValue_add_const, pennies_value]
  norm_num

private theorem repeatedPennies_residual_zero :
    repeatedPennies.shapleyResidual (fun _ ↦ 0) = 1 := by
  have hop : repeatedPennies.shapleyOperator (fun _ ↦ 0) = fun _ ↦ 1 := by
    funext s
    have hm : repeatedPennies.actionMatrix (fun _ ↦ 0) s = fun a b ↦ pennies a b + 1 := by
      funext a b
      rw [FiniteZeroSumGame.actionMatrix, FiniteMDP.actionValue,
        FiniteProbability.expectation_const (repeatedPennies.jointModel.transition_mem s (a, b))]
      change 1 + pennies a b + (1 / 2 : ℝ) * 0 = pennies a b + 1
      ring
    rw [FiniteZeroSumGame.shapleyOperator, hm, Game.matrixValue_add_const, pennies_value]
    norm_num
  rw [FiniteZeroSumGame.shapleyResidual, hop]
  change ‖(1 : PUnit.{1} → ℝ) - 0‖ = 1
  simp only [sub_zero, norm_one]

example (q : FiniteZeroSumGame.HistoryStrategy PUnit Bool Bool Bool) :
    repeatedPennies.historyValue (FiniteZeroSumGame.stationaryHistoryStrategy
      (repeatedPennies.minimizingPolicyAt (fun _ ↦ 0))) q (fun _ ↦ 1) ≤ 2 := by
  have h := repeatedPennies.historyValue_minimizingPolicyAt_le_residual (fun _ ↦ 0) q
    (by norm_num [simplex] : (fun _ : PUnit ↦ (1 : ℝ)) ∈ simplex PUnit)
  rw [repeatedPennies_residual_zero] at h
  simp only [FiniteProbability.expectation, mul_zero, sum_const_zero] at h
  change _ ≤ (0 : ℝ) + 1 / (1 - (1 / 2 : ℝ)) at h
  norm_num at h
  exact h

example (q : FiniteZeroSumGame.HistoryStrategy PUnit Bool Bool Bool) :
    repeatedPennies.historyValue
      (FiniteZeroSumGame.stationaryHistoryStrategy repeatedPennies.minimizingPolicy) q
        (fun _ ↦ 1) ≤ 2 := by
  have h := repeatedPennies.historyValue_minimizingPolicy_le q
    (by norm_num [simplex] : (fun _ : PUnit ↦ (1 : ℝ)) ∈ simplex PUnit)
  simpa only [repeatedPennies_value, FiniteProbability.expectation_const
    (by norm_num [simplex] : (fun _ : PUnit ↦ (1 : ℝ)) ∈ simplex PUnit)] using h

example (p : FiniteZeroSumGame.HistoryStrategy PUnit Bool Bool Bool) :
    2 ≤ repeatedPennies.historyValue p
      (FiniteZeroSumGame.stationaryHistoryStrategy repeatedPennies.maximizingPolicy)
        (fun _ ↦ 1) := by
  have h := repeatedPennies.le_historyValue_maximizingPolicy p
    (by norm_num [simplex] : (fun _ : PUnit ↦ (1 : ℝ)) ∈ simplex PUnit)
  simpa only [repeatedPennies_value, FiniteProbability.expectation_const
    (by norm_num [simplex] : (fun _ : PUnit ↦ (1 : ℝ)) ∈ simplex PUnit)] using h

example : ¬ ∃ a b : Bool, ∀ a' b', pennies a b' ≤ pennies a' b := by
  rintro ⟨a, b, h⟩
  have h' := h (!b) a
  cases a <;> cases b <;> norm_num [pennies] at h'

private def terminalControl : FiniteHorizonControl Bool (fun _ ↦ Bool) where
  nextState _ _ a := a
  runningCost _ _ a := if a then 1 else 0
  terminalCost s := if s then -4 else 0

example (s : Bool) : terminalControl.value 1 0 s = -3 := by
  apply le_antisymm
  · exact (terminalControl.value_le_step 0 0 s true).trans_eq
      (by norm_num [FiniteHorizonControl.value, terminalControl])
  · change -3 ≤ Finset.univ.inf' _ _
    apply Finset.le_inf'
    intro a _
    cases a <;> norm_num [FiniteHorizonControl.value, terminalControl]

end OptimizationDynamicsTest.DecisionProcesses
