/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.StateDependentExistence
import OptimizationDynamics.DecisionProcess.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# State-dependent actions and unequal discounts

State `false` has one admissible action per player; state `true` has two. Transitions always
move to `true`. Player `false` has discount zero and cost three in `true`; player `true` has
discount one half and cost two in `true`. Their values are therefore different even though
they share the same transition. The equilibrium witness comes from Fink's theorem.
-/

open OptimizationDynamics

namespace OptimizationDynamicsTest.MarkovEquilibrium

private abbrev Action (s : Bool) (_ : Bool) := Fin (if s then 2 else 1)

private instance (s i : Bool) : Nonempty (Action s i) :=
  ⟨⟨0, by cases s <;> decide⟩⟩

private noncomputable def game : FiniteStateMarkovGame Bool Bool Action where
  transition _ _ := Pi.single true 1
  transition_mem _ _ := single_mem_simplex true
  cost i s _ := if s then (if i then 2 else 3) else 0
  discount i := if i then 1 / 2 else 0
  discount_lt_one i := by cases i <;> norm_num

private def values (i s : Bool) : ℝ :=
  if i then (if s then 4 else 2) else (if s then 3 else 0)

private theorem values_eq (π : FiniteStateMarkovGame.PolicyProfile
    (S := Bool) (A := Action)) (i : Bool) : game.playerValue π i = values i := by
  apply ((game.playerMDP i).policyValue_unique (FiniteStateMarkovGame.jointPolicy π) ?_).symm
  funext s
  rw [FiniteMDP.policyOperator]
  have hone (a : (j : Bool) → Action s j) :
      (game.playerMDP i).actionValue (values i) s a = values i s := by
    cases i <;> cases s <;>
      norm_num [FiniteMDP.actionValue, game, FiniteStateMarkovGame.playerMDP,
        values, FiniteProbability.expectation, Pi.single_apply]
  change (∑ a, (FiniteStateMarkovGame.jointPolicy π s).1 a *
    (game.playerMDP i).actionValue (values i) s a) = _
  simp_rw [hone]
  exact FiniteProbability.expectation_const (FiniteStateMarkovGame.jointPolicy π s).property _

example : ∃ π, game.IsMarkovPerfect π ∧ game.playerValue π false true = 3 ∧
    game.playerValue π true false = 2 := by
  obtain ⟨π, hπ⟩ := game.exists_isMarkovPerfect
  exact ⟨π, hπ, by rw [values_eq]; rfl, by rw [values_eq]; rfl⟩

end OptimizationDynamicsTest.MarkovEquilibrium
