/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.Basic
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Stochastic.StateDependent
import OptimizationDynamics.Game.Stochastic.StateDependentExistence

/-!
# Equilibrium existence for the common-discount Markov-game interface

The existing model embeds exactly in the state-dependent, player-discount model. Its constructed
stationary equilibrium therefore uses the same policy profiles, transitions, costs, and values.
-/

@[expose] public section

namespace OptimizationDynamics.FiniteMarkovGame

variable {I S : Type*} {A : I → Type*} [Fintype S] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (A i)] (G : FiniteMarkovGame I S A)

/-- The state-dependent model with constant action families and a common player discount. -/
def toStateDependent : FiniteStateMarkovGame I S (fun _ i ↦ A i) where
  toFiniteControlledProcess := G.toFiniteControlledProcess
  cost := G.cost
  discount _ := G.discount
  discount_lt_one _ := G.discount_lt_one

/-- The embedding preserves each player's actual policy value. -/
@[simp]
theorem playerValue_toStateDependent (π : PolicyProfile (S := S) (A := A)) (i : I) :
    G.toStateDependent.playerValue π i = G.playerValue π i := rfl

/-- Both interfaces express exactly the same statewise policy comparison. -/
@[simp]
theorem isMarkovPerfect_toStateDependent_iff (π : PolicyProfile (S := S) (A := A)) :
    G.toStateDependent.IsMarkovPerfect π ↔ G.IsMarkovPerfect π := Iff.rfl

/-- Finite discounted Markov games admit a stationary Markov-perfect profile. This is the
common-discount, state-independent-action specialization of [fink1964], Theorem 2. -/
@[main_result, cite fink1964 "Theorem 2" (relation := specializes)]
theorem exists_isMarkovPerfect [∀ i, Nonempty (A i)] :
    ∃ π : PolicyProfile (S := S) (A := A), G.IsMarkovPerfect π :=
  G.toStateDependent.exists_isMarkovPerfect

/-- The common-discount coupled Bellman equations have a constructed simultaneous solution. -/
@[main_result, folklore]
theorem exists_coupled_bellman_best_response [∀ i, Nonempty (A i)] :
    ∃ π : PolicyProfile (S := S) (A := A),
      ∀ i, G.playerValue π i = (G.bestResponseMDP π i).optimalValue := by
  obtain ⟨π, hπ⟩ := G.exists_isMarkovPerfect
  exact ⟨π, (G.isMarkovPerfect_iff_bellman_best_response π).mp hπ⟩

end OptimizationDynamics.FiniteMarkovGame
