/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv

/-!
# Games

A *game* with player set `ι` consists, for each player `i`, of a strategy set
`strategies i ⊆ E i` and a loss `loss i : (∀ j, E j) → ℝ` that the player *minimizes*. Utility
maximization games are covered by `Game.ofUtility`, which negates the utilities.

## Main definitions

* `Game ι E`: strategy sets and losses.
* `Game.profiles`: the feasible strategy profiles `∏ i, strategies i`.
* `Game.deviate x i y`: the profile `x` with player `i`'s strategy replaced by `y`.
* `Game.individualGradient i x`: the derivative of `y ↦ loss i (deviate x i y)` at `x i`.
* `Game.operator x`: the *game operator* `v ↦ ∑ i, individualGradient i x (v i)` on the product
  space, an element of `StrongDual ℝ (∀ i, E i)`. Monotonicity properties of games are properties
  of this operator.

## Conventions

Players minimize losses, so that the game operator of a monotone game is a monotone operator and
Nash equilibria solve its variational inequality (see `OptimizationDynamics.Game.Equilibrium`).
-/

@[expose] public section

namespace OptimizationDynamics

/-- A game with players `ι`: player `i` chooses a strategy in `strategies i ⊆ E i` and minimizes
`loss i` over profiles `x : ∀ j, E j`. -/
structure Game (ι : Type*) (E : ι → Type*) where
  /-- The strategy set of each player. -/
  strategies : ∀ i, Set (E i)
  /-- The loss of each player as a function of the strategy profile. -/
  loss : ι → (∀ j, E j) → ℝ

namespace Game

variable {ι : Type*} {E : ι → Type*} (G : Game ι E)

/-- The game in which player `i` maximizes the utility `u i`, i.e. minimizes `-u i`. -/
def ofUtility (strategies : ∀ i, Set (E i)) (u : ι → (∀ j, E j) → ℝ) : Game ι E where
  strategies := strategies
  loss i x := -u i x

/-- The feasible strategy profiles. -/
def profiles : Set (∀ i, E i) :=
  Set.univ.pi G.strategies

theorem mem_profiles {x : ∀ i, E i} : x ∈ G.profiles ↔ ∀ i, x i ∈ G.strategies i := by
  simp [profiles]

variable [DecidableEq ι]

/-- The profile `x` with player `i`'s strategy replaced by `y`. -/
def deviate (x : ∀ j, E j) (i : ι) (y : E i) : ∀ j, E j :=
  Function.update x i y

@[simp]
theorem deviate_self (x : ∀ j, E j) (i : ι) : deviate x i (x i) = x :=
  Function.update_eq_self i x

@[simp]
theorem deviate_same (x : ∀ j, E j) (i : ι) (y : E i) : deviate x i y i = y :=
  Function.update_self i y x

theorem deviate_of_ne (x : ∀ j, E j) {i j : ι} (h : j ≠ i) (y : E i) : deviate x i y j = x j :=
  Function.update_of_ne h y x

theorem deviate_mem_profiles {x : ∀ j, E j} (hx : x ∈ G.profiles) {i : ι} {y : E i}
    (hy : y ∈ G.strategies i) : deviate x i y ∈ G.profiles := by
  rw [mem_profiles] at hx ⊢
  intro j
  by_cases h : j = i
  · subst h
    simpa using hy
  · simpa [deviate_of_ne _ h] using hx j

/-! ### The game operator -/

section Operator

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- The *individual gradient* of player `i` at `x`: the derivative of the player's loss in its own
strategy, `fderiv ℝ (fun y ↦ loss i (deviate x i y)) (x i)`. -/
noncomputable def individualGradient (i : ι) (x : ∀ j, E j) : StrongDual ℝ (E i) :=
  fderiv ℝ (fun y ↦ G.loss i (deviate x i y)) (x i)

/-- The *game operator* (pseudo-gradient) at `x`: `v ↦ ∑ i, individualGradient i x (v i)`. -/
noncomputable def operator (x : ∀ j, E j) : StrongDual ℝ (∀ j, E j) :=
  ∑ i, (G.individualGradient i x).comp (ContinuousLinearMap.proj i)

theorem operator_apply (x v : ∀ j, E j) :
    G.operator x v = ∑ i, G.individualGradient i x (v i) := by
  simp [operator]

/-- The game operator applied to a unilateral deviation only sees the deviating player. -/
theorem operator_apply_deviate_sub (x : ∀ j, E j) (i : ι) (y : E i) :
    G.operator x (deviate x i y - x) = G.individualGradient i x (y - x i) := by
  rw [operator_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [deviate_of_ne _ hj]
  · simp

end Operator

end Game

end OptimizationDynamics
