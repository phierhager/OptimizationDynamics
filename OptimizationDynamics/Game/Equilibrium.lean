/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Basic
public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Equilibria of games

## Main definitions

* `Game.IsNashEquilibrium G x`: no player can lower its loss by a unilateral deviation.
* `Game.IsApproxNashEquilibrium G ε x`: no unilateral deviation lowers a loss by more than `ε`.

## Main results

* `Game.IsNashEquilibrium.isVISolution`: in a game with convex strategy sets and losses
  differentiable in the own strategy, Nash equilibria solve the variational inequality of the game
  operator.
* `Game.isNashEquilibrium_iff_isVISolution`: if moreover each loss is convex in the own strategy,
  the converse holds.
-/

@[expose] public section

namespace OptimizationDynamics.Game

variable {ι : Type*} {E : ι → Type*} (G : Game ι E) [DecidableEq ι]

/-- `x` is a *Nash equilibrium*: a feasible profile at which no player can lower its loss by a
unilateral deviation to another strategy. -/
def IsNashEquilibrium (x : ∀ i, E i) : Prop :=
  x ∈ G.profiles ∧ ∀ i, ∀ y ∈ G.strategies i, G.loss i x ≤ G.loss i (deviate x i y)

/-- `x` is an *`ε`-Nash equilibrium*: a feasible profile at which no unilateral deviation lowers
a player's loss by more than `ε`. -/
def IsApproxNashEquilibrium (ε : ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ G.profiles ∧ ∀ i, ∀ y ∈ G.strategies i, G.loss i x ≤ G.loss i (deviate x i y) + ε

variable {G} {x : ∀ i, E i} {ε ε' : ℝ}

theorem isApproxNashEquilibrium_zero_iff :
    G.IsApproxNashEquilibrium 0 x ↔ G.IsNashEquilibrium x := by
  simp [IsApproxNashEquilibrium, IsNashEquilibrium]

theorem IsNashEquilibrium.isApproxNashEquilibrium (h : G.IsNashEquilibrium x) (hε : 0 ≤ ε) :
    G.IsApproxNashEquilibrium ε x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (le_add_of_nonneg_right hε)⟩

theorem IsApproxNashEquilibrium.mono (h : G.IsApproxNashEquilibrium ε x) (hε : ε ≤ ε') :
    G.IsApproxNashEquilibrium ε' x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (by linarith)⟩

/-- A Nash equilibrium is a profile at which each player's strategy minimizes its loss against
the other players' strategies. -/
theorem isNashEquilibrium_iff_forall_isMinOn :
    G.IsNashEquilibrium x ↔
      x ∈ G.profiles ∧ ∀ i, IsMinOn (fun y ↦ G.loss i (deviate x i y)) (G.strategies i) (x i) := by
  simp only [IsNashEquilibrium, IsMinOn, IsMinFilter, Filter.eventually_principal, deviate_self]

section Smooth

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- In a game with convex strategy sets whose losses are differentiable in the own strategy,
every Nash equilibrium solves the variational inequality of the game operator. -/
theorem IsNashEquilibrium.isVISolution (h : G.IsNashEquilibrium x)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate x i y)) (x i)) :
    IsVISolution G.operator G.profiles x := by
  rw [isNashEquilibrium_iff_forall_isMinOn] at h
  obtain ⟨hx, hmin⟩ := h
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [G.operator_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mem_profiles] at hx hy
  exact (hmin i).fderiv_apply_sub_nonneg (hconv i) (hx i) (hy i) (hdiff i).hasFDerivAt

/-- **Nash equilibria are the solutions of the game's variational inequality.** In a game with
convex strategy sets whose losses are convex and differentiable in the own strategy, a profile is
a Nash equilibrium if and only if it solves the variational inequality of the game operator. -/
@[main_result, folklore]
theorem isNashEquilibrium_iff_isVISolution (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hloss : ∀ i, ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate x i y)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate x i y)) (x i)) :
    G.IsNashEquilibrium x ↔ IsVISolution G.operator G.profiles x := by
  refine ⟨fun h ↦ h.isVISolution hconv hdiff, fun h ↦ ⟨h.1, fun i y hy ↦ ?_⟩⟩
  have hvi := h.2 (G.deviate_mem_profiles h.1 hy)
  rw [G.operator_apply_deviate_sub] at hvi
  have hxi : x i ∈ G.strategies i := (G.mem_profiles.mp h.1) i
  have htan := (hloss i).fderiv_apply_sub_le hxi hy (hdiff i).hasFDerivAt
  simp only [deviate_self] at htan
  exact sub_nonneg.mp (hvi.trans htan)

end Smooth

end OptimizationDynamics.Game

namespace OptimizationDynamics

alias Game.nash_iff_vi := Game.isNashEquilibrium_iff_isVISolution

end OptimizationDynamics
