/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.CongestionAndEfficiency
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regression tests for congestion games, Wardrop equilibria, and PoA/PoS (`10.19`–`10.23`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.CongestionAndEfficiency

/-- Two-player, two-link affine congestion game (`10.19`, `10.21`–`10.23`). -/
def twoPlayerCongestion : CongestionGame Bool Bool where
  resources := {false, true}
  strategies _ := {{false}, {true}}
  subset_resources := by
    intro _ s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  strategies_nonempty := fun _ ↦ ⟨{false}, by simp⟩
  cost r k := if r then 2 else (k : ℝ)

example : ∃ x, twoPlayerCongestion.toGame.IsNashEquilibrium x :=
  twoPlayerCongestion.exists_pureNashEquilibrium

example : twoPlayerCongestion.toGame.IsPotential twoPlayerCongestion.rosenthalPotential :=
  twoPlayerCongestion.isPotential_rosenthalPotential

example :
    ¬ ∃ f : ℕ → (Bool → Finset Bool), f 0 ∈ twoPlayerCongestion.toGame.profiles ∧
      ∀ n, twoPlayerCongestion.toGame.IsImprovementStep (f n) (f (n + 1)) :=
  twoPlayerCongestion.finite_improvement_property

example :
    (∀ ⦃x xOpt : Bool → Finset Bool⦄,
      twoPlayerCongestion.toGame.IsNashEquilibrium x → xOpt ∈ twoPlayerCongestion.toGame.profiles →
        twoPlayerCongestion.toGame.socialCost x ≤
          (5 / 2 : ℝ) * twoPlayerCongestion.toGame.socialCost xOpt) ∧
    (∀ ⦃xOpt : Bool → Finset Bool⦄, xOpt ∈ twoPlayerCongestion.toGame.profiles →
      ∃ x, twoPlayerCongestion.toGame.IsNashEquilibrium x ∧
        twoPlayerCongestion.toGame.socialCost x ≤
          2 * twoPlayerCongestion.toGame.socialCost xOpt) :=
  affine_congestion_poa_and_pos twoPlayerCongestion
    (fun r ↦ if r then 0 else 1) (fun r ↦ if r then 2 else 0)
    (fun r ↦ by cases r <;> norm_num) (fun r ↦ by cases r <;> norm_num)
    (fun r k ↦ by cases r <;> simp [twoPlayerCongestion])

/-- Classic two-link Pigou Wardrop network (`10.20`, `10.21`–`10.23`):
link `false` has latency `t` and link `true` has constant latency `1`, demand `1`. -/
def pigouWardrop : WardropModel Unit Bool Bool where
  od _ := ()
  demand _ := 1
  demand_nonneg _ := by norm_num
  hasPath _ := ⟨false, rfl⟩
  edges p := {p}
  latency e t := if e then 1 else t

example : ∃ f, pigouWardrop.IsWardropEquilibrium f := by
  refine pigouWardrop.exists_isWardropEquilibrium fun e ↦ ?_
  cases e <;> dsimp [pigouWardrop]
  · exact continuousOn_id
  · exact continuousOn_const

lemma pigou_eq_allFalse :
    pigouWardrop.IsWardropEquilibrium (fun p : Bool ↦ if p then 0 else 1) := by
  refine ⟨⟨fun p ↦ by cases p <;> norm_num, fun _ ↦ ?_⟩, ?_⟩
  · rw [Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
    norm_num [Fintype.sum_bool, pigouWardrop]
  · intro _ p q _ _ hp
    cases p <;> cases q
    · exact le_rfl
    · simp [WardropModel.pathLatency, WardropModel.edgeLoad, pigouWardrop]
    · simp at hp
    · exact le_rfl

example :
    let f : Bool → ℝ := fun p ↦ if p then 0 else 1
    let g : Bool → ℝ := fun _ ↦ 1 / 2
    pigouWardrop.socialLatency f ≤ (4 / 3 : ℝ) * pigouWardrop.socialLatency g := by
  refine wardrop_affine_poa_4_3 pigouWardrop (fun e ↦ if e then 0 else 1)
    (fun e ↦ if e then 1 else 0) (fun e ↦ by cases e <;> norm_num)
    (fun e ↦ by cases e <;> norm_num) (fun e t ↦ by cases e <;> simp [pigouWardrop])
    pigou_eq_allFalse ⟨fun _ ↦ by norm_num, fun _ ↦ ?_⟩
  rw [Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
  norm_num [Fintype.sum_bool, pigouWardrop]

/-- Exact Beckmann potential characterization on Pigou's network. -/
example (f : Bool → ℝ) :
    pigouWardrop.IsWardropEquilibrium f ↔
      f ∈ pigouWardrop.feasibleFlows ∧
        IsMinOn (pigouWardrop.beckmannPotential fun e t ↦ if e then t else t ^ 2 / 2)
          pigouWardrop.feasibleFlows f := by
  refine pigouWardrop.isWardropEquilibrium_iff_isMinOn_beckmannPotential
    (fun e t ↦ if e then t else t ^ 2 / 2) (fun e t ↦ ?_) (fun e ↦ ?_) f
  · cases e <;> dsimp [pigouWardrop]
    · convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    · exact hasDerivAt_id t
  · cases e <;> dsimp [pigouWardrop]
    · exact monotoneOn_id
    · exact monotoneOn_const

end OptimizationDynamicsTest.CongestionAndEfficiency
