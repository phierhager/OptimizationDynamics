/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.FiniteHistory
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import Mathlib.Tactic.NormNum

/-!
# Mean-field population consistency with unnormalized mass

Each action selects the next state, so the representative agent can change its future
population. The cost coupling is the state population itself. At discount one half and a
uniform initial law, the unique consistent population is `(1, 1)`, of total mass two.
The equilibrium theorem constructs a policy and strict monotonicity identifies its population.
-/

open Finset OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame

namespace OptimizationDynamicsTest.MeanField

private noncomputable def game : FiniteMeanFieldGame Bool (fun _ ↦ Bool) where
  base := {
    transition _ a := Pi.single a 1
    transition_mem _ a := single_mem_simplex a
    cost _ _ := 0
    discount := 1 / 2
    discount_lt_one := by norm_num }
  coupling m := m

private noncomputable def initial (_ : Bool) : ℝ := 1 / 2
private noncomputable def balanced (_ _ : Bool) : ℝ := 1 / 2

private theorem initial_mem : initial ∈ OptimizationDynamics.simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]

private theorem balanced_eq : game.IsEquilibrium initial balanced := by
  constructor
  · refine ⟨fun _ _ ↦ by norm_num [balanced], fun s ↦ ?_⟩
    cases s <;> norm_num [game, initial, balanced, Pi.single_apply]
  · intro y hy
    have hm := hy.total_mass game.base
    norm_num [game, initial, balanced, objective, population, FiniteMDP.occupancyCost] at hm ⊢
    linarith

private theorem strict_coupling : game.IsStrictLasryLionsMonotone := by
  intro m n hne
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  change 0 < ∑ t, (m t - n t) * (m t - n t)
  exact sum_pos' (fun t _ ↦ mul_self_nonneg _) ⟨s, mem_univ s,
    mul_self_pos.mpr (sub_ne_zero.mpr hs)⟩

example : ∃ π : StationaryPolicy Bool (fun _ ↦ Bool),
    game.IsEquilibrium initial (game.base.occupancy π initial) ∧
      population (game.base.occupancy π initial) = (fun _ ↦ 1) ∧
        ∀ σ : FullHistoryPolicy (fun _ : Bool ↦ Bool),
          2 ≤ (game.frozenMDP (fun _ ↦ 1)).historyReturn σ initial := by
  obtain ⟨π, hπ, hhistory⟩ := game.exists_equilibrium_against_history continuous_id initial_mem
  have hpop : population (game.base.occupancy π initial) = fun _ ↦ 1 := by
    rw [game.equilibrium_population_unique strict_coupling hπ balanced_eq]
    funext s
    norm_num [population, balanced]
  refine ⟨π, hπ, hpop, fun σ ↦ ?_⟩
  have hs := hhistory σ
  rw [hpop] at hs
  have hreturn : (game.frozenMDP (fun _ ↦ 1)).historyReturn (fun _ _ ↦ π) initial = 2 := by
    rw [(game.frozenMDP (fun _ ↦ 1)).historyReturn_stationary π initial_mem,
      ← game.objective_occupancy_eq_policyValue _ _ initial_mem, objective, hpop]
    norm_num [game, FiniteMDP.occupancyCost]
  rwa [hreturn] at hs

end OptimizationDynamicsTest.MeanField
