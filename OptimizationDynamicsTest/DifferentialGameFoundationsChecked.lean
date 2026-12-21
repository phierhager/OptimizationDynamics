/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.DifferentialGameBase
import OptimizationDynamics.Game.Differential.NonanticipativeAndElliottKalton
import OptimizationDynamics.Game.Differential.OpenLoopAndFeedbackNash

/-!
# Concrete witnesses for Section 19.01–19.06 differential game foundations

Exercises non-vacuous witnesses on `ℝ` for:
1. Multi-agent controlled ODE existence (`19.01`).
2. Zero-sum agent cost conservation (`19.02`).
3. Nonanticipative strategy closure under composition (`19.05`).
4. Elliott–Kalton discrete saddle-point value equality (`19.06`).
-/

open Set
open OptimizationDynamics.DifferentialGame
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.DifferentialGameFoundationsChecked

private def trivialGame : MultiAgentControlledODE ℝ (fun _ : Fin 2 ↦ ℝ) where
  a := 0
  b := 1
  hab := zero_le_one
  admissible _ _ := Set.univ
  f _ _ _ := 0
  k _ := 0
  g _ := 0
  hk_int := MeasureTheory.integrableOn_zero
  hk_nn := Filter.Eventually.of_forall fun _ ↦ le_rfl
  hg_int := MeasureTheory.integrableOn_zero
  hf_meas _ {_} _ := measurable_const.aestronglyMeasurable
  hf_bound := Filter.Eventually.of_forall fun _ _ _ ↦ by simp
  hf_lip := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ by simp

private def zeroProfile : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0

private theorem zeroProfile_adm :
    IsOpenLoopAdmissible trivialGame.toSystem.admissible trivialGame.a trivialGame.b zeroProfile :=
  ⟨measurable_const, Filter.Eventually.of_forall fun _ _ _ ↦ Set.mem_univ _⟩

example :
    ∃! x : C(Icc (0 : ℝ) 1, ℝ), ∀ t : Icc (0 : ℝ) 1,
      x t = 0 + ∫ _s in (0 : ℝ)..(t : ℝ), (0 : ℝ) :=
  multi_agent_ode_exists_unique trivialGame 0 (u := zeroProfile) zeroProfile_adm

example :
    (∑ i : Fin 2, trivialGame.agentCost (fun _ _ _ _ ↦ 0) (fun _ _ ↦ 0) 0
      (u := zeroProfile) zeroProfile_adm i) = 0 :=
  (zero_sum_and_potential_agent_cost_structure trivialGame
    (fun _ _ _ _ ↦ 0) (fun _ _ ↦ 0) 0
    (u := zeroProfile) zeroProfile_adm
    (fun _ ↦ MeasureTheory.integrableOn_zero)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (by simp)).1

example :
    IsNonanticipative (fun _ ↦ (Set.univ : Set ℝ)) (fun _ ↦ (Set.univ : Set ℝ)) 0 1
      (fun w ↦ w) := by
  have h := (nonanticipative_composition_and_feedback_embedding (E := ℝ)
    (fun _ ↦ (Set.univ : Set ℝ)) (fun _ ↦ (Set.univ : Set ℝ)) (fun _ ↦ (Set.univ : Set ℝ)) 0 1).2.1
    (α₁ := fun w ↦ w) (α₂ := fun w ↦ w)
    ⟨fun hw ↦ hw, fun _ _ _ _ h ↦ h⟩
    ⟨fun hw ↦ hw, fun _ _ _ _ h ↦ h⟩
  exact h

example :
    let J : (ℕ → Unit) → (ℕ → Unit) → ℝ := fun _ _ ↦ 0
    let V_low := ⨆ β : {β : (ℕ → Unit) → (ℕ → Unit) // DiscreteStrictlyCausal β},
      ⨅ α : {α : (ℕ → Unit) → (ℕ → Unit) // DiscreteNonanticipative α},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2
    let V_up := ⨅ α : {α : (ℕ → Unit) → (ℕ → Unit) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → Unit) → (ℕ → Unit) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2
    V_low ≤ V_up := by
  have : Nonempty {β : (ℕ → Unit) → (ℕ → Unit) // DiscreteStrictlyCausal β} :=
    ⟨⟨fun _ _ ↦ (), fun _ _ _ _ ↦ rfl⟩⟩
  exact (elliott_kalton_discrete_saddle_and_value (U := Unit) (W := Unit) (fun _ _ ↦ (0 : ℝ))
    (fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩)
    (fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩)
    (fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩)
    ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩).1

end OptimizationDynamicsTest.DifferentialGameFoundationsChecked
