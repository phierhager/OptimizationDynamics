/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.Duality
import OptimizationDynamics.Game.Transport.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Independent finite Kantorovich regressions

A rectangular signed cost has nonuniform marginals and a zero row with much
cheaper costs. Independent primal and dual arrays attain value -1. A feasible
nonoptimal plan has exact gap 2/3. A zero column, zero mass, empty index type,
and nonprobability total mass exercise the support and feasibility conventions.
-/

noncomputable section
open Finset Set OptimizationDynamics.Transport
namespace OptimizationDynamicsTest.FiniteKantorovich

private def p (i : Fin 3) : ℝ := if i = 2 then 0 else 1 / 2
private def q (b : Bool) : ℝ := if b then 2 / 3 else 1 / 3
private def cost (i : Fin 3) (b : Bool) : ℝ :=
  if i = 0 then (if b then 1 else -2) else if i = 1 then (if b then -1 else 0) else -100
private def plan (i : Fin 3) (b : Bool) : ℝ :=
  if i = 0 then (if b then 1 / 6 else 1 / 3) else if i = 1 then (if b then 1 / 2 else 0) else 0
private def left (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else -100
private def right (b : Bool) : ℝ := if b then 0 else -3

private lemma plan_mem : IsCoupling p q plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    fin_cases i <;> cases b <;> norm_num [plan]
  · intro i
    fin_cases i <;> norm_num [plan, p]
  · intro b
    cases b <;> norm_num [plan, q, Fin.sum_univ_succ]

private lemma dual_mem : IsDualFeasible cost left right := by
  intro i b
  fin_cases i <;> cases b <;> norm_num [cost, left, right]

private lemma plan_cost : transportCost cost plan = -1 := by
  norm_num [transportCost, cost, plan, Fin.sum_univ_succ]

private lemma dual_value : dualTransportValue p q left right = -1 := by
  norm_num [dualTransportValue, p, q, left, right, Fin.sum_univ_succ]

private lemma value : optimalTransportCost p q cost = -1 := by
  apply le_antisymm
  · simpa only [plan_cost] using optimalTransportCost_le plan_mem cost
  · simpa only [dual_value] using
      dualTransportValue_le_optimalTransportCost ⟨plan, plan_mem⟩ dual_mem

private lemma plan_min : IsMinOn (transportCost cost) {ρ | IsCoupling p q ρ} plan := by
  apply (isMinOn_transportCost_iff_exists_dual plan_mem cost).mpr
  refine ⟨left, right, dual_mem, ?_⟩
  intro i b
  fin_cases i <;> cases b <;> norm_num [plan, cost, left, right]

-- The actual existence theorem supplies a dual optimum from the original marginals alone.
example : ∃ u : Fin 3 → ℝ, ∃ v : Bool → ℝ,
    IsDualFeasible cost u v ∧ dualTransportValue p q u v = -1 := by
  obtain ⟨u, v, hd, hv⟩ := exists_kantorovich_potentials
    plan_mem.nonneg_left plan_mem.nonneg_right plan_mem.total_mass cost
  exact ⟨u, v, hd, hv.trans value⟩

-- Optimality also constructs complementary potentials for the independently specified plan.
example : ∃ u : Fin 3 → ℝ, ∃ v : Bool → ℝ, IsDualFeasible cost u v ∧
    ∀ i b, plan i b * (cost i b - u i - v b) = 0 :=
  (isMinOn_transportCost_iff_exists_dual plan_mem cost).mp plan_min

private def bad (i : Fin 3) (b : Bool) : ℝ :=
  if i = 2 then 0 else if b then 1 / 3 else 1 / 6
private lemma bad_mem : IsCoupling p q bad := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    fin_cases i <;> cases b <;> norm_num [bad]
  · intro i
    fin_cases i <;> norm_num [bad, p]
  · intro b
    cases b <;> norm_num [bad, q, Fin.sum_univ_succ]
private lemma bad_cost : transportCost cost bad = -1 / 3 := by
  norm_num [transportCost, cost, bad, Fin.sum_univ_succ]

example : transportCost cost bad - dualTransportValue p q left right = 2 / 3 := by
  rw [bad_mem.transportCost_sub_dualTransportValue]
  norm_num [bad, cost, left, right, Fin.sum_univ_succ]

example : ¬ IsMinOn (transportCost cost) {ρ | IsCoupling p q ρ} bad := by
  intro h
  have hh := h plan_mem
  change transportCost cost bad ≤ transportCost cost plan at hh
  rw [bad_cost, plan_cost] at hh
  norm_num at hh

-- A zero column is removed without a strict-positivity assumption on the original marginal.
private def q0 (b : Bool) : ℝ := if b then 0 else 1
private def plan0 (i : Fin 3) (b : Bool) : ℝ := if b then 0 else p i
private def left0 (i : Fin 3) : ℝ := if i = 0 then -2 else if i = 1 then 0 else -100
private def right0 (b : Bool) : ℝ := if b then -1 else 0
private lemma plan0_mem : IsCoupling p q0 plan0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    fin_cases i <;> cases b <;> norm_num [plan0, p]
  · intro i
    fin_cases i <;> norm_num [plan0]
  · intro b
    cases b <;> norm_num [plan0, p, q0, Fin.sum_univ_succ]

example : ∃ u : Fin 3 → ℝ, ∃ v : Bool → ℝ,
    IsDualFeasible cost u v ∧ dualTransportValue p q0 u v = -1 := by
  have hd : IsDualFeasible cost left0 right0 := by
    intro i b
    fin_cases i <;> cases b <;> norm_num [cost, left0, right0]
  have hv : optimalTransportCost p q0 cost = -1 := by
    apply le_antisymm
    · simpa [transportCost, plan0, cost, p, Fin.sum_univ_succ] using
        optimalTransportCost_le plan0_mem cost
    · simpa [dualTransportValue, left0, right0, p, q0, Fin.sum_univ_succ] using
        dualTransportValue_le_optimalTransportCost ⟨plan0, plan0_mem⟩ hd
  obtain ⟨u, v, hdu, heq⟩ := exists_kantorovich_potentials
    plan0_mem.nonneg_left plan0_mem.nonneg_right plan0_mem.total_mass cost
  exact ⟨u, v, hdu, heq.trans hv⟩

-- Signed costs and zero total mass retain the original value zero.
example : optimalTransportCost (0 : Fin 3 → ℝ) (0 : Bool → ℝ) cost = 0 := by
  obtain ⟨u, v, _, hv⟩ := exists_kantorovich_potentials
    (p := (0 : Fin 3 → ℝ)) (q := (0 : Bool → ℝ))
    (by simp) (by simp) (by simp) cost
  simpa [dualTransportValue] using hv.symm

-- No nonempty index-type instance is required by the actual dual construction.
example (c : Fin 0 → Bool → ℝ) :
    optimalTransportCost (0 : Fin 0 → ℝ) (0 : Bool → ℝ) c = 0 := by
  obtain ⟨u, v, _, hv⟩ := exists_kantorovich_potentials
    (p := (0 : Fin 0 → ℝ)) (q := (0 : Bool → ℝ))
    (by simp) (by simp) (by simp) c
  simpa [dualTransportValue] using hv.symm

-- Total mass two checks the unnormalized finite-mass dual convention.
example : optimalTransportCost (fun _ : Unit ↦ (2 : ℝ)) (fun _ : Unit ↦ (2 : ℝ))
    (fun _ _ ↦ (-3 : ℝ)) = -6 := by
  obtain ⟨u, v, hd, hv⟩ := exists_kantorovich_potentials
    (p := fun _ : Unit ↦ (2 : ℝ)) (q := fun _ : Unit ↦ (2 : ℝ))
    (by simp) (by simp) (by simp) (fun _ _ ↦ (-3 : ℝ))
  have hgreatest := isGreatest_dualTransportValue
    (p := fun _ : Unit ↦ (2 : ℝ)) (q := fun _ : Unit ↦ (2 : ℝ))
    (by simp) (by simp) (by simp) (fun _ _ ↦ (-3 : ℝ))
  have hdu : IsDualFeasible (fun _ : Unit ↦ fun _ : Unit ↦ (-3 : ℝ))
      (fun _ ↦ (-3 : ℝ)) (fun _ ↦ (0 : ℝ)) := by intro _ _; norm_num
  have hlower := hgreatest.2 ⟨((fun _ ↦ (-3 : ℝ)), (fun _ ↦ (0 : ℝ))), hdu, rfl⟩
  have hupper := hd () ()
  rw [← hv] at hlower ⊢
  norm_num [dualTransportValue] at hlower ⊢
  apply le_antisymm
  · linarith
  · exact hlower

end OptimizationDynamicsTest.FiniteKantorovich
