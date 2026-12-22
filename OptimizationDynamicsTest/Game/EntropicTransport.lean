/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.Entropic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Actual entropic optima and sharp hypotheses

A positive nonuniform plan is identified as the actual constructed optimizer
of a negative-cost problem. Its unregularized cost is strictly suboptimal.
Zero regularization has two distinct minima; zero marginal columns prevent
global positivity even with positive regularization. Rectangular, empty and
zero-mass problems and an explicit vanishing-regularization sequence are checked.
-/

noncomputable section

open Finset Set Filter Topology OptimizationDynamics OptimizationDynamics.Transport

namespace OptimizationDynamicsTest.EntropicTransport

private def mass : Bool → ℝ := fun _ ↦ 1 / 2
private def target (a b : Bool) : ℝ := if a = b then 1 / 3 else 1 / 6
private def logCost (a b : Bool) : ℝ := -100 - Real.log (target a b)
private def diagonal (a b : Bool) : ℝ := if a = b then 1 / 2 else 0
private def offDiagonal (a b : Bool) : ℝ := if a = b then 0 else 1 / 2

private lemma target_feasible : IsCoupling mass mass target := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [target]
  · intro a
    cases a <;> norm_num [target, mass]
  · intro b
    cases b <;> norm_num [target, mass]

private lemma target_positive (a b : Bool) : 0 < target a b := by
  cases a <;> cases b <;> norm_num [target]

private lemma diagonal_feasible : IsCoupling mass mass diagonal := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [diagonal]
  · intro a
    cases a <;> norm_num [diagonal, mass]
  · intro b
    cases b <;> norm_num [diagonal, mass]

private lemma offDiagonal_feasible : IsCoupling mass mass offDiagonal := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [offDiagonal]
  · intro a
    cases a <;> norm_num [offDiagonal, mass]
  · intro b
    cases b <;> norm_num [offDiagonal, mass]

private def actual : Bool → Bool → ℝ :=
  entropicCoupling ⟨target, target_feasible⟩ logCost (by norm_num : (0 : ℝ) < 1)

private lemma actual_eq : actual = target := by
  unfold actual
  apply entropicCoupling_eq_of_potentials ⟨target, target_feasible⟩ target_feasible
    target_positive (by norm_num) (u := fun _ ↦ -100) (v := fun _ ↦ 0)
  intro a b
  dsimp only [logCost]
  ring

example : actual false true = 1 / 6 ∧ actual true true = 1 / 3 := by
  rw [actual_eq]
  norm_num [target]

example : logCost false true < 0 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
  have hi : Real.log (1 / 6 : ℝ) = -Real.log 6 := by simp
  norm_num [logCost, target, hi]
  linarith

-- The actual entropy-regularized plan is not a linear transport minimizer.
-- A separate explicit diagonal plan has strictly lower linear cost.
example : optimalTransportCost mass mass logCost < transportCost logCost actual := by
  have hl : Real.log (1 / 6 : ℝ) < Real.log (1 / 3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hcost : transportCost logCost diagonal < transportCost logCost target := by
    norm_num [transportCost, logCost, diagonal, target]
    linarith
  rw [actual_eq]
  exact (optimalTransportCost_le diagonal_feasible logCost).trans_lt hcost

-- The exact objective gap to any competing plan is a positive multiple of KL.
example : entropicTransportCost logCost 1 diagonal - entropicTransportCost logCost 1 target =
    relativeEntropy (Function.uncurry diagonal) (Function.uncurry target) := by
  simpa only [one_mul] using entropicTransportCost_sub_eq_relativeEntropy
    target_feasible diagonal_feasible (c := logCost) (ε := 1)
    (u := fun _ ↦ -100) (v := fun _ ↦ 0) (fun a b ↦ by dsimp [logCost]; ring)

-- Strictly positive regularization cannot be dropped from the uniqueness claim.
example : IsCoupling mass mass diagonal ∧ IsCoupling mass mass offDiagonal ∧
    IsMinOn (entropicTransportCost (fun _ _ : Bool ↦ 0) 0)
      {π | IsCoupling mass mass π} diagonal ∧
    IsMinOn (entropicTransportCost (fun _ _ : Bool ↦ 0) 0)
      {π | IsCoupling mass mass π} offDiagonal ∧ diagonal ≠ offDiagonal := by
  refine ⟨diagonal_feasible, offDiagonal_feasible, ?_, ?_, ?_⟩
  · intro π _
    simp [entropicTransportCost, transportCost]
  · intro π _
    simp [entropicTransportCost, transportCost]
  · intro h
    have hh := congrFun (congrFun h false) false
    norm_num [diagonal, offDiagonal] at hh

private def p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
private def q : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

private lemma raw_feasibility : ∃ π, IsCoupling p q π := by
  apply exists_isCoupling_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a
    fin_cases a <;> norm_num [p]
  · intro b
    fin_cases b <;> norm_num [q]
  · norm_num [p, q, Fin.sum_univ_succ]

-- The chosen entropic optimizer handles zero columns without asserting a
-- globally positive plan or cancelling their zero mass.
example (c : Fin 2 → Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε) (a : Fin 2) :
    entropicCoupling raw_feasibility c hε a 2 = 0 :=
  (entropicCoupling_isCoupling raw_feasibility c hε).eq_zero_of_right (by norm_num [q]) a

example (c : Fin 2 → Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    transportCost c (entropicCoupling raw_feasibility c hε) - optimalTransportCost p q c ≤
      ε * Real.log 6 := by
  simpa using (entropicCoupling_cost_gap_le raw_feasibility
    (by norm_num [p, Fin.sum_univ_succ]) c hε).2

-- The explicit schedule requires no convergence certificate for an algorithm.
example (c : Fin 2 → Fin 3 → ℝ) :
    Tendsto (fun n : ℕ ↦ transportCost c
      (entropicCoupling raw_feasibility c (by positivity : 0 < 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (optimalTransportCost p q c)) :=
  entropicCoupling_cost_tendsto raw_feasibility (by norm_num [p, Fin.sum_univ_succ]) c
    (fun n ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat

example (c : Empty → Fin 3 → ℝ) :
    ∃! π, IsCoupling (0 : Empty → ℝ) (0 : Fin 3 → ℝ) π ∧
      IsMinOn (entropicTransportCost c 1) {ρ | IsCoupling 0 0 ρ} π :=
  exists_unique_entropicCoupling (by intro a; exact isEmptyElim a) (by simp) (by simp) c
    (by norm_num)

example (c : Bool → Fin 3 → ℝ) :
    entropicCoupling ⟨0, isCoupling_zero⟩ c (by norm_num : (0 : ℝ) < 1) = 0 := by
  funext a b
  have h := entropicCoupling_isCoupling ⟨0, isCoupling_zero⟩ c (by norm_num : (0 : ℝ) < 1)
  exact h.eq_zero_of_left (a := a) rfl b

end OptimizationDynamicsTest.EntropicTransport
