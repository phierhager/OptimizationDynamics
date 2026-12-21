/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.Gluing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite transport attainment, zero-mass gluing and infeasible junk values

A rectangular nonuniform problem has a zero column and negative costs. Its
independently calculated optimum is `-3/4`, below the independent-product cost `0`.
Gluing through a zero intermediate mass is checked against explicit endpoints.
Empty and zero-mass problems are included. A finite distance example shows why
triangle claims must exclude infeasible leg problems with junk infimum values.
-/

noncomputable section

open Finset Set OptimizationDynamics.Transport

namespace OptimizationDynamicsTest.FiniteTransport

private def p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
private def q : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
private def plan : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 0, 1 / 4], ![0, 0, 1 / 4]]
private def cost : Fin 2 → Fin 3 → ℝ := ![![-2, 17, 1], ![3, -9, 0]]

private lemma plan_feasible : IsCoupling p q plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [plan]
  · intro a
    fin_cases a <;> norm_num [plan, p, Fin.sum_univ_succ]
  · intro b
    fin_cases b <;> norm_num [plan, q, Fin.sum_univ_succ]

private lemma cost_plan : transportCost cost plan = -3 / 4 := by
  norm_num [transportCost, cost, plan, Fin.sum_univ_succ]

private lemma cost_lower {π : Fin 2 → Fin 3 → ℝ} (hπ : IsCoupling p q π) :
    -3 / 4 ≤ transportCost cost π := by
  have hz0 := hπ.eq_zero_of_right (b := 1) (by norm_num [q]) 0
  have hz1 := hπ.eq_zero_of_right (b := 1) (by norm_num [q]) 1
  have hr0 := hπ.2.1 0
  have hr1 := hπ.2.1 1
  have hc0 := hπ.2.2 0
  have hn := hπ.1 1 0
  norm_num [p, q, Fin.sum_univ_succ, hz0, hz1] at hr0 hr1 hc0
  norm_num [transportCost, cost, Fin.sum_univ_succ]
  linarith

private lemma optimal_value : optimalTransportCost p q cost = -3 / 4 := by
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling_of_feasible ⟨plan, plan_feasible⟩ cost
  apply le_antisymm
  · simpa only [cost_plan] using optimalTransportCost_le plan_feasible cost
  · rw [← hc]
    exact cost_lower hπ

-- The existence theorem produces a genuinely feasible optimum with a separately
-- derived value; no optimizer or value certificate is supplied to it.
example : ∃ π : Fin 2 → Fin 3 → ℝ, IsCoupling p q π ∧ transportCost cost π = -3 / 4 := by
  have hp (a : Fin 2) : 0 ≤ p a := by fin_cases a <;> norm_num [p]
  have hq (b : Fin 3) : 0 ≤ q b := by fin_cases b <;> norm_num [q]
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling hp hq
    (by norm_num [p, q, Fin.sum_univ_succ]) cost
  exact ⟨π, hπ, hc.trans optimal_value⟩

example : transportCost cost (fun a b ↦ p a * q b) = 0 ∧
    optimalTransportCost p q cost < transportCost cost (fun a b ↦ p a * q b) := by
  rw [optimal_value]
  norm_num [transportCost, cost, p, q, Fin.sum_univ_succ]

-- Negative constant costs scale with transported mass, not the number of entries.
example : optimalTransportCost p q (fun _ _ ↦ -7) = -7 := by
  rw [optimalTransportCost_const ⟨plan, plan_feasible⟩]
  norm_num [p, Fin.sum_univ_succ]

example : |optimalTransportCost p q cost -
    optimalTransportCost p q (fun a b ↦ cost a b + 2)| ≤ 2 := by
  have h := optimalTransportCost_perturbation ⟨plan, plan_feasible⟩
    (C := cost) (D := fun a b ↦ cost a b + 2) (ε := 2) (fun a b ↦ by simp)
  norm_num [p, Fin.sum_univ_succ] at h ⊢
  exact h

private def r : Bool → ℝ := fun _ ↦ 1 / 2
private def secondPlan : Fin 3 → Bool → ℝ :=
  fun b c ↦ if c then ![0, 0, 1 / 2] b else ![1 / 2, 0, 0] b

private lemma second_feasible : IsCoupling q r secondPlan := by
  refine ⟨?_, ?_, ?_⟩
  · intro b c
    fin_cases b <;> cases c <;> norm_num [secondPlan]
  · intro b
    fin_cases b <;> norm_num [secondPlan, q]
  · intro c
    cases c <;> norm_num [secondPlan, r, Fin.sum_univ_succ]

-- The zero intermediate state contributes zero to every joint slice. The
-- remaining endpoint masses are independently predicted from the two plans.
example : IsCoupling p r (gluedCoupling q plan secondPlan) ∧
    gluingPlan q plan secondPlan 0 1 false = 0 ∧
    gluedCoupling q plan secondPlan 0 false = 1 / 2 ∧
    gluedCoupling q plan secondPlan 0 true = 1 / 4 ∧
    gluedCoupling q plan secondPlan 1 true = 1 / 4 := by
  refine ⟨plan_feasible.gluedCoupling second_feasible, ?_⟩
  norm_num [gluingPlan, gluedCoupling, q, plan, secondPlan, Fin.sum_univ_succ]

example : ∃ Γ : Fin 2 → Fin 3 → Bool → ℝ,
    (∀ a b c, 0 ≤ Γ a b c) ∧
    (∀ a b, (∑ c, Γ a b c) = plan a b) ∧
    (∀ b c, (∑ a, Γ a b c) = secondPlan b c) :=
  exists_gluingPlan plan_feasible second_feasible

-- A triangular cost bound can be sharp even when one leg's costs are negative.
example : optimalTransportCost p r (fun _ _ ↦ 2) =
    optimalTransportCost p q (fun _ _ ↦ -1) + optimalTransportCost q r (fun _ _ ↦ 3) := by
  have hpr : ∃ π, IsCoupling p r π := ⟨_, plan_feasible.gluedCoupling second_feasible⟩
  rw [optimalTransportCost_const hpr, optimalTransportCost_const ⟨plan, plan_feasible⟩,
    optimalTransportCost_const ⟨secondPlan, second_feasible⟩]
  norm_num [p, q, Fin.sum_univ_succ]

example : optimalTransportCost p r (fun _ _ ↦ 2) ≤
    optimalTransportCost p q (fun _ _ ↦ -1) + optimalTransportCost q r (fun _ _ ↦ 3) :=
  optimalTransportCost_triangle ⟨plan, plan_feasible⟩ ⟨secondPlan, second_feasible⟩
    (by intros; norm_num)

-- Empty source spaces and zero total mass do not require a fictitious positive denominator.
example (c : Empty → Fin 3 → ℝ) :
    ∃ π : Empty → Fin 3 → ℝ, IsCoupling 0 0 π ∧ transportCost c π = 0 := by
  obtain ⟨π, hπ, _⟩ := exists_optimalCoupling (p := (0 : Empty → ℝ)) (q := (0 : Fin 3 → ℝ))
    (by intro a; exact isEmptyElim a) (by simp) (by simp) c
  exact ⟨π, hπ, by simp [transportCost]⟩

example : IsCoupling (0 : Bool → ℝ) (0 : Bool → ℝ)
    (gluedCoupling (0 : Fin 3 → ℝ) (0 : Bool → Fin 3 → ℝ) (0 : Fin 3 → Bool → ℝ)) :=
  isCoupling_zero.gluedCoupling isCoupling_zero

private def leftMass (b : Bool) : ℝ := if b then 0 else 1
private def rightMass (b : Bool) : ℝ := if b then 1 else 0
private def diracPlan (a b : Bool) : ℝ := if a then 0 else (if b then 1 else 0)
private def distanceCost (a b : Bool) : ℝ := if a = b then 0 else 1

private lemma dirac_feasible : IsCoupling leftMass rightMass diracPlan := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [diracPlan]
  · intro a
    cases a <;> norm_num [leftMass, diracPlan]
  · intro b
    cases b <;> norm_num [rightMass, diracPlan]

private lemma dirac_optimal_value : optimalTransportCost leftMass rightMass distanceCost = 1 := by
  have hvalue : ∀ π, IsCoupling leftMass rightMass π → transportCost distanceCost π = 1 := by
    intro π hπ
    have hz := hπ.eq_zero_of_left (a := true) (by norm_num [leftMass]) false
    have hz' := hπ.eq_zero_of_right (b := false) (by norm_num [rightMass]) false
    have hrow := hπ.2.1 false
    norm_num [leftMass] at hrow
    norm_num [transportCost, distanceCost, hz]
    linarith
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling_of_feasible ⟨diracPlan, dirac_feasible⟩ distanceCost
  rw [← hc, hvalue π hπ]

private lemma infeasible_left : ¬∃ π, IsCoupling leftMass (0 : Bool → ℝ) π := by
  rw [exists_isCoupling_iff]
  norm_num [leftMass]

private lemma infeasible_right : ¬∃ π, IsCoupling (0 : Bool → ℝ) rightMass π := by
  rw [exists_isCoupling_iff]
  norm_num [rightMass]

example (a b c : Bool) : distanceCost a c ≤ distanceCost a b + distanceCost b c := by
  cases a <;> cases b <;> cases c <;> norm_num [distanceCost]

-- Without feasibility, the existing real infimum takes its documented junk
-- value zero and an unconditional triangle claim would be false.
example : ¬optimalTransportCost leftMass rightMass distanceCost ≤
    optimalTransportCost leftMass (0 : Bool → ℝ) distanceCost +
      optimalTransportCost (0 : Bool → ℝ) rightMass distanceCost := by
  have h₁ : {π | IsCoupling leftMass (0 : Bool → ℝ) π} = ∅ := by
    ext π
    exact ⟨fun h ↦ False.elim (infeasible_left ⟨π, h⟩), fun h ↦ False.elim h⟩
  have h₂ : {π | IsCoupling (0 : Bool → ℝ) rightMass π} = ∅ := by
    ext π
    exact ⟨fun h ↦ False.elim (infeasible_right ⟨π, h⟩), fun h ↦ False.elim h⟩
  rw [dirac_optimal_value]
  simp [optimalTransportCost, h₁, h₂]

end OptimizationDynamicsTest.FiniteTransport
