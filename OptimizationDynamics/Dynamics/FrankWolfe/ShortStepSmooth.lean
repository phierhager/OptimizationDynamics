/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FrankWolfe/LineSearch.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026a]).
Changes: actual constructed short steps and shared continuous-dual smoothness on the
compact domain, with a local direction-norm model and explicit zero-smoothness behavior.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe.ShortStep
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth

/-! # Derived local models and sufficient decrease for actual short steps -/

@[expose] public section

open Set

namespace OptimizationDynamics

private lemma quadratic_min_le {G a η : ℝ} (ha : 0 < a) (hη : η ∈ Icc (0 : ℝ) 1) :
    -min 1 (G / a) * G + a / 2 * min 1 (G / a) ^ 2 ≤ -η * G + a / 2 * η ^ 2 := by
  set γ := min 1 (G / a)
  have hid : (-η * G + a / 2 * η ^ 2) - (-γ * G + a / 2 * γ ^ 2) -
      a / 2 * (η - γ) ^ 2 = (γ - η) * (G - a * γ) := by ring
  have hrem : 0 ≤ (γ - η) * (G - a * γ) := by
    rcases le_total (G / a) 1 with hle | hge
    · have hγ : γ = G / a := min_eq_right hle
      rw [hγ, mul_div_cancel₀ G ha.ne', sub_self, mul_zero]
    · have hγ : γ = 1 := min_eq_left hge
      have hag : a ≤ G := by linarith [(le_div_iff₀ ha).mp hge]
      rw [hγ, mul_one]
      exact mul_nonneg (sub_nonneg.mpr hη.2) (sub_nonneg.mpr hag)
  have hsq : 0 ≤ a / 2 * (η - γ) ^ 2 := by positivity
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- The actual short step does at least as well as every feasible parameter in the
local quadratic model when `L > 0`. This differs from [paperlib2026a] by deriving
the model from shared continuous-dual calculus on the domain and using the constructed atom. -/
@[cite paperlib2026a (relation := adapted)]
theorem frankWolfeShortStep_objective_le_model (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (hL : 0 < (L : ℝ)) (x : C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeShortStep hC hne hconv L D x) ≤
      f x - η * D x ((x : E) - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * ‖(x : E) - frankWolfeAtom hC hne (D x)‖ ^ 2) / 2 * η ^ 2 := by
  let s := frankWolfeAtom hC hne (D x)
  let a := (L : ℝ) * ‖(x : E) - s‖ ^ 2
  let G := D x ((x : E) - s)
  let γ := frankWolfeShortStepSize hC hne L D x
  have hq := frankWolfeStep_objective_le hC hne hconv hF hLip x.2
    (frankWolfeShortStepSize_mem hC hne L D x)
  change f (frankWolfeShortStep hC hne hconv L D x) ≤ f x - γ * G + a / 2 * γ ^ 2 at hq
  change f (frankWolfeShortStep hC hne hconv L D x) ≤ f x - η * G + a / 2 * η ^ 2
  by_cases hxs : (x : E) = s
  · have ha : a = 0 := by dsimp only [a]; rw [← hxs]; simp
    have hG : G = 0 := by dsimp only [G]; rw [← hxs]; simp
    simpa only [ha, hG, mul_zero, zero_mul, zero_div, sub_zero, add_zero] using hq
  · have ha : 0 < a := mul_pos hL
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxs)))
    have hγ : γ = min 1 (G / a) := rfl
    have hh := quadratic_min_le (G := G) ha hη
    rw [← hγ] at hh
    linarith

/-- The actual short step satisfies every diameter-based quadratic competitor bound.
This differs from [paperlib2026a] by deriving the domain model and its diameter
constant for the constructed update, without a supplied trajectory or descent certificate. -/
@[cite paperlib2026a (relation := adapted)]
theorem frankWolfeShortStep_objective_le_diam (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (hL : 0 < (L : ℝ)) (x : C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeShortStep hC hne hconv L D x) ≤
      f x - η * D x ((x : E) - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 := by
  have hnorm : ‖(x : E) - frankWolfeAtom hC hne (D x)‖ ≤ Metric.diam C := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC.isBounded x.2 (frankWolfeAtom_mem hC hne (D x))
  have hsquare := pow_le_pow_left₀ (norm_nonneg ((x : E) - frankWolfeAtom hC hne (D x)))
    hnorm 2
  have hterm := mul_le_mul_of_nonneg_left hsquare
    (show (0 : ℝ) ≤ (L : ℝ) / 2 * η ^ 2 by positivity)
  exact (frankWolfeShortStep_objective_le_model hC hne hconv hF hLip hL x hη).trans (by
    nlinarith only [hterm])

/-- Actual short-step sufficient decrease, including the stationary `L = 0` case.
This differs from [paperlib2026a] by allowing zero smoothness and deriving descent
from shared continuous-dual derivatives on the compact domain rather than a global
gradient predicate. The rate comparisons still require positive smoothness. -/
@[cite paperlib2026a (relation := adapted)]
theorem frankWolfeShortStep_sufficient_decrease (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (x : C) :
    f (frankWolfeShortStep hC hne hconv L D x) ≤ f x -
      frankWolfeShortStepSize hC hne L D x *
        D x ((x : E) - frankWolfeAtom hC hne (D x)) / 2 := by
  let G := D x ((x : E) - frankWolfeAtom hC hne (D x))
  let a := (L : ℝ) * ‖(x : E) - frankWolfeAtom hC hne (D x)‖ ^ 2
  let γ := frankWolfeShortStepSize hC hne L D x
  have hγ : 0 ≤ γ := (frankWolfeShortStepSize_mem hC hne L D x).1
  have hG : 0 ≤ G := frankWolfeAtom_gap_nonneg (D := D) hC hne x.2
  have hprod : γ * a ≤ G := by
    by_cases ha : a = 0
    · have hz : γ = 0 := by
        change min 1 (G / a) = 0
        rw [ha]
        norm_num
      rw [hz, zero_mul]
      exact hG
    · have ha_pos : 0 < a := lt_of_le_of_ne (by positivity) (Ne.symm ha)
      apply (le_div_iff₀ ha_pos).mp
      exact min_le_right _ _
  have hh := mul_le_mul_of_nonneg_left hprod hγ
  have hq := frankWolfeStep_objective_le hC hne hconv hF hLip x.2
    (frankWolfeShortStepSize_mem hC hne L D x)
  change f (frankWolfeShortStep hC hne hconv L D x) ≤ f x - γ * G + a / 2 * γ ^ 2 at hq
  change f (frankWolfeShortStep hC hne hconv L D x) ≤ f x - γ * G / 2
  nlinarith only [hh, hq]

/-- Every actual short-step update is nonincreasing, even for a nonconvex objective. -/
theorem frankWolfeShortStep_objective_le_self (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (x : C) :
    f (frankWolfeShortStep hC hne hconv L D x) ≤ f x := by
  have hγ := (frankWolfeShortStepSize_mem hC hne L D x).1
  have hG := frankWolfeAtom_gap_nonneg (D := D) hC hne x.2
  exact (frankWolfeShortStep_sufficient_decrease hC hne hconv hF hLip x).trans
    (sub_le_self _ (by positivity))

end OptimizationDynamics
