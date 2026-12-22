/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.KKT
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A constrained quadratic

The minimum of x² over x ≥ 1 has one active inequality, multiplier 2,
and a Lagrangian whose derivative vanishes at x = 1.
-/

open OptimizationDynamics Set

private def constraint (_ : Unit) (x : ℝ) : ℝ := 1 - x

example : IsInequalityKKT univ (fun x : ℝ ↦ x ^ 2) constraint 1 (fun _ ↦ 2) := by
  let Lagrangian := fun x ↦ inequalityLagrangian (fun y : ℝ ↦ y ^ 2) constraint x (fun _ ↦ 2)
  have he : Lagrangian = fun x ↦ (x - 1) ^ 2 + 1 := by
    funext x
    simp [Lagrangian, inequalityLagrangian, constraint]
    ring
  have hd : HasDerivAt Lagrangian 0 1 := by
    rw [he]
    have h : HasDerivAt (fun x : ℝ ↦ x - 1) 1 1 := (hasDerivAt_id' 1).sub_const 1
    have hh := h.pow 2
    norm_num at hh
    exact hh.add_const 1
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · intro y _
    have hf := hd.hasFDerivAt.fderiv
    change 0 ≤ fderiv ℝ Lagrangian 1 (y - 1)
    rw [hf]
    simp
  · intro _
    norm_num
  · intro _
    norm_num [constraint]
  · intro _
    norm_num [constraint]
