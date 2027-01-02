/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.StateConstrainedElliptic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tests for state-constrained elliptic optimal control with Radon measure multipliers -/

open Set OptimizationDynamics.OptimalControl.StateConstrainedElliptic

example :
    let x0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let δ₀ : StrongDual ℝ C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.evalCLM ℝ x0
    δ₀ (ContinuousMap.const _ 1) = 1 ∧
    (∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ δ₀ φ) :=
  ⟨dirac_active_constraint_kkt.2.1, dirac_active_constraint_kkt.1⟩

example (S : ℝ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) (ψ : C(Icc (0 : ℝ) 1, ℝ)) :
    Convex ℝ (stateFeasible S ψ) :=
  convex_stateFeasible S ψ

example (S : ℝ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) (ψ : C(Icc (0 : ℝ) 1, ℝ)) :
    IsClosed (stateFeasible S ψ) :=
  isClosed_stateFeasible S ψ
