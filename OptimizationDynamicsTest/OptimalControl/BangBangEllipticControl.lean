/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.BangBangEllipticControl
import OptimizationDynamics.Meta.Provenance

/-! # Tests for bang-bang and directional-sparsity elliptic PDE control -/

open MeasureTheory Set OptimizationDynamics.OptimalControl.BangBangEllipticControl

example {ε : ℝ} (hε : 0 < ε) :
    (volume { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε }).toReal ≤ 2 * ε :=
  linear_adjoint_casas_measure hε

example :
    ((-(1 : ℝ) + 1) / 2) ∈ Ioo (-1 : ℝ) 1 ∧
    (0 : ℝ) * ((-(1 : ℝ) + 1) / 2) = (0 : ℝ) * (-1) ∧
    (0 : ℝ) * ((-(1 : ℝ) + 1) / 2) = (0 : ℝ) * 1 ∧
    (-(1 : ℝ) + 1) / 2 ≠ -1 ∧ (-(1 : ℝ) + 1) / 2 ≠ 1 :=
  singular_arc_nonunique_counterexample (a := -1) (b := 1) (by norm_num)

example (p₁ p₂ : ℝ) :
    let op := fun p ↦ OptimizationDynamics.OptimalControl.Sparse.clampBox (-1) 1
      ((2 : ℝ)⁻¹ * OptimizationDynamics.OptimalControl.Sparse.softThresh 1 (-p))
    |op p₁ - op p₂| ≤ (2 : ℝ)⁻¹ * |p₁ - p₂| :=
  bb_softThresh_lipschitz (by norm_num) (by norm_num) (by norm_num) p₁ p₂
