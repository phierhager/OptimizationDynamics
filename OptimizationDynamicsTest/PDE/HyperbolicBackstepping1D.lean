/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.HyperbolicBackstepping1D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 1D hyperbolic backstepping (`HyperbolicBackstepping1D`) -/

open Set OptimizationDynamics.PDE.Hyperbolic.HyperbolicBackstepping1D

example : ∃! k : C(Icc (0 : ℝ) 1, ℝ), ∀ x : Icc (0 : ℝ) 1,
    (2 : ℝ) * k x - ∫ y in (0 : ℝ)..x.1,
      (1 : ℝ) * k (projIcc 0 1 zero_le_one y) = -(1 : ℝ) :=
  existsUnique_hyperbolicKernel (by norm_num) (ContinuousMap.const _ 1)

example {u : C(Icc (0 : ℝ) 1, ℝ)}
    (hw : ∀ x : Icc (0 : ℝ) 1,
      u x - ∫ y in (0 : ℝ)..x.1, (1 : ℝ) * u (projIcc 0 1 zero_le_one y) = 0) :
    ∀ x : Icc (0 : ℝ) 1, u x = 0 :=
  hyperbolic_backstepping_finite_time_zero (fun _ _ ↦ 1) continuous_const zero_le_one
    (fun _ _ _ _ ↦ by norm_num) u hw

example : ∃ μ A : ℝ, 0 < μ ∧ 0 < A ∧
    ∀ {u v : ℝ → ℝ → ℝ} {T : ℝ}, 0 ≤ T →
    (∀ t ∈ Icc 0 T, u t 0 = (1 / 2 : ℝ) * v t 0) →
    (∀ t ∈ Icc 0 T, v t 1 = (1 : ℝ) * u t 1) →
    True := by
  obtain ⟨μ, A, hμ, hA, _⟩ :=
    hyperbolic2x2_exp_stable (c₁ := 1) (c₂ := 2) (q₀ := 1 / 2) (q₁ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨μ, A, hμ, hA, fun _ _ _ ↦ trivial⟩
