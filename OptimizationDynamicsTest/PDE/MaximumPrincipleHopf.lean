/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.MaximumPrincipleHopf
import OptimizationDynamics.Meta.Provenance

/-! # Tests for elliptic maximum principles, Hopf lemma, and Harnack inequalities -/

open OptimizationDynamics.PDE.Elliptic.MaximumPrincipleHopf

example :
    let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    (∀ x : ℝ, -deriv (deriv u) x + (-(Real.pi ^ 2)) * u x = 0) ∧
    u 0 = 0 ∧ u 1 = 0 ∧ u (1 / 2) = 1 :=
  wmp_counterexample_neg_c

example :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
    u (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ, |p.2| < p.1 → 0 < u p) ∧
    (∀ x : ℝ, deriv (fun s ↦ u (s, 0)) x = 2 * x) ∧
    (∀ y : ℝ, deriv (fun s ↦ u (0, s)) y = -2 * y) ∧
    deriv (fun s ↦ u (s, 0)) 0 = 0 ∧
    deriv (fun s ↦ u (0, s)) 0 = 0 :=
  hopf_counterexample_reentrant_corner

example (θ : ℝ) :
    (1 : ℝ) / 3 ≤ (1 - (1 / 2 : ℝ) ^ 2) / (1 - 2 * (1 / 2) * Real.cos θ + (1 / 2) ^ 2) ∧
    (1 - (1 / 2 : ℝ) ^ 2) / (1 - 2 * (1 / 2) * Real.cos θ + (1 / 2) ^ 2) ≤ 3 := by
  have h := poisson_kernel_bounds (r := 1 / 2) (by norm_num) (by norm_num) θ
  norm_num at h ⊢
  exact h
