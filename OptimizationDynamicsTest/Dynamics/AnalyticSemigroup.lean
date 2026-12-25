/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.AnalyticSemigroup
import OptimizationDynamics.Meta.Provenance

/-! # Tests for analytic semigroups and maximal parabolic regularity (`AnalyticSemigroup`) -/

open OptimizationDynamics.Dynamics.AnalyticSemigroup

example (u : ℝ) (hu : 0 ≤ u) : u * Real.exp (-u) ≤ Real.exp (-1) :=
  mul_exp_neg_le hu

example (u : ℝ) (hu : 0 ≤ u) : u ^ 3 * Real.exp (-u) ≤ 6 := by
  have h := pow_exp_neg_le hu 3
  norm_num [Nat.factorial] at h
  exact h

example :
    let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2
    let hlam : ∀ k, (0 : ℝ) ≤ lam k := fun _ ↦ sq_nonneg _
    IsAnalyticSemigroup (diagSemigroup e lam hlam) 1 (Real.exp (-1)) 0 ∧
    ∀ t : ℝ, 0 ≤ t → ‖(diagSemigroup e lam hlam).op t‖ ≤ Real.exp (-t) :=
  dirichletLaplacian1D_isAnalyticSemigroup

example {U' A_n B_n F U : ℝ} (hU' : 0 ≤ U')
    (hunp : U' + A_n ≤ 2 * (F + B_n)) (hrel : B_n ≤ (1 / 4 : ℝ) * A_n + 3 * U) :
    U' + A_n ≤ 4 * (F + 3 * U) := by
  have h := maximal_regularity_perturbation (η := 1 / 4) (by norm_num) (by norm_num) hunp hrel hU'
  norm_num at h
  exact h
