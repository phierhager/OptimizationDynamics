/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.AdmissibleSemigroup
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Weiss admissible observation/control operators (`AdmissibleSemigroup`) -/

open OptimizationDynamics.OptimalControl.AdmissibleSemigroup

example (N : ℕ) (a : Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let lam : Fin N → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
    ∫ t in (0 : ℝ)..τ, ∑ k : Fin N, 2 * lam k * Real.exp (-2 * lam k * t) * a k ^ 2 ≤
      ∑ k : Fin N, a k ^ 2 :=
  heat1D_boundary_flux_admissible N a hτ

example :
    (∀ u : ℝ, ‖((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toLinearMap u‖ ≤ 2 * ‖u‖) ↔
    (∀ x : (⊤ : Submodule ℝ ℝ),
      ‖(((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toLinearMap.comp (⊤ : Submodule ℝ ℝ).subtype) x‖ ≤
        2 * ‖(x : ℝ)‖) :=
  isAdmissibleCtrl_iff_dual_isAdmissibleObs (⊤ : Submodule ℝ ℝ)
    (by simp [dense_univ])
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toLinearMap
    (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toLinearMap.comp (⊤ : Submodule ℝ ℝ).subtype)
    (by norm_num)
    (fun u x ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, smul_apply,
        real_inner_smul_left, real_inner_smul_right])

example (Ψ_T Ψ_S : ℝ →ₗ[ℝ] ℝ)
    (hT : ∀ x : ℝ, ‖Ψ_T x‖ ≤ 1 * ‖x‖)
    (hdiff : ∀ x : ℝ, ‖Ψ_S x - Ψ_T x‖ ≤ (1 / 2 : ℝ) * ‖x‖) :
    ∀ x : ℝ, ‖Ψ_S x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := fun x ↦ by
  have h := admissible_obs_perturbation hT hdiff x
  linarith
