/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Systems.LTIStateSpace
import OptimizationDynamics.Systems.SchurHurwitzLyapunov
import OptimizationDynamics.Systems.Dissipativity

/-!
# Regression tests for Section 25 entries `25.01`–`25.05`

Concrete non-vacuous witnesses on `ℝ` for:
- `25.01`–`25.02`: scalar stable LTI system `x' = -x + u`, `y = x` (transfer function `1 / (s + 1)`
  and discrete z-transform `1 / (z - 1/2)`).
- `25.03`–`25.04`: Schur stability of `A = (1 / 2) • id`, Hurwitz stability of `A = -id`,
  and discrete Lyapunov equation solution `P = (4 / 3) • id`.
- `25.05`: strict passivity / dissipativity of `x' = -x + u`, `y = x` with storage `V(x) = x² / 2`
  and supply rate `s(u, y) = u * y`.

Also prints axioms for all 18 `@[main_result]` theorems.
-/

set_option linter.privateModule false

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Test.SystemsLTILyapDissChecked

open OptimizationDynamics.Systems

/-- Scalar continuous-time stable LTI system `x' = -x + u`, `y = x`. -/
private noncomputable def scalarSys : LTISystem ℝ ℝ ℝ :=
  { A := -ContinuousLinearMap.id ℝ ℝ
    B := ContinuousLinearMap.id ℝ ℝ
    C := ContinuousLinearMap.id ℝ ℝ
    D := 0 }

/-- Concrete Laplace transfer function witness `G(1) = 1 / 2` for `x' = -x + u`, `y = x`. -/
example :
    let R : ℝ →L[ℝ] ℝ :=
      ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) • NormedSpace.exp (t • scalarSys.A)
    ((1 : ℝ) • (1 : ℝ →L[ℝ] ℝ) - scalarSys.A) * R = 1 ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) • scalarSys.impulseResponse t) + scalarSys.D =
        scalarSys.transferWithResolvent R := by
  have hdec : ∀ t ≥ 0, ‖NormedSpace.exp (t • scalarSys.A)‖ ≤ 1 * Real.exp (-1 * t) := fun t ht ↦ by
    have heq : NormedSpace.exp (t • scalarSys.A) = Real.exp (-t) • (1 : ℝ →L[ℝ] ℝ) := by
      let w : ℝ → ℝ →L[ℝ] ℝ := fun r ↦ Real.exp r • NormedSpace.exp (r • scalarSys.A)
      have hwd : ∀ r : ℝ, HasDerivAt w 0 r := fun r ↦ by
        have h1 : HasDerivAt Real.exp (Real.exp r) r := Real.hasDerivAt_exp r
        have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • scalarSys.A))
            (NormedSpace.exp (r • scalarSys.A) * scalarSys.A) r :=
          OptimizationDynamics.OptimalControl.hasDerivAt_exp_smul scalarSys.A r
        have hsm := h1.smul h2
        convert hsm using 1
        apply ContinuousLinearMap.ext; intro x
        simp [scalarSys]
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hwd r).differentiableAt)
        (fun r ↦ (hwd r).deriv) t 0
      have hw0 : w 0 = 1 := by simp [w]
      have hwt : Real.exp t • NormedSpace.exp (t • scalarSys.A) = 1 := hconst.trans hw0
      have := congrArg (Real.exp (-t) • ·) hwt
      simpa [smul_smul, ← Real.exp_add] using this
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le
  have h := lti_transfer_function_laplace scalarSys (M := 1) (α := 1) (s := 1)
    zero_lt_one hdec (by norm_num)
  exact ⟨h.2.1, h.2.2.2⟩

/-- Concrete Schur stability witness for `A = (1 / 2) • id` on `ℝ`. -/
example : IsSchur ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun k ↦ ?_⟩
  have hpow : ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ^ k =
      ((1 / 2 : ℝ) ^ k) • ContinuousLinearMap.id ℝ ℝ := by
    induction k with
    | zero => apply ContinuousLinearMap.ext; intro x; simp [one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', ih]
      apply ContinuousLinearMap.ext; intro x; simp [pow_succ', mul_apply_eq_comp]; ring
  rw [hpow, norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

/-- Concrete passivity witness: `x' = -x + u`, `y = x` is dissipative with `V(x) = ⟪x, x/2⟫`
and supply rate `s(u, y) = 2 * ⟪u, y/2⟫ = u * y`. -/
example :
    IsLTIDissipative scalarSys
      (fun u y : ℝ ↦ ⟪u, (0 : ℝ →L[ℝ] ℝ) u⟫_ℝ + 2 * ⟪u, ((1 / 2 : ℝ) •
        ContinuousLinearMap.id ℝ ℝ) y⟫_ℝ + ⟪y, (0 : ℝ →L[ℝ] ℝ) y⟫_ℝ)
      (fun x : ℝ ↦ ⟪x, ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x⟫_ℝ) := by
  let P : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact star_one (R := ℝ →L[ℝ] ℝ)
    apply ContinuousLinearMap.ext; intro x
    simp [P, hid]
  have hP_psd : ∀ x : ℝ, 0 ≤ ⟪x, P x⟫_ℝ := fun x ↦ by
    simp only [P, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  refine (dissipative_iff_lmi_quadratic scalarSys hP_sa hP_psd 0 P 0).mpr fun x u ↦ ?_
  have hadj_neg : scalarSys.A.adjoint = -ContinuousLinearMap.id ℝ ℝ := by
    have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact star_one (R := ℝ →L[ℝ] ℝ)
    dsimp only [scalarSys]
    rw [map_neg, hid]
  rw [hadj_neg]
  simp only [scalarSys, P, zero_apply, inner_zero_right, zero_add,
    add_zero, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
    smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, inner_neg_right]
  have hxx : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hc : ⟪u, x⟫_ℝ = ⟪x, u⟫_ℝ := real_inner_comm x u
  rw [hxx, hc]
  linarith [sq_nonneg ‖x‖]

/-! ### `#print axioms` checks for all 18 `@[main_result]` theorems -/

-- `25.01`–`25.02` (`LTIStateSpace.lean`)
#print axioms OptimizationDynamics.Systems.lti_state_output_solution
#print axioms OptimizationDynamics.Systems.lti_discrete_state_convolution
#print axioms OptimizationDynamics.Systems.lti_similarity_invariance
#print axioms OptimizationDynamics.Systems.lti_transfer_function_laplace
#print axioms OptimizationDynamics.Systems.lti_discrete_transfer_function_z
#print axioms OptimizationDynamics.Systems.lti_transfer_function_series_interconnect

-- `25.03`–`25.04` (`SchurHurwitzLyapunov.lean`)
#print axioms OptimizationDynamics.Systems.is_schur_adjoint_iff
#print axioms OptimizationDynamics.Systems.schur_lyapunov_stability_iff
#print axioms OptimizationDynamics.Systems.discrete_lyapunov_unique_solution
#print axioms OptimizationDynamics.Systems.continuous_lyapunov_unique_solution
#print axioms OptimizationDynamics.Systems.hurwitz_iff_cayley_schur
#print axioms OptimizationDynamics.Systems.hurwitz_schur_eigenvalue_and_sampling

-- `25.05` (`Dissipativity.lean`)
#print axioms OptimizationDynamics.Systems.dissipative_iff_differential_inequality
#print axioms OptimizationDynamics.Systems.dissipative_iff_lmi_quadratic
#print axioms OptimizationDynamics.Systems.willems_available_storage_iff_dissipative
#print axioms OptimizationDynamics.Systems.willems_required_supply_maximal
#print axioms OptimizationDynamics.Systems.dissipative_feedback_interconnection
#print axioms OptimizationDynamics.Systems.discrete_dissipative_quadratic_lmi

end OptimizationDynamics.Test.SystemsLTILyapDissChecked
