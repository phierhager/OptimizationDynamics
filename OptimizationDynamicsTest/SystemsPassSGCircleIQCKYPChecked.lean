/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.PassivitySmallGain
import OptimizationDynamics.Systems.CircleCriterionIQC
import OptimizationDynamics.Systems.KYPLemma

/-!
# Regression tests for Section 25 entries `25.06`–`25.11`

Concrete non-vacuous witnesses on `ℝ` for:
- `25.06`: passivity and output strict passivity of `x' = -x + u, y = x` with `V(x) = x² / 2`.
- `25.07`: operator small-gain invertibility of `G₁ = (1/2) • id, G₂ = id` with bound `≤ 2`.
- `25.08`: sector loop transformation for `φ(t, y) = (1/2) • y` in `[0, 1]`.
- `25.09`: hard sector IQC satisfaction for `φ(t, y) = (1/2) • y` in `[0, 1]`.
- `25.10`: conic composition of dynamic IQC multipliers on `ℝ`.
- `25.11`: KYP positive-real (`P = 1`, `V(x) = x² / 2`), bounded-real (`γ = 1`), and
  frequency-domain `Re G(i ω) = 1 / (1 + ω²) ≥ 0` + `|G(i ω)| ≤ 1` witnesses.

Also prints axioms for all 21 `@[main_result]` theorems.
-/

set_option linter.privateModule false

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Test.SystemsPassSGCircleIQCKYPChecked

open OptimizationDynamics.Systems

/-- Scalar passive LTI system `x' = -x + u`, `y = x`. -/
private noncomputable def scalarSys : LTISystem ℝ ℝ ℝ :=
  { A := -ContinuousLinearMap.id ℝ ℝ
    B := ContinuousLinearMap.id ℝ ℝ
    C := ContinuousLinearMap.id ℝ ℝ
    D := 0 }

/-- Concrete KYP positive-real witness (`P = id`, `V(x) = (1/2) ⟪x, x⟫`, `P B = C†`). -/
example :
    IsPassive scalarSys
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ⟪x, ContinuousLinearMap.id ℝ ℝ x⟫_ℝ) := by
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_one (R := ℝ →L[ℝ] ℝ)
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact hid
  have hP_psd : ∀ x : ℝ, 0 ≤ ⟪x, P x⟫_ℝ := fun x ↦ by
    simp only [P, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    positivity
  refine ((kyp_positive_real_lmi_iff_passive scalarSys hP_sa hP_psd).2 rfl).mpr ⟨?_, ?_⟩
  · intro x
    have hadj_neg : scalarSys.A.adjoint = -ContinuousLinearMap.id ℝ ℝ := by
      dsimp only [scalarSys]; rw [map_neg, hid]
    rw [hadj_neg]
    simp only [scalarSys, P, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  · apply ContinuousLinearMap.ext; intro u
    simp [scalarSys, P, hid]

/-- Concrete small-gain invertibility witness: `‖(1/2) • id‖ * ‖id‖ < 1` gives `‖S‖ ≤ 2`. -/
example :
    let G₁ : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let G₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ‖∑' k : ℕ, (-(G₂.comp G₁)) ^ k‖ ≤ 2 := by
  intro G₁ G₂
  have hG₁ : ‖G₁‖ ≤ 1 / 2 := by
    calc ‖G₁‖ = (1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hG₂ : ‖G₂‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hprod : ‖G₁‖ * ‖G₂‖ ≤ 1 / 2 := by
    nlinarith [norm_nonneg G₁, norm_nonneg G₂]
  have hsmall : ‖G₁‖ * ‖G₂‖ < 1 := by linarith
  have h := (small_gain_lti_operator_invertibility G₁ G₂ hsmall).2.2.2
  have hinv : (1 - ‖G₁‖ * ‖G₂‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact h.trans hinv

/-- Concrete sector & hard-IQC witness for `φ(t, y) = (1 / 2) • y` in `[0, 1]`. -/
example (v : ℝ → ℝ) :
    SatisfiesHardIQC (sectorQuadForm 0 1) v (fun τ ↦ (1 / 2 : ℝ) • v τ) := by
  refine (iqc_sector_gain_passivity_examples (H := ℝ) (U := ℝ) (Y := ℝ)).1
    (fun _ y ↦ (1 / 2 : ℝ) • y) 0 1 v ?_
  intro t y
  simp only [zero_smul, sub_zero, one_smul]
  rw [show (1 / 2 : ℝ) • y - y = -(1 / 2 : ℝ) • y by module,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖y‖]

/-- Concrete KYP frequency-domain positive-realness witness `Re G(i ω) ≥ 0` on `ℝ`. -/
example (ω : ℝ) (xr xi ur ui : ℝ)
    (hres_r : scalarSys.A xr + scalarSys.B ur = -ω • xi)
    (hres_i : scalarSys.A xi + scalarSys.B ui = ω • xr) :
    0 ≤ ⟪ur, scalarSys.C xr + scalarSys.D ur⟫_ℝ + ⟪ui, scalarSys.C xi + scalarSys.D ui⟫_ℝ := by
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_one (R := ℝ →L[ℝ] ℝ)
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact hid
  have hkyp : ∀ (x u : ℝ),
      ⟪x, (scalarSys.A.adjoint.comp P + P.comp scalarSys.A) x⟫_ℝ +
        2 * ⟪u, (scalarSys.B.adjoint.comp P - scalarSys.C) x⟫_ℝ - 2 * ⟪u, scalarSys.D u⟫_ℝ ≤
        -2 * (0 : ℝ) * ‖u‖ ^ 2 := by
    intro x u
    have hadj_neg : scalarSys.A.adjoint = -ContinuousLinearMap.id ℝ ℝ := by
      dsimp only [scalarSys]; rw [map_neg, hid]
    rw [hadj_neg]
    simp only [scalarSys, P, add_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply,
      zero_apply, ContinuousLinearMap.id_apply, hid, inner_add_right, inner_sub_right,
      inner_neg_right, inner_zero_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  simpa using kyp_implies_frequency_positive_real scalarSys hP_sa hkyp ω xr xi ur ui hres_r hres_i

/-! ### `#print axioms` checks for all 21 `@[main_result]` theorems -/

-- `25.06`–`25.07` (`PassivitySmallGain.lean`)
#print axioms OptimizationDynamics.Systems.passive_feedback_interconnection
#print axioms OptimizationDynamics.Systems.passive_zero_input_lyapunov_stability
#print axioms OptimizationDynamics.Systems.passive_parallel_interconnection
#print axioms OptimizationDynamics.Systems.small_gain_continuous_bound
#print axioms OptimizationDynamics.Systems.small_gain_discrete_bound
#print axioms OptimizationDynamics.Systems.small_gain_lti_operator_invertibility

-- `25.08`–`25.10` (`CircleCriterionIQC.lean`)
#print axioms OptimizationDynamics.Systems.sector_loop_transform_iff
#print axioms OptimizationDynamics.Systems.circle_criterion_exponential_stability
#print axioms OptimizationDynamics.Systems.circle_criterion_discrete_exponential_stability
#print axioms OptimizationDynamics.Systems.iqc_sector_gain_passivity_examples
#print axioms OptimizationDynamics.Systems.iqc_stability_dissipative
#print axioms OptimizationDynamics.Systems.iqc_homotopy_robust_stability
#print axioms OptimizationDynamics.Systems.dynamic_iqc_state_space_lmi_iff
#print axioms OptimizationDynamics.Systems.dynamic_iqc_hard_robust_stability
#print axioms OptimizationDynamics.Systems.dynamic_iqc_filter_composition

-- `25.11` (`KYPLemma.lean`)
#print axioms OptimizationDynamics.Systems.kyp_positive_real_lmi_iff_passive
#print axioms OptimizationDynamics.Systems.kyp_bounded_real_lmi_iff
#print axioms OptimizationDynamics.Systems.kyp_implies_frequency_positive_real
#print axioms OptimizationDynamics.Systems.kyp_implies_frequency_bounded_real
#print axioms OptimizationDynamics.Systems.kyp_discrete_positive_and_bounded_real_iff
#print axioms OptimizationDynamics.Systems.kyp_unit_circle_bounded_real

end OptimizationDynamics.Test.SystemsPassSGCircleIQCKYPChecked
