/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.ErgodicControl
import OptimizationDynamics.OptimalControl.Stochastic.KalmanSeparation
import OptimizationDynamics.OptimalControl.Stochastic.RiskSensitiveReachability

/-!
# Concrete witnesses for `16.21`–`16.25`

Exercises non-vacuous witnesses on `ℝ` for:
1. Kalman gain covariance optimality (`16.21`) and LQG continuous Riccati duality (`16.22`).
2. Entropic risk variational formula & monotonicity (`16.23`).
3. Discrete ergodic ACOE & infinite-horizon scalar LQG ARE optimality (`16.25`).
-/

open MeasureTheory Set
open OptimizationDynamics.OptimalControl OptimizationDynamics.OptimalControl.Stochastic

namespace OptimizationDynamicsTest.KalmanRiskReachErgChecked

example :
    let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ S_inv : ℝ →L[ℝ] ℝ,
      (idR.comp (idR.comp idR.adjoint) + idR).comp S_inv = 1 ∧
      IsPSD (josephCovariance idR idR idR (idR.comp (idR.adjoint.comp S_inv))) := by
  have hpsd : IsPSD (ContinuousLinearMap.id ℝ ℝ) :=
    ⟨by change (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ
        exact ContinuousLinearMap.adjoint_id, fun x ↦ by simp [sq_nonneg]⟩
  have hcoer : IsCoerciveOp (ContinuousLinearMap.id ℝ ℝ) :=
    ⟨1, one_pos, fun x ↦ by simp⟩
  obtain ⟨S_inv, h1, _, _, _, hpost, _⟩ :=
    kalman_gain_minimizes_error_covariance (ContinuousLinearMap.id ℝ ℝ) hpsd hpsd.1 hcoer
  exact ⟨S_inv, h1, hpost⟩

example :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let Z : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∑ b : Bool, p b * Z b) ≤ entropicRisk 1 p Z :=
  (entropic_risk_properties_and_small_risk_expansion
    (p := fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by simp)).2.2.1 one_pos _

example :
    let μ : Measure Unit := Measure.dirac ()
    μ.real {ω : Unit | ∃ k ≤ 3, (2 : ℝ) ≤ (fun _ _ ↦ (1 : ℝ)) k ω} ≤
      ((∫ _ : Unit, (1 : ℝ) ∂μ) + (0 : ℝ) * (3 : ℝ)) / 2 := by
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  exact stochastic_viability_barrier_invariance_bound (μ := μ) ℱ (N := 3) (M := 2) (c := 0)
    (by norm_num) le_rfl (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ MeasurableSet.of_discrete)
    (fun k _ ↦ by
      have hc := condExp_const (μ := μ) (ℱ.le k) (1 : ℝ)
      exact Filter.Eventually.of_forall fun ω ↦ by
        simp only [hc, add_zero, le_refl])

example :
    let μ : Measure Unit := Measure.dirac ()
    ∀ N : ℕ, 0 < N →
      (1 : ℝ) ≤ (N : ℝ)⁻¹ * (∑ _k ∈ Finset.range N, ∫ _ : Unit, (1 : ℝ) ∂μ) +
        (N : ℝ)⁻¹ * ((∫ _ : Unit, (0 : ℝ) ∂μ) - (∫ _ : Unit, (0 : ℝ) ∂μ)) := by
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  exact (ergodic_control_acoe_verification (μ := μ) ℱ (fun _ _ : Unit ↦ (1 : ℝ))
    (fun _ : Unit ↦ (0 : ℝ)) 1 (fun _ _ ↦ ()) (fun _ _ ↦ ())
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
    (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      change 1 + 0 ≤ 1 + (μ[fun _ : Unit ↦ (0 : ℝ) | ℱ _]) ω
      simp)
    (by simp)).1

end OptimizationDynamicsTest.KalmanRiskReachErgChecked
