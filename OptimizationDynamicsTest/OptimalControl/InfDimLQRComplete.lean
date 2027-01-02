/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.InfDimLQRComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for Unconditional Infinite-Horizon LQR Riccati Loop

Concrete smoke test on the **unstable 1D heat equation** `λ_n = 5 - n²` (modes `n = 0, 1, 2`
strictly unstable!), `b_n = 1`, `c_n = 1`:
1. Exact positive Riccati gain `p_n > 0` solves the modewise ARE identically for ALL `n : ℕ`.
2. Closed-loop semigroup decays uniformly as `exp (-t)` across ALL modes `n : ℕ`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.InfDimLQRComplete

open OptimizationDynamics.InfDimLQRComplete

/-- Unstable heat eigenvalues `λ_n = 5 - n²` (`n = 0, 1, 2` strictly positive!). -/
def unstableHeatEig (n : ℕ) : ℝ := 5 - (n : ℝ) ^ 2

/-- Exact modewise ARE zero residual and positivity for all modes `n : ℕ`. -/
theorem unstable_heat_are (n : ℕ) :
    let p := diagRiccatiEntry (unstableHeatEig n) 1 1
    0 < p ∧ 2 * unstableHeatEig n * p - 1 ^ 2 * p ^ 2 + 1 ^ 2 = 0 :=
  ⟨diagRiccatiEntry_pos one_ne_zero one_pos, diagRiccati_solves_are one_ne_zero⟩

/-- Uniform exponential stabilization `exp (μ_n * t) ≤ exp (-t)` across all modes `n : ℕ`
(including the three unstable modes `n = 0, 1, 2`!). -/
theorem unstable_heat_uniform_exp_stable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let μ := unstableHeatEig n - 1 ^ 2 * diagRiccatiEntry (unstableHeatEig n) 1 1
    μ ≤ -1 ∧ Real.exp (μ * t) ≤ Real.exp (-t) := by
  have h := diagRiccati_closed_loop_exp_stable unstableHeatEig (fun _ ↦ 1) (fun _ ↦ 1)
    (γ := 1) one_pos (fun _ ↦ one_ne_zero) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) n t ht
  simpa using h

section ConcreteOperatorRiccatiTest

open Filter MeasureTheory OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.InfDimLQR
open scoped Topology

/-- Scalar exponential `C₀`-semigroup `t ↦ exp (a * t) • id` on `ℝ` (unstable when `a > 0`). -/
noncomputable def scalarExpSemigroup (a : ℝ) : C0Semigroup ℝ ℝ where
  op t := Real.exp (a * t) • ContinuousLinearMap.id ℝ ℝ
  op_zero := by simp [ContinuousLinearMap.one_def]
  op_add s t _ _ := by
    ext
    simp [mul_add, Real.exp_add]
    ring
  strong_continuous x :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn

/-- Concrete unstable LQR problem on `ℝ` with `A = 2`, `B = 1`, `C = 1`, `R = 1`. -/
noncomputable def unstableScalarLQR : InfDimLQRProblem ℝ ℝ ℝ where
  T := scalarExpSemigroup 2
  Tadj := scalarExpSemigroup 2
  Tadj_eq _ _ := by
    ext
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [scalarExpSemigroup]
  B := ContinuousLinearMap.id ℝ ℝ
  C := ContinuousLinearMap.id ℝ ℝ
  R := ContinuousLinearMap.id ℝ ℝ
  hR_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm]
  rCoerc := 1
  hr_pos := zero_lt_one
  hR_coerc u := by simp
  Pf := 0
  hPf_psd := ⟨by rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro _ _; simp,
    fun _ ↦ by simp⟩

/-- End-to-end test: `hasFiniteCostCondition_of_isExpStabilizableC0` +
`infDimLQR_complete_coercive_exp_stable` constructs `P_∞`, `S_cl`, optimal feedback
`u* = -R⁻¹ B† P_∞ x*`, weak ARE, minimality, and exponential stability for `A = 2`! -/
theorem unstable_scalar_lqr_complete :
    ∃ (P_inf : ℝ →L[ℝ] ℝ) (S_cl : C0Semigroup ℝ ℝ) (M ω : ℝ),
      IsPSD P_inf ∧ 0 < M ∧ 0 < ω ∧
      (∀ t : ℝ, 0 ≤ t → ‖S_cl.op t‖ ≤ M * Real.exp (-ω * t)) ∧
      (∀ x y : unstableScalarLQR.T.generatorDomain,
        inner ℝ (unstableScalarLQR.T.generator x) (P_inf y.1) +
        inner ℝ (P_inf x.1) (unstableScalarLQR.T.generator y) -
        inner ℝ (unstableScalarLQR.B.adjoint (P_inf x.1))
          (unstableScalarLQR.Rinv (unstableScalarLQR.B.adjoint (P_inf y.1))) +
        inner ℝ (unstableScalarLQR.C x.1) (unstableScalarLQR.C y.1) = 0) ∧
      (∀ x₀ : ℝ, infLqrCost unstableScalarLQR x₀
        (fun t ↦ -unstableScalarLQR.Rinv
          (unstableScalarLQR.B.adjoint (P_inf (S_cl.op t x₀)))) =
        inner ℝ x₀ (P_inf x₀)) := by
  have hstab : IsExpStabilizableC0 unstableScalarLQR.toInfDimLTISystem := by
    refine ⟨(-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, scalarExpSemigroup (-1), (1 : ℝ), (1 : ℝ),
      zero_lt_one, zero_lt_one, ?_, ?_⟩
    · intro t ht x
      have hderiv : ∀ s : ℝ,
          HasDerivAt (fun s ↦ Real.exp (-3 * s) * x) (-3 * Real.exp (-3 * s) * x) s := fun s ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) s := by
          simpa using (hasDerivAt_id s).const_mul (-3 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (Real.exp (-3 * s) * (-3)) s :=
          (Real.hasDerivAt_exp (-3 * s)).comp s h1
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2.mul_const x
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
      simp only [mul_zero, Real.exp_zero, one_mul] at hftc
      have hint : (∫ s in (0 : ℝ)..t,
          unstableScalarLQR.T.op (t - s)
            (unstableScalarLQR.B (((-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
              ((scalarExpSemigroup (-1)).op s x)))) =
          Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, -3 * Real.exp (-3 * s) * x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [unstableScalarLQR, scalarExpSemigroup, ContinuousLinearMap.id_apply,
          smul_apply, smul_eq_mul]
        have hexp : Real.exp (2 * (t - s)) * Real.exp (-1 * s) =
            Real.exp (2 * t) * Real.exp (-3 * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (2 * (t - s)) * (-3 * (Real.exp (-1 * s) * x))
            = -3 * (Real.exp (2 * (t - s)) * Real.exp (-1 * s)) * x := by ring
          _ = -3 * (Real.exp (2 * t) * Real.exp (-3 * s)) * x := by rw [hexp]
          _ = Real.exp (2 * t) * (-3 * Real.exp (-3 * s) * x) := by ring
      rw [hint, hftc]
      simp only [unstableScalarLQR, scalarExpSemigroup, ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul]
      have hexp : Real.exp (2 * t) * Real.exp (-3 * t) = Real.exp (-1 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-1 * t) * x
          = Real.exp (2 * t) * Real.exp (-3 * t) * x := by rw [hexp]
        _ = Real.exp (2 * t) * x + Real.exp (2 * t) * (Real.exp (-3 * t) * x - x) := by ring
    · intro t _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      simp [scalarExpSemigroup, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfc := hasFiniteCostCondition_of_isExpStabilizableC0 unstableScalarLQR hstab
  obtain ⟨P_inf, S_cl, M, ω, hP, hM, hω, hdec, hware, hfb, _⟩ :=
    infDimLQR_complete_coercive_exp_stable unstableScalarLQR hfc zero_lt_one (fun x ↦ by
      simp [unstableScalarLQR])
  exact ⟨P_inf, S_cl, M, ω, hP, hM, hω, hdec, hware, hfb⟩

end ConcreteOperatorRiccatiTest

end OptimizationDynamics.Test.InfDimLQRComplete
