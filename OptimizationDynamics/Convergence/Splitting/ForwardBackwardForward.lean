/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module


public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Operator.Perturbation
import OptimizationDynamics.Dynamics.Splitting.ForwardBackwardForward

/-!
# Tseng forward–backward–forward splitting

For a monotone Lipschitz field and a maximal monotone backward operator, the
unprojected constant-step iteration has a squared-distance decrease controlled
by its forward–backward residual.
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H} {F J : H → H} {γ : ℝ} {L : NNReal} {x p : H}

/-- **Tseng forward–backward–forward convergence.** With a positive constant step
`γ L < 1` and a nonempty zero set, the corrected iterates converge weakly to a
zero of the sum and the forward–backward residual vanishes in norm. This is the
whole-space, constant-step case of [tseng2000]. -/
@[main_result, cite tseng2000 "Theorem 3.4" (relation := specializes),
  convergence (problem := monotone) (algorithm := forwardBackwardForward) (mode := lastIterate)]
theorem forwardBackwardForward_weak_convergence [CompleteSpace H]
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J)
    (hF : (SetValuedOperator.ofFunction F).IsMonotone)
    (hL : LipschitzWith L F) (hγ : 0 < γ) (hstep : γ * (L : ℝ) < 1)
    (hzero : (A.add (SetValuedOperator.ofFunction F)).zeros.Nonempty) (x₀ : H) :
    let x := forwardBackwardForwardIterate γ F J x₀
    (∃ p ∈ (A.add (SetValuedOperator.ofFunction F)).zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖x n - forwardBackwardStep γ F J (x n)‖) atTop (𝓝 0) := by
  dsimp only
  let x := fun n ↦ (forwardBackwardForwardStep γ F J)^[n] x₀
  let y := fun n ↦ forwardBackwardStep γ F J (x n)
  let S := (A.add (SetValuedOperator.ofFunction F)).zeros
  let c := 1 - (γ * (L : ℝ)) ^ 2
  have hc : 0 < c := by
    have hnonneg : 0 ≤ γ * (L : ℝ) := by positivity
    dsimp [c]
    nlinarith [mul_pos (sub_pos.mpr hstep) (show 0 < 1 + γ * (L : ℝ) by positivity)]
  have hdist {p : H} (hp : p ∈ S) (n : ℕ) :
      ‖x (n + 1) - p‖ ^ 2 + c * ‖x n - y n‖ ^ 2 ≤ ‖x n - p‖ ^ 2 := by
    simpa only [x, y, c, Function.iterate_succ_apply'] using
      norm_forwardBackwardForward_sub_sq_add_le (x := x n) hA hJ hF hL hγ hp
  have hf : FejerMonotone x S := fun p hp n ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (by positivity)).trans (hdist hp n))
  obtain ⟨p, hp⟩ := hzero
  have hsum : Summable (fun n ↦ c * ‖x n - y n‖ ^ 2) :=
    summable_of_add_le_add (p := 0) (V := fun n ↦ ‖x n - p‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) summable_zero
      (fun n ↦ by simpa using hdist hp n)
  have hr : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
    have h := (hsum.tendsto_atTop_zero.const_mul c⁻¹).sqrt
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using h
  refine ⟨hf.weak_convergence ⟨p, hp⟩ ?_, hr⟩
  intro φ hφ q hq
  have hdiff : Tendsto (fun n ↦ x n - y n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hr
  have hwy : Tendsto (fun n ↦ toWeakSpace ℝ H (y (φ n))) atTop (𝓝 (toWeakSpace ℝ H q)) := by
    have h := hq.sub ((hdiff.comp hφ.tendsto_atTop).toWeakSpace)
    simpa only [Function.comp_apply, map_zero, sub_zero, ← map_sub, sub_sub_cancel] using h
  have hsmall : Tendsto (fun n ↦ F (x n) - F (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    · exact Eventually.of_forall fun n ↦ by
        simpa only [dist_eq_norm] using hL.dist_le_mul (x n) (y n)
    · simpa only [mul_zero] using hr.const_mul (L : ℝ)
  let v := fun n ↦ γ⁻¹ • (x n - x (n + 1))
  have hv : Tendsto v atTop (𝓝 0) := by
    have hlim := (hdiff.sub (hsmall.const_smul γ)).const_smul γ⁻¹
    simp only [smul_zero, sub_zero] at hlim
    convert hlim using 1
    ext n
    change γ⁻¹ • (x n - x (n + 1)) = γ⁻¹ • (x n - y n - γ • (F (x n) - F (y n)))
    congr 1
    change x n - (forwardBackwardForwardStep γ F J)^[n + 1] x₀ = _
    rw [Function.iterate_succ_apply']
    change x n - (y n + γ • (F (x n) - F (y n))) = _
    abel
  have hmax := SetValuedOperator.isMaximallyMonotone_add_ofFunction hA hJ hF hL hγ hstep
  exact hmax.mem_zeros_of_weak_tendsto_of_tendsto_zero
    (fun n ↦ by
      change γ⁻¹ • (x (φ n) - (forwardBackwardForwardStep γ F J)^[φ n + 1] x₀) ∈
        (A.add (SetValuedOperator.ofFunction F)) (y (φ n))
      rw [Function.iterate_succ_apply']
      exact forwardBackwardForward_residual_mem hJ hγ)
    hwy (hv.comp hφ.tendsto_atTop)

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias forwardBackwardForward_weak_convergence :=
  Splitting.forwardBackwardForward_weak_convergence

alias tseng_weak_convergence := Splitting.forwardBackwardForward_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.forwardBackwardForward_iterate_tendsto_weak :=
  OptimizationDynamics.Splitting.forwardBackwardForward_weak_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.forwardBackwardForward_weakConvergence :=
  OptimizationDynamics.Splitting.forwardBackwardForward_weak_convergence

end OptimizationDynamics
