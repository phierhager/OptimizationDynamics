/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Newton
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Local quadratic convergence of Newton iteration

An inverse bound and a Lipschitz bound on the derivative make a sufficiently
small closed ball invariant. Squaring the scaled error gives the explicit
iteration bound.
-/

public section

namespace OptimizationDynamics

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Local quadratic convergence.** This differs from [nocedal2006], Theorem 3.5, by using
    bounds specified on a closed ball for a general equation. The scaled error is bounded by
    its initial value raised to the power `2 ^ n`. -/
@[main_result, cite nocedal2006 "Theorem 3.5, local quadratic convergence" (relation := adapted),
  convergence (problem := general) (algorithm := newton) (mode := lastIterate)
    (rate := "Scaled error at most its initial value to the power 2ⁿ")]
theorem newton_local_quadratic_convergence {f : E → Y} {D : E → E ≃L[ℝ] Y} {p x₀ : E}
    {r B : ℝ} {L : NNReal} (hB : 0 ≤ B) (hsmall : B * (L : ℝ) * r < 1)
    (hzero : f p = 0) (hx₀ : x₀ ∈ Metric.closedBall p r)
    (hD : ∀ z ∈ Metric.closedBall p r, HasFDerivAt f (D z : E →L[ℝ] Y) z)
    (hL : LipschitzOnWith L (fun z ↦ (D z : E →L[ℝ] Y)) (Metric.closedBall p r))
    (hinv : ∀ z ∈ Metric.closedBall p r, ‖((D z).symm : Y →L[ℝ] E)‖ ≤ B) (n : ℕ) :
    let x := (newtonStep f D)^[n] x₀
    x ∈ Metric.closedBall p r ∧
      B * (L : ℝ) * ‖x - p‖ ≤ (B * (L : ℝ) * ‖x₀ - p‖) ^ (2 ^ n) := by
  let C := B * (L : ℝ)
  have hC : 0 ≤ C := mul_nonneg hB L.coe_nonneg
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hx₀)
  have hp := Metric.mem_closedBall_self hr (x := p)
  induction n with
  | zero => exact ⟨hx₀, by simp⟩
  | succ n ih =>
    let x := (newtonStep f D)^[n] x₀
    change x ∈ Metric.closedBall p r ∧ C * ‖x - p‖ ≤ (C * ‖x₀ - p‖) ^ (2 ^ n) at ih
    simp only [Function.iterate_succ_apply']
    have he :=
      newtonStep_quadraticErrorBound (convex_closedBall p r) ih.1 hp hzero hD hL (hinv x ih.1)
    have hx : ‖x - p‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp ih.1
    have hb : C * ‖x - p‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx hC).trans hsmall.le
    refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
    · rw [dist_eq_norm]
      calc
        _ ≤ C * ‖x - p‖ ^ 2 := he
        _ = (C * ‖x - p‖) * ‖x - p‖ := by ring
        _ ≤ ‖x - p‖ := mul_le_of_le_one_left (norm_nonneg _) hb
        _ ≤ r := hx
    · calc
        _ ≤ C * (C * ‖x - p‖ ^ 2) := mul_le_mul_of_nonneg_left he hC
        _ = (C * ‖x - p‖) ^ 2 := by ring
        _ ≤ ((C * ‖x₀ - p‖) ^ (2 ^ n)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) ih.2 2
        _ = _ := by rw [← pow_mul, pow_succ]

@[deprecated (since := "2026-12-13")]
alias newton_iterate_local_quadratic := newton_local_quadratic_convergence

@[deprecated (since := "2026-12-13")]
alias newton_localQuadraticConvergence := OptimizationDynamics.newton_local_quadratic_convergence

end OptimizationDynamics
