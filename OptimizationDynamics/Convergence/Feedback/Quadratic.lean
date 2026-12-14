/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Feedback
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Quadratic certificates for feedback algorithms

This is the pointwise quadratic-constraint case of feedback analysis. A supplied
dissipation certificate is checked as an inequality on every state and input,
then combined with the nonnegative supply along the actual orbit.
-/

public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pointwise IQC certificate yields a geometric quadratic-energy bound. This differs from
    [lessard2016], Theorem 4, by treating a memoryless supply in explicit feedback and stating
    the certificate as a scalar quadratic-form inequality instead of the matrix LMI. -/
@[main_result, cite lessard2016 "Theorem 4, IQC stability and rate" (relation := adapted),
  convergence (problem := general) (algorithm := feedbackIteration) (mode := lastIterate)
    (rate := "Quadratic energy factor qⁿ")]
theorem pointwiseIQC_quadratic_lyapunov_certificate {P : FeedbackPlant X H} {F : H → H}
    {M : X →L[ℝ] X} {σ : H → H → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hσ : ∀ y, 0 ≤ σ y (F y))
    (hcert : ∀ x u, ⟪P.A x + P.B u, M (P.A x + P.B u)⟫_ℝ + σ (P.C x) u ≤
      q * ⟪x, M x⟫_ℝ) (x₀ : X) (n : ℕ) :
    let x := (P.step F)^[n] x₀
    ⟪x, M x⟫_ℝ ≤ q ^ n * ⟪x₀, M x₀⟫_ℝ := by
  apply le_pow_mul_of_le_mul (u := fun k ↦ ⟪(P.step F)^[k] x₀, M ((P.step F)^[k] x₀)⟫_ℝ) hq
  intro k
  let x := (P.step F)^[k] x₀
  rw [Function.iterate_succ_apply', FeedbackPlant.step]
  exact (le_add_of_nonneg_right (hσ (P.C x))).trans (hcert x (F (P.C x)))

/-- A perturbed trajectory inherits the weighted error budget of its quadratic certificate.
    `b n` bounds the energy increment due to the disturbance at step `n`. -/
@[main_result, folklore,
  convergence (problem := general) (algorithm := feedbackIteration) (mode := lastIterate)
    (rate := "Geometric transient with weighted disturbance budget")]
theorem pointwiseIQC_quadratic_lyapunov_certificate_disturbance {P : FeedbackPlant X H} {F : H → H}
    {M : X →L[ℝ] X} {σ : H → H → ℝ} {q : ℝ} {x e : ℕ → X} {b : ℕ → ℝ} (hq : 0 ≤ q)
    (hσ : ∀ y, 0 ≤ σ y (F y))
    (hcert : ∀ z u, ⟪P.A z + P.B u, M (P.A z + P.B u)⟫_ℝ + σ (P.C z) u ≤
      q * ⟪z, M z⟫_ℝ)
    (hrec : ∀ n, x (n + 1) = P.step F (x n) + e n)
    (herr : ∀ n, ⟪P.step F (x n) + e n, M (P.step F (x n) + e n)⟫_ℝ ≤
      ⟪P.step F (x n), M (P.step F (x n))⟫_ℝ + b n) (n : ℕ) :
    ⟪x n, M (x n)⟫_ℝ ≤ q ^ n * ⟪x 0, M (x 0)⟫_ℝ +
      ∑ k ∈ Finset.range n, q ^ (n - (k + 1)) * b k := by
  apply le_pow_mul_add_sum_of_le_mul_add (u := fun k ↦ ⟪x k, M (x k)⟫_ℝ) hq
  intro k
  rw [hrec k]
  refine (herr k).trans (add_le_add_left ?_ _)
  exact (le_add_of_nonneg_right (hσ (P.C (x k)))).trans (hcert (x k) (F (P.C (x k))))

@[deprecated (since := "2026-12-13")]
alias quadraticEnergy_feedback_le := pointwiseIQC_quadratic_lyapunov_certificate

@[deprecated (since := "2026-12-13")]
alias quadraticEnergy_feedback_disturbance_le :=
  OptimizationDynamics.pointwiseIQC_quadratic_lyapunov_certificate_disturbance

@[deprecated (since := "2026-12-13")]
alias pointwiseIQC_quadraticLyapunovCertificate :=
  OptimizationDynamics.pointwiseIQC_quadratic_lyapunov_certificate

@[deprecated (since := "2026-12-13")]
alias pointwiseIQC_quadraticLyapunovCertificate_disturbance :=
  OptimizationDynamics.pointwiseIQC_quadratic_lyapunov_certificate_disturbance

end OptimizationDynamics
