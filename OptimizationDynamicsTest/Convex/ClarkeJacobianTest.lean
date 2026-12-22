/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeJacobian
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeInverse

/-!
# Regression tests for Clarke generalized Jacobian and inverse function theorem (`2.12`)

Exercises `clarkeJacobian_eq_singleton_of_hasStrictFDerivAt`, `clarkeJacobian_scalarization_eq`,
`upperHemicontinuousAt_clarkeJacobian`, `clarkeSubdiff_comp_clarkeJacobian`, and
`clarke_inverse_function`.
-/

open OptimizationDynamics.VariationalAnalysis Filter Set Topology

section ClarkeJacobianAndInverseTests

private noncomputable def scaleMap (c : ℝ) : ℝ → ℝ := fun x ↦ c * x

private lemma scaleMap_hasStrictFDerivAt (c x₀ : ℝ) :
    HasStrictFDerivAt (scaleMap c) (c • ContinuousLinearMap.id ℝ ℝ) x₀ := by
  have h := (c • ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt (x := x₀)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  simp [scaleMap, smul_eq_mul]

private lemma scaleMap_isLocallyLipschitz (c x₀ : ℝ) :
    IsLocallyLipschitzMapWithAt (|c| + 1) (scaleMap c) x₀ := by
  refine ⟨by positivity, univ, univ_mem, fun x _ y _ ↦ ?_⟩
  rw [scaleMap, scaleMap, ← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (abs_nonneg _)

/-- At a strictly differentiable point, the Clarke Jacobian reduces to the strict derivative. -/
example (x₀ : ℝ) :
    clarkeJacobian (scaleMap 2) x₀ = {(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ} :=
  clarkeJacobian_eq_singleton_of_hasStrictFDerivAt (scaleMap_hasStrictFDerivAt 2 x₀)

/-- Scalarization of the Clarke Jacobian for `scaleMap 2`. -/
example (x₀ : ℝ) (η : StrongDual ℝ ℝ) :
    clarkeSubdiff (fun u ↦ η (scaleMap 2 u)) x₀ =
      (fun A : ℝ →L[ℝ] ℝ ↦ η.comp A) '' clarkeJacobian (scaleMap 2) x₀ :=
  clarkeJacobian_scalarization_eq (scaleMap_isLocallyLipschitz 2 x₀) η

/-- Upper hemicontinuity of the Clarke Jacobian for `scaleMap 2`. -/
example (x₀ : ℝ) {W : Set (ℝ →L[ℝ] ℝ)} (hW : IsOpen W)
    (hsub : clarkeJacobian (scaleMap 2) x₀ ⊆ W) :
    ∀ᶠ x in 𝓝 x₀, clarkeJacobian (scaleMap 2) x ⊆ W :=
  upperHemicontinuousAt_clarkeJacobian (scaleMap_isLocallyLipschitz 2 x₀) hW hsub

/-- Nonsmooth vector-inner chain rule `clarkeSubdiff_comp_clarkeJacobian`. -/
example {f : ℝ → ℝ} {K_f : ℝ} (x₀ : ℝ) (hf : IsLocallyLipschitzWithAt K_f f (scaleMap 2 x₀)) :
    clarkeSubdiff (f ∘ scaleMap 2) x₀ ⊆
      convexHull ℝ {ξ : ℝ →L[ℝ] ℝ |
        ∃ ζ ∈ clarkeSubdiff f (scaleMap 2 x₀),
          ∃ A ∈ clarkeJacobian (scaleMap 2) x₀, ξ = ζ.comp A} :=
  clarkeSubdiff_comp_clarkeJacobian (scaleMap_isLocallyLipschitz 2 x₀) hf

/-- Clarke inverse function theorem produces a local Lipschitz inverse around `x₀ = 0`. -/
example (x₀ : ℝ) :
    ∃ δ > 0, ∃ r > 0, ∃ L : NNReal, ∃ H : ℝ → ℝ,
      (∀ x ∈ Metric.ball x₀ δ,
        scaleMap 2 x ∈ Metric.ball (scaleMap 2 x₀) r → H (scaleMap 2 x) = x) ∧
      (∀ y ∈ Metric.ball (scaleMap 2 x₀) r,
        H y ∈ Metric.ball x₀ δ ∧ scaleMap 2 (H y) = y) ∧
      LipschitzOnWith L H (Metric.ball (scaleMap 2 x₀) r) := by
  refine clarke_inverse_function (scaleMap_isLocallyLipschitz 2 x₀) ?_
  intro A hA
  rw [clarkeJacobian_eq_singleton_of_hasStrictFDerivAt (scaleMap_hasStrictFDerivAt 2 x₀),
    mem_singleton_iff] at hA
  subst hA
  constructor
  · intro x y hxy
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hxy
    linarith
  · intro y
    refine ⟨y / 2, ?_⟩
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

end ClarkeJacobianAndInverseTests
