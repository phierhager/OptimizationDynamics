/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.Gradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Rates for retraction gradient descent

A quadratic upper model of the retraction pullbacks gives sufficient decrease
in the squared norm defined by the actual tangent-space metric. This yields
a best-iterate stationarity bound on any manifold equipped with the given
gradient section and retraction.
-/

public section

open Bundle Manifold Filter Topology
open scoped Manifold

namespace OptimizationDynamics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)} {R : FirstOrderRetraction I M}
  {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {L η fmin : ℝ}

/-- The global quadratic upper model for the retraction pullbacks. The
quadratic term uses the metric in the tangent fiber at the base point. -/
@[expose] def HasQuadraticRetractionUpperBound
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p)) (R : FirstOrderRetraction I M)
    (f : M → ℝ) (grad : ∀ x : M, TangentSpace I x) (L : ℝ) : Prop :=
  ∀ x : M, HasRiemannianGradientAt g f x (grad x) ∧ ∀ ξ : TangentSpace I x,
    f (R.apply x ξ) ≤ f x + g.inner x (grad x) ξ + L / 2 * g.inner x ξ ξ

private theorem metric_inner_self_nonneg (x : M) (ξ : TangentSpace I x) : 0 ≤ g.inner x ξ ξ := by
  by_cases h : ξ = 0
  · simp [h]
  · exact (g.pos x ξ h).le

/-- Sufficient decrease for the Riemannian retraction gradient step under the
pullback model in [boumal2019], Assumption A3. -/
@[main_result, cite boumal2019 "Assumption A3, sufficient decrease for retraction gradient descent"
    (relation := specializes),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Riemannian sufficient decrease")]
theorem riemannianGradientStep_sufficient_decrease
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L) (x : M) :
    f (riemannianGradientStep R η grad x) ≤
      f x - (η - L * η ^ 2 / 2) * g.inner x (grad x) (grad x) := by
  have hh := (hmodel x).2 (-η • grad x)
  simp only [map_smul, smul_apply, smul_eq_mul] at hh
  exact hh.trans_eq (by ring)

private theorem riemannianGradientDescent_descent
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L)
    (hη : 0 < η) (hstep : η * L ≤ 1) (x₀ : M) (n : ℕ) :
    let x := fun k ↦ (riemannianGradientStep R η grad)^[k] x₀
    f (x (n + 1)) - fmin ≤ f (x n) - fmin - η / 2 * g.inner (x n) (grad (x n)) (grad (x n)) := by
  let x := (riemannianGradientStep R η grad)^[n] x₀
  change f ((riemannianGradientStep R η grad)^[n + 1] x₀) - fmin ≤
    f x - fmin - η / 2 * g.inner x (grad x) (grad x)
  rw [Function.iterate_succ_apply']
  have h := riemannianGradientStep_sufficient_decrease (η := η) hmodel x
  have hc : η / 2 ≤ η - L * η ^ 2 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hstep hη.le]
  linarith only [h, mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg (g := g) x (grad x))]

/-- The best iterate among the first `T` Riemannian gradient iterates has
squared gradient norm at most `2(f(x₀)-fmin)/(η T)`. This specializes the
complexity bound of [boumal2019] to a constant admissible stepsize. -/
@[main_result, cite boumal2019 "Gradient-descent complexity for first-order stationarity"
    (relation := specializes),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := bestIterate)
    (rate := "O(1/T) squared Riemannian gradient norm")]
theorem riemannianGradientDescent_best_gradient_norm_sq_le
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L)
    (hη : 0 < η) (hstep : η * L ≤ 1) (hlower : ∀ x, fmin ≤ f x) (x₀ : M) {T : ℕ} (hT : 0 < T) :
    let x := fun n ↦ (riemannianGradientStep R η grad)^[n] x₀
    ∃ n < T, g.inner (x n) (grad (x n)) (grad (x n)) ≤ 2 * (f x₀ - fmin) / (η * T) := by
  obtain ⟨n, hn, h⟩ := exists_lt_le_div_of_le_sub_mul (half_pos hη)
    (fun n ↦ sub_nonneg.mpr (hlower ((riemannianGradientStep R η grad)^[n] x₀)))
    (riemannianGradientDescent_descent hmodel hη hstep x₀) hT
  refine ⟨n, hn, h.trans_eq ?_⟩
  simp only [Function.iterate_zero_apply]
  ring

@[deprecated (since := "2026-12-13")]
alias exists_lt_riemannianGradientDescent_sq_le :=
  riemannianGradientDescent_best_gradient_norm_sq_le

@[deprecated (since := "2026-12-13")]
alias riemannianGradientStep_objective_le :=
  OptimizationDynamics.riemannianGradientStep_sufficient_decrease

@[deprecated (since := "2026-12-13")]
alias riemannianGradientDescent_bestGradientNormSq_le :=
  OptimizationDynamics.riemannianGradientDescent_best_gradient_norm_sq_le

@[deprecated (since := "2026-12-13")]
alias riemannianGradientStep_sufficientDecrease :=
  OptimizationDynamics.riemannianGradientStep_sufficient_decrease

end OptimizationDynamics
