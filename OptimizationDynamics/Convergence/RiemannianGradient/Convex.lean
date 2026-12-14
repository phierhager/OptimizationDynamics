/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RiemannianGradient.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Convex comparison along Riemannian retraction segments

The tangent derivative at the start of a convex comparison segment bounds
the objective gap by the gradient pairing. Combined with a pullback descent
model, bounded comparison lengths give an inverse-horizon objective bound.
For the exponential retraction, these comparison segments are geodesics.
-/

public section

open Bundle Manifold Set
open scoped Manifold

namespace OptimizationDynamics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)} {R : FirstOrderRetraction I M}
  {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {L η D : ℝ}

private theorem riemannian_inner_sq_le {x : M} (u w : TangentSpace I x) :
    (g.inner x u w) ^ 2 ≤ g.inner x u u * g.inner x w w := by
  let B := g.toCore x
  let _ : NormedAddCommGroup (TangentSpace I x) := B.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (TangentSpace I x) := InnerProductSpace.ofCore B.toCore
  have h := abs_real_inner_le_norm u w
  change |g.inner x u w| ≤ Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x w w) at h
  have he (d : TangentSpace I x) : 0 ≤ g.inner x d d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · exact (g.pos x d hd).le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (he u), Real.sq_sqrt (he w)] at hsq

/-- A bounded geodesically convex comparison yields an inverse-horizon
objective rate. This differs from [zhang2016] by using convexity along
comparison segments of a supplied retraction and a quadratic pullback
upper model. With the exponential map, the comparison directions are
logarithms of the comparator and the bound is in the Riemannian metric. -/
@[main_result, cite zhang2016 "Gradient descent for smooth geodesically convex minimization"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Riemannian objective gap ≤ 2 D²/(η n)")]
theorem riemannianGradientDescent_objective_gap_le_of_geodesic_convexity
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L)
    (hη : 0 < η) (hstep : η * L ≤ 1) (hD : 0 < D) (x₀ : M) {p : M}
    (hp : IsMinOn f univ p)
    (hcomp : ∀ n : ℕ,
      let x := (riemannianGradientStep R η grad)^[n] x₀
      ∃ w : TangentSpace I x, R.apply x w = p ∧ g.inner x w w ≤ D ^ 2 ∧
        ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ f (R.apply x (t • w))))
    {n : ℕ} (hn : 0 < n) :
    f ((riemannianGradientStep R η grad)^[n] x₀) - f p ≤ 2 * D ^ 2 / (η * n) := by
  let x (k : ℕ) := (riemannianGradientStep R η grad)^[k] x₀
  let V (k : ℕ) := f (x k) - f p
  let c := η / (2 * D ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hV (k : ℕ) : 0 ≤ V k := sub_nonneg.mpr (hp (mem_univ _))
  have hdec (k : ℕ) : V (k + 1) ≤ V k - c * (V k) ^ 2 := by
    obtain ⟨w, hw, hwD, hwc⟩ := hcomp k
    have hlin := FirstOrderRetraction.inner_le_sub_of_convex_segment (hmodel (x k)).1 hwc
    rw [hw] at hlin
    have hs : V k ≤ -(g.inner (x k) (grad (x k)) w) := by dsimp only [V]; linarith only [hlin]
    have hgrad : 0 ≤ g.inner (x k) (grad (x k)) (grad (x k)) := by
      rcases eq_or_ne (grad (x k)) 0 with h | h
      · simp [h]
      · exact (g.pos _ _ h).le
    have hgap : V k ^ 2 ≤ g.inner (x k) (grad (x k)) (grad (x k)) * D ^ 2 :=
      (pow_le_pow_left₀ (hV k) hs 2).trans (by
      rw [neg_sq]
      exact (riemannian_inner_sq_le (grad (x k)) w).trans (mul_le_mul_of_nonneg_left hwD hgrad))
    have hscale : c * V k ^ 2 ≤ η / 2 * g.inner (x k) (grad (x k)) (grad (x k)) := by
      dsimp only [c]
      apply (le_of_mul_le_mul_right _ (show 0 < 2 * D ^ 2 by positivity))
      field_simp [hD.ne']
      simpa only [mul_comm (g.inner (x k) (grad (x k)) (grad (x k))) (D ^ 2)] using hgap
    have hd := riemannianGradientStep_sufficient_decrease (η := η) hmodel (x k)
    have he : η / 2 ≤ η - L * η ^ 2 / 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hstep hη.le]
    have hsucc : x (k + 1) = riemannianGradientStep R η grad (x k) :=
      Function.iterate_succ_apply' ..
    dsimp only [V]
    rw [hsucc]
    linarith only [hd, hscale, mul_le_mul_of_nonneg_right he hgrad]
  refine (le_inv_mul_of_le_sub_sq hV hc hdec hn).trans_eq ?_
  dsimp only [c]
  field_simp [hD.ne', hη.ne', Nat.cast_ne_zero.mpr hn.ne']

@[deprecated (since := "2026-12-13")]
alias riemannianGradientDescent_objective_sub_le_of_convex_segments :=
  riemannianGradientDescent_objective_gap_le_of_geodesic_convexity

@[deprecated (since := "2026-12-13")]
alias riemannianGradientDescent_objectiveGap_le_of_geodesicConvexity :=
  OptimizationDynamics.riemannianGradientDescent_objective_gap_le_of_geodesic_convexity

end OptimizationDynamics
