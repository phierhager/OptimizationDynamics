/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalGradient.AdaptiveAndAccelerated

/-!
# Regression tests for adaptive proximal gradient, Chambolle–Dossal FISTA, and restarted FISTA

Exercises `gradientDescent_ergodic_gap_le_adaptive`, `fista_objective_gap_le_chambolle_dossal`, and
`restartedFista_linear_convergence_of_strong_convexity` on concrete strongly convex quadratics.
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section AdaptiveProximalTests

private noncomputable def apQuad (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

private lemma apQuad_convex : ConvexOn ℝ univ apQuad := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [apQuad, smul_eq_mul]
  have h : (a + b) * ((1 / 2 : ℝ) * (a * x ^ 2 + b * y ^ 2)) -
      (1 / 2 : ℝ) * (a * x + b * y) ^ 2 = (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h
  linarith [show 0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 by positivity]

private lemma apQuad_strongConvex : StrongConvexOn univ 1 apQuad := by
  refine strongConvexOn_iff_convex.mpr ?_
  have hzero : (fun x : ℝ ↦ apQuad x - (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    simp [apQuad, Real.norm_eq_abs, sq_abs]
  rw [hzero]
  exact convexOn_const 0 convex_univ

private lemma apQuad_fderiv (z : ℝ) : HasFDerivAt apQuad (innerSL ℝ z) z := by
  have hderiv : HasDerivAt apQuad z z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
    exact h1.congr_deriv (by ring)
  have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z = innerSL ℝ z := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    simp [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hclm]
  exact hderiv.hasFDerivAt

private lemma zero_resolvent_one :
    (subdifferentialOn (fun _ : ℝ ↦ (0 : ℝ)) univ).IsResolvent 1 (id : ℝ → ℝ) := by
  intro x
  refine ⟨0, ⟨trivial, fun y _ ↦ ?_⟩, ?_⟩
  · simp
  · simp

theorem ex_adaptiveGD_scalar :
    let lam : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let w := adaptiveGDWeight lam 4
    let W := ∑ k ∈ Finset.Icc 1 4, w k
    apQuad ((W⁻¹) • ∑ k ∈ Finset.Icc 1 4, w k • x k) - apQuad 0 ≤
      (‖x 1 - 0‖ ^ 2 + (1 / 2) * ‖x 1 - x 0‖ ^ 2 +
        2 * lam 1 * (lam 1 / lam 0) * (apQuad (x 0) - apQuad 0)) / (2 * W) := by
  have had : IsAdaptiveGDSeq id (fun k ↦ (1 / 2 : ℝ) ^ k) (fun _ ↦ (1 / 2 : ℝ)) := by
    refine ⟨fun _ ↦ by norm_num, fun k ↦ ?_, fun k _ ↦ by norm_num, fun k hk ↦ ?_⟩
    · simp only [smul_eq_mul, id_eq, pow_succ]
      ring
    · simp only [id_eq, Real.norm_eq_abs]
      linarith [abs_nonneg ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k - 1))]
  have hmin : ∀ z : ℝ, apQuad 0 ≤ apQuad z := fun z ↦ by
    simpa [apQuad] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg z)
  exact (gradientDescent_ergodic_gap_le_adaptive apQuad_convex apQuad_fderiv had hmin
    (N := 4) (by omega)).2

theorem ex_chambolleDossal_fista_scalar (n : ℕ) :
    let G := fun z : ℝ ↦ apQuad z + 0
    let x := fun k ↦ (cdFistaPair 1 3 id id 1 k).1
    G (x (n + 1)) - G 0 ≤ 3 ^ 2 / (2 * 1 * ((n : ℝ) + 3) ^ 2) * ‖(1 : ℝ) - 0‖ ^ 2 := by
  have hmin : IsMinOn (fun z : ℝ ↦ apQuad z + 0) univ 0 := by
    intro y _
    simpa [apQuad] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg y)
  have hcd := fista_objective_gap_le_chambolle_dossal apQuad_convex (convexOn_const 0 convex_univ)
    apQuad_fderiv LipschitzWith.id zero_resolvent_one zero_lt_one (by norm_num)
    (a := 3) (by norm_num) (x₀ := 1) trivial trivial hmin n
  exact hcd.2.1

theorem ex_restartedFista_scalar :
    Tendsto (fun m ↦ apQuad (restartedFISTA 1 id id 3 1 m) + 0) atTop (𝓝 (apQuad 0 + 0)) := by
  have hmin : IsMinOn (fun z : ℝ ↦ apQuad z + 0) univ 0 := by
    intro y _
    simpa [apQuad] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg y)
  have hrf := restartedFista_linear_convergence_of_strong_convexity
    apQuad_convex (convexOn_const 0 convex_univ)
    (by simpa using apQuad_strongConvex) apQuad_fderiv LipschitzWith.id zero_resolvent_one
    zero_lt_one (by norm_num) (μ := 1) zero_lt_one (x₀ := 1) trivial trivial hmin 3
  exact hrf.2 (by norm_num)

end AdaptiveProximalTests
