/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.HamiltonJacobi.HopfLaxViscosity
import OptimizationDynamics.PDE.Viscosity.MultidimComparison

/-!
Smoke tests for the multidimensional viscosity definitions, the Hopf–Lax PDE theorem
(both viscosity and classical at points of differentiability), and linear-growth
comparison/uniqueness.
-/

open OptimizationDynamics OptimizationDynamics.PDE.Viscosity.Multidim Set Filter Topology
open scoped InnerProductSpace NNReal

section QuadraticLagrangian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma isSuperlinear_half_norm_sq : IsSuperlinear (fun v : H ↦ ‖v‖ ^ 2 / 2) := by
  intro R
  refine ⟨R ^ 2 / 2, fun v ↦ ?_⟩
  have h : 0 ≤ (‖v‖ - R) ^ 2 / 2 := by positivity
  linarith

private lemma legendreTransform_half_norm_sq (p : H) :
    legendreTransform (fun v : H ↦ ‖v‖ ^ 2 / 2) p = ‖p‖ ^ 2 / 2 := by
  have hbd := (isSuperlinear_half_norm_sq (H := H)).bddAbove_inner_sub p
  apply le_antisymm
  · refine (legendreTransform_le_iff hbd).mpr fun v ↦ ?_
    have hcs : ⟪p, v⟫_ℝ ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    have hsq : 0 ≤ (‖v‖ - ‖p‖) ^ 2 / 2 := by positivity
    linarith
  · have h := inner_sub_le_legendreTransform (L := fun v : H ↦ ‖v‖ ^ 2 / 2) hbd (v := p)
    rw [real_inner_self_eq_norm_sq] at h
    linarith

example [FiniteDimensional ℝ H] {g : H → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsLocalSolutionOn (fun (_ : H) (_ : ℝ) (p : H) ↦ ‖p‖ ^ 2 / 2) (Ioi 0 ×ˢ univ) (Ioi 0) univ
      (hopfLax (fun v : H ↦ ‖v‖ ^ 2 / 2) · g) := by
  have hconv : ConvexOn ℝ univ (fun v : H ↦ ‖v‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (a • x + b • y)]
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have : a * b * (‖x‖ - ‖y‖) ^ 2 ≥ 0 := by positivity
      nlinarith
    linarith
  have hlsc : LowerSemicontinuous (fun v : H ↦ ‖v‖ ^ 2 / 2) :=
    (continuous_norm.pow 2 |>.div_const 2).lowerSemicontinuous
  have hsol := hopfLax_isLocalSolution hconv hlsc isSuperlinear_half_norm_sq hg
  simpa only [legendreTransform_half_norm_sq] using hsol

example :
    legendreTransform (fun v : ℝ ↦ v ^ 2 / 2) 3 = (9 : ℝ) / 2 := by
  have h := legendreTransform_half_norm_sq (H := ℝ) 3
  norm_num at h ⊢
  exact h

end QuadraticLagrangian

/-- Classical-to-viscosity smoke test for the linear transport equation `u_t + u_x = 0` on
`(0, 2) × ℝ` with exact traveling wave `u(t, x) = x - t`. -/
example :
    IsLocalSolutionOn (fun _ _ (p : ℝ) ↦ p) (Ioo (0 : ℝ) 2 ×ˢ univ) (Ioo 0 2) univ
      (fun t x ↦ x - t) :=
  classical_isLocalSolutionOn
    (ut := fun _ _ ↦ -1) (ux := fun _ _ ↦ 1)
    (fun _ ht _ _ ↦ (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
    (fun s y ↦ by simpa using (hasDerivAt_id s).const_sub y)
    (fun s (y : ℝ) ↦ by
      have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const s
      refine h.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [innerSL_apply_apply])
    continuous_const continuous_const
    (fun _ _ _ _ ↦ by ring)

/-- Linear-growth uniqueness smoke test for `u_t + u_x = 0` on `[0, 1] × ℝ`. -/
example (v : ℝ → ℝ → ℝ)
    (hv : ContinuousOn (Function.uncurry v) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hvg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |v t x| ≤ 1 * (1 + ‖x‖))
    (hsub : IsLocalSubsolutionOn (fun _ _ (p : ℝ) ↦ p) (Icc 0 1 ×ˢ univ) (Ioc 0 1) univ v)
    (hsup : IsLocalSupersolutionOn (fun _ _ (p : ℝ) ↦ p) (Icc 0 1 ×ˢ univ) (Ioc 0 1) univ v)
    (hinit : ∀ x : ℝ, v 0 x = x) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, v t x = x - t := by
  have hu_sol : IsLocalSolutionOn (fun _ _ (p : ℝ) ↦ p) (Icc (0 : ℝ) 1 ×ˢ univ) (Ioc 0 1) univ
      (fun t x ↦ x - t) := by
    constructor
    · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
      have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
      have hray := hasDerivAt_backward_ray (q := (1 : ℝ)) hφ_fd
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ), φ t x - φ (t - h) (x - h • (1 : ℝ)) ≤ h * 0 := by
        have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • (1 : ℝ))) := by fun_prop
        have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • (1 : ℝ))) (𝓝[>] 0) (𝓝 (t, x)) := by
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hd ⟨_, hht⟩
        have hm := hmax ⟨⟨⟨(sub_pos.mpr hht).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change (x - h • (1 : ℝ)) - (t - h) - φ (t - h) (x - h • (1 : ℝ)) ≤ x - t - φ t x at hm
        simp only [smul_eq_mul, mul_one] at hm ⊢
        linarith
      have hle := le_of_hasDerivAt_zero_right_le hray (by simp) hbd
      simpa using hle
    · intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmin⟩
      have hφ_fd := (testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
      have hray := hasDerivAt_backward_ray (q := (1 : ℝ)) hφ_fd
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * 0 ≤ φ t x - φ (t - h) (x - h • (1 : ℝ)) := by
        have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • (1 : ℝ))) := by fun_prop
        have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • (1 : ℝ))) (𝓝[>] 0) (𝓝 (t, x)) := by
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [htend.eventually (Metric.ball_mem_nhds (t, x) hr),
          Ioo_mem_nhdsGT ht.1] with h hd ⟨_, hht⟩
        have hm := hmin ⟨⟨⟨(sub_pos.mpr hht).le, by linarith [ht.2]⟩, mem_univ _⟩, hd⟩
        change x - t - φ t x ≤ (x - h • (1 : ℝ)) - (t - h) - φ (t - h) (x - h • (1 : ℝ)) at hm
        simp only [smul_eq_mul, mul_one] at hm ⊢
        linarith
      have hge := ge_of_hasDerivAt_zero_right_ge hray (by simp) hbd
      simpa using hge
  exact uniqueness_cauchy_linear_growth id 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun p q ↦ by simp [Real.norm_eq_abs]) v (fun t x ↦ x - t) hv
    (continuous_snd.sub continuous_fst).continuousOn hvg
    (fun t ht x ↦ by
      rw [abs_le, Real.norm_eq_abs]
      exact ⟨by linarith [neg_abs_le x, ht.2], by linarith [le_abs_self x, ht.1]⟩)
    hsub hsup hu_sol.1 hu_sol.2 (fun x ↦ by simp [hinit x])
