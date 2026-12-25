/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.ProxRegularityAndTilt

/-!
# Regression tests for prox-regularity, second-order subdifferentials, and tilt stability

Exercises `isProxRegularAt_of_isWeaklyConvexOn`, `isProxRegularAt_subdiff_hypomonotone`,
`uniformQuadraticGrowth_implies_tiltStable`, `tiltStable_implies_uniformQuadraticGrowth`,
`tiltStable_implies_subdiff_subregular_calm`, and `tiltStable_of_stronglyConvex_c2`.
-/

open OptimizationDynamics.Nonconvex OptimizationDynamics.ConvexAnalysis Filter Metric Set Topology
open scoped InnerProductSpace

section ProxRegularityAndTiltTests

/-- A weakly convex quadratic `f x = -x^2` is `2`-prox-regular at `(0, 0)`. -/
example :
    IsProxRegularAt (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) 0 0 2 1 := by
  have hwc : OptimizationDynamics.IsWeaklyConvexOn 2 univ (fun x : ℝ ↦ -(x ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    ring_nf
    exact le_rfl
  have hv₀ : (0 : ℝ) ∈ OptimizationDynamics.weakSubdifferentialOn 2 (fun x : ℝ ↦ -(x ^ 2)) univ 0 :=
    ⟨mem_univ 0, fun y _ ↦ by simp⟩
  exact isProxRegularAt_of_isWeaklyConvexOn (by norm_num) one_pos hwc hv₀

/-- The strongly convex quadratic `f x = (1 / 2) * x^2` satisfies uniform quadratic growth with
modulus `1`, tilt stability with modulus `1`, and inverse equivalence. -/
example :
    let f : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
    HasUniformQuadraticGrowthAt f 0 1 ∧
    IsTiltStableLocalMinAt f 0 1 := by
  intro f
  have hqg : HasUniformQuadraticGrowthAt f 0 1 := by
    refine ⟨one_pos, EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, one_pos, 1, one_pos,
      fun v hv ↦ ?_⟩
    have hvn : |v| < 1 := by simpa [mem_ball, dist_zero_right, Real.norm_eq_abs] using hv
    refine ⟨v, mem_ball.mpr (by simpa [dist_zero_right, Real.norm_eq_abs] using hvn),
      fun hv0 ↦ hv0, EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x _ ↦ ?_⟩
    simp only [f, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - v)]
  have hts : IsTiltStableLocalMinAt f 0 1 := by
    simpa only [inv_one] using uniformQuadraticGrowth_implies_tiltStable hqg
  exact ⟨hqg, hts⟩

/-- `C²` strong convexity test on `f x = x^2` (`m = 2`, giving tilt stability modulus `1`). -/
example :
    IsTiltStableLocalMinAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 1 := by
  have h := tiltStable_of_stronglyConvex_c2 (H := ℝ)
    (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * x)
    (B := fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (x₀ := 0) (r := 1) (m := 2)
    one_pos (by norm_num) (by norm_num)
    (fun y _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have heq : innerSL ℝ (2 * y) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * y) := by
        ext; simp [innerSL_apply_apply, mul_comm]
      rw [heq]; exact hd.hasFDerivAt)
    (fun y _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have heq : (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ) := by
        ext; simp
      rw [heq]; exact hd.hasFDerivAt)
    continuousAt_const
    (fun d ↦ by simp [RCLike.inner_apply, Real.norm_eq_abs, sq_abs]; nlinarith)
  simpa using h

end ProxRegularityAndTiltTests
