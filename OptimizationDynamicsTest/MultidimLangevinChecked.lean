/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.MultidimLangevinInvariance

/-! # Regressions for multidimensional nonquadratic Langevin diffusion and ULA bias

Tests exercise:
1. A genuinely **nonquadratic 2D potential** on `EuclideanSpace ℝ (Fin 2)`:
   `U(x) = ‖x‖² + (1 / 4) * (Real.sin (x 0) + Real.cos (x 1))`, which is `C¹`,
   `m = 7 / 4`-strongly convex, and `L = 9 / 4`-smooth (with non-constant Hessian!).
   We verify `multidimLangevin_sde_and_unique`, `multidimLangevin_gibbs_invariant`,
   `multidimLangevin_exists_unique_invariant_gibbs`, `multidim_ula_vs_langevin_wasserstein_two_le`,
   and `multidim_ula_gibbs_bias_tendsto_zero`.
2. An **isotropic 3D Gaussian** (`d = 3, m = 2, h = 1 / 4`) verifying the sharp `√(d m) h / 4`
   lower bound and strict Gibbs non-invariance `ulaInvariant ≠ gibbsMeasure` via
   `multidim_gaussian_ula_bias_lower_bound`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace OptimizationDynamicsTest.MultidimLangevinChecked

open OptimizationDynamics.Transport

local instance : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-- Nonquadratic 2D potential `U(x) = ‖x‖² + (1/4) (sin x₀ + cos x₁)`. -/
noncomputable def nonquadU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + (1 / 4 : ℝ) * (Real.sin (x 0) + Real.cos (x 1))

/-- Exact gradient `∇U(x) = 2 x + (1/4) (cos x₀, -sin x₁)`. -/
noncomputable def nonquadGradU (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x + WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (1 / 4 : ℝ) * Real.cos (x 0) else -(1 / 4 : ℝ) * Real.sin (x 1))

/-- `nonquadU` is `(7/4)`-strongly convex and `(9/4)`-smooth on `ℝ²`
(and genuinely nonquadratic). -/
lemma nonquadU_stronglyConvexSmooth :
    IsStronglyConvexSmooth nonquadU nonquadGradU (7 / 4) (9 / 4) where
  hm_pos := by norm_num
  hm_le_L := by norm_num
  hasFDeriv x := by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      convert this using 1
      · funext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext v; simp [real_inner_comm x v]; ring
    have hev0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have hev1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
        (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      have h := (Real.hasDerivAt_sin (x 0)).hasFDerivAt.comp x hev0
      exact h.congr_fderiv (by ext v; simp [mul_comm])
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 1))
        (-Real.sin (x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      have h := (Real.hasDerivAt_cos (x 1)).hasFDerivAt.comp x hev1
      exact h.congr_fderiv (by ext v; simp [mul_comm])
    have htot := hsq.add ((hsin.add hcos).const_mul (1 / 4 : ℝ))
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · dsimp [nonquadU]
    · ext v
      simp [nonquadGradU, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
  strong_mono x y := by
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      have h := Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      simpa [Real.dist_eq] using h
    have hsin : |Real.sin (x 1) - Real.sin (y 1)| ≤ |x 1 - y 1| := by
      have h := Real.lipschitzWith_sin.dist_le_mul (x 1) (y 1)
      simpa [Real.dist_eq] using h
    have hnorm_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hinner : ⟪nonquadGradU x - nonquadGradU y, x - y⟫ =
        2 * ‖x - y‖ ^ 2 + (1 / 4 : ℝ) * (Real.cos (x 0) - Real.cos (y 0)) * (x 0 - y 0) -
          (1 / 4 : ℝ) * (Real.sin (x 1) - Real.sin (y 1)) * (x 1 - y 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hnorm_sq]
      simp [nonquadGradU]
      ring
    rw [hinner, hnorm_sq]
    have h0 : -(x 0 - y 0) ^ 2 ≤ (Real.cos (x 0) - Real.cos (y 0)) * (x 0 - y 0) := by
      have := (mul_le_mul_of_nonneg_right hcos (abs_nonneg (x 0 - y 0)))
      rw [← abs_mul, ← sq, sq_abs] at this
      linarith [neg_abs_le ((Real.cos (x 0) - Real.cos (y 0)) * (x 0 - y 0))]
    have h1 : (Real.sin (x 1) - Real.sin (y 1)) * (x 1 - y 1) ≤ (x 1 - y 1) ^ 2 := by
      have := (mul_le_mul_of_nonneg_right hsin (abs_nonneg (x 1 - y 1)))
      rw [← abs_mul, ← sq, sq_abs] at this
      linarith [le_abs_self ((Real.sin (x 1) - Real.sin (y 1)) * (x 1 - y 1))]
    nlinarith
  lip x y := by
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      have h := Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      simpa [Real.dist_eq] using h
    have hsin : |Real.sin (x 1) - Real.sin (y 1)| ≤ |x 1 - y 1| := by
      have h := Real.lipschitzWith_sin.dist_le_mul (x 1) (y 1)
      simpa [Real.dist_eq] using h
    let g₁ (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • z
    let g₂ (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then (1 / 4 : ℝ) * Real.cos (z 0) else -(1 / 4 : ℝ) * Real.sin (z 1))
    have hg1 : ‖g₁ x - g₁ y‖ = 2 * ‖x - y‖ := by
      rw [show g₁ x - g₁ y = (2 : ℝ) • (x - y) by dsimp [g₁]; rw [smul_sub],
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hg2 : ‖g₂ x - g₂ y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [g₂, Real.norm_eq_abs]
      have h0sq : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        nlinarith [sq_abs (Real.cos (x 0) - Real.cos (y 0)), sq_abs (x 0 - y 0),
          abs_nonneg (Real.cos (x 0) - Real.cos (y 0)), abs_nonneg (x 0 - y 0)]
      have h1sq : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
        nlinarith [sq_abs (Real.sin (x 1) - Real.sin (y 1)), sq_abs (x 1 - y 1),
          abs_nonneg (Real.sin (x 1) - Real.sin (y 1)), abs_nonneg (x 1 - y 1)]
      nlinarith
    have hsplit : nonquadGradU x - nonquadGradU y = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by
      dsimp [nonquadGradU, g₁, g₂]; abel
    rw [hsplit]
    linarith [norm_add_le (g₁ x - g₁ y) (g₂ x - g₂ y), hg1, hg2]

/-- End-to-end verification of `23.18` and `23.19` on the nonquadratic 2D potential `nonquadU`. -/
theorem nonquad2D_langevin_and_bias_verified :
    (∀ t : ℝ≥0,
      multidimLangevinPush nonquadU_stronglyConvexSmooth t
        (gibbsMeasure nonquadU nonquadU_stronglyConvexSmooth) =
      gibbsMeasure nonquadU nonquadU_stronglyConvexSmooth) ∧
    (∀ t : ℝ≥0, ∀ μ₀ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin 2)),
      dist (multidimLangevinPush nonquadU_stronglyConvexSmooth t μ₀)
        (gibbsMeasure nonquadU nonquadU_stronglyConvexSmooth) ≤
        Real.exp (-(7 / 4 : ℝ) * (t : ℝ)) *
          dist μ₀ (gibbsMeasure nonquadU nonquadU_stronglyConvexSmooth)) ∧
    Tendsto (fun h : ℝ ↦
      if hh : 0 < h ∧ h ≤ 1 / (9 / 4 : ℝ) then
        dist (ulaInvariant nonquadU_stronglyConvexSmooth hh.1 hh.2)
          (gibbsMeasure nonquadU nonquadU_stronglyConvexSmooth)
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := multidimLangevin_exists_unique_invariant_gibbs nonquadU_stronglyConvexSmooth
  exact ⟨h.1, h.2.2, multidim_ula_gibbs_bias_tendsto_zero nonquadU_stronglyConvexSmooth⟩

/-- Isotropic 3D Gaussian strict non-invariance and `√(d m) h / 4` lower bound. -/
theorem isotropic3D_gaussian_ula_bias_strictly_pos :
    let U : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ((2 : ℝ) / 2) * ‖x‖ ^ 2
    let gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ (2 : ℝ) • x
    let hU : IsStronglyConvexSmooth U gradU 2 2 :=
      ⟨by norm_num, le_rfl,
        fun x ↦ by
          have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
              ((2 : ℝ) • innerSL ℝ x) x := by
            have := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            convert this using 1
            · funext y; exact (real_inner_self_eq_norm_sq y).symm
            · ext v; simp [real_inner_comm x v]; ring
          convert hsq.const_mul ((2 : ℝ) / 2) using 1
          ext v; simp [gradU],
        fun x y ↦ by rw [← smul_sub, inner_smul_left, real_inner_self_eq_norm_sq]; simp,
        fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]⟩
    Real.sqrt ((3 : ℝ) * 2) * (1 / 4 : ℝ) / 4 ≤
        dist (ulaInvariant hU (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
          (gibbsMeasure U hU) ∧
      ulaInvariant hU (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) ≠ gibbsMeasure U hU :=
  multidim_gaussian_ula_bias_lower_bound (d := 3) (m := 2) (by norm_num) (by omega)
    (h := 1 / 4) (by norm_num) (by norm_num)

end OptimizationDynamicsTest.MultidimLangevinChecked
