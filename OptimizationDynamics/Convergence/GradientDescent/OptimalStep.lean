/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Complexity.Interpolation.StronglyConvex
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Sharp distance estimate for smooth strongly convex gradient descent

Two interpolation inequalities give a quadratic certificate for the
distance contraction at step `2 / (L + μ)`. The quadratic of curvature `L`
attains the bound at every horizon.
-/

public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {F : H → H} {μ L : NNReal}

private theorem strongSmooth_sector_bound (hμL : μ < L)
    (hf : StrongConvexOn univ (μ : ℝ) f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (x y : H) :
    (μ : ℝ) * (L : ℝ) * ‖x - y‖ ^ 2 + ‖F x - F y‖ ^ 2 ≤
      ((L : ℝ) + μ) * ⟪F x - F y, x - y⟫_ℝ := by
  let pts (b : Bool) := if b then x else y
  have hi := (smoothStronglyConvex_interpolation_iff hμL
    pts (F ∘ pts) (f ∘ pts)).mp ⟨f, F, hf, hF, hL, fun _ ↦ ⟨rfl, rfl⟩⟩
  have hxy := hi false true
  have hyx := hi true false
  simp only [pts, Bool.false_eq_true, ite_false, ite_true, Function.comp_apply] at hxy hyx
  let u := x - y
  let v := F x - F y
  let K := (L : ℝ) - μ
  have hK : 0 < K := sub_pos.mpr hμL
  have hu : y - x = -u := by dsimp only [u]; abel
  have hv : F y - F x - (μ : ℝ) • (y - x) = -(v - (μ : ℝ) • u) := by
    rw [hu, smul_neg]
    dsimp only [v]
    abel
  rw [hv, hu, norm_neg, norm_neg, inner_neg_right] at hyx
  have hpair : (μ : ℝ) * ‖u‖ ^ 2 + K⁻¹ * ‖v - (μ : ℝ) • u‖ ^ 2 ≤ ⟪v, u⟫_ℝ := by
    dsimp only [v, u, K]
    rw [inner_sub_left]
    linarith only [hxy, hyx]
  have hs := mul_le_mul_of_nonneg_left hpair hK.le
  rw [mul_add, ← mul_assoc K K⁻¹, mul_inv_cancel₀ hK.ne', one_mul,
    norm_sub_sq_real v ((μ : ℝ) • u), real_inner_smul_right, real_inner_comm u v,
    norm_smul, Real.norm_of_nonneg μ.coe_nonneg, mul_pow] at hs
  change (μ : ℝ) * (L : ℝ) * ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ((L : ℝ) + μ) * ⟪v, u⟫_ℝ
  rw [real_inner_comm u v]
  dsimp only [K] at hs
  linarith only [hs]

private theorem norm_sub_gradientStep_le (hμL : μ < L)
    (hf : StrongConvexOn univ (μ : ℝ) f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (x y : H) :
    let η := 2 / ((L : ℝ) + μ)
    ‖gradientStep η F x - gradientStep η F y‖ ≤ ((L : ℝ) - μ) / ((L : ℝ) + μ) * ‖x - y‖ := by
  let P := (L : ℝ) + μ
  let η := 2 / P
  have hdiff : 0 < (L : ℝ) - μ := sub_pos.mpr hμL
  have hP : 0 < P := by dsimp only [P]; linarith only [hdiff, μ.coe_nonneg]
  have hη : 0 ≤ η := div_nonneg zero_le_two hP.le
  have hbound := strongSmooth_sector_bound hμL hf hF hL x y
  change ‖gradientStep η F x - gradientStep η F y‖ ≤ ((L : ℝ) - μ) / P * ‖x - y‖
  have hv : gradientStep η F x - gradientStep η F y = (x - y) - η • (F x - F y) := by
    simp only [gradientStep, smul_sub]
    abel
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hdiff.le hP.le) (norm_nonneg _)), hv,
    norm_sub_sq_real (x - y) (η • (F x - F y)), real_inner_smul_right,
    real_inner_comm (F x - F y) (x - y), norm_smul η (F x - F y), Real.norm_of_nonneg hη]
  dsimp only [η]
  field_simp [hP.ne']
  dsimp only [P]
  linarith only [show _ ≤ _ from mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 4)]

/-- The sharp distance bound at the optimal fixed step for smooth strongly
convex gradient descent, as in [lessard2016]. The factor at each iteration
is `(L - μ)/(L + μ)`. -/
@[main_result, cite lessard2016 "Gradient descent, optimal fixed-step rate"
  (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Sharp distance factor ((L − μ)/(L + μ))ⁿ")]
theorem gradientDescent_optimal_step_distance_contraction (hμL : μ < L)
    (hf : StrongConvexOn univ (μ : ℝ) f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {p : H} (hp : F p = 0) (x₀ : H) (n : ℕ) :
    let η := 2 / ((L : ℝ) + μ)
    ‖(gradientStep η F)^[n] x₀ - p‖ ≤ (((L : ℝ) - μ) / ((L : ℝ) + μ)) ^ n * ‖x₀ - p‖ := by
  let T := gradientStep (2 / ((L : ℝ) + μ)) F
  let q := ((L : ℝ) - μ) / ((L : ℝ) + μ)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hμL.le) (by positivity)
  have hfix : T p = p := by simp [T, gradientStep, hp]
  have h := le_pow_mul_of_le_mul (u := fun k ↦ ‖T^[k] x₀ - p‖) hq (fun k ↦ by
    rw [iterate_succ_apply']
    have hstep : ‖T (T^[k] x₀) - T p‖ ≤ q * ‖T^[k] x₀ - p‖ :=
      norm_sub_gradientStep_le hμL hf hF hL (T^[k] x₀) p
    simpa only [hfix] using hstep) n
  simpa only [iterate_zero_apply] using h

/-- The one-dimensional quadratic with curvature `L` attains the distance
bound of [lessard2016] at every horizon. -/
@[main_result, cite lessard2016 "Gradient descent, sharp fixed-step rate"
  (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Attains distance factor ((L − μ)/(L + μ))ⁿ")]
theorem gradientDescent_optimal_step_exact_worst_case_distance (hμL : μ < L) (R : ℝ) (n : ℕ) :
    ∃ (f F : ℝ → ℝ), StrongConvexOn univ (μ : ℝ) f ∧
      (∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) ∧ LipschitzWith L F ∧ F 0 = 0 ∧
      ‖(gradientStep (2 / ((L : ℝ) + μ)) F)^[n] R‖ =
        (((L : ℝ) - μ) / ((L : ℝ) + μ)) ^ n * ‖R‖ := by
  let q := ((L : ℝ) - μ) / ((L : ℝ) + μ)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hμL.le) (by positivity)
  have hP : 0 < (L : ℝ) + μ := by
    have : 0 < (L : ℝ) := μ.coe_nonneg.trans_lt hμL
    positivity
  let f (z : ℝ) := (L : ℝ) / 2 * z ^ 2
  let F (z : ℝ) := (L : ℝ) * z
  refine ⟨f, F, ⟨convex_univ, ?_⟩, ?_, ?_, by simp [F], ?_⟩
  · intro x _ y _ a b ha hb hab
    have h : b = 1 - a := by linarith only [hab]
    subst b
    simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith only [mul_nonneg (mul_nonneg ha hb)
      (mul_nonneg (sub_nonneg.mpr (show (μ : ℝ) ≤ L from hμL.le)) (sq_nonneg (x - y)))]
  · intro x
    have hd := ((hasDerivAt_id' x).pow 2).const_mul ((L : ℝ) / 2)
    have h : HasDerivAt f (F x) x := hd.congr_deriv (by dsimp only [F]; norm_num; ring)
    exact h.hasFDerivAt
  · intro x y
    simp only [F, edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg,
      ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, le_refl]
  · let T := gradientStep (2 / ((L : ℝ) + μ)) F
    have hT (z : ℝ) : T z = -q * z := by
      dsimp only [T, gradientStep, F, q, smul_eq_mul]
      field_simp [hP.ne']
      ring
    have h (k : ℕ) : ‖T^[k] R‖ = q ^ k * ‖R‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', hT, norm_mul, norm_neg, Real.norm_of_nonneg hq, ih, pow_succ']
        ring
    exact h n

@[deprecated (since := "2026-12-13")]
alias gradientDescent_dist_le_optimal_step :=
  OptimizationDynamics.gradientDescent_optimal_step_distance_contraction

@[deprecated (since := "2026-12-13")]
alias exists_gradientDescent_dist_eq_optimal_step :=
  OptimizationDynamics.gradientDescent_optimal_step_exact_worst_case_distance

@[deprecated (since := "2026-12-13")]
alias gradientDescent_optimalStep_distanceContraction :=
  OptimizationDynamics.gradientDescent_optimal_step_distance_contraction

@[deprecated (since := "2026-12-13")]
alias gradientDescent_optimalStep_exactWorstCaseDistance :=
  OptimizationDynamics.gradientDescent_optimal_step_exact_worst_case_distance

end OptimizationDynamics
