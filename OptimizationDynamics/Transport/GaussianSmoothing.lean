/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.EuclideanGibbs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gaussian Smoothing of Strongly Convex Smooth Euclidean Potentials

This module establishes the Gaussian smoothing regularization `smoothU U ε` (`ε > 0`) on
`EuclideanSpace ℝ (Fin d)` for any `C¹` `m`-strongly convex, `L`-smooth potential `U`:

1. **`IsHessianLipschitz`**: `C^{2,1}` regularity predicate stating that `gradU` has Fréchet
   derivative `hessU` which is globally `M_H`-Lipschitz in operator norm.
2. **Preservation of strong convexity and smoothness** (`smoothU_stronglyConvexSmooth`):
   `smoothU U ε` inherits `IsStronglyConvexSmooth` with identical `(m, L)` parameters and
   smoothed gradient `smoothGradU gradU ε`.
3. **Global Hessian Lipschitz regularity** (`smoothGradU_hasFDerivAt`, `smoothU_hessianLipschitz`):
   changing variables to Lebesgue measure and differentiating under the integral sign yields
   `smoothHessU gradU ε`, which is globally Lipschitz with constant `L * √d / √ε`.
4. **Uniform value and gradient approximation** (`smoothU_sub_le`, `smoothGradU_sub_le`):
   `|smoothU U ε x - U x| ≤ (L / 2) * ε * d` and `‖smoothGradU gradU ε x - gradU x‖ ≤ L * √(ε * d)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

section HessianLipschitz

/-- Global Lipschitz Hessian regularity (`C^{2,1}`) of a differentiable vector field `gradU`
on `EuclideanSpace ℝ (Fin d)`. -/
structure IsHessianLipschitz {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (M_H : ℝ) : Prop where
  /-- Hessian Lipschitz constant is nonnegative. -/
  hM_nonneg : 0 ≤ M_H
  /-- `hessU x` is the Fréchet derivative of `gradU` at `x`. -/
  hasFDeriv : ∀ x, HasFDerivAt gradU (hessU x) x
  /-- `hessU` is `M_H`-Lipschitz in operator norm. -/
  lipschitz : ∀ x y, ‖hessU x - hessU y‖ ≤ M_H * ‖x - y‖

lemma IsHessianLipschitz.continuous_hessU {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M_H : ℝ} (hH : IsHessianLipschitz gradU hessU M_H) :
    Continuous hessU := by
  have hM0 := hH.hM_nonneg
  refine Metric.continuous_iff.mpr fun x δ hδ ↦ ?_
  refine ⟨δ / (M_H + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖hessU y - hessU x‖
      ≤ M_H * ‖y - x‖ := hH.lipschitz y x
    _ ≤ (M_H + 1) * ‖y - x‖ := by
        nlinarith [norm_nonneg (y - x), hM0]
    _ < (M_H + 1) * (δ / (M_H + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

end HessianLipschitz

section GaussianSmoothing

variable {d : ℕ}

/-- Gaussian-smoothed potential `U_ε(x) := E_{Z ~ N(0, I_d)}[U(x + √ε Z)]`. -/
def smoothU (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), U (x + Real.sqrt ε • z) ∂(stdNormalVec d : Measure _)

/-- Gaussian-smoothed gradient `∇U_ε(x) := E_{Z ~ N(0, I_d)}[∇U(x + √ε Z)]`. -/
def smoothGradU (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z : EuclideanSpace ℝ (Fin d), gradU (x + Real.sqrt ε • z) ∂(stdNormalVec d : Measure _)

/-- Explicit Gaussian-smoothed Hessian representation:
`H_ε(x) v = (√ε)⁻¹ E_Z[⟨Z, v⟩ ∇U(x + √ε Z)]`. -/
def smoothHessU (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ z : EuclideanSpace ℝ (Fin d),
    (Real.sqrt ε)⁻¹ • (innerSL ℝ z).smulRight (gradU (x + Real.sqrt ε • z))
    ∂(stdNormalVec d : Measure _)

private lemma IsStronglyConvexSmooth.continuous_grad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) : Continuous gradU := by
  have hL0 := hU.hL_pos
  refine Metric.continuous_iff.mpr fun x δ hδ ↦ ?_
  refine ⟨δ / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradU y - gradU x‖
      ≤ L * ‖y - x‖ := hU.lip y x
    _ ≤ (L + 1) * ‖y - x‖ := by
        nlinarith [norm_nonneg (y - x), hL0]
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

private lemma norm_pow_add_smul_integrable (d k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x + r • z‖ ^ k)
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hpoly : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) ^ k * (‖x‖ ^ k + |r| ^ k * ‖z‖ ^ k))
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k)
        (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) :=
      integrable_const (‖x‖ ^ k)
    have h2 := (stdNormalVec_norm_pow_integrable d k).const_mul (|r| ^ k)
    exact (h1.add h2).const_mul ((2 : ℝ) ^ k)
  refine hpoly.mono (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : ‖x + r • z‖ ≤ ‖x‖ + |r| * ‖z‖ :=
    (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
  have h2 : ‖x‖ + |r| * ‖z‖ ≤ 2 * max ‖x‖ (|r| * ‖z‖) := by
    linarith [le_max_left ‖x‖ (|r| * ‖z‖), le_max_right ‖x‖ (|r| * ‖z‖)]
  calc ‖x + r • z‖ ^ k
      ≤ (2 * max ‖x‖ (|r| * ‖z‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) k
    _ = (2 : ℝ) ^ k * (max ‖x‖ (|r| * ‖z‖)) ^ k := by ring
    _ ≤ (2 : ℝ) ^ k * (‖x‖ ^ k + |r| ^ k * ‖z‖ ^ k) := by
        gcongr
        rcases max_choice ‖x‖ (|r| * ‖z‖) with hm | hm <;> rw [hm]
        · linarith [show 0 ≤ |r| ^ k * ‖z‖ ^ k by positivity]
        · rw [mul_pow]; linarith [show 0 ≤ ‖x‖ ^ k by positivity]

private lemma gradU_norm_linear_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (y : H) :
    ‖gradU y‖ ≤ ‖gradU 0‖ + L * ‖y‖ := by
  have h1 : ‖gradU y - gradU 0‖ ≤ L * ‖y‖ := by
    simpa [sub_zero] using hU.lip y 0
  linarith [norm_sub_norm_le (gradU y) (gradU 0)]

private lemma abs_U_quadratic_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (y : H) :
    |U y| ≤ |U 0| + ‖gradU 0‖ * ‖y‖ + (L / 2) * ‖y‖ ^ 2 := by
  have hlo := hU.quad_lower 0 y
  have hhi := hU.quad_upper 0 y
  have hcs : |inner ℝ (gradU 0) y| ≤ ‖gradU 0‖ * ‖y‖ := abs_real_inner_le_norm (gradU 0) y
  have hcs_lo := (abs_le.mp hcs).1
  have hcs_hi := (abs_le.mp hcs).2
  have hm_le : m / 2 * ‖y‖ ^ 2 ≤ L / 2 * ‖y‖ ^ 2 := by
    nlinarith [hU.hm_le_L, sq_nonneg ‖y‖]
  have hm_nn : 0 ≤ m / 2 * ‖y‖ ^ 2 := mul_nonneg (by linarith [hU.hm_pos]) (sq_nonneg ‖y‖)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -(‖gradU 0‖ * ‖y‖) ≤ inner ℝ (gradU 0) y := by linarith
    have h2 : -|U 0| ≤ U 0 := neg_abs_le (U 0)
    simp only [sub_zero] at hlo
    nlinarith
  · have h1 : U 0 ≤ |U 0| := le_abs_self (U 0)
    simp only [sub_zero] at hhi
    nlinarith

lemma smoothU_integrable {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ U (x + Real.sqrt ε • z)) (stdNormalVec d : Measure _) := by
  let s := Real.sqrt ε
  have hL0 := hU.hL_pos
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      |U 0| + ‖gradU 0‖ * ‖x + s • z‖ ^ 1 + (L / 2) * ‖x + s • z‖ ^ 2)
      (stdNormalVec d : Measure _) :=
    ((integrable_const |U 0|).add ((norm_pow_add_smul_integrable d 1 x s).const_mul _)).add
      ((norm_pow_add_smul_integrable d 2 x s).const_mul _)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ U (x + s • z)) :=
    hU.continuous.comp ((continuous_const_add x).comp (continuous_const_smul s))
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, pow_one, Real.norm_of_nonneg (by positivity)]
  exact abs_U_quadratic_bound hU (x + s • z)

lemma smoothGradU_integrable {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ gradU (x + Real.sqrt ε • z)) (stdNormalVec d : Measure _) := by
  let s := Real.sqrt ε
  have hL0 := hU.hL_pos
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖gradU 0‖ + L * ‖x + s • z‖ ^ 1) (stdNormalVec d : Measure _) :=
    (integrable_const ‖gradU 0‖).add ((norm_pow_add_smul_integrable d 1 x s).const_mul L)
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ gradU (x + s • z))
      (stdNormalVec d : Measure _) :=
    (hU.continuous_grad.comp
      ((continuous_const_add x).comp (continuous_const_smul s))).aestronglyMeasurable
  refine hdom.mono hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [pow_one, Real.norm_of_nonneg (by positivity)]
  exact gradU_norm_linear_bound hU (x + s • z)

private lemma continuous_smulRight_uncurry (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun p : E × E ↦ (innerSL ℝ p.1).smulRight p.2) := by
  refine Metric.continuous_iff.mpr fun p₀ δ hδ ↦ ?_
  let M : ℝ := ‖p₀.1‖ + ‖p₀.2‖ + 1
  have hM : 0 < M := by positivity
  let η : ℝ := min 1 (δ / (2 * M))
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hf_dist : ‖p.1 - p₀.1‖ < η := by
    simpa [dist_eq_norm] using (max_lt_iff.mp hp).1
  have hg_dist : ‖p.2 - p₀.2‖ < η := by
    simpa [dist_eq_norm] using (max_lt_iff.mp hp).2
  have hdiff : (innerSL ℝ p.1).smulRight p.2 - (innerSL ℝ p₀.1).smulRight p₀.2 =
      (innerSL ℝ (p.1 - p₀.1)).smulRight p₀.2 +
        (innerSL ℝ p.1).smulRight (p.2 - p₀.2) := by
    ext v
    simp [ContinuousLinearMap.smulRight_apply, smul_sub, sub_smul]
  have hf_le : ‖p.1‖ ≤ ‖p₀.1‖ + 1 := by
    have hfz : ‖p.1‖ ≤ ‖p₀.1‖ + ‖p.1 - p₀.1‖ := by
      calc ‖p.1‖ = ‖p₀.1 + (p.1 - p₀.1)‖ := by congr 1; abel
        _ ≤ ‖p₀.1‖ + ‖p.1 - p₀.1‖ := norm_add_le _ _
    linarith [hf_dist.le.trans (min_le_left 1 (δ / (2 * M)))]
  rw [dist_eq_norm, hdiff]
  calc ‖(innerSL ℝ (p.1 - p₀.1)).smulRight p₀.2 +
          (innerSL ℝ p.1).smulRight (p.2 - p₀.2)‖
      ≤ ‖(innerSL ℝ (p.1 - p₀.1)).smulRight p₀.2‖ +
          ‖(innerSL ℝ p.1).smulRight (p.2 - p₀.2)‖ := norm_add_le _ _
    _ = ‖innerSL ℝ (p.1 - p₀.1)‖ * ‖p₀.2‖ + ‖innerSL ℝ p.1‖ * ‖p.2 - p₀.2‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
    _ = ‖p.1 - p₀.1‖ * ‖p₀.2‖ + ‖p.1‖ * ‖p.2 - p₀.2‖ := by
        simp only [innerSL_apply_norm]
    _ ≤ η * ‖p₀.2‖ + (‖p₀.1‖ + 1) * η := by gcongr
    _ = η * M := by dsimp [M]; ring
    _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
    _ = δ / 2 := by field_simp [hM.ne']
    _ < δ := half_lt_self hδ

private lemma continuous_smulRight_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [TopologicalSpace X] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ (innerSL ℝ (f z)).smulRight (g z)) :=
  (continuous_smulRight_uncurry E).comp (hf.prodMk hg)

lemma smoothHessU_integrable {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt ε)⁻¹ • (innerSL ℝ z).smulRight (gradU (x + Real.sqrt ε • z)))
      (stdNormalVec d : Measure _) := by
  let s := Real.sqrt ε
  have hL0 := hU.hL_pos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z))) :=
    continuous_const_smul s⁻¹ |>.comp
      (continuous_smulRight_pair continuous_id
        (hU.continuous_grad.comp ((continuous_const_add x).comp (continuous_const_smul s))))
  let C1 : ℝ := |s⁻¹| * (‖gradU 0‖ + L * ‖x‖)
  let C2 : ℝ := |s⁻¹| * (L * s)
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      C1 * ‖z‖ ^ 1 + C2 * ‖z‖ ^ 2) (stdNormalVec d : Measure _) :=
    ((stdNormalVec_norm_pow_integrable d 1).const_mul C1).add
      ((stdNormalVec_norm_pow_integrable d 2).const_mul C2)
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  rw [Real.norm_of_nonneg (by positivity)]
  have hg := gradU_norm_linear_bound hU (x + s • z)
  have hxsz : ‖x + s • z‖ ≤ ‖x‖ + s * ‖z‖ :=
    (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_of_nonneg hs0])
  calc |s⁻¹| * (‖z‖ * ‖gradU (x + s • z)‖)
      ≤ |s⁻¹| * (‖z‖ * (‖gradU 0‖ + L * (‖x‖ + s * ‖z‖))) := by
        gcongr
        exact hg.trans (by gcongr)
    _ = C1 * ‖z‖ ^ 1 + C2 * ‖z‖ ^ 2 := by dsimp [C1, C2]; ring

/-- `smoothU` is everywhere Fréchet differentiable with gradient `smoothGradU`. -/
lemma smoothU_hasFDerivAt {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothU U ε) (innerSL ℝ (smoothGradU gradU ε x₀)) x₀ := by
  let s := Real.sqrt ε
  have hL0 := hU.hL_pos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x z ↦ U (x + s • z)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x z ↦ innerSL ℝ (gradU (x + s • z))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (‖gradU 0‖ + L * (‖x₀‖ + 1)) + (L * s) * ‖z‖
  have hbound_int : Integrable bound (stdNormalVec d : Measure _) :=
    (integrable_const (‖gradU 0‖ + L * (‖x₀‖ + 1))).add
      ((stdNormalVec_norm_pow_integrable d 1).const_mul (L * s) |>.congr
        (Filter.Eventually.of_forall fun z ↦ by simp))
  have hF'_int : Integrable (F' x₀) (stdNormalVec d : Measure _) := by
    have hmeas : AEStronglyMeasurable (F' x₀) (stdNormalVec d : Measure _) :=
      (((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous).comp
        (hU.continuous_grad.comp
          ((continuous_const_add x₀).comp (continuous_const_smul s)))).aestronglyMeasurable
    refine hbound_int.mono hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [F', bound]
    rw [innerSL_apply_norm]
    have hxsz : ‖x₀ + s • z‖ ≤ ‖x₀‖ + 1 + s * ‖z‖ := by
      have := norm_add_le x₀ (s • z)
      rw [norm_smul, Real.norm_of_nonneg hs0] at this
      linarith
    have hlin : ‖gradU 0‖ + L * ‖x₀ + s • z‖ ≤ ‖gradU 0‖ + L * (‖x₀‖ + 1) + L * s * ‖z‖ := by
      nlinarith
    exact (gradU_norm_linear_bound hU _).trans (hlin.trans (le_abs_self _))
  have hdiff_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x ↦
      (hU.continuous.comp
        ((continuous_const_add x).comp (continuous_const_smul s))).aestronglyMeasurable)
    (smoothU_integrable hU ε x₀)
    hF'_int.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z x hx ↦ by
      dsimp [F', bound]
      rw [innerSL_apply_norm]
      have hx1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hxsz : ‖x + s • z‖ ≤ ‖x₀‖ + 1 + s * ‖z‖ := by
        have := norm_add_le x (s • z)
        rw [norm_smul, Real.norm_of_nonneg hs0] at this
        linarith
      exact (gradU_norm_linear_bound hU _).trans (by nlinarith))
    hbound_int
    (Filter.Eventually.of_forall fun z x _ ↦ by
      have hcomp := (hU.hasFDeriv (x + s • z)).comp x
        ((hasFDerivAt_id x).add_const (s • z))
      dsimp only [Function.comp_def] at hcomp
      exact hcomp)
  have hderiv_eq : (∫ z : EuclideanSpace ℝ (Fin d), F' x₀ z ∂(stdNormalVec d : Measure _)) =
      innerSL ℝ (smoothGradU gradU ε x₀) := by
    ext v
    rw [ContinuousLinearMap.integral_apply hF'_int v]
    have hinner_comm : ∫ z : EuclideanSpace ℝ (Fin d), (F' x₀ z) v ∂(stdNormalVec d : Measure _) =
        ∫ z : EuclideanSpace ℝ (Fin d), (innerSL ℝ v) (gradU (x₀ + s • z))
          ∂(stdNormalVec d : Measure _) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      change inner ℝ (gradU (x₀ + s • z)) v = inner ℝ v (gradU (x₀ + s • z))
      exact real_inner_comm v (gradU (x₀ + s • z))
    rw [hinner_comm,
      (innerSL ℝ v).integral_comp_comm (smoothGradU_integrable hU ε x₀)]
    simp only [coe_innerSL_apply]
    exact real_inner_comm (smoothGradU gradU ε x₀) v
  rwa [hderiv_eq] at hdiff_int

/-- Gaussian smoothing preserves `IsStronglyConvexSmooth` with identical parameters `(m, L)`. -/
theorem smoothU_stronglyConvexSmooth {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (ε : ℝ) :
    IsStronglyConvexSmooth (smoothU U ε) (smoothGradU gradU ε) m L where
  hm_pos := hU.hm_pos
  hm_le_L := hU.hm_le_L
  hasFDeriv := smoothU_hasFDerivAt hU ε
  strong_mono x y := by
    have hgrad_x := smoothGradU_integrable hU ε x
    have hgrad_y := smoothGradU_integrable hU ε y
    have hsub_int : Integrable (fun z ↦ gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z))
        (stdNormalVec d : Measure _) := hgrad_x.sub hgrad_y
    have hsub : smoothGradU gradU ε x - smoothGradU gradU ε y =
        ∫ z : EuclideanSpace ℝ (Fin d),
          gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)
          ∂(stdNormalVec d : Measure _) :=
      (integral_sub hgrad_x hgrad_y).symm
    have hinner : inner ℝ (smoothGradU gradU ε x - smoothGradU gradU ε y) (x - y) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          inner ℝ (gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)) (x - y)
          ∂(stdNormalVec d : Measure _) := by
      have hcomm := ((innerSL ℝ (x - y)).integral_comp_comm hsub_int).symm
      simp only [coe_innerSL_apply] at hcomm
      rw [hsub, real_inner_comm, hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      exact real_inner_comm _ (x - y)
    rw [hinner]
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d), m * ‖x - y‖ ^ 2 ≤
        inner ℝ (gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)) (x - y) := by
      intro z
      have hxy : (x + Real.sqrt ε • z) - (y + Real.sqrt ε • z) = x - y := by abel
      simpa [hxy] using hU.strong_mono (x + Real.sqrt ε • z) (y + Real.sqrt ε • z)
    have hconst : ∫ _ : EuclideanSpace ℝ (Fin d), m * ‖x - y‖ ^ 2
        ∂(stdNormalVec d : Measure _) = m * ‖x - y‖ ^ 2 := by
      simp
    have hi_lhs : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ m * ‖x - y‖ ^ 2)
        (stdNormalVec d : Measure _) := integrable_const _
    have hi_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)) (x - y))
        (stdNormalVec d : Measure _) :=
      ((innerSL ℝ (x - y)).integrable_comp hsub_int).congr
        (Filter.Eventually.of_forall fun z ↦ by
          dsimp only
          rw [coe_innerSL_apply]
          exact real_inner_comm _ _)
    calc m * ‖x - y‖ ^ 2
        = ∫ _ : EuclideanSpace ℝ (Fin d), m * ‖x - y‖ ^ 2
            ∂(stdNormalVec d : Measure _) := hconst.symm
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin d),
            inner ℝ (gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)) (x - y)
            ∂(stdNormalVec d : Measure _) :=
          integral_mono hi_lhs hi_rhs hpt
  lip x y := by
    have hgrad_x := smoothGradU_integrable hU ε x
    have hgrad_y := smoothGradU_integrable hU ε y
    have hsub : smoothGradU gradU ε x - smoothGradU gradU ε y =
        ∫ z : EuclideanSpace ℝ (Fin d),
          gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)
          ∂(stdNormalVec d : Measure _) :=
      (integral_sub hgrad_x hgrad_y).symm
    rw [hsub]
    calc ‖∫ z : EuclideanSpace ℝ (Fin d),
            gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)
            ∂(stdNormalVec d : Measure _)‖
        ≤ ∫ z : EuclideanSpace ℝ (Fin d),
            ‖gradU (x + Real.sqrt ε • z) - gradU (y + Real.sqrt ε • z)‖
            ∂(stdNormalVec d : Measure _) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), L * ‖x - y‖ ∂(stdNormalVec d : Measure _) := by
          refine integral_mono (hgrad_x.sub hgrad_y).norm (integrable_const _) fun z ↦ ?_
          have hxy : (x + Real.sqrt ε • z) - (y + Real.sqrt ε • z) = x - y := by abel
          simpa [hxy] using hU.lip (x + Real.sqrt ε • z) (y + Real.sqrt ε • z)
      _ = L * ‖x - y‖ := by simp

private lemma gaussian_kernel_hasFDerivAt
    (y : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x' - y‖ ^ 2 / (2 * ε)))
      ((Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹) • innerSL ℝ (y - x)) x := by
  have h1 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - y)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
  have h2 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ ‖x' - y‖ ^ 2)
      (2 • innerSL ℝ (x - y)) x := by
    have hi := h1.inner ℝ h1
    have hf_eq : (fun t : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (t - y) (t - y)) =
        fun x' ↦ ‖x' - y‖ ^ 2 := by
      funext t
      exact real_inner_self_eq_norm_sq _
    have hd_eq : (fderivInnerCLM ℝ (x - y, x - y) ∘SL
        (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) =
        2 • innerSL ℝ (x - y) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, two_smul,
        add_apply, coe_innerSL_apply, real_inner_comm]
    rw [hf_eq, hd_eq] at hi
    exact hi
  have h3 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ -‖x' - y‖ ^ 2 / (2 * ε))
      ((-1 / (2 * ε)) • (2 • innerSL ℝ (x - y))) x := by
    have hc := h2.const_mul (-1 / (2 * ε))
    have hf_eq : (fun x' : EuclideanSpace ℝ (Fin d) ↦ (-1 / (2 * ε)) * ‖x' - y‖ ^ 2) =
        fun x' ↦ -‖x' - y‖ ^ 2 / (2 * ε) := by
      funext x'; ring
    rwa [hf_eq] at hc
  have h4 := h3.exp
  have hexp_eq : Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) • (-1 / (2 * ε)) • (2 • innerSL ℝ (x - y)) =
      (Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹) • innerSL ℝ (y - x) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_innerSL_apply]
    have hinv : inner ℝ (y - x) v = -inner ℝ (x - y) v := by
      rw [← neg_sub x y, inner_neg_left]
    rw [hinv]
    field_simp [hε.ne']
    ring
  rwa [hexp_eq] at h4

private lemma smoothGradU_eq_volume_integral
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothGradU gradU ε x =
      ∫ y : EuclideanSpace ℝ (Fin d),
        (((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) • gradU y ∂volume := by
  let s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  let c₀ : ℝ := (√(2 * Real.pi))⁻¹ ^ d
  have hc₀_pos : 0 < c₀ := by positivity
  rw [smoothGradU, stdNormalVec_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hclean : (∫ z : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (c₀ * Real.exp (-‖z‖ ^ 2 / 2))).toReal • gradU (x + s • z) ∂volume) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        (c₀ * Real.exp (-‖x - (x + s • z)‖ ^ 2 / (2 * ε))) • gradU (x + s • z) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity)]
    congr 2
    rw [show x - (x + s • z) = -(s • z) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le, mul_pow, hs_sq]
    congr 1
    field_simp [hε.ne']
  rw [hclean]
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (c₀ * Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) • gradU y) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const (2 * ε)))).smul
      hU.continuous_grad).aestronglyMeasurable
  rw [euclidean_integral_affine_smul d x hs hmeas, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_smul]
  congr 1
  dsimp [c₀, s]
  ring

private def smoothGradKernel
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹) *
    Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) • gradU y

private def smoothGradKernelDeriv
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹) *
    Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹) •
    (innerSL ℝ (y - x)).smulRight (gradU y)

private lemma smoothGradKernelDeriv_bound
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let c₁ : ℝ := (√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹
    let C0 : ℝ := c₁ * ε⁻¹ * Real.exp (1 / (2 * ε)) * (‖x₀‖ + 1) * ‖gradU 0‖
    let C1 : ℝ := c₁ * ε⁻¹ * Real.exp (1 / (2 * ε)) * (‖gradU 0‖ + L * (‖x₀‖ + 1))
    let C2 : ℝ := c₁ * ε⁻¹ * Real.exp (1 / (2 * ε)) * L
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      C0 * (‖y‖ ^ 0 * Real.exp (-(1 / (4 * ε)) * ‖y - x₀‖ ^ 2)) +
        C1 * (‖y‖ ^ 1 * Real.exp (-(1 / (4 * ε)) * ‖y - x₀‖ ^ 2)) +
        C2 * (‖y‖ ^ 2 * Real.exp (-(1 / (4 * ε)) * ‖y - x₀‖ ^ 2))
    Integrable bound volume ∧
      ∀ y (x : EuclideanSpace ℝ (Fin d)), x ∈ Metric.ball x₀ 1 →
        ‖smoothGradKernelDeriv gradU ε x y‖ ≤ bound y := by
  intro c₁ C0 C1 C2 bound
  have hL0 := hU.hL_pos
  have hc_rate : (0 : ℝ) < 1 / (4 * ε) := by positivity
  refine ⟨?_, fun y x hx ↦ ?_⟩
  · exact (((euclidean_integrable_norm_pow_exp_neg_sq d 0 x₀ hc_rate).const_mul C0).add
      ((euclidean_integrable_norm_pow_exp_neg_sq d 1 x₀ hc_rate).const_mul C1)).add
      ((euclidean_integrable_norm_pow_exp_neg_sq d 2 x₀ hc_rate).const_mul C2)
  · have hx1 : ‖x - x₀‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x - x₀‖ < 1).le
    have hyx : ‖y - x‖ ≤ ‖y‖ + (‖x₀‖ + 1) := by
      have h1 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      have h2 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      linarith
    have hsq : ‖y - x₀‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 := by
      have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      have hpow : ‖y - x₀‖ ^ 2 ≤ (‖y - x‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
      nlinarith [sq_nonneg (‖y - x‖ - 1)]
    have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ≤
        Real.exp (1 / (2 * ε)) * Real.exp (-(1 / (4 * ε)) * ‖y - x₀‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv : -‖x - y‖ ^ 2 / (2 * ε) ≤ -(1 / (4 * ε)) * ‖y - x₀‖ ^ 2 + 1 / (2 * ε) := by
        have h2 : -‖x - y‖ ^ 2 * 2 ≤ -‖y - x₀‖ ^ 2 + 2 := by linarith
        calc -‖x - y‖ ^ 2 / (2 * ε)
            = (-‖x - y‖ ^ 2 * 2) / (4 * ε) := by field_simp [hε.ne']; ring
          _ ≤ (-‖y - x₀‖ ^ 2 + 2) / (4 * ε) := div_le_div_of_nonneg_right h2 (by positivity)
          _ = -(1 / (4 * ε)) * ‖y - x₀‖ ^ 2 + 1 / (2 * ε) := by field_simp [hε.ne']; ring
      linarith
    have hgrad_le := gradU_norm_linear_bound hU y
    have hc₁_nn : 0 ≤ c₁ := by positivity
    dsimp [smoothGradKernelDeriv]
    change ‖(c₁ * Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹) •
        (innerSL ℝ (y - x)).smulRight (gradU y)‖ ≤ bound y
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_smulRight_apply,
      innerSL_apply_norm]
    calc c₁ * Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹ * (‖y - x‖ * ‖gradU y‖)
        ≤ c₁ * (Real.exp (1 / (2 * ε)) * Real.exp (-(1 / (4 * ε)) * ‖y - x₀‖ ^ 2)) * ε⁻¹ *
            ((‖y‖ + (‖x₀‖ + 1)) * (‖gradU 0‖ + L * ‖y‖)) := by
          gcongr
      _ = bound y := by
          dsimp [bound, C0, C1, C2]
          simp only [pow_zero, pow_one, one_mul]
          ring

private lemma smoothGradKernelDeriv_integral_eq_smoothHessU
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (_hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hmeas : AEStronglyMeasurable (smoothGradKernelDeriv gradU ε x₀) volume) :
    ∫ y : EuclideanSpace ℝ (Fin d), smoothGradKernelDeriv gradU ε x₀ y ∂volume =
      smoothHessU gradU ε x₀ := by
  let s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  let c₀ : ℝ := (√(2 * Real.pi))⁻¹ ^ d
  let c₁ : ℝ := c₀ * (s ^ d)⁻¹
  have hs_inv : ε⁻¹ * s = s⁻¹ := by
    rw [← hs_sq]
    field_simp [hs.ne']
  have hsd : s ^ d ≠ 0 := pow_ne_zero d hs.ne'
  symm
  rw [smoothHessU, stdNormalVec_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hback : (∫ z : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (c₀ * Real.exp (-‖z‖ ^ 2 / 2))).toReal •
        (s⁻¹ • (innerSL ℝ z).smulRight (gradU (x₀ + s • z))) ∂volume) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        ((s ^ d) • smoothGradKernelDeriv gradU ε x₀ (x₀ + s • z)) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hnorm : -‖x₀ - (x₀ + s • z)‖ ^ 2 / (2 * ε) = -‖z‖ ^ 2 / 2 := by
      rw [show x₀ - (x₀ + s • z) = -(s • z) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.le, mul_pow, hs_sq]
      field_simp [hε.ne']
    have hdiff_yx : (x₀ + s • z) - x₀ = s • z := add_sub_cancel_left x₀ (s • z)
    dsimp only [smoothGradKernelDeriv]
    rw [hnorm, hdiff_yx]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      coe_innerSL_apply, inner_smul_left, RCLike.conj_to_real]
    simp only [smul_smul]
    congr 1
    calc c₀ * Real.exp (-‖z‖ ^ 2 / 2) * (s⁻¹ * inner ℝ z v)
        = (c₀ * Real.exp (-‖z‖ ^ 2 / 2)) * (ε⁻¹ * s) * inner ℝ z v := by rw [hs_inv]; ring
      _ = s ^ d * (c₀ * (s ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) * ε⁻¹ * (s * inner ℝ z v)) := by
          field_simp [hsd]
  rw [hback, integral_smul, euclidean_integral_affine_smul d x₀ hs hmeas, smul_smul,
    mul_inv_cancel₀ hsd, one_smul]

/-- `smoothGradU` is everywhere Fréchet differentiable with derivative `smoothHessU`. -/
lemma smoothGradU_hasFDerivAt {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothGradU gradU ε) (smoothHessU gradU ε x₀) x₀ := by
  let c₁ : ℝ := (√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹
  have hF_eq : smoothGradU gradU ε = fun x ↦ ∫ y, smoothGradKernel gradU ε x y ∂volume := by
    funext x
    exact smoothGradU_eq_volume_integral hU hε x
  have hF_meas (x : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (smoothGradKernel gradU ε x) volume := by
    unfold smoothGradKernel
    have hc := hU.continuous_grad
    fun_prop
  have hF'_meas : AEStronglyMeasurable (smoothGradKernelDeriv gradU ε x₀) volume := by
    unfold smoothGradKernelDeriv
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt ε ^ d)⁻¹) *
          Real.exp (-‖x₀ - y‖ ^ 2 / (2 * ε)) * ε⁻¹) := by fun_prop
    exact (hc.smul (continuous_smulRight_pair (continuous_id.sub continuous_const)
      hU.continuous_grad)).aestronglyMeasurable
  have hF_int : Integrable (smoothGradKernel gradU ε x₀) volume := by
    have hdom0 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        c₁ * ‖gradU 0‖ * (‖y‖ ^ 0 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) +
          c₁ * L * (‖y‖ ^ 1 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2))) volume :=
      ((euclidean_integrable_norm_pow_exp_neg_sq d 0 x₀ (by positivity)).const_mul _).add
        ((euclidean_integrable_norm_pow_exp_neg_sq d 1 x₀ (by positivity)).const_mul _)
    refine hdom0.mono (hF_meas x₀) (Filter.Eventually.of_forall fun y ↦ ?_)
    have hc₁_nn : 0 ≤ c₁ := by positivity
    dsimp [smoothGradKernel]
    change ‖(c₁ * Real.exp (-‖x₀ - y‖ ^ 2 / (2 * ε))) • gradU y‖ ≤ _
    have hL0 := hU.hL_pos
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hexp_eq : Real.exp (-‖x₀ - y‖ ^ 2 / (2 * ε)) =
        Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2) := by
      congr 1; rw [norm_sub_rev]; ring
    rw [hexp_eq]
    have hg := gradU_norm_linear_bound hU y
    have hnn_rhs : 0 ≤ c₁ * ‖gradU 0‖ * (‖y‖ ^ 0 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) +
        c₁ * L * (‖y‖ ^ 1 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) := by
      positivity
    calc c₁ * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2) * ‖gradU y‖
        ≤ c₁ * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2) * (‖gradU 0‖ + L * ‖y‖) := by
          gcongr
      _ = c₁ * ‖gradU 0‖ * (‖y‖ ^ 0 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) +
            c₁ * L * (‖y‖ ^ 1 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) := by
          simp only [pow_zero, pow_one, one_mul]; ring
      _ ≤ ‖c₁ * ‖gradU 0‖ * (‖y‖ ^ 0 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2)) +
            c₁ * L * (‖y‖ ^ 1 * Real.exp (-(1 / (2 * ε)) * ‖y - x₀‖ ^ 2))‖ := by
          rw [Real.norm_of_nonneg hnn_rhs]
  rcases smoothGradKernelDeriv_bound hU hε x₀ with ⟨hbound_int, h_bound_pt⟩
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (x₀ := x₀) (s := Metric.ball x₀ 1)
    (F := smoothGradKernel gradU ε) (F' := smoothGradKernelDeriv gradU ε)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (Filter.Eventually.of_forall h_bound_pt)
    hbound_int
    (Filter.Eventually.of_forall fun y x _ ↦ by
      have hgauss := (gaussian_kernel_hasFDerivAt y hε x).const_mul c₁
      have hsmul := hgauss.smul_const (gradU y)
      have hF'_eq : (c₁ • (Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) * ε⁻¹) •
          innerSL ℝ (y - x)).smulRight (gradU y) = smoothGradKernelDeriv gradU ε x y := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [smoothGradKernelDeriv, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [smul_smul]
        congr 1
        dsimp [c₁]
        ring
      rw [hF'_eq] at hsmul
      exact hsmul)
  rw [← hF_eq, smoothGradKernelDeriv_integral_eq_smoothHessU hU hε x₀ hF'_meas] at hdiff
  exact hdiff

/-- Gaussian smoothing produces a globally Hessian-Lipschitz potential `C^{2,1}` with explicit
Hessian Lipschitz constant `L * √d / √ε`. -/
theorem smoothU_hessianLipschitz {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 < ε) :
    IsHessianLipschitz (smoothGradU gradU ε) (smoothHessU gradU ε)
      (L * Real.sqrt d / Real.sqrt ε) where
  hM_nonneg := by have := hU.hL_pos; positivity
  hasFDeriv := smoothGradU_hasFDerivAt hU hε
  lipschitz x y := by
    let s := Real.sqrt ε
    have hs : 0 < s := Real.sqrt_pos.mpr hε
    have hint_x := smoothHessU_integrable hU ε x
    have hint_y := smoothHessU_integrable hU ε y
    have hdiff_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z) - gradU (y + s • z)))
        (stdNormalVec d : Measure _) := by
      have hcongr : (fun z : EuclideanSpace ℝ (Fin d) ↦
          (Real.sqrt ε)⁻¹ • (innerSL ℝ z).smulRight (gradU (x + Real.sqrt ε • z)) -
          (Real.sqrt ε)⁻¹ • (innerSL ℝ z).smulRight (gradU (y + Real.sqrt ε • z))) =
          fun z ↦ s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z) - gradU (y + s • z)) := by
        funext z
        ext v
        simp [s, ContinuousLinearMap.smulRight_apply, smul_sub]
      exact (hint_x.sub hint_y).congr (Filter.Eventually.of_forall fun z ↦
        congrArg (fun f ↦ f z) hcongr)
    have hsub : smoothHessU gradU ε x - smoothHessU gradU ε y =
        ∫ z : EuclideanSpace ℝ (Fin d),
          s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z) - gradU (y + s • z))
          ∂(stdNormalVec d : Measure _) := by
      rw [smoothHessU, smoothHessU, ← integral_sub hint_x hint_y]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      ext v
      simp [s, ContinuousLinearMap.smulRight_apply, smul_sub]
    rw [hsub]
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (s⁻¹ * L * ‖x - y‖) * ‖z‖)
        (stdNormalVec d : Measure _) := by
      simpa using (stdNormalVec_norm_pow_integrable d 1).const_mul (s⁻¹ * L * ‖x - y‖)
    calc ‖∫ z : EuclideanSpace ℝ (Fin d),
            s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z) - gradU (y + s • z))
            ∂(stdNormalVec d : Measure _)‖
        ≤ ∫ z : EuclideanSpace ℝ (Fin d),
            ‖s⁻¹ • (innerSL ℝ z).smulRight (gradU (x + s • z) - gradU (y + s • z))‖
            ∂(stdNormalVec d : Measure _) := norm_integral_le_integral_norm _
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin d), (s⁻¹ * L * ‖x - y‖) * ‖z‖
            ∂(stdNormalVec d : Measure _) := by
          refine integral_mono hdiff_int.norm hdom fun z ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le,
            ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
          have hxy : (x + s • z) - (y + s • z) = x - y := by abel
          have hlip : ‖gradU (x + s • z) - gradU (y + s • z)‖ ≤ L * ‖x - y‖ := by
            simpa [hxy] using hU.lip (x + s • z) (y + s • z)
          calc s⁻¹ * (‖z‖ * ‖gradU (x + s • z) - gradU (y + s • z)‖)
              ≤ s⁻¹ * (‖z‖ * (L * ‖x - y‖)) := by gcongr
            _ = (s⁻¹ * L * ‖x - y‖) * ‖z‖ := by ring
      _ = (s⁻¹ * L * ‖x - y‖) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖
            ∂(stdNormalVec d : Measure _) := integral_const_mul _ _
      _ ≤ (s⁻¹ * L * ‖x - y‖) * Real.sqrt d := by
          have hL0 := hU.hL_pos
          exact mul_le_mul_of_nonneg_left (integral_norm_stdNormalVec_le_sqrt d) (by positivity)
      _ = L * Real.sqrt d / Real.sqrt ε * ‖x - y‖ := by dsimp [s]; ring

/-- Uniform potential approximation error `|U_ε(x) - U(x)| ≤ (L / 2) ε d`. -/
lemma smoothU_sub_le {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    |smoothU U ε x - U x| ≤ (L / 2) * ε * d := by
  let s := Real.sqrt ε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε
  have hU_int : Integrable (fun z ↦ U (x + Real.sqrt ε • z)) (stdNormalVec d : Measure _) :=
    smoothU_integrable hU ε x
  have hc_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ U x)
      (stdNormalVec d : Measure _) := integrable_const _
  have hsub : smoothU U ε x - U x =
      ∫ z : EuclideanSpace ℝ (Fin d), (U (x + s • z) - U x) ∂(stdNormalVec d : Measure _) := by
    have hcx : U x = ∫ _ : EuclideanSpace ℝ (Fin d), U x ∂(stdNormalVec d : Measure _) := by simp
    dsimp [s]
    conv_lhs => rw [smoothU, hcx]
    rw [← integral_sub hU_int hc_int]
  have hsz_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ s • z)
      (stdNormalVec d : Measure _) :=
    Integrable.smul s (stdNormalVec_integrable_id d)
  have hlin_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (gradU x) (s • z))
      (stdNormalVec d : Measure _) :=
    ((innerSL ℝ (gradU x)).integrable_comp hsz_int).congr
      (Filter.Eventually.of_forall fun z ↦ by simp only [coe_innerSL_apply])
  have hlin_zero : ∫ z : EuclideanSpace ℝ (Fin d), inner ℝ (gradU x) (s • z)
      ∂(stdNormalVec d : Measure _) = 0 := by
    have hcomm := ((innerSL ℝ (gradU x)).integral_comp_comm hsz_int).symm
    simp only [coe_innerSL_apply] at hcomm
    rw [← hcomm, integral_smul, integral_stdNormalVec_eq_zero d, smul_zero, inner_zero_right]
  have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (L / 2) * (s ^ 2 * ‖z‖ ^ 2))
      (stdNormalVec d : Measure _) :=
    ((stdNormalVec_norm_pow_integrable d 2).const_mul ((L / 2) * s ^ 2)).congr
      (Filter.Eventually.of_forall fun z ↦ by ring)
  have hquad_hi : ∀ z : EuclideanSpace ℝ (Fin d),
      U (x + s • z) - U x ≤ inner ℝ (gradU x) (s • z) + (L / 2) * (s ^ 2 * ‖z‖ ^ 2) := by
    intro z
    have h := hU.quad_upper x (x + s • z)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow] at h
    linarith
  have hquad_lo : ∀ z : EuclideanSpace ℝ (Fin d),
      inner ℝ (gradU x) (s • z) - (L / 2) * (s ^ 2 * ‖z‖ ^ 2) ≤ U (x + s • z) - U x := by
    intro z
    have h := hU.quad_lower x (x + s • z)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow] at h
    have hm_nn : 0 ≤ (m / 2) * (s ^ 2 * ‖z‖ ^ 2) :=
      mul_nonneg (by linarith [hU.hm_pos]) (by positivity)
    have hL_nn : 0 ≤ (L / 2) * (s ^ 2 * ‖z‖ ^ 2) :=
      mul_nonneg (by linarith [hU.hL_pos]) (by positivity)
    linarith
  have hsq_val : ∫ z : EuclideanSpace ℝ (Fin d), (L / 2) * (s ^ 2 * ‖z‖ ^ 2)
      ∂(stdNormalVec d : Measure _) = (L / 2) * ε * d := by
    simp_rw [← mul_assoc]
    rw [integral_const_mul, integral_norm_sq_stdNormalVec d, hs_sq]
  have hU_int' : Integrable (fun z ↦ U (x + s • z)) (stdNormalVec d : Measure _) := hU_int
  rw [hsub]
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -((L / 2) * ε * d)
        = ∫ z : EuclideanSpace ℝ (Fin d),
            (inner ℝ (gradU x) (s • z) - (L / 2) * (s ^ 2 * ‖z‖ ^ 2))
            ∂(stdNormalVec d : Measure _) := by
          rw [integral_sub hlin_int hsq_int, hlin_zero, hsq_val]; ring
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin d), (U (x + s • z) - U x)
            ∂(stdNormalVec d : Measure _) :=
          integral_mono (hlin_int.sub hsq_int) (hU_int'.sub hc_int) hquad_lo
  · calc ∫ z : EuclideanSpace ℝ (Fin d), (U (x + s • z) - U x) ∂(stdNormalVec d : Measure _)
        ≤ ∫ z : EuclideanSpace ℝ (Fin d),
            (inner ℝ (gradU x) (s • z) + (L / 2) * (s ^ 2 * ‖z‖ ^ 2))
            ∂(stdNormalVec d : Measure _) :=
          integral_mono (hU_int'.sub hc_int) (hlin_int.add hsq_int) hquad_hi
      _ = (L / 2) * ε * d := by
          rw [integral_add hlin_int hsq_int, hlin_zero, hsq_val]; ring

/-- Uniform gradient approximation error `‖∇U_ε(x) - ∇U(x)‖ ≤ L √(ε d)`. -/
lemma smoothGradU_sub_le {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖smoothGradU gradU ε x - gradU x‖ ≤ L * Real.sqrt (ε * d) := by
  let s := Real.sqrt ε
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ε
  have hgrad_int : Integrable (fun z ↦ gradU (x + Real.sqrt ε • z))
      (stdNormalVec d : Measure _) :=
    smoothGradU_integrable hU ε x
  have hc_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ gradU x)
      (stdNormalVec d : Measure _) := integrable_const _
  have hsub : smoothGradU gradU ε x - gradU x =
      ∫ z : EuclideanSpace ℝ (Fin d), (gradU (x + s • z) - gradU x)
        ∂(stdNormalVec d : Measure _) := by
    have hcx : gradU x = ∫ _ : EuclideanSpace ℝ (Fin d), gradU x
        ∂(stdNormalVec d : Measure _) := by simp
    dsimp [s]
    conv_lhs => rw [smoothGradU, hcx]
    rw [← integral_sub hgrad_int hc_int]
  have hgrad_int' : Integrable (fun z ↦ gradU (x + s • z)) (stdNormalVec d : Measure _) :=
    hgrad_int
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (L * s) * ‖z‖)
      (stdNormalVec d : Measure _) := by
    simpa using (stdNormalVec_norm_pow_integrable d 1).const_mul (L * s)
  have hL0 := hU.hL_pos
  rw [hsub]
  calc ‖∫ z : EuclideanSpace ℝ (Fin d), (gradU (x + s • z) - gradU x)
          ∂(stdNormalVec d : Measure _)‖
      ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖gradU (x + s • z) - gradU x‖
          ∂(stdNormalVec d : Measure _) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : EuclideanSpace ℝ (Fin d), (L * s) * ‖z‖ ∂(stdNormalVec d : Measure _) := by
        refine integral_mono (hgrad_int'.sub hc_int).norm hdom fun z ↦ ?_
        calc ‖gradU (x + s • z) - gradU x‖
            ≤ L * ‖(x + s • z) - x‖ := hU.lip _ _
          _ = (L * s) * ‖z‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]; ring
    _ = (L * s) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdNormalVec d : Measure _) :=
        integral_const_mul _ _
    _ ≤ (L * s) * Real.sqrt d :=
        mul_le_mul_of_nonneg_left (integral_norm_stdNormalVec_le_sqrt d) (by positivity)
    _ = L * Real.sqrt (ε * d) := by
        rw [mul_assoc, ← Real.sqrt_mul hε d]

end GaussianSmoothing

end OptimizationDynamics.Transport
