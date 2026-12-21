/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoIntegral
import Mathlib.Analysis.Convex.Integral

/-! # Multidimensional Gaussian Steiner Lipschitz Selection

For any nonempty compact convex set `K ⊆ MultiState d := EuclideanSpace ℝ (Fin d)`, the
**Gaussian Steiner point**

```text
gaussianSteinerPoint K := ∫ v, supportFun K v • (WithLp.toLp 2 v) ∂(stdGaussianPi d)
```

is a canonical, elementary, differential-geometry-free Lipschitz selection in arbitrary finite
dimension `d`, where `stdGaussianPi d` is the standard `d`-dimensional product Gaussian
probability measure on `Fin d → ℝ` and
`supportFun K v := sSup ((fun x ↦ ⟪WithLp.toLp 2 v, x⟫) '' K)`.

Main results:
* `gaussianSteinerPoint_mem`: `gaussianSteinerPoint K ∈ K`.
* `norm_gaussianSteinerPoint_sub_le`:
  `‖gaussianSteinerPoint K₁ - gaussianSteinerPoint K₂‖ ≤ (d : ℝ) * Metric.hausdorffDist K₁ K₂`.
* `lipschitzWith_gaussianSteinerSelection`: `(d * L)`-Lipschitz selection for any
  Hausdorff-`L`-Lipschitz compact-convex-valued correspondence.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section SupportAndGaussian

/-- Standard `d`-dimensional product Gaussian probability measure on `Fin d → ℝ`. -/
def stdGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

instance stdGaussianPi_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianPi d) := by
  unfold stdGaussianPi
  infer_instance

/-- The support function of a set `K ⊆ MultiState d` evaluated at `v : Fin d → ℝ`. -/
def supportFun {d : ℕ} (K : Set (MultiState d)) (v : Fin d → ℝ) : ℝ :=
  sSup ((fun x : MultiState d ↦ ⟪WithLp.toLp 2 v, x⟫) '' K)

private lemma continuous_toLp_multi (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → MultiState d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous

private lemma supportFun_eq_of_mem_argmax {d : ℕ} {K : Set (MultiState d)} {v : Fin d → ℝ}
    {x₀ : MultiState d} (hx₀ : x₀ ∈ K)
    (hmax : ∀ x ∈ K, ⟪WithLp.toLp 2 v, x⟫ ≤ ⟪WithLp.toLp 2 v, x₀⟫) :
    supportFun K v = ⟪WithLp.toLp 2 v, x₀⟫ := by
  unfold supportFun
  refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmax x hx

private lemma exists_mem_argmax {d : ℕ} {K : Set (MultiState d)} (hne : K.Nonempty)
    (hK : IsCompact K) (v : Fin d → ℝ) :
    ∃ x₀ ∈ K, ∀ x ∈ K, ⟪WithLp.toLp 2 v, x⟫ ≤ ⟪WithLp.toLp 2 v, x₀⟫ := by
  have hcont : Continuous (fun x : MultiState d ↦ ⟪WithLp.toLp 2 v, x⟫) :=
    continuous_const.inner continuous_id
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨x₀, hx₀, fun x hx ↦ hmax hx⟩

private lemma supportFun_le_of_mem {d : ℕ} {K : Set (MultiState d)} (hK : IsCompact K)
    (v : Fin d → ℝ) {x : MultiState d} (hx : x ∈ K) :
    ⟪WithLp.toLp 2 v, x⟫ ≤ supportFun K v := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_argmax ⟨x, hx⟩ hK v
  rw [supportFun_eq_of_mem_argmax hx₀ hmax]
  exact hmax x hx

private lemma abs_supportFun_le_of_bound {d : ℕ} {K : Set (MultiState d)} (hne : K.Nonempty)
    (hK : IsCompact K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (v : Fin d → ℝ) :
    |supportFun K v| ≤ R * ‖WithLp.toLp 2 v‖ := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_argmax hne hK v
  rw [supportFun_eq_of_mem_argmax hx₀ hmax]
  calc |⟪WithLp.toLp 2 v, x₀⟫| ≤ ‖WithLp.toLp 2 v‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * R := mul_le_mul_of_nonneg_left (hR x₀ hx₀) (norm_nonneg _)
    _ = R * ‖WithLp.toLp 2 v‖ := mul_comm _ _

private lemma abs_supportFun_sub_le_hausdorff {d : ℕ} {K₁ K₂ : Set (MultiState d)}
    (hne₁ : K₁.Nonempty) (hK₁ : IsCompact K₁) (hne₂ : K₂.Nonempty) (hK₂ : IsCompact K₂)
    (v : Fin d → ℝ) :
    |supportFun K₁ v - supportFun K₂ v| ≤
      ‖WithLp.toLp 2 v‖ * Metric.hausdorffDist K₁ K₂ := by
  have hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hK₁.isBounded hK₂.isBounded
  have h1 : ∀ {A B : Set (MultiState d)}, A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
      Metric.hausdorffEDist A B ≠ ⊤ →
      supportFun A v - supportFun B v ≤ ‖WithLp.toLp 2 v‖ * Metric.hausdorffDist A B := by
    intro A B hneA hA hneB hB hAB
    obtain ⟨x₁, hx₁, hmax₁⟩ := exists_mem_argmax hneA hA v
    rw [supportFun_eq_of_mem_argmax hx₁ hmax₁]
    have hinf_le := Metric.infDist_le_hausdorffDist_of_mem hx₁ hAB
    obtain ⟨x₂, hx₂, hdist⟩ := hB.exists_infDist_eq_dist hneB x₁
    have hle₂ := supportFun_le_of_mem hB v hx₂
    have hdiff : ⟪WithLp.toLp 2 v, x₁⟫ - ⟪WithLp.toLp 2 v, x₂⟫ ≤
        ‖WithLp.toLp 2 v‖ * dist x₁ x₂ := by
      rw [← inner_sub_right]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [dist_eq_norm]))
    calc ⟪WithLp.toLp 2 v, x₁⟫ - supportFun B v
        ≤ ⟪WithLp.toLp 2 v, x₁⟫ - ⟪WithLp.toLp 2 v, x₂⟫ := by linarith
      _ ≤ ‖WithLp.toLp 2 v‖ * dist x₁ x₂ := hdiff
      _ = ‖WithLp.toLp 2 v‖ * Metric.infDist x₁ B := by rw [← hdist]
      _ ≤ ‖WithLp.toLp 2 v‖ * Metric.hausdorffDist A B :=
          mul_le_mul_of_nonneg_left hinf_le (norm_nonneg _)
  refine abs_sub_le_iff.mpr ⟨h1 hne₁ hK₁ hne₂ hK₂ hfin, ?_⟩
  rw [Metric.hausdorffDist_comm]
  exact h1 hne₂ hK₂ hne₁ hK₁ (by rwa [Metric.hausdorffEDist_comm])

private lemma supportFun_continuous {d : ℕ} {K : Set (MultiState d)} (hne : K.Nonempty)
    (hK : IsCompact K) : Continuous (supportFun K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : MultiState d)
  have hRb : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
    simpa [mem_closedBall, dist_zero_right] using hR hx
  have hR_nn : 0 ≤ R := by obtain ⟨x, hx⟩ := hne; exact (norm_nonneg x).trans (hRb x hx)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨max R 0 * Real.sqrt d, by positivity⟩)
    fun u v ↦ ?_).continuous
  rw [Real.dist_eq]
  have h1 : ∀ a b : Fin d → ℝ, supportFun K a - supportFun K b ≤
      R * ‖WithLp.toLp 2 (a - b)‖ := fun a b ↦ by
    obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_argmax hne hK a
    rw [supportFun_eq_of_mem_argmax hx₀ hmax]
    have hb := supportFun_le_of_mem hK b hx₀
    have hdiff : ⟪WithLp.toLp 2 a, x₀⟫ - ⟪WithLp.toLp 2 b, x₀⟫ =
        ⟪WithLp.toLp 2 (a - b), x₀⟫ := by rw [← inner_sub_left]; rfl
    calc ⟪WithLp.toLp 2 a, x₀⟫ - supportFun K b
        ≤ ⟪WithLp.toLp 2 (a - b), x₀⟫ := by linarith [hdiff]
      _ ≤ ‖WithLp.toLp 2 (a - b)‖ * ‖x₀‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖WithLp.toLp 2 (a - b)‖ * R := mul_le_mul_of_nonneg_left (hRb x₀ hx₀) (norm_nonneg _)
      _ = R * ‖WithLp.toLp 2 (a - b)‖ := mul_comm _ _
  have h_sub : |supportFun K u - supportFun K v| ≤ R * ‖WithLp.toLp 2 (u - v)‖ := by
    refine abs_sub_le_iff.mpr ⟨h1 u v, ?_⟩
    have hneg : ‖WithLp.toLp 2 (v - u)‖ = ‖WithLp.toLp 2 (u - v)‖ := by
      have : WithLp.toLp 2 (v - u) = -WithLp.toLp 2 (u - v) := by ext i; simp
      rw [this, norm_neg]
    exact (h1 v u).trans_eq (by rw [hneg])
  have hnorm_le : ‖WithLp.toLp 2 (u - v)‖ ≤ Real.sqrt d * dist u v := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin d, ((u - v) i) ^ 2 ≤ (d : ℝ) * (dist u v) ^ 2 := by
      calc ∑ i : Fin d, ((u - v) i) ^ 2
          ≤ ∑ _i : Fin d, (dist u v) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |u i - v i| ≤ dist u v := by rw [← Real.dist_eq]; exact dist_le_pi_dist u v i
            rw [← sq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg dist_nonneg] using hi)
        _ = (d : ℝ) * (dist u v) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ((u - v) i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * (dist u v) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * dist u v := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]
  calc |supportFun K u - supportFun K v|
      ≤ R * (Real.sqrt d * dist u v) := h_sub.trans (mul_le_mul_of_nonneg_left hnorm_le hR_nn)
    _ = max R 0 * Real.sqrt d * dist u v := by rw [max_eq_left hR_nn]; ring

private lemma integrable_norm_sq_stdGaussianPi (d : ℕ) :
    Integrable (fun v : Fin d → ℝ ↦ ‖WithLp.toLp 2 v‖ ^ 2) (stdGaussianPi d) ∧
      ∫ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 ∂(stdGaussianPi d) = (d : ℝ) := by
  have h1_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1_val : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    have hmean : ∫ x : ℝ, id x ∂(gaussianReal 0 1) = 0 := by
      simp [integral_id_gaussianReal]
    rw [variance_eq_integral aemeasurable_id, hmean] at hvar
    simpa using hvar
  have hi_int : ∀ i : Fin d, Integrable (fun v : Fin d → ℝ ↦ (v i) ^ 2) (stdGaussianPi d) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)
      |>.integrable_comp_of_integrable h1_int
  have hi_val : ∀ i : Fin d, ∫ v : Fin d → ℝ, (v i) ^ 2 ∂(stdGaussianPi d) = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have h := integral_map (μ := stdGaussianPi d) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable
    rw [show (stdGaussianPi d).map (Function.eval i) = gaussianReal 0 1 from hmp.map_eq] at h
    exact h.symm.trans h1_val
  have heq : (fun v : Fin d → ℝ ↦ ‖WithLp.toLp 2 v‖ ^ 2) = fun v ↦ ∑ i : Fin d, (v i) ^ 2 := by
    ext v; exact EuclideanSpace.real_norm_sq_eq _
  rw [heq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hi_int i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
  simp [hi_val]

private lemma integrable_supportFun_smul {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) :
    Integrable (fun v : Fin d → ℝ ↦ supportFun K v • WithLp.toLp 2 v) (stdGaussianPi d) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : MultiState d)
  have hRb : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
    simpa [mem_closedBall, dist_zero_right] using hR hx
  have hR_nn : 0 ≤ R := by obtain ⟨x, hx⟩ := hne; exact (norm_nonneg x).trans (hRb x hx)
  have hcont : Continuous (fun v : Fin d → ℝ ↦ supportFun K v • WithLp.toLp 2 v) :=
    (supportFun_continuous hne hK).smul (continuous_toLp_multi d)
  refine ((integrable_norm_sq_stdGaussianPi d).1.const_mul R).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |supportFun K v| * ‖WithLp.toLp 2 v‖
      ≤ (R * ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 v‖ :=
        mul_le_mul_of_nonneg_right (abs_supportFun_le_of_bound hne hK hRb v) (norm_nonneg _)
    _ = R * ‖WithLp.toLp 2 v‖ ^ 2 := by ring

/-- **Gaussian Steiner point** of a compact convex subset `K ⊆ MultiState d`:
`∫ v, supportFun K v • (WithLp.toLp 2 v) ∂(stdGaussianPi d)`. -/
def gaussianSteinerPoint {d : ℕ} (K : Set (MultiState d)) : MultiState d :=
  ∫ v : Fin d → ℝ, supportFun K v • WithLp.toLp 2 v ∂(stdGaussianPi d)

/-- **Lipschitz continuity in Hausdorff distance:** the Gaussian Steiner point is `d`-Lipschitz
with respect to `Metric.hausdorffDist` on nonempty compact subsets of `MultiState d`. -/
theorem norm_gaussianSteinerPoint_sub_le {d : ℕ} {K₁ K₂ : Set (MultiState d)}
    (hne₁ : K₁.Nonempty) (hK₁ : IsCompact K₁) (hne₂ : K₂.Nonempty) (hK₂ : IsCompact K₂) :
    ‖gaussianSteinerPoint K₁ - gaussianSteinerPoint K₂‖ ≤
      (d : ℝ) * Metric.hausdorffDist K₁ K₂ := by
  unfold gaussianSteinerPoint
  rw [← integral_sub (integrable_supportFun_smul hne₁ hK₁) (integrable_supportFun_smul hne₂ hK₂)]
  have hsq := integrable_norm_sq_stdGaussianPi d
  calc ‖∫ v, (supportFun K₁ v • WithLp.toLp 2 v - supportFun K₂ v • WithLp.toLp 2 v)
          ∂(stdGaussianPi d)‖
      ≤ ∫ v, ‖supportFun K₁ v • WithLp.toLp 2 v - supportFun K₂ v • WithLp.toLp 2 v‖
          ∂(stdGaussianPi d) := norm_integral_le_integral_norm _
    _ ≤ ∫ v, ‖WithLp.toLp 2 v‖ ^ 2 * Metric.hausdorffDist K₁ K₂ ∂(stdGaussianPi d) := by
        refine integral_mono
          (((integrable_supportFun_smul hne₁ hK₁).sub
            (integrable_supportFun_smul hne₂ hK₂)).norm)
          (hsq.1.mul_const _) fun v ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |supportFun K₁ v - supportFun K₂ v| * ‖WithLp.toLp 2 v‖
            ≤ (‖WithLp.toLp 2 v‖ * Metric.hausdorffDist K₁ K₂) * ‖WithLp.toLp 2 v‖ :=
              mul_le_mul_of_nonneg_right
                (abs_supportFun_sub_le_hausdorff hne₁ hK₁ hne₂ hK₂ v) (norm_nonneg _)
          _ = ‖WithLp.toLp 2 v‖ ^ 2 * Metric.hausdorffDist K₁ K₂ := by ring
    _ = (∫ v, ‖WithLp.toLp 2 v‖ ^ 2 ∂(stdGaussianPi d)) * Metric.hausdorffDist K₁ K₂ :=
        integral_mul_const _ _
    _ = (d : ℝ) * Metric.hausdorffDist K₁ K₂ := by rw [hsq.2]

end SupportAndGaussian

section GaussianIBP

/-- 1D Gaussian integration by parts for a continuous function with a bounded measurable right
derivative everywhere and linear growth:
`∫ t, f' t ∂(gaussianReal 0 1) = ∫ t, t * f t ∂(gaussianReal 0 1)`. -/
private lemma gaussianReal_ibp_of_hasDerivRight {f f' : ℝ → ℝ} {R : ℝ} (hR_nn : 0 ≤ R)
    (hf_cont : Continuous f)
    (hf_deriv : ∀ t : ℝ, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf'_meas : Measurable f')
    (hf'_bnd : ∀ t : ℝ, |f' t| ≤ R)
    (hf_growth : ∀ t : ℝ, |f t| ≤ |f 0| + R * |t|) :
    ∫ t : ℝ, f' t ∂(gaussianReal 0 1) = ∫ t : ℝ, t * f t ∂(gaussianReal 0 1) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hφ_eq : ∀ t : ℝ, φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := fun t ↦ by
    simp [φ, gaussianPDFReal]
  have hφ_cont : Continuous φ := by
    have : φ = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := funext hφ_eq
    rw [this]; fun_prop
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ by rw [hφ_eq]; positivity
  have h_int_eq : ∀ g : ℝ → ℝ, ∫ t, g t ∂(gaussianReal 0 1) = ∫ t, g t * φ t ∂volume := fun g ↦ by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [smul_eq_mul, toReal_gaussianPDF, φ]; ring)
  rw [h_int_eq f', h_int_eq (fun t ↦ t * f t)]
  have hftc : ∀ t : ℝ, f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := fun t ↦ by
    have h_on : ∀ a b : ℝ, IntegrableOn f' (Ioc a b) volume := fun a b ↦
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hf'_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ by
          simpa [Real.norm_eq_abs] using hf'_bnd s)
    have h_ii : IntervalIntegrable f' volume 0 t := ⟨h_on 0 t, h_on t 0⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont.continuousOn
      (fun s _ ↦ hf_deriv s) h_ii
    linarith
  have hφ_int : Integrable φ volume := by
    have : φ = fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; rw [hφ_eq]; ring_nf
    rw [this]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have htφ_int : Integrable (fun t : ℝ ↦ t * φ t) volume := by
    have hdom := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * 2)
    refine hdom.mono' (continuous_id.mul hφ_cont).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t), hφ_eq]
    have h1 : |t| ≤ 2 * Real.exp (t ^ 2 / 4) := by
      have he : t ^ 2 / 4 + 1 ≤ Real.exp (t ^ 2 / 4) := Real.add_one_le_exp _
      nlinarith [sq_nonneg (|t| - 2), sq_abs t]
    calc |t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
        ≤ (2 * Real.exp (t ^ 2 / 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * 2 * (Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2) / 2)) := by
          ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have ht2_int : Integrable (fun t : ℝ ↦ t ^ 2 * φ t) volume := by
    have hdom := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * 4)
    refine hdom.mono' ((continuous_pow 2).mul hφ_cont).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (hφ_nn t), hφ_eq]
    have h1 : t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4) := by
      have he : t ^ 2 / 4 + 1 ≤ Real.exp (t ^ 2 / 4) := Real.add_one_le_exp _
      linarith
    calc t ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
        ≤ (4 * Real.exp (t ^ 2 / 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * 4 * (Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2) / 2)) := by
          ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have htφ_zero : ∫ t : ℝ, t * φ t ∂volume = 0 := by
    have hodd := integral_neg_eq_self (fun t : ℝ ↦ t * φ t) volume
    have heq_neg : (fun t : ℝ ↦ (-t) * φ (-t)) = fun t ↦ -(t * φ t) := by
      ext t; simp [hφ_eq]
    rw [heq_neg, integral_neg] at hodd
    linarith
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-t * φ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      convert this using 1; ring
    have h3 := ((Real.hasDerivAt_exp _).comp t h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h3 using 1
    · ext x; exact hφ_eq x
    · rw [hφ_eq]; ring
  have hφ_tendsto_top : Tendsto φ atTop (𝓝 0) := by
    have : φ = fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := funext hφ_eq
    rw [this]
    have h_arg : Tendsto (fun t : ℝ ↦ -(t ^ 2) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id))
        |>.atBot_div_const (by norm_num : (0 : ℝ) < 2)
    simpa using (Real.tendsto_exp_atBot.comp h_arg).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have h_tail_pos : ∀ s : ℝ, ∫ t in Ioi s, t * φ t ∂volume = φ s := fun s ↦ by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t ↦ -φ t) (f' := fun t ↦ t * φ t)
      (hφ_deriv s).neg.continuousAt.continuousWithinAt
      (fun t _ ↦ by convert (hφ_deriv t).neg using 1; ring)
      htφ_int.integrableOn (by simpa using hφ_tendsto_top.neg)
    linarith
  have h_tail_neg : ∀ s : ℝ, ∫ t in Iic s, t * φ t ∂volume = -φ s := fun s ↦ by
    have h_union : (∫ t in Iic s, t * φ t ∂volume) + ∫ t in Ioi s, t * φ t ∂volume =
        ∫ t, t * φ t ∂volume := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        htφ_int.integrableOn htφ_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    linarith [h_tail_pos s, htφ_zero]
  have h_tri_int : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S →
      (∀ t : ℝ, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ |t| ∧ {s | (t, s) ∈ S} ⊆ Ico a b) →
      Integrable (S.indicator fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) (volume.prod volume) := by
    intro S hS hslice
    have h_m : Measurable (S.indicator fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) :=
      ((hf'_meas.comp measurable_snd).mul (measurable_fst.mul (hφ_cont.measurable.comp
        measurable_fst))).indicator hS
    refine integrable_prod_iff h_m.aestronglyMeasurable |>.mpr ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · obtain ⟨a, b, _, _, hsub⟩ := hslice t
      have hdom : Integrable ((Ico a b).indicator fun _ : ℝ ↦ R * (|t| * φ t)) volume :=
        (integrable_indicator_iff measurableSet_Ico).mpr
          (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      refine hdom.mono' (h_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)
      by_cases hs : (t, s) ∈ S
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs), Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_nonneg (hφ_nn t)]
        exact mul_le_mul_of_nonneg_right (hf'_bnd s) (mul_nonneg (abs_nonneg t) (hφ_nn t))
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact Set.indicator_nonneg
          (fun _ _ ↦ mul_nonneg hR_nn (mul_nonneg (abs_nonneg t) (hφ_nn t))) s
    · have hnorm_meas : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ s : ℝ, ‖S.indicator (fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) (t, s)‖
            ∂volume) volume :=
        h_m.aestronglyMeasurable.norm.integral_prod_right'
      refine (ht2_int.const_mul R).mono' hnorm_meas (ae_of_all _ fun t ↦ ?_)
      obtain ⟨a, b, hab, hlen, hsub⟩ := hslice t
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hdom : Integrable ((Ico a b).indicator fun _ : ℝ ↦ R * (|t| * φ t)) volume :=
        (integrable_indicator_iff measurableSet_Ico).mpr
          (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      have h_pt : ∀ s : ℝ, ‖S.indicator (fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) (t, s)‖ ≤
          (Ico a b).indicator (fun _ : ℝ ↦ R * (|t| * φ t)) s := fun s ↦ by
        by_cases hs : (t, s) ∈ S
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs), Real.norm_eq_abs, abs_mul,
            abs_mul, abs_of_nonneg (hφ_nn t)]
          exact mul_le_mul_of_nonneg_right (hf'_bnd s) (mul_nonneg (abs_nonneg t) (hφ_nn t))
        · rw [Set.indicator_of_notMem hs, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦
            mul_nonneg hR_nn (mul_nonneg (abs_nonneg t) (hφ_nn t))) s
      have h_lhs_int : Integrable
          (fun s : ℝ ↦ ‖S.indicator (fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) (t, s)‖) volume :=
        hdom.mono' (h_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.norm
          (ae_of_all _ fun s ↦ by rw [norm_norm]; exact h_pt s)
      calc ∫ s : ℝ, ‖S.indicator (fun p : ℝ × ℝ ↦ f' p.2 * (p.1 * φ p.1)) (t, s)‖ ∂volume
          ≤ ∫ s : ℝ, (Ico a b).indicator (fun _ : ℝ ↦ R * (|t| * φ t)) s ∂volume :=
            integral_mono h_lhs_int hdom h_pt
        _ = (b - a) * (R * (|t| * φ t)) := by
            rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
              Real.volume_real_Ico_of_le hab]
        _ ≤ |t| * (R * (|t| * φ t)) :=
            mul_le_mul_of_nonneg_right hlen (mul_nonneg hR_nn (mul_nonneg (abs_nonneg t) (hφ_nn t)))
        _ = R * (t ^ 2 * φ t) := by
            rw [show |t| * (R * (|t| * φ t)) = R * (|t| ^ 2 * φ t) by ring, sq_abs]
  let Spos : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < p.1}
  let Sneg : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 < 0}
  have hSpos : MeasurableSet Spos :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hSneg : MeasurableSet Sneg :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hpos_int := h_tri_int Spos hSpos fun t ↦ by
    by_cases ht : 0 ≤ t
    · exact ⟨0, t, ht, by rw [sub_zero, abs_of_nonneg ht], fun s hs ↦ hs⟩
    · exact ⟨0, 0, le_rfl, by simp [abs_nonneg], fun s hs ↦ by linarith [hs.1, hs.2]⟩
  have hneg_int := h_tri_int Sneg hSneg fun t ↦ by
    by_cases ht : t ≤ 0
    · exact ⟨t, 0, ht, by rw [zero_sub, abs_of_nonpos ht], fun s hs ↦ hs⟩
    · exact ⟨0, 0, le_rfl, by simp [abs_nonneg], fun s hs ↦ by linarith [hs.1, hs.2]⟩
  have hswap_pos : ∫ t in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume =
      ∫ s in Ici (0 : ℝ), f' s * φ s ∂volume := by
    have hL : ∫ t : ℝ, (∫ s : ℝ, Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume)
          ∂volume = ∫ t in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume := by
      have heq_t : ∀ t : ℝ,
          ∫ s : ℝ, Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume =
          (Ioi (0 : ℝ)).indicator (fun t ↦ (∫ s in (0 : ℝ)..t, f' s) * (t * φ t)) t := by
        intro t
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
          have h1 : (fun s : ℝ ↦ Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) =
              (Ico 0 t).indicator (fun s ↦ f' s * (t * φ t)) := by
            ext s; simp only [Set.indicator_apply, Spos, mem_ofPred_eq, mem_Ico]
          rw [h1, integral_indicator measurableSet_Ico, integral_mul_const,
            integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
        · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
          have h1 : (fun s : ℝ ↦ Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) = 0 := by
            ext s
            exact Set.indicator_of_notMem (show (t, s) ∉ Spos from fun ⟨h0, hlt⟩ ↦ by linarith) _
          rw [h1, Pi.zero_def, integral_zero]
      simp_rw [heq_t]
      exact integral_indicator measurableSet_Ioi
    have hR : ∫ s : ℝ, (∫ t : ℝ, Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume)
          ∂volume = ∫ s in Ici (0 : ℝ), f' s * φ s ∂volume := by
      have heq_s : ∀ s : ℝ,
          ∫ t : ℝ, Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume =
          (Ici (0 : ℝ)).indicator (fun s ↦ f' s * φ s) s := by
        intro s
        by_cases hs : 0 ≤ s
        · rw [Set.indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs)]
          have h1 : (fun t : ℝ ↦ Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) =
              (Ioi s).indicator (fun t ↦ f' s * (t * φ t)) := by
            ext t; simp only [Set.indicator_apply, Spos, mem_ofPred_eq, mem_Ioi, hs, true_and]
          rw [h1, integral_indicator measurableSet_Ioi, integral_const_mul, h_tail_pos s]
        · rw [Set.indicator_of_notMem (show s ∉ Ici (0 : ℝ) from hs)]
          have h1 : (fun t : ℝ ↦ Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) = 0 := by
            ext t
            exact Set.indicator_of_notMem (show (t, s) ∉ Spos from fun ⟨h0, _⟩ ↦ hs h0) _
          rw [h1, Pi.zero_def, integral_zero]
      simp_rw [heq_s]
      exact integral_indicator measurableSet_Ici
    rw [← hL, ← hR]
    exact integral_integral_swap
      (f := fun t s ↦ Spos.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) hpos_int
  have hswap_neg : ∫ t in Iio (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume =
      ∫ s in Iio (0 : ℝ), f' s * φ s ∂volume := by
    have hL : ∫ t : ℝ, (∫ s : ℝ, Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume)
          ∂volume = -(∫ t in Iio (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume) := by
      have heq_t : ∀ t : ℝ,
          ∫ s : ℝ, Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume =
          -((Iio (0 : ℝ)).indicator (fun t ↦ (∫ s in (0 : ℝ)..t, f' s) * (t * φ t)) t) := by
        intro t
        by_cases ht : t < 0
        · rw [Set.indicator_of_mem (show t ∈ Iio (0 : ℝ) from ht)]
          have h1 : (fun s : ℝ ↦ Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) =
              (Ico t 0).indicator (fun s ↦ f' s * (t * φ t)) := by
            ext s; simp only [Set.indicator_apply, Sneg, mem_ofPred_eq, mem_Ico]
          rw [h1, integral_indicator measurableSet_Ico, integral_mul_const,
            integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
            intervalIntegral.integral_symm 0 t]
          ring
        · rw [Set.indicator_of_notMem (show t ∉ Iio (0 : ℝ) from ht), neg_zero]
          have h1 : (fun s : ℝ ↦ Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) = 0 := by
            ext s
            exact Set.indicator_of_notMem (show (t, s) ∉ Sneg from fun ⟨hle, hlt⟩ ↦ by linarith) _
          rw [h1, Pi.zero_def, integral_zero]
      simp_rw [heq_t]
      rw [integral_neg, integral_indicator measurableSet_Iio]
    have hR : ∫ s : ℝ, (∫ t : ℝ, Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume)
          ∂volume = -(∫ s in Iio (0 : ℝ), f' s * φ s ∂volume) := by
      have heq_s : ∀ s : ℝ,
          ∫ t : ℝ, Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s) ∂volume =
          -((Iio (0 : ℝ)).indicator (fun s ↦ f' s * φ s) s) := by
        intro s
        by_cases hs : s < 0
        · rw [Set.indicator_of_mem (show s ∈ Iio (0 : ℝ) from hs)]
          have h1 : (fun t : ℝ ↦ Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) =
              (Iic s).indicator (fun t ↦ f' s * (t * φ t)) := by
            ext t; simp only [Set.indicator_apply, Sneg, mem_ofPred_eq, mem_Iic, hs, and_true]
          rw [h1, integral_indicator measurableSet_Iic, integral_const_mul, h_tail_neg s]
          ring
        · rw [Set.indicator_of_notMem (show s ∉ Iio (0 : ℝ) from hs), neg_zero]
          have h1 : (fun t : ℝ ↦ Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) = 0 := by
            ext t
            exact Set.indicator_of_notMem (show (t, s) ∉ Sneg from fun ⟨_, hlt⟩ ↦ hs hlt) _
          rw [h1, Pi.zero_def, integral_zero]
      simp_rw [heq_s]
      rw [integral_neg, integral_indicator measurableSet_Iio]
    have h := integral_integral_swap
      (f := fun t s ↦ Sneg.indicator (fun p ↦ f' p.2 * (p.1 * φ p.1)) (t, s)) hneg_int
    rw [hL, hR] at h
    linarith
  have hf'_φ_int : Integrable (fun s : ℝ ↦ f' s * φ s) volume :=
    (hφ_int.const_mul R).mono' (hf'_meas.mul hφ_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn s)]
        exact mul_le_mul_of_nonneg_right (hf'_bnd s) (hφ_nn s))
  have h_diff_int : Integrable (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f' s) * (t * φ t)) volume := by
    have heq_f : (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f' s) * (t * φ t)) =
        fun t ↦ (f t - f 0) * (t * φ t) := by
      ext t; rw [show ∫ s in (0 : ℝ)..t, f' s = f t - f 0 by linarith [hftc t]]
    rw [heq_f]
    refine ((htφ_int.norm.const_mul (2 * |f 0|)).add (ht2_int.const_mul R)).mono'
      ((hf_cont.sub continuous_const).mul (continuous_id.mul hφ_cont)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ_nn t)]
        have hsub : |f t - f 0| ≤ 2 * |f 0| + R * |t| := by
          linarith [abs_sub (f t) (f 0), hf_growth t]
        calc |f t - f 0| * (|t| * φ t)
            ≤ (2 * |f 0| + R * |t|) * (|t| * φ t) :=
              mul_le_mul_of_nonneg_right hsub (mul_nonneg (abs_nonneg t) (hφ_nn t))
          _ = 2 * |f 0| * ‖t * φ t‖ + R * (t ^ 2 * φ t) := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t), ← sq_abs t]; ring)
  have h_lhs : ∫ s : ℝ, f' s * φ s ∂volume =
      ∫ t : ℝ, (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume := by
    have hsplit_s : ∫ s : ℝ, f' s * φ s ∂volume =
        (∫ s in Iio (0 : ℝ), f' s * φ s ∂volume) + ∫ s in Ici (0 : ℝ), f' s * φ s ∂volume := by
      rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
        hf'_φ_int.integrableOn hf'_φ_int.integrableOn, Set.Iio_union_Ici, setIntegral_univ]
    have hsplit_t : ∫ t : ℝ, (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume =
        (∫ t in Iio (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume) +
        ∫ t in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume := by
      rw [← integral_Iic_eq_integral_Iio,
        ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          h_diff_int.integrableOn h_diff_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    linarith [hswap_pos, hswap_neg]
  have h_rhs : ∫ t : ℝ, t * f t * φ t ∂volume =
      ∫ t : ℝ, (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) ∂volume := by
    have heq : (fun t : ℝ ↦ t * f t * φ t) =
        fun t ↦ f 0 * (t * φ t) + (∫ s in (0 : ℝ)..t, f' s) * (t * φ t) := by
      ext t; rw [hftc t]; ring
    rw [heq, integral_add (htφ_int.const_mul (f 0)) h_diff_int, integral_const_mul, htφ_zero,
      mul_zero, zero_add]
  linarith

end GaussianIBP

section SteinerMembership

private def argmaxSupp {d : ℕ} (K : Set (MultiState d)) (v : Fin d → ℝ) : Set (MultiState d) :=
  {x ∈ K | ⟪WithLp.toLp 2 v, x⟫ = supportFun K v}

private lemma argmaxSupp_nonempty_compact {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (v : Fin d → ℝ) :
    (argmaxSupp K v).Nonempty ∧ IsCompact (argmaxSupp K v) := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_argmax hne hK v
  exact ⟨⟨x₀, hx₀, (supportFun_eq_of_mem_argmax hx₀ hmax).symm⟩,
    hK.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)⟩

private def rightDerivSupp {d : ℕ} (K : Set (MultiState d)) (i : Fin d) (v : Fin d → ℝ) : ℝ :=
  sSup ((fun x : MultiState d ↦ x i) '' argmaxSupp K v)

private lemma rightDerivSupp_attained {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) (v : Fin d → ℝ) :
    ∃ x ∈ argmaxSupp K v, x i = rightDerivSupp K i v := by
  obtain ⟨hneA, hcompA⟩ := argmaxSupp_nonempty_compact hne hK v
  obtain ⟨x₀, hx₀, hmax⟩ := hcompA.exists_isMaxOn hneA
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn
  exact ⟨x₀, hx₀, (IsGreatest.csSup_eq (s := (fun x : MultiState d ↦ x i) '' argmaxSupp K v)
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩).symm⟩

private lemma abs_rightDerivSupp_le {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (i : Fin d) (v : Fin d → ℝ) :
    |rightDerivSupp K i v| ≤ R := by
  obtain ⟨x₀, hx₀, hxi⟩ := rightDerivSupp_attained hne hK i v
  rw [← hxi]
  exact (PiLp.norm_apply_le x₀ i).trans (hR x₀ hx₀.1)

private lemma inner_update_sub {d : ℕ} (v : Fin d → ℝ) (i : Fin d) (u w : ℝ) (x : MultiState d) :
    ⟪WithLp.toLp 2 (Function.update v i u), x⟫ -
      ⟪WithLp.toLp 2 (Function.update v i w), x⟫ = (u - w) * x i := by
  rw [← inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, PiLp.sub_apply]
  have hterm : ∀ j : Fin d, x j * ((Function.update v i u) j - (Function.update v i w) j) =
      if j = i then (u - w) * x i else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [mul_comm]
    · simp [hj]
  simp_rw [hterm]; simp

private lemma rightDerivSupp_mono_coord {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) (v : Fin d → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    rightDerivSupp K i (Function.update v i t₁) ≤
      rightDerivSupp K i (Function.update v i t₂) := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨x₁, hx₁, hxi₁⟩ := rightDerivSupp_attained hne hK i (Function.update v i t₁)
    obtain ⟨x₂, hx₂, hxi₂⟩ := rightDerivSupp_attained hne hK i (Function.update v i t₂)
    have hle1 : ⟪WithLp.toLp 2 (Function.update v i t₁), x₂⟫ ≤
        ⟪WithLp.toLp 2 (Function.update v i t₁), x₁⟫ := by
      rw [hx₁.2]; exact supportFun_le_of_mem hK _ hx₂.1
    have hle2 : ⟪WithLp.toLp 2 (Function.update v i t₂), x₁⟫ ≤
        ⟪WithLp.toLp 2 (Function.update v i t₂), x₂⟫ := by
      rw [hx₂.2]; exact supportFun_le_of_mem hK _ hx₁.1
    have hpos : 0 ≤ (t₂ - t₁) * (x₂ i - x₁ i) := by
      linarith [inner_update_sub v i t₂ t₁ x₂, inner_update_sub v i t₂ t₁ x₁]
    have hxle : 0 ≤ x₂ i - x₁ i := nonneg_of_mul_nonneg_right hpos (sub_pos.mpr hlt)
    linarith

private lemma rightDerivSupp_rightContinuous {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, t < s → s < t + δ →
      rightDerivSupp K i (Function.update v i s) <
        rightDerivSupp K i (Function.update v i t) + ε := by
  intro ε hε
  by_contra hbad
  push Not at hbad
  choose s hs_gt hs_lt hs_ge using fun n : ℕ ↦ hbad ((n + 1 : ℝ)⁻¹) (by positivity)
  choose x hx_mem hx_i using
    fun n : ℕ ↦ rightDerivSupp_attained hne hK i (Function.update v i (s n))
  obtain ⟨x₀, hx₀_K, φ, hφ_mono, hx_tend⟩ := hK.tendsto_subseq fun n ↦ (hx_mem n).1
  have hs_tend : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h0 : Tendsto (fun n : ℕ ↦ (φ n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ 1
              (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
        simpa using tendsto_const_nhds.add h0)
      (fun n ↦ (hs_gt (φ n)).le) (fun n ↦ (hs_lt (φ n)).le)
  have hu_pi : Tendsto (fun n ↦ Function.update v i (s (φ n)))
      atTop (𝓝 (Function.update v i t)) := by
    rw [tendsto_pi_nhds]; intro j
    by_cases hj : j = i
    · subst hj; simpa using hs_tend
    · simp [hj]
  have h_inner_tend : Tendsto (fun n ↦ ⟪WithLp.toLp 2 (Function.update v i (s (φ n))), x (φ n)⟫)
      atTop (𝓝 ⟪WithLp.toLp 2 (Function.update v i t), x₀⟫) :=
    (((continuous_toLp_multi d).continuousAt.tendsto).comp hu_pi).inner hx_tend
  have h_supp_tend : Tendsto (fun n ↦ supportFun K (Function.update v i (s (φ n))))
      atTop (𝓝 (supportFun K (Function.update v i t))) :=
    ((supportFun_continuous hne hK).continuousAt.tendsto).comp hu_pi
  have hx₀_arg : x₀ ∈ argmaxSupp K (Function.update v i t) :=
    ⟨hx₀_K, tendsto_nhds_unique h_inner_tend
      (h_supp_tend.congr fun n ↦ (hx_mem (φ n)).2.symm)⟩
  have hx₀_le : x₀ i ≤ rightDerivSupp K i (Function.update v i t) := by
    obtain ⟨_, hcompA⟩ := argmaxSupp_nonempty_compact hne hK (Function.update v i t)
    exact le_csSup (hcompA.image (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).bddAbove
      ⟨x₀, hx₀_arg, rfl⟩
  have hxi_tend : Tendsto (fun n ↦ x (φ n) i) atTop (𝓝 (x₀ i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hx_tend
  have hx₀_ge : rightDerivSupp K i (Function.update v i t) + ε ≤ x₀ i :=
    ge_of_tendsto hxi_tend (Eventually.of_forall fun n ↦ by rw [hx_i (φ n)]; exact hs_ge (φ n))
  linarith

private lemma hasDerivWithinAt_supportFun_right {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ supportFun K (Function.update v i s))
      (rightDerivSupp K i (Function.update v i t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := rightDerivSupp_rightContinuous hne hK i v t ε hε
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t hδ_pos)),
    nhdsWithin_mono t Set.sdiff_subset self_mem_nhdsWithin] with s hs_lt hs_gt
  rw [slope_def_field, Real.dist_eq]
  have hts_pos : 0 < s - t := sub_pos.mpr hs_gt
  obtain ⟨xt, hxt, hxti⟩ := rightDerivSupp_attained hne hK i (Function.update v i t)
  obtain ⟨xs, hxs, hxsi⟩ := rightDerivSupp_attained hne hK i (Function.update v i s)
  have h_lo : rightDerivSupp K i (Function.update v i t) ≤
      (supportFun K (Function.update v i s) - supportFun K (Function.update v i t)) / (s - t) := by
    rw [le_div_iff₀ hts_pos]
    have d1 := inner_update_sub v i s t xt
    have h1 := supportFun_le_of_mem hK (Function.update v i s) hxt.1
    rw [← hxti]; nlinarith [hxt.2]
  have h_hi : (supportFun K (Function.update v i s) - supportFun K (Function.update v i t)) /
      (s - t) ≤ rightDerivSupp K i (Function.update v i s) := by
    rw [div_le_iff₀ hts_pos]
    have d2 := inner_update_sub v i s t xs
    have h2 := supportFun_le_of_mem hK (Function.update v i t) hxs.1
    rw [← hxsi]; nlinarith [hxs.2]
  have h_ub := hδ s hs_gt hs_lt
  rw [abs_lt]; constructor <;> linarith

private lemma rightDerivSupp_measurable {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) :
    Measurable (rightDerivSupp K i) := by
  let g : ℕ → (Fin d → ℝ) → ℝ := fun n v ↦
    ((n + 1 : ℝ)) * (supportFun K (Function.update v i (v i + (n + 1 : ℝ)⁻¹)) - supportFun K v)
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    continuous_const.mul ((supportFun_continuous hne hK).comp (continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hj]; exact continuous_apply j)
      |>.sub (supportFun_continuous hne hK))
  have hg_tend : ∀ v : Fin d → ℝ, Tendsto (fun n ↦ g n v) atTop (𝓝 (rightDerivSupp K i v)) := by
    intro v
    have hderiv := hasDerivWithinAt_supportFun_right hne hK i v (v i)
    rw [Function.update_eq_self, hasDerivWithinAt_iff_tendsto_slope] at hderiv
    have hseq : Tendsto (fun n : ℕ ↦ v i + (n + 1 : ℝ)⁻¹) atTop (𝓝[Ioi (v i) \ {v i}] (v i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
              tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add this)
        (Eventually.of_forall fun n ↦ ⟨lt_add_of_pos_right _ (by positivity),
          (lt_add_of_pos_right _ (by positivity)).ne'⟩)
    refine (hderiv.comp hseq).congr fun n ↦ ?_
    simp only [Function.comp_apply, slope_def_field, Function.update_eq_self, g]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [add_sub_cancel_left, div_inv_eq_mul, mul_comm]
  exact measurable_of_tendsto_metrizable (fun n ↦ (hg_cont n).measurable)
    (tendsto_pi_nhds.mpr hg_tend)

private lemma argmaxSupp_coord_eq_of_continuousAt {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (i : Fin d) (v : Fin d → ℝ)
    (hcont : ContinuousAt (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t)) (v i))
    {x : MultiState d} (hx : x ∈ argmaxSupp K v) :
    x i = rightDerivSupp K i v := by
  have h_le : x i ≤ rightDerivSupp K i v := by
    obtain ⟨_, hcompA⟩ := argmaxSupp_nonempty_compact hne hK v
    exact le_csSup (hcompA.image (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).bddAbove
      ⟨x, hx, rfl⟩
  have h_ge : ∀ s : ℝ, s < v i → rightDerivSupp K i (Function.update v i s) ≤ x i := by
    intro s hs
    obtain ⟨xs, hxs, hxsi⟩ := rightDerivSupp_attained hne hK i (Function.update v i s)
    have h1 := supportFun_le_of_mem hK (Function.update v i s) hx.1
    have h2 := supportFun_le_of_mem hK v hxs.1
    have d1 := inner_update_sub v i (v i) s x
    have d2 := inner_update_sub v i (v i) s xs
    rw [Function.update_eq_self] at d1 d2
    have hprod : 0 ≤ (v i - s) * (x i - xs i) := by linarith [hx.2, hxs.2]
    linarith [nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hs)]
  have h0 : Tendsto (fun n : ℕ ↦ v i - (n + 1 : ℝ)⁻¹) atTop (𝓝 (v i)) := by
    have : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub this
  have htend : Tendsto (fun n : ℕ ↦ rightDerivSupp K i (Function.update v i (v i - (n + 1 : ℝ)⁻¹)))
      atTop (𝓝 (rightDerivSupp K i v)) :=
    (show Tendsto ((fun t ↦ rightDerivSupp K i (Function.update v i t)) ∘
        fun n : ℕ ↦ v i - (n + 1 : ℝ)⁻¹) atTop (𝓝 (rightDerivSupp K i v)) by
      simpa [Function.update_eq_self] using hcont.tendsto.comp h0)
  linarith [le_of_tendsto htend
    (Eventually.of_forall fun n ↦ h_ge _ (sub_lt_self _ (by positivity)))]

/-- **Membership of the Gaussian Steiner point:** for every nonempty compact convex set
`K ⊆ MultiState d`, `gaussianSteinerPoint K ∈ K`. -/
theorem gaussianSteinerPoint_mem {d : ℕ} {K : Set (MultiState d)}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) :
    gaussianSteinerPoint K ∈ K := by
  cases d with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hne
    have : gaussianSteinerPoint K = x₀ := Subsingleton.elim _ _
    rwa [this]
  | succ n =>
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : MultiState (n + 1))
    have hRb : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
      simpa [mem_closedBall, dist_zero_right] using hR hx
    have hR_nn : 0 ≤ R := by obtain ⟨x, hx⟩ := hne; exact (norm_nonneg x).trans (hRb x hx)
    let xGrad : (Fin (n + 1) → ℝ) → MultiState (n + 1) := fun v ↦
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦ rightDerivSupp K i v)
    have hxGrad_meas : Measurable xGrad :=
      (continuous_toLp_multi (n + 1)).measurable.comp
        (Measurable.of_eval fun i ↦ rightDerivSupp_measurable hne hK i)
    have h_ae_coord : ∀ i : Fin (n + 1), ∀ᵐ v : Fin (n + 1) → ℝ ∂(stdGaussianPi (n + 1)),
        ContinuousAt (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t)) (v i) := by
      intro i
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e (stdGaussianPi (n + 1))
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i
      let S : Set (Fin (n + 1) → ℝ) :=
        {v | ContinuousAt (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t)) (v i)}
      have hS_meas : MeasurableSet S := by
        let lhs : (Fin (n + 1) → ℝ) → ℝ := rightDerivSupp K i
        let rhs : (Fin (n + 1) → ℝ) → ℝ := fun v ↦
          ⨆ q : ℚ, if (q : ℝ) < v i then rightDerivSupp K i (Function.update v i (q : ℝ))
            else -R - 1
        have h_eq : S = {v | lhs v = rhs v} := by
          ext v
          have hmono : Monotone (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t)) :=
            fun _ _ h12 ↦ rightDerivSupp_mono_coord hne hK i v h12
          have hbnd : ∀ t : ℝ, -R ≤ rightDerivSupp K i (Function.update v i t) ∧
              rightDerivSupp K i (Function.update v i t) ≤ R := fun t ↦
            abs_le.mp (abs_rightDerivSupp_le hne hK hRb i _)
          have h_bdd : BddAbove (Set.range fun q : ℚ ↦
              if (q : ℝ) < v i then rightDerivSupp K i (Function.update v i (q : ℝ))
              else -R - 1) := by
            refine ⟨R, ?_⟩
            rintro _ ⟨q, rfl⟩
            dsimp only
            by_cases hq : (q : ℝ) < v i
            · rw [ite_eq_left hq]; exact (hbnd _).2
            · rw [ite_eq_right hq]; linarith
          constructor
          · intro hc
            refine le_antisymm ?_ (ciSup_le fun q ↦ ?_)
            · by_contra hlt
              push Not at hlt
              have hc' : ContinuousAt (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t))
                  (v i) := hc
              obtain ⟨δ, hδ, hδc⟩ :=
                Metric.continuousAt_iff.mp hc' (lhs v - rhs v) (sub_pos.mpr hlt)
              obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (sub_lt_self (v i) hδ)
              have hc_q := hδc (show dist (q : ℝ) (v i) < δ by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [Real.dist_eq, Function.update_eq_self, abs_lt] at hc_q
              have hq_le : rightDerivSupp K i (Function.update v i (q : ℝ)) ≤ rhs v := by
                have hq_eq : rightDerivSupp K i (Function.update v i (q : ℝ)) =
                    (if (q : ℝ) < v i then rightDerivSupp K i (Function.update v i (q : ℝ))
                      else -R - 1) := by rw [ite_eq_left hq_lt]
                rw [hq_eq]
                exact le_ciSup h_bdd q
              linarith [show lhs v = rightDerivSupp K i v from rfl]
            · split_ifs with hq
              · simpa [lhs, Function.update_eq_self] using hmono hq.le
              · have := (hbnd (v i)).1; rw [Function.update_eq_self] at this; linarith
          · intro heq
            change ContinuousAt (fun t : ℝ ↦ rightDerivSupp K i (Function.update v i t)) (v i)
            refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
            let ε' : ℝ := min ε 1
            have hε' : 0 < ε' := lt_min hε one_pos
            obtain ⟨δ₂, hδ₂, hrc⟩ := rightDerivSupp_rightContinuous hne hK i v (v i) ε' hε'
            obtain ⟨q, hq_gt⟩ := exists_lt_of_lt_ciSup (by
              have : rhs v = lhs v := heq.symm
              linarith : lhs v - ε' < rhs v)
            have hq_lt : (q : ℝ) < v i := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hq_gt
              have := (hbnd (v i)).1; rw [Function.update_eq_self] at this
              linarith [min_le_right ε 1]
            simp only [hq_lt, ↓reduceIte] at hq_gt
            refine ⟨min (v i - (q : ℝ)) δ₂, lt_min (sub_pos.mpr hq_lt) hδ₂, fun s hs ↦ ?_⟩
            rw [Real.dist_eq] at hs ⊢
            rw [Function.update_eq_self]
            rw [abs_lt] at hs ⊢
            have hε'_le : ε' ≤ ε := min_le_left _ _
            by_cases hle : s ≤ v i
            · have h1 := hmono (show (q : ℝ) ≤ s by linarith [min_le_left (v i - (q : ℝ)) δ₂])
              change rightDerivSupp K i (Function.update v i (q : ℝ)) ≤
                rightDerivSupp K i (Function.update v i s) at h1
              have h2 : rightDerivSupp K i (Function.update v i s) ≤ lhs v := by
                simpa [lhs, Function.update_eq_self] using hmono hle
              exact ⟨by linarith, by linarith⟩
            · have hgt : v i < s := lt_of_not_ge hle
              have h1 : lhs v ≤ rightDerivSupp K i (Function.update v i s) := by
                simpa [lhs, Function.update_eq_self] using hmono hgt.le
              have h2 := hrc s hgt (by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)])
              rw [Function.update_eq_self] at h2
              exact ⟨by linarith, by linarith⟩
        rw [h_eq]
        refine measurableSet_eq_fun (rightDerivSupp_measurable hne hK i) ?_
        refine Measurable.iSup fun q ↦
          Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
            ((rightDerivSupp_measurable hne hK i).comp (Measurable.of_eval fun j ↦ by
              by_cases hj : j = i
              · subst hj; simp only [Function.update_self]; exact measurable_const
              · simp only [Function.update_of_ne hj]; exact measurable_pi_apply j))
            measurable_const
      have h_ins_ne : ∀ (t₁ t₂ : ℝ) (y : Fin n → ℝ) (j : Fin (n + 1)), j ≠ i →
          e.symm (t₁, y) j = e.symm (t₂, y) j := fun t₁ t₂ y j hj ↦ by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e]
      have h_pre : ∀ y : Fin n → ℝ, ∀ᵐ t : ℝ ∂(gaussianReal 0 1), e.symm (t, y) ∈ S := fun y ↦ by
        have hmono : Monotone (fun t : ℝ ↦ rightDerivSupp K i (e.symm (t, y))) := by
          intro t₁ t₂ h12
          have hupd : e.symm (t₂, y) = Function.update (e.symm (t₁, y)) i t₂ := by
            ext j; by_cases hj : j = i
            · subst hj; simp [e]
            · rw [Function.update_of_ne hj]; exact h_ins_ne t₂ t₁ y j hj
          change rightDerivSupp K i (e.symm (t₁, y)) ≤ rightDerivSupp K i (e.symm (t₂, y))
          rw [hupd]
          have hm := rightDerivSupp_mono_coord hne hK i (e.symm (t₁, y)) h12
          have hself : Function.update (e.symm (t₁, y)) i t₁ = e.symm (t₁, y) := by
            ext j; by_cases hj : j = i
            · subst hj; simp [e]
            · rw [Function.update_of_ne hj]
          rwa [hself] at hm
        have hnull : (gaussianReal 0 1)
            {t : ℝ | ¬ ContinuousAt (fun s : ℝ ↦ rightDerivSupp K i (e.symm (s, y))) t} = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
          exact withDensity_absolutelyContinuous _ _
            (hmono.countable_not_continuousAt.measure_zero volume)
        refine ae_iff.mpr ?_
        have h_eq : {t : ℝ | e.symm (t, y) ∉ S} =
            {t : ℝ | ¬ ContinuousAt (fun s : ℝ ↦ rightDerivSupp K i (e.symm (s, y))) t} := by
          ext t; simp only [S, mem_ofPred_eq, not_iff_not]
          have : (fun s : ℝ ↦ rightDerivSupp K i (Function.update (e.symm (t, y)) i s)) =
              fun s ↦ rightDerivSupp K i (e.symm (s, y)) := by
            ext s; congr 1; ext j; by_cases hj : j = i
            · subst hj; simp [e]
            · rw [Function.update_of_ne hj]; exact h_ins_ne t s y j hj
          rw [this]; simp [e]
        rw [h_eq]; exact hnull
      have hprod_ae : ∀ᵐ p : ℝ × (Fin n → ℝ)
          ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)),
          e.symm p ∈ S := by
        have hswap : ∀ᵐ p : (Fin n → ℝ) × ℝ
            ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod (gaussianReal 0 1)),
            e.symm p.swap ∈ S :=
          (Measure.ae_prod_iff_ae_ae (hS_meas.preimage
            (e.symm.measurable.comp measurable_swap))).mpr (ae_of_all _ h_pre)
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
      exact (hmp.quasiMeasurePreserving.ae hprod_ae).mono fun v hv ↦ by simpa [S] using hv
    have h_ae_K : ∀ᵐ v : Fin (n + 1) → ℝ ∂(stdGaussianPi (n + 1)), xGrad v ∈ K := by
      filter_upwards [ae_all_iff.mpr h_ae_coord] with v hv
      obtain ⟨x₀, hx₀⟩ := (argmaxSupp_nonempty_compact hne hK v).1
      have heq : xGrad v = x₀ := by
        ext i; exact (argmaxSupp_coord_eq_of_continuousAt hne hK i v (hv i) hx₀).symm
      rw [heq]; exact hx₀.1
    have hxGrad_int : Integrable xGrad (stdGaussianPi (n + 1)) :=
      Integrable.of_bound hxGrad_meas.aestronglyMeasurable (Real.sqrt (n + 1) * R)
        (ae_of_all _ fun v ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
          have hsum : ∑ i : Fin (n + 1), (rightDerivSupp K i v) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * R ^ 2 :=
            calc ∑ i : Fin (n + 1), (rightDerivSupp K i v) ^ 2
                ≤ ∑ _i : Fin (n + 1), R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [← sq_abs]
                  exact sq_le_sq.mpr (by simpa [abs_of_nonneg hR_nn] using
                    abs_rightDerivSupp_le hne hK hRb i v)
              _ = ((n + 1 : ℕ) : ℝ) * R ^ 2 := by simp
          calc Real.sqrt (∑ i : Fin (n + 1), (rightDerivSupp K i v) ^ 2)
              ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum
            _ = Real.sqrt (n + 1) * R := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hR_nn]; push_cast; rfl)
    have h_mem : ∫ v : Fin (n + 1) → ℝ, xGrad v ∂(stdGaussianPi (n + 1)) ∈ K :=
      hconv.integral_mem hK.isClosed h_ae_K hxGrad_int
    have h_eq : gaussianSteinerPoint K =
        ∫ v : Fin (n + 1) → ℝ, xGrad v ∂(stdGaussianPi (n + 1)) := by
      ext i
      let proj_i : MultiState (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj i
      have h_proj_L : (gaussianSteinerPoint K) i =
          ∫ v : Fin (n + 1) → ℝ, supportFun K v * v i ∂(stdGaussianPi (n + 1)) := by
        have hcomm := proj_i.integral_comp_comm (integrable_supportFun_smul hne hK)
        simpa [proj_i, gaussianSteinerPoint, smul_eq_mul] using hcomm.symm
      have h_proj_R : (∫ v : Fin (n + 1) → ℝ, xGrad v ∂(stdGaussianPi (n + 1))) i =
          ∫ v : Fin (n + 1) → ℝ, rightDerivSupp K i v ∂(stdGaussianPi (n + 1)) := by
        have hcomm := proj_i.integral_comp_comm hxGrad_int
        simpa [proj_i, xGrad] using hcomm.symm
      rw [h_proj_L, h_proj_R]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e (stdGaussianPi (n + 1))
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i
      rw [← hmp.symm.integral_comp' (g := fun v ↦ supportFun K v * v i),
        ← hmp.symm.integral_comp' (g := fun v ↦ rightDerivSupp K i v)]
      have hi_L : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          supportFun K (e.symm p) * (e.symm p) i)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
        hmp.symm.integrable_comp_of_integrable
          (proj_i.integrable_comp (integrable_supportFun_smul hne hK))
      have hi_R : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ rightDerivSupp K i (e.symm p))
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
        hmp.symm.integrable_comp_of_integrable (proj_i.integrable_comp hxGrad_int)
      rw [integral_prod_symm _ hi_L, integral_prod_symm _ hi_R]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have h_upd : ∀ t : ℝ, e.symm (t, y) = Function.update (e.symm (0, y)) i t := fun t ↦ by
        ext j; by_cases hj : j = i
        · subst hj; simp [e]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [e]
      have h_ibp := gaussianReal_ibp_of_hasDerivRight hR_nn
        (f := fun t ↦ supportFun K (e.symm (t, y)))
        (f' := fun t ↦ rightDerivSupp K i (e.symm (t, y)))
        ((supportFun_continuous hne hK).comp (continuous_pi fun j ↦ by
          by_cases hj : j = i
          · subst hj
            have : (fun t : ℝ ↦ e.symm (t, y) j) = id := by ext t; simp [e]
            rw [this]; exact continuous_id
          · have : (fun t : ℝ ↦ e.symm (t, y) j) = fun _ ↦ e.symm (0, y) j := by
              ext t; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [e]
            rw [this]; exact continuous_const))
        (fun t ↦ by
          have hd := hasDerivWithinAt_supportFun_right hne hK i (e.symm (0, y)) t
          have heq1 : (fun s : ℝ ↦ supportFun K (Function.update (e.symm (0, y)) i s)) =
              fun s ↦ supportFun K (e.symm (s, y)) := by ext s; rw [← h_upd s]
          rw [heq1, ← h_upd t] at hd; exact hd)
        ((rightDerivSupp_measurable hne hK i).comp (e.symm.measurable.comp
          (measurable_id.prodMk measurable_const)))
        (fun t ↦ abs_rightDerivSupp_le hne hK hRb i _)
        (fun t ↦ by
          obtain ⟨x₀, hx₀, hmax₀⟩ := exists_mem_argmax hne hK (e.symm (t, y))
          obtain ⟨x₁, hx₁, hmax₁⟩ := exists_mem_argmax hne hK (e.symm (0, y))
          rw [supportFun_eq_of_mem_argmax hx₀ hmax₀, supportFun_eq_of_mem_argmax hx₁ hmax₁]
          have h_diff_t : ∀ x : MultiState (n + 1),
              ⟪WithLp.toLp 2 (e.symm (t, y)), x⟫ -
                ⟪WithLp.toLp 2 (e.symm (0, y)), x⟫ = t * x i := fun x ↦ by
            have := inner_update_sub (e.symm (0, y)) i t 0 x
            rw [← h_upd t, ← h_upd 0] at this
            simpa using this
          have hd0 := h_diff_t x₀
          have hd1 := h_diff_t x₁
          have hb0 : |t * x₀ i| ≤ R * |t| := by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x₀ i).trans (hRb x₀ hx₀))
              (abs_nonneg t)
          have hb1 : |t * x₁ i| ≤ R * |t| := by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x₁ i).trans (hRb x₁ hx₁))
              (abs_nonneg t)
          rw [abs_le]
          constructor
          · linarith [hmax₀ x₁ hx₁, neg_abs_le ⟪WithLp.toLp 2 (e.symm (0, y)), x₁⟫,
              neg_abs_le (t * x₁ i)]
          · linarith [hmax₁ x₀ hx₀, le_abs_self ⟪WithLp.toLp 2 (e.symm (0, y)), x₁⟫,
              le_abs_self (t * x₀ i)])
      simpa [e, mul_comm] using h_ibp.symm
    rw [h_eq]; exact h_mem

/-- **Gaussian Steiner Lipschitz selection:** for any Hausdorff-Lipschitz compact-convex-valued
correspondence `F : X → Set (MultiState d)`, `x ↦ gaussianSteinerPoint (F x)` is a
`(d * L)`-Lipschitz selection. -/
theorem lipschitzWith_gaussianSteinerSelection {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (F : X → Set (MultiState d)) {L : ℝ≥0}
    (hne : ∀ x, (F x).Nonempty) (hcomp : ∀ x, IsCompact (F x)) (hconv : ∀ x, Convex ℝ (F x))
    (hlip : ∀ x y, Metric.hausdorffDist (F x) (F y) ≤ (L : ℝ) * dist x y) :
    (∀ x, gaussianSteinerPoint (F x) ∈ F x) ∧
      LipschitzWith ((d : ℝ≥0) * L) (fun x ↦ gaussianSteinerPoint (F x)) := by
  refine ⟨fun x ↦ gaussianSteinerPoint_mem (hne x) (hcomp x) (hconv x), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm]
  calc ‖gaussianSteinerPoint (F x) - gaussianSteinerPoint (F y)‖
      ≤ (d : ℝ) * Metric.hausdorffDist (F x) (F y) :=
        norm_gaussianSteinerPoint_sub_le (hne x) (hcomp x) (hne y) (hcomp y)
    _ ≤ (d : ℝ) * ((L : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hlip x y) (Nat.cast_nonneg d)
    _ = (((d : ℝ≥0) * L : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

end SteinerMembership

end OptimizationDynamics.Probability.Multidim
