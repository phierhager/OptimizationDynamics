/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Sufficient conditions for (conditional) sub-Gaussianity

Complements to `Mathlib.Probability.Moments.SubGaussian`:

* `ProbabilityTheory.hasSubgaussianMGF_of_abs_le_of_integral_eq_zero`: Hoeffding's lemma for a
  centered variable with `|X| ≤ R`, with proxy `R²`.
* `ProbabilityTheory.hasCondSubgaussianMGF_of_abs_le_of_condExp_eq_zero`: the conditional
  Hoeffding lemma, for a conditionally centered (`μ[X | m] = 0`) variable with `|X| ≤ R`.
* `ProbabilityTheory.HasLaw.hasSubgaussianMGF`: a centered Gaussian variable of variance `v` is
  sub-Gaussian with proxy `v`; `ProbabilityTheory.hasCondSubgaussianMGF_of_condExpKernel_map_eq`
  is the conditional version.
* `ProbabilityTheory.HasCondSubgaussianMGF.hasSubgaussianMGF`: conditional sub-Gaussianity with a
  deterministic proxy implies sub-Gaussianity.
* `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_ge_le`: the two-sided tail bound.
* `ProbabilityTheory.HasSubgaussianMGF.const_mul_of_coe`: scaling with the proxy given by its real
  value.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- `(‖R + R‖₊ / 2) ^ 2 = R ^ 2`: the Hoeffding proxy of the interval `[-R, R]`. -/
private theorem hoeffding_proxy_eq (R : ℝ≥0) : (‖(R : ℝ) - -R‖₊ / 2) ^ 2 = R ^ 2 := by
  ext
  simp only [sub_neg_eq_add, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    NNReal.coe_ofNat]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- **Hoeffding's lemma** for a centered variable bounded by `R` in absolute value: it is
sub-Gaussian with proxy `R²`. -/
theorem hasSubgaussianMGF_of_abs_le_of_integral_eq_zero [IsProbabilityMeasure μ] {R : ℝ≥0}
    (hX : AEMeasurable X μ) (hR : ∀ᵐ ω ∂μ, |X ω| ≤ R) (h0 : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X (R ^ 2) μ := by
  rw [← hoeffding_proxy_eq]
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX
    (by filter_upwards [hR] with ω hω; exact abs_le.mp hω) h0

/-- **Conditional Hoeffding lemma.** A conditionally centered variable (`μ[X | m] = 0`) bounded by
`R` in absolute value is conditionally sub-Gaussian given `m` with proxy `R²`. -/
theorem hasCondSubgaussianMGF_of_abs_le_of_condExp_eq_zero [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {R : ℝ≥0} (hX : AEMeasurable X μ)
    (hR : ∀ᵐ ω ∂μ, |X ω| ≤ R) (h0 : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X (R ^ 2) μ := by
  have hXint : Integrable X μ :=
    (integrable_const (R : ℝ)).mono' hX.aestronglyMeasurable (by simpa using hR)
  -- centering under the conditional kernel
  have hcenter : ∀ᵐ ω' ∂μ.trim hm, ∫ ω, X ω ∂condExpKernel μ m ω' = 0 := by
    have h1 : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
        stronglyMeasurable_const h0
    filter_upwards [h1, condExp_ae_eq_trim_integral_condExpKernel hm hXint] with ω h1 h2
    rw [← h2, h1, Pi.zero_apply]
  have hlocalMeas : ∀ᵐ ω' ∂μ.trim hm, X =ᵐ[condExpKernel μ m ω'] hX.mk X := by
    apply Measure.ae_ae_of_ae_comp
    rw [condExpKernel_comp_trim hm]
    exact hX.ae_eq_mk
  have hlocalBound : ∀ᵐ ω' ∂μ.trim hm, ∀ᵐ ω ∂condExpKernel μ m ω', |X ω| ≤ R := by
    apply Measure.ae_ae_of_ae_comp
    rw [condExpKernel_comp_trim hm]
    exact hR
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hX (by filter_upwards [hR] with ω hω; exact abs_le.mp hω)
  · filter_upwards [hlocalMeas, hlocalBound, hcenter] with ω' hmeas hbound hc
    exact (hasSubgaussianMGF_of_abs_le_of_integral_eq_zero
      ((hX.measurable_mk).aemeasurable.congr hmeas.symm) hbound hc).mgf_le

/-- A centered Gaussian variable of variance `v` is sub-Gaussian with proxy `v`. -/
theorem HasLaw.hasSubgaussianMGF {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ where
  integrable_exp_mul t := by
    have hmap : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp hmap
  mgf_le t := by
    rw [mgf_gaussianReal hX]
    simp

/-- Conditional Gaussian laws with conditional variance at most `c` give conditional
sub-Gaussianity with proxy `c`. The global exponential integrability is a hypothesis. -/
theorem hasCondSubgaussianMGF_of_condExpKernel_map_eq [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {v : Ω → ℝ≥0} {c : ℝ≥0}
    (hint : ∀ t, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hlaw : ∀ᵐ ω' ∂μ.trim hm, HasLaw X (gaussianReal 0 (v ω')) (condExpKernel μ m ω'))
    (hv : ∀ᵐ ω' ∂μ.trim hm, v ω' ≤ c) :
    HasCondSubgaussianMGF m hm X c μ := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [condExpKernel_comp_trim hm]
    exact hint t
  · filter_upwards [hlaw, hv] with ω' hω' hv' t
    refine (hω'.hasSubgaussianMGF.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    gcongr

/-- Conditional sub-Gaussianity with a deterministic proxy implies sub-Gaussianity with the same
proxy. -/
theorem HasCondSubgaussianMGF.hasSubgaussianMGF [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    {hm : m ≤ mΩ} {c : ℝ≥0} (h : HasCondSubgaussianMGF m hm X c μ) :
    HasSubgaussianMGF X c μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := by
    rw [mgf, ← integral_condExp hm]
    calc ∫ ω, μ[fun ω' ↦ Real.exp (t * X ω') | m] ω ∂μ ≤ ∫ _ω, Real.exp (c * t ^ 2 / 2) ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const _) (h.ae_condExp_le t)
      _ = Real.exp (c * t ^ 2 / 2) := by simp

/-- **Two-sided sub-Gaussian tail bound**: `μ {ε ≤ |X|} ≤ 2 exp (- ε² / (2 c))`. -/
theorem HasSubgaussianMGF.measureReal_abs_ge_le [IsFiniteMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) := by
  have hsub : {ω | ε ≤ |X ω|} ⊆ {ω | ε ≤ X ω} ∪ {ω | ε ≤ (-X) ω} := by
    intro ω hω
    rcases abs_cases (X ω) with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl (by simpa [Set.mem_ofPred_eq, he] using hω)
    · exact Or.inr (by simpa [Set.mem_ofPred_eq, he] using hω)
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ (-X) ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * c)) + Real.exp (-ε ^ 2 / (2 * c)) :=
        add_le_add (h.measure_ge_le hε) (h.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * c)) := by ring

/-- Scaling a sub-Gaussian variable by `r` multiplies the proxy by `r²`; the new proxy `c'` is given
through its real value. -/
theorem HasSubgaussianMGF.const_mul_of_coe {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ) (r : ℝ)
    (hc' : (c' : ℝ) = r ^ 2 * c) : HasSubgaussianMGF (fun ω ↦ r * X ω) c' μ := by
  convert h.const_mul r using 1
  exact NNReal.eq hc'

end ProbabilityTheory
