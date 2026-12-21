/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lasry-Lions monotonicity and mixture-convexity equivalence on measure spaces

Formalizes Lasry-Lions monotonicity on arbitrary measurable spaces `(X, ℱ)` (`20.09`):

- General Lasry-Lions pairing `llPairing F μ ν` and monotonicity predicates
  `IsLasryLionsMonotone F 𝒟`, `IsStrictLasryLionsMonotone F 𝒟` over subsets
  `𝒟 ⊆ ProbabilityMeasure X`, with closure under nonnegative linear combinations.
- Convex mixture calculus `probMix μ ν t` (`t ∈ [0, 1]`), linearity of expectation along
  mixtures, and mixture directional differentiability `HasMixtureDerivative`.
- Full equivalence between mixture convexity of a potential `E : ProbabilityMeasure X → ℝ` and
  Lasry-Lions monotonicity of its flat derivative `F` (`mixture_convex_iff_lasry_lions_monotone`,
  plus strict counterpart `strict_mixture_convex_iff_strict_lasry_lions_monotone`).
- Canonical examples on arbitrary measure and Hilbert spaces: Hilbert-space feature kernel
  monotonicity (`hilbert_kernel_lasry_lions_monotone`) and monotone density-dependent
  congestion (`density_congestion_lasry_lions_monotone`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace OptimizationDynamics.LasryLionsMonotonicity

section MonotonicityDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- The Lasry-Lions monotonicity pairing
`(∫ F(μ) dμ - ∫ F(ν) dμ) - (∫ F(μ) dν - ∫ F(ν) dν)` on probability measures. -/
def llPairing (F : ProbabilityMeasure X → X → ℝ) (μ ν : ProbabilityMeasure X) : ℝ :=
  (∫ x, F μ x ∂(μ : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) -
    (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F ν x ∂(ν : Measure X))

theorem llPairing_self (F : ProbabilityMeasure X → X → ℝ) (μ : ProbabilityMeasure X) :
    llPairing F μ μ = 0 := by
  simp [llPairing]

theorem llPairing_comm (F : ProbabilityMeasure X → X → ℝ) (μ ν : ProbabilityMeasure X) :
    llPairing F μ ν = llPairing F ν μ := by
  unfold llPairing; ring

theorem llPairing_eq_integral_sub {F : ProbabilityMeasure X → X → ℝ} {μ ν : ProbabilityMeasure X}
    (h1 : Integrable (F μ) (μ : Measure X)) (h2 : Integrable (F ν) (μ : Measure X))
    (h3 : Integrable (F μ) (ν : Measure X)) (h4 : Integrable (F ν) (ν : Measure X)) :
    llPairing F μ ν =
      (∫ x, (F μ x - F ν x) ∂(μ : Measure X)) - ∫ x, (F μ x - F ν x) ∂(ν : Measure X) := by
  unfold llPairing
  rw [integral_sub h1 h2, integral_sub h3 h4]

/-- Lasry-Lions monotonicity of `F : ProbabilityMeasure X → X → ℝ` on `𝒟`. -/
def IsLasryLionsMonotone (F : ProbabilityMeasure X → X → ℝ)
    (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 → 0 ≤ llPairing F μ ν

/-- Strict Lasry-Lions monotonicity of `F : ProbabilityMeasure X → X → ℝ` on `𝒟`. -/
def IsStrictLasryLionsMonotone (F : ProbabilityMeasure X → X → ℝ)
    (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 → μ ≠ ν → 0 < llPairing F μ ν

theorem IsStrictLasryLionsMonotone.isLasryLionsMonotone {F : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)} (h : IsStrictLasryLionsMonotone F 𝒟) :
    IsLasryLionsMonotone F 𝒟 := by
  intro μ ν hμ hν
  by_cases heq : μ = ν
  · subst heq; rw [llPairing_self]
  · exact (h hμ hν heq).le

theorem IsLasryLionsMonotone.mono {F : ProbabilityMeasure X → X → ℝ}
    {𝒟₁ 𝒟₂ : Set (ProbabilityMeasure X)} (h : IsLasryLionsMonotone F 𝒟₂) (hsub : 𝒟₁ ⊆ 𝒟₂) :
    IsLasryLionsMonotone F 𝒟₁ :=
  fun _ _ hμ hν ↦ h (hsub hμ) (hsub hν)

theorem IsLasryLionsMonotone.add {F₁ F₂ : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)}
    (h1 : IsLasryLionsMonotone F₁ 𝒟) (h2 : IsLasryLionsMonotone F₂ 𝒟)
    (hi1 : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟, Integrable (F₁ μ) (ν : Measure X))
    (hi2 : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟, Integrable (F₂ μ) (ν : Measure X)) :
    IsLasryLionsMonotone (fun μ x ↦ F₁ μ x + F₂ μ x) 𝒟 := by
  intro μ ν hμ hν
  have hll : llPairing (fun η x ↦ F₁ η x + F₂ η x) μ ν =
      llPairing F₁ μ ν + llPairing F₂ μ ν := by
    unfold llPairing
    rw [integral_add (hi1 μ hμ μ hμ) (hi2 μ hμ μ hμ),
      integral_add (hi1 ν hν μ hμ) (hi2 ν hν μ hμ),
      integral_add (hi1 μ hμ ν hν) (hi2 μ hμ ν hν),
      integral_add (hi1 ν hν ν hν) (hi2 ν hν ν hν)]
    ring
  rw [hll]
  exact add_nonneg (h1 hμ hν) (h2 hμ hν)

theorem IsLasryLionsMonotone.smul {F : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)} (h : IsLasryLionsMonotone F 𝒟) {c : ℝ} (hc : 0 ≤ c) :
    IsLasryLionsMonotone (fun μ x ↦ c * F μ x) 𝒟 := by
  intro μ ν hμ hν
  have hll : llPairing (fun η x ↦ c * F η x) μ ν = c * llPairing F μ ν := by
    unfold llPairing
    simp only [integral_const_mul]
    ring
  rw [hll]
  exact mul_nonneg hc (h hμ hν)

theorem IsStrictLasryLionsMonotone.add_monotone {F₁ F₂ : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)}
    (h1 : IsStrictLasryLionsMonotone F₁ 𝒟) (h2 : IsLasryLionsMonotone F₂ 𝒟)
    (hi1 : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟, Integrable (F₁ μ) (ν : Measure X))
    (hi2 : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟, Integrable (F₂ μ) (ν : Measure X)) :
    IsStrictLasryLionsMonotone (fun μ x ↦ F₁ μ x + F₂ μ x) 𝒟 := by
  intro μ ν hμ hν hne
  have hll : llPairing (fun η x ↦ F₁ η x + F₂ η x) μ ν =
      llPairing F₁ μ ν + llPairing F₂ μ ν := by
    unfold llPairing
    rw [integral_add (hi1 μ hμ μ hμ) (hi2 μ hμ μ hμ),
      integral_add (hi1 ν hν μ hμ) (hi2 ν hν μ hμ),
      integral_add (hi1 μ hμ ν hν) (hi2 μ hμ ν hν),
      integral_add (hi1 ν hν ν hν) (hi2 ν hν ν hν)]
    ring
  rw [hll]
  exact add_pos_of_pos_of_nonneg (h1 hμ hν hne) (h2 hμ hν)

end MonotonicityDefinitions

section MixtureCalculus

variable {X : Type*} [MeasurableSpace X]

/-- Convex mixture `(1 - s) μ + s ν` clamped to `s ∈ [0, 1]` as a native `ProbabilityMeasure`. -/
def probMix (μ ν : ProbabilityMeasure X) (t : ℝ) : ProbabilityMeasure X :=
  let s : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  ⟨ENNReal.ofReal (1 - s) • (μ : Measure X) + ENNReal.ofReal s • (ν : Measure X), by
    refine ⟨?_⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs.2) hs.1]
    simp⟩

theorem probMix_toMeasure_of_mem_Icc (μ ν : ProbabilityMeasure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (probMix μ ν t : Measure X) =
      ENNReal.ofReal (1 - t) • (μ : Measure X) + ENNReal.ofReal t • (ν : Measure X) := by
  simp only [probMix, Set.projIcc_of_mem zero_le_one ht]
  rfl

theorem probMix_zero (μ ν : ProbabilityMeasure X) : probMix μ ν 0 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem_Icc μ ν (by simp)]
  simp

theorem probMix_one (μ ν : ProbabilityMeasure X) : probMix μ ν 1 = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem_Icc μ ν (by simp)]
  simp

theorem probMix_reparam (μ ν : ProbabilityMeasure X) {s₁ s₂ θ : ℝ}
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    probMix (probMix μ ν s₁) (probMix μ ν s₂) θ = probMix μ ν ((1 - θ) * s₁ + θ * s₂) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have h1s1 : 0 ≤ 1 - s₁ := sub_nonneg.mpr hs₁.2
  have h1s2 : 0 ≤ 1 - s₂ := sub_nonneg.mpr hs₂.2
  have hc : (1 - θ) * s₁ + θ * s₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs₁.1, hs₂.1, hθ.1], by nlinarith [hs₁.2, hs₂.2, hθ.1]⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem_Icc _ _ hθ, probMix_toMeasure_of_mem_Icc _ _ hs₁,
    probMix_toMeasure_of_mem_Icc _ _ hs₂, probMix_toMeasure_of_mem_Icc _ _ hc]
  ext A _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h1c : 0 ≤ 1 - ((1 - θ) * s₁ + θ * s₂) := sub_nonneg.mpr hc.2
  have hμA : (μ : Measure X) A ≠ ∞ := measure_ne_top _ _
  have hνA : (ν : Measure X) A ≠ ∞ := measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h1θ, ENNReal.toReal_ofReal hθ.1,
    ENNReal.toReal_ofReal h1s1, ENNReal.toReal_ofReal hs₁.1,
    ENNReal.toReal_ofReal h1s2, ENNReal.toReal_ofReal hs₂.1,
    ENNReal.toReal_ofReal h1c, ENNReal.toReal_ofReal hc.1]
  ring

/-- Distinct probabilities induce an injective affine segment `t ↦ probMix μ ν t` on `[0, 1]`. -/
theorem probMix_injective_of_ne {μ ν : ProbabilityMeasure X} (hne : μ ≠ ν)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : probMix μ ν s = probMix μ ν t) : s = t := by
  by_contra hst
  apply hne
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  have hmeas := congrArg (fun η : ProbabilityMeasure X ↦ (η : Measure X) A) heq
  rw [probMix_toMeasure_of_mem_Icc μ ν hs, probMix_toMeasure_of_mem_Icc μ ν ht] at hmeas
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at hmeas
  have htoReal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2), ENNReal.toReal_ofReal hs.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1] at htoReal
  have hdiff : (s - t) * (((ν : Measure X) A).toReal - ((μ : Measure X) A).toReal) = 0 := by
    linarith
  have hsub : ((ν : Measure X) A).toReal - ((μ : Measure X) A).toReal = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hst)
  have htr : ((μ : Measure X) A).toReal = ((ν : Measure X) A).toReal := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htr

theorem integral_probMix {μ ν : ProbabilityMeasure X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {f : X → ℝ} (hfμ : Integrable f (μ : Measure X)) (hfν : Integrable f (ν : Measure X)) :
    ∫ x, f x ∂(probMix μ ν t : Measure X) =
      (1 - t) * ∫ x, f x ∂(μ : Measure X) + t * ∫ x, f x ∂(ν : Measure X) := by
  rw [probMix_toMeasure_of_mem_Icc μ ν ht]
  have h1 : Integrable f (ENNReal.ofReal (1 - t) • (μ : Measure X)) :=
    hfμ.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal t • (ν : Measure X)) :=
    hfν.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
    smul_eq_mul, smul_eq_mul]

/-- A subset `𝒟 ⊆ ProbabilityMeasure X` is mixture-convex if it is closed under `probMix`. -/
def IsMixtureConvex (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 → ∀ t ∈ Icc (0 : ℝ) 1, probMix μ ν t ∈ 𝒟

/-- Mixture convexity of a scalar functional `E : ProbabilityMeasure X → ℝ` on `𝒟`. -/
def IsMixtureConvexFunctional (E : ProbabilityMeasure X → ℝ)
    (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 →
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ E (probMix μ ν t))

/-- Strict mixture convexity of a scalar functional `E : ProbabilityMeasure X → ℝ` on `𝒟`. -/
def IsStrictMixtureConvexFunctional (E : ProbabilityMeasure X → ℝ)
    (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 → μ ≠ ν →
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ E (probMix μ ν t))

/-- Directional flat/first-variation differentiability of `E` along mixtures `probMix μ ν t`
with derivative density `F : ProbabilityMeasure X → X → ℝ`. -/
def HasMixtureDerivative (E : ProbabilityMeasure X → ℝ)
    (F : ProbabilityMeasure X → X → ℝ) (𝒟 : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ⦃μ ν : ProbabilityMeasure X⦄, μ ∈ 𝒟 → ν ∈ 𝒟 →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (F (probMix μ ν t)) (μ : Measure X) ∧
      Integrable (F (probMix μ ν t)) (ν : Measure X)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ E (probMix μ ν s))
        (∫ x, F (probMix μ ν t) x ∂(ν : Measure X) -
          ∫ x, F (probMix μ ν t) x ∂(μ : Measure X))
        (Icc (0 : ℝ) 1) t

end MixtureCalculus

section ConvexityEquivalence

variable {X : Type*} [MeasurableSpace X]

private lemma deriv_endpts_le_of_convexOn {φ : ℝ → ℝ} {d0 d1 : ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ)
    (hd0 : HasDerivWithinAt φ d0 (Icc (0 : ℝ) 1) 0)
    (hd1 : HasDerivWithinAt φ d1 (Icc (0 : ℝ) 1) 1) : d0 ≤ d1 := by
  have hslope0 : Tendsto (slope φ 0) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 d0) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
  have hslope1 : Tendsto (slope φ 1) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 d1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd1).mono_left
      (nhdsWithin_mono 1 (fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩))
  have hle_chord0 : ∀ t ∈ Ioo (0 : ℝ) 1, slope φ 0 t ≤ φ 1 - φ 0 := by
    intro t ht
    have hc := hconv.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    linarith
  have hchord_le1 : ∀ t ∈ Ioo (0 : ℝ) 1, φ 1 - φ 0 ≤ slope φ 1 t := by
    intro t ht
    have hc := hconv.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have heq : slope φ 1 t = (φ 1 - φ t) / (1 - t) := by
      rw [slope_def_field]
      have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
      field_simp; ring
    rw [heq, le_div_iff₀ h1t]
    linarith
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm]
    exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) ▸ (by simp : (0 : ℝ) ∈ Icc 0 1)
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm]
    exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) ▸ (by simp : (1 : ℝ) ∈ Icc 0 1)
  have h0c : d0 ≤ φ 1 - φ 0 :=
    le_of_tendsto hslope0 (eventually_nhdsWithin_of_forall fun t ht ↦ hle_chord0 t ht)
  have hc1 : φ 1 - φ 0 ≤ d1 :=
    ge_of_tendsto hslope1 (eventually_nhdsWithin_of_forall fun t ht ↦ hchord_le1 t ht)
  exact h0c.trans hc1

private lemma deriv_endpts_lt_of_strictConvexOn {φ : ℝ → ℝ} {d0 d1 : ℝ}
    (hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ)
    (hd0 : HasDerivWithinAt φ d0 (Icc (0 : ℝ) 1) 0)
    (hd1 : HasDerivWithinAt φ d1 (Icc (0 : ℝ) 1) 1) : d0 < d1 := by
  have hconv := hstrict.convexOn
  have hhalf : φ (1 / 2) < (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hstrict.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hslope0 : Tendsto (slope φ 0) (𝓝[Ioo (0 : ℝ) (1 / 2)] 0) (𝓝 d0) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) ↦
        ⟨⟨ht.1.le, by linarith [ht.2]⟩, ht.1.ne'⟩))
  have hslope1 : Tendsto (slope φ 1) (𝓝[Ioo (1 / 2 : ℝ) 1] 1) (𝓝 d1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd1).mono_left
      (nhdsWithin_mono 1 (fun t (ht : t ∈ Ioo (1 / 2 : ℝ) 1) ↦
        ⟨⟨by linarith [ht.1], ht.2.le⟩, ht.2.ne⟩))
  have hle0 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), slope φ 0 t ≤ 2 * (φ (1 / 2) - φ 0) := by
    intro t ht
    have hc := hconv.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by linarith [ht.2] : 0 ≤ 1 - 2 * t) (by linarith [ht.1] : 0 ≤ 2 * t) (by ring)
    have hpt : (1 - 2 * t) • (0 : ℝ) + (2 * t) • (1 / 2 : ℝ) = t := by
      simp only [smul_eq_mul]; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    linarith
  have hle1 : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, 2 * (φ 1 - φ (1 / 2)) ≤ slope φ 1 t := by
    intro t ht
    have hc := hconv.2 (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (by linarith [ht.2] : 0 ≤ 2 * (1 - t)) (by linarith [ht.1] : 0 ≤ 2 * t - 1) (by ring)
    have hpt : (2 * (1 - t)) • (1 / 2 : ℝ) + (2 * t - 1) • (1 : ℝ) = t := by
      simp only [smul_eq_mul]; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have heq : slope φ 1 t = (φ 1 - φ t) / (1 - t) := by
      rw [slope_def_field]
      have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
      field_simp; ring
    rw [heq, le_div_iff₀ h1t]
    linarith
  have : (𝓝[Ioo (0 : ℝ) (1 / 2)] 0).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    norm_num
  have : (𝓝[Ioo (1 / 2 : ℝ) 1] 1).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    norm_num
  have hd0_le : d0 ≤ 2 * (φ (1 / 2) - φ 0) :=
    le_of_tendsto hslope0 (eventually_nhdsWithin_of_forall hle0)
  have hd1_ge : 2 * (φ 1 - φ (1 / 2)) ≤ d1 :=
    ge_of_tendsto hslope1 (eventually_nhdsWithin_of_forall hle1)
  linarith

private lemma convexOn_Icc_of_monotoneOn_deriv {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t)
    (hmono : MonotoneOn φ' (Icc (0 : ℝ) 1)) : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
  refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv ↦ ?_⟩
  by_cases heq : a = b
  · subst heq
    have huv1 : u + v = 1 := huv
    simp only [smul_eq_mul]
    have hx : u * a + v * a = a := by
      calc u * a + v * a = (u + v) * a := by ring
        _ = 1 * a := by rw [huv1]
        _ = a := one_mul a
    have hy : u * φ a + v * φ a = φ a := by
      calc u * φ a + v * φ a = (u + v) * φ a := by ring
        _ = 1 * φ a := by rw [huv1]
        _ = φ a := one_mul (φ a)
    rw [hx, hy]
  · wlog hab : a < b generalizing a b u v
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm heq)
      simp only [smul_eq_mul]
      rw [add_comm (u * a), add_comm (u * φ a)]
      exact this b hb a ha v u hv hu (by linarith) (Ne.symm heq) hba
    by_cases hu0 : u = 0
    · subst hu0
      have hv1 : v = 1 := by linarith
      subst hv1
      simp
    by_cases hv0 : v = 0
    · subst hv0
      have hu1 : u = 1 := by linarith
      subst hu1
      simp
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    let c : ℝ := u * a + v * b
    have hac : a < c := by
      have : c - a = v * (b - a) := by
        dsimp [c]
        calc u * a + v * b - a = (u + v - 1) * a + v * (b - a) := by ring
          _ = v * (b - a) := by rw [huv]; ring
      nlinarith [sub_pos.mpr hab]
    have hcb : c < b := by
      have : b - c = u * (b - a) := by
        dsimp [c]
        calc b - (u * a + v * b) = (1 - (u + v)) * b + u * (b - a) := by ring
          _ = u * (b - a) := by rw [huv]; ring
      nlinarith [sub_pos.mpr hab]
    have hcIcc : c ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ha.1, hac], by linarith [hb.2, hcb]⟩
    have hcont_ac : ContinuousOn φ (Icc a c) := fun t ht ↦
      ((hderiv t ⟨by linarith [ha.1, ht.1], by linarith [hcIcc.2, ht.2]⟩).continuousWithinAt).mono
        (fun s hs ↦ ⟨by linarith [ha.1, hs.1], by linarith [hcIcc.2, hs.2]⟩)
    have hdiff_ac : ∀ t ∈ Ioo a c, HasDerivAt φ (φ' t) t := by
      intro t ht
      have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [ha.1, ht.1], by linarith [hcIcc.2, ht.2]⟩
      exact (hderiv t ⟨htIoo.1.le, htIoo.2.le⟩).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hcont_cb : ContinuousOn φ (Icc c b) := fun t ht ↦
      ((hderiv t ⟨by linarith [hcIcc.1, ht.1], by linarith [hb.2, ht.2]⟩).continuousWithinAt).mono
        (fun s hs ↦ ⟨by linarith [hcIcc.1, hs.1], by linarith [hb.2, hs.2]⟩)
    have hdiff_cb : ∀ t ∈ Ioo c b, HasDerivAt φ (φ' t) t := by
      intro t ht
      have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hcIcc.1, ht.1], by linarith [hb.2, ht.2]⟩
      exact (hderiv t ⟨htIoo.1.le, htIoo.2.le⟩).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hac hcont_ac hdiff_ac
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hcb hcont_cb hdiff_cb
    have hξ_le : φ' ξ₁ ≤ φ' ξ₂ :=
      hmono ⟨by linarith [ha.1, hξ₁.1], by linarith [hcIcc.2, hξ₁.2]⟩
        ⟨by linarith [hcIcc.1, hξ₂.1], by linarith [hb.2, hξ₂.2]⟩
        (by linarith [hξ₁.2, hξ₂.1])
    rw [hslope₁, hslope₂] at hξ_le
    have hca : c - a = v * (b - a) := by
      dsimp [c]
      calc u * a + v * b - a = (u + v - 1) * a + v * (b - a) := by ring
        _ = v * (b - a) := by rw [huv]; ring
    have hbc : b - c = u * (b - a) := by
      dsimp [c]
      calc b - (u * a + v * b) = (1 - (u + v)) * b + u * (b - a) := by ring
        _ = u * (b - a) := by rw [huv]; ring
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    rw [hca, hbc] at hξ_le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hξ_le (by positivity : 0 ≤ u * (b - a)))
      (by positivity : 0 ≤ v * (b - a))
    have hL : u * (b - a) * ((φ c - φ a) / (v * (b - a))) * (v * (b - a)) =
        u * (b - a) * (φ c - φ a) := by field_simp
    have hR : u * (b - a) * ((φ b - φ c) / (u * (b - a))) * (v * (b - a)) =
        v * (b - a) * (φ b - φ c) := by field_simp
    rw [hL, hR] at hmul
    have hmain : (b - a) * (φ c - (u * φ a + v * φ b)) ≤ 0 := by
      calc (b - a) * (φ c - (u * φ a + v * φ b))
          = (u + v) * (b - a) * φ c - u * (b - a) * φ a - v * (b - a) * φ b := by
              rw [huv]; ring
        _ = u * (b - a) * (φ c - φ a) - v * (b - a) * (φ b - φ c) := by ring
        _ ≤ 0 := sub_nonpos.mpr hmul
    have hle : φ c - (u * φ a + v * φ b) ≤ 0 := by
      nlinarith [hmain, hba_pos]
    simpa only [smul_eq_mul, c] using sub_nonpos.mp hle

private lemma strictConvexOn_Icc_of_strictMonoOn_deriv {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t)
    (hmono : StrictMonoOn φ' (Icc (0 : ℝ) 1)) : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
  refine ⟨convex_Icc 0 1, fun a ha b hb hne u v hu hv huv ↦ ?_⟩
  wlog hab : a < b generalizing a b u v
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne)
    simp only [smul_eq_mul]
    rw [add_comm (u * a), add_comm (u * φ a)]
    exact this b hb a ha (Ne.symm hne) v u hv hu (by linarith) hba
  let c : ℝ := u * a + v * b
  have hac : a < c := by
    have : c - a = v * (b - a) := by
      dsimp [c]
      calc u * a + v * b - a = (u + v - 1) * a + v * (b - a) := by ring
        _ = v * (b - a) := by rw [huv]; ring
    nlinarith [sub_pos.mpr hab]
  have hcb : c < b := by
    have : b - c = u * (b - a) := by
      dsimp [c]
      calc b - (u * a + v * b) = (1 - (u + v)) * b + u * (b - a) := by ring
        _ = u * (b - a) := by rw [huv]; ring
    nlinarith [sub_pos.mpr hab]
  have hcIcc : c ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ha.1, hac], by linarith [hb.2, hcb]⟩
  have hcont_ac : ContinuousOn φ (Icc a c) := fun t ht ↦
    ((hderiv t ⟨by linarith [ha.1, ht.1], by linarith [hcIcc.2, ht.2]⟩).continuousWithinAt).mono
      (fun s hs ↦ ⟨by linarith [ha.1, hs.1], by linarith [hcIcc.2, hs.2]⟩)
  have hdiff_ac : ∀ t ∈ Ioo a c, HasDerivAt φ (φ' t) t := by
    intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ha.1, ht.1], by linarith [hcIcc.2, ht.2]⟩
    exact (hderiv t ⟨htIoo.1.le, htIoo.2.le⟩).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
  have hcont_cb : ContinuousOn φ (Icc c b) := fun t ht ↦
    ((hderiv t ⟨by linarith [hcIcc.1, ht.1], by linarith [hb.2, ht.2]⟩).continuousWithinAt).mono
      (fun s hs ↦ ⟨by linarith [hcIcc.1, hs.1], by linarith [hb.2, hs.2]⟩)
  have hdiff_cb : ∀ t ∈ Ioo c b, HasDerivAt φ (φ' t) t := by
    intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hcIcc.1, ht.1], by linarith [hb.2, ht.2]⟩
    exact (hderiv t ⟨htIoo.1.le, htIoo.2.le⟩).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hac hcont_ac hdiff_ac
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hcb hcont_cb hdiff_cb
  have hξ_lt : φ' ξ₁ < φ' ξ₂ :=
    hmono ⟨by linarith [ha.1, hξ₁.1], by linarith [hcIcc.2, hξ₁.2]⟩
      ⟨by linarith [hcIcc.1, hξ₂.1], by linarith [hb.2, hξ₂.2]⟩
      (by linarith [hξ₁.2, hξ₂.1])
  rw [hslope₁, hslope₂] at hξ_lt
  have hca : c - a = v * (b - a) := by
    dsimp [c]
    calc u * a + v * b - a = (u + v - 1) * a + v * (b - a) := by ring
      _ = v * (b - a) := by rw [huv]; ring
  have hbc : b - c = u * (b - a) := by
    dsimp [c]
    calc b - (u * a + v * b) = (1 - (u + v)) * b + u * (b - a) := by ring
      _ = u * (b - a) := by rw [huv]; ring
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [hca, hbc] at hξ_lt
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hξ_lt (by positivity : 0 < u * (b - a)))
    (by positivity : 0 < v * (b - a))
  have hL : u * (b - a) * ((φ c - φ a) / (v * (b - a))) * (v * (b - a)) =
      u * (b - a) * (φ c - φ a) := by field_simp
  have hR : u * (b - a) * ((φ b - φ c) / (u * (b - a))) * (v * (b - a)) =
      v * (b - a) * (φ b - φ c) := by field_simp
  rw [hL, hR] at hmul
  have hmain : (b - a) * (φ c - (u * φ a + v * φ b)) < 0 := by
    calc (b - a) * (φ c - (u * φ a + v * φ b))
        = (u + v) * (b - a) * φ c - u * (b - a) * φ a - v * (b - a) * φ b := by
            rw [huv]; ring
      _ = u * (b - a) * (φ c - φ a) - v * (b - a) * (φ b - φ c) := by ring
      _ < 0 := sub_neg.mpr hmul
  have hlt : φ c - (u * φ a + v * φ b) < 0 := by
    nlinarith [hmain, hba_pos]
  simpa only [smul_eq_mul, c] using sub_neg.mp hlt

private lemma llPairing_probMix_eq {F : ProbabilityMeasure X → X → ℝ}
    {μ ν : ProbabilityMeasure X} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hi_sμ : Integrable (F (probMix μ ν s)) (μ : Measure X))
    (hi_sν : Integrable (F (probMix μ ν s)) (ν : Measure X))
    (hi_tμ : Integrable (F (probMix μ ν t)) (μ : Measure X))
    (hi_tν : Integrable (F (probMix μ ν t)) (ν : Measure X)) :
    llPairing F (probMix μ ν s) (probMix μ ν t) =
      (t - s) * ((∫ x, F (probMix μ ν t) x ∂(ν : Measure X) -
          ∫ x, F (probMix μ ν t) x ∂(μ : Measure X)) -
        (∫ x, F (probMix μ ν s) x ∂(ν : Measure X) -
          ∫ x, F (probMix μ ν s) x ∂(μ : Measure X))) := by
  unfold llPairing
  rw [integral_probMix hs hi_sμ hi_sν, integral_probMix hs hi_tμ hi_tν,
    integral_probMix ht hi_sμ hi_sν, integral_probMix ht hi_tμ hi_tν]
  ring

/-- **Convexity vs. Lasry-Lions monotonicity equivalence (`20.09`, `[lasry2007]`).**
On any mixture-convex domain `𝒟 ⊆ ProbabilityMeasure X`, a potential `E` with mixture derivative
`F` is mixture-convex on `𝒟` if and only if `F` is Lasry-Lions monotone on `𝒟`.
This differs from `[lasry2007]` by stating the equivalence on arbitrary measurable spaces `X`
via first-variation directional derivatives along measure mixtures `probMix μ ν t`. -/
@[main_result, cite lasry2007 "Theorem 2.4 (Monotonicity and convexity of potential MFGs)"
  (relation := adapted)]
theorem mixture_convex_iff_lasry_lions_monotone
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)} (h𝒟 : IsMixtureConvex 𝒟)
    (hE : HasMixtureDerivative E F 𝒟) :
    IsMixtureConvexFunctional E 𝒟 ↔ IsLasryLionsMonotone F 𝒟 := by
  constructor
  · intro hconv μ ν hμ hν
    obtain ⟨hint, hderiv⟩ := hE hμ hν
    have hd0 : HasDerivWithinAt (fun s ↦ E (probMix μ ν s))
        (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) (Icc (0 : ℝ) 1) 0 := by
      simpa only [probMix_zero] using hderiv 0 (by simp)
    have hd1 : HasDerivWithinAt (fun s ↦ E (probMix μ ν s))
        (∫ x, F ν x ∂(ν : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) (Icc (0 : ℝ) 1) 1 := by
      simpa only [probMix_one] using hderiv 1 (by simp)
    have hle := deriv_endpts_le_of_convexOn (hconv hμ hν) hd0 hd1
    have hsub : 0 ≤ (∫ x, F ν x ∂(ν : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) -
        (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) := sub_nonneg.mpr hle
    have heq : llPairing F μ ν =
        (∫ x, F ν x ∂(ν : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) -
          (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) := by
      unfold llPairing; ring
    rwa [heq]
  · intro hmono μ ν hμ hν
    obtain ⟨hint, hderiv⟩ := hE hμ hν
    let φ' (t : ℝ) : ℝ :=
      ∫ x, F (probMix μ ν t) x ∂(ν : Measure X) - ∫ x, F (probMix μ ν t) x ∂(μ : Measure X)
    refine convexOn_Icc_of_monotoneOn_deriv hderiv (fun s hs t ht hst ↦ ?_)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hsmem : probMix μ ν s ∈ 𝒟 := h𝒟 hμ hν s hs
      have htmem : probMix μ ν t ∈ 𝒟 := h𝒟 hμ hν t ht
      have hll : 0 ≤ llPairing F (probMix μ ν s) (probMix μ ν t) := hmono hsmem htmem
      rw [llPairing_probMix_eq hs ht (hint s hs).1 (hint s hs).2 (hint t ht).1 (hint t ht).2]
        at hll
      have hpos : 0 < t - s := sub_pos.mpr hlt
      have hdiff : 0 ≤ φ' t - φ' s := nonneg_of_mul_nonneg_right hll hpos
      exact sub_nonneg.mp hdiff

/-- Strict mixture convexity vs. strict Lasry-Lions monotonicity equivalence (`20.09`). -/
theorem strict_mixture_convex_iff_strict_lasry_lions_monotone
    {E : ProbabilityMeasure X → ℝ} {F : ProbabilityMeasure X → X → ℝ}
    {𝒟 : Set (ProbabilityMeasure X)} (h𝒟 : IsMixtureConvex 𝒟)
    (hE : HasMixtureDerivative E F 𝒟) :
    IsStrictMixtureConvexFunctional E 𝒟 ↔ IsStrictLasryLionsMonotone F 𝒟 := by
  constructor
  · intro hstrict μ ν hμ hν hne
    obtain ⟨_, hderiv⟩ := hE hμ hν
    have hd0 : HasDerivWithinAt (fun s ↦ E (probMix μ ν s))
        (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) (Icc (0 : ℝ) 1) 0 := by
      simpa only [probMix_zero] using hderiv 0 (by simp)
    have hd1 : HasDerivWithinAt (fun s ↦ E (probMix μ ν s))
        (∫ x, F ν x ∂(ν : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) (Icc (0 : ℝ) 1) 1 := by
      simpa only [probMix_one] using hderiv 1 (by simp)
    have hlt := deriv_endpts_lt_of_strictConvexOn (hstrict hμ hν hne) hd0 hd1
    have heq : llPairing F μ ν =
        (∫ x, F ν x ∂(ν : Measure X) - ∫ x, F ν x ∂(μ : Measure X)) -
          (∫ x, F μ x ∂(ν : Measure X) - ∫ x, F μ x ∂(μ : Measure X)) := by
      unfold llPairing; ring
    rw [heq]
    exact sub_pos.mpr hlt
  · intro hstrict μ ν hμ hν hne
    obtain ⟨hint, hderiv⟩ := hE hμ hν
    refine strictConvexOn_Icc_of_strictMonoOn_deriv hderiv (fun s hs t ht hlt ↦ ?_)
    have hsmem : probMix μ ν s ∈ 𝒟 := h𝒟 hμ hν s hs
    have htmem : probMix μ ν t ∈ 𝒟 := h𝒟 hμ hν t ht
    have hmne : probMix μ ν s ≠ probMix μ ν t := fun heq ↦
      hlt.ne (probMix_injective_of_ne hne hs ht heq)
    have hll : 0 < llPairing F (probMix μ ν s) (probMix μ ν t) := hstrict hsmem htmem hmne
    rw [llPairing_probMix_eq hs ht (hint s hs).1 (hint s hs).2 (hint t ht).1 (hint t ht).2] at hll
    have hpos : 0 < t - s := sub_pos.mpr hlt
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hpos).mp hll)

end ConvexityEquivalence

section CanonicalMonotoneCouplings

/-- **Hilbert-space feature kernel Lasry-Lions monotonicity (`20.09`, `[lasry2007]`).**
For any measurable feature map `Φ : X → K` into a real inner product space `K` with integrable
norm, the kernel coupling `F μ x = ⟨Φ x, ∫ Φ dμ⟩_K` satisfies the exact identity
`llPairing F μ ν = ‖∫ Φ dμ - ∫ Φ dν‖_K² ≥ 0`, hence is universally Lasry-Lions monotone.
This differs from `[lasry2007]` by proving the Hilbert feature identity on arbitrary measurable
spaces `X` and inner product spaces `K`. -/
@[main_result, cite lasry2007 "Section 2.2 (Separable / positive-definite kernel monotonicity)"
  (relation := adapted)]
theorem hilbert_kernel_lasry_lions_monotone {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Φ : X → K) (hΦ_int : ∀ μ : ProbabilityMeasure X, Integrable Φ (μ : Measure X)) :
    IsLasryLionsMonotone (fun μ x ↦ inner ℝ (Φ x) (∫ y, Φ y ∂(μ : Measure X))) Set.univ := by
  intro μ ν _ _
  let mμ : K := ∫ y, Φ y ∂(μ : Measure X)
  let mν : K := ∫ y, Φ y ∂(ν : Measure X)
  have h1 : ∫ x, inner ℝ (Φ x) mμ ∂(μ : Measure X) = inner ℝ mμ mμ := by
    rw [← integral_inner (hΦ_int μ) mμ]
    congr 1; ext x; exact real_inner_comm _ _
  have h2 : ∫ x, inner ℝ (Φ x) mν ∂(μ : Measure X) = inner ℝ mμ mν := by
    rw [real_inner_comm, ← integral_inner (hΦ_int μ) mν]
    congr 1; ext x; exact real_inner_comm _ _
  have h3 : ∫ x, inner ℝ (Φ x) mμ ∂(ν : Measure X) = inner ℝ mν mμ := by
    rw [real_inner_comm, ← integral_inner (hΦ_int ν) mμ]
    congr 1; ext x; exact real_inner_comm _ _
  have h4 : ∫ x, inner ℝ (Φ x) mν ∂(ν : Measure X) = inner ℝ mν mν := by
    rw [← integral_inner (hΦ_int ν) mν]
    congr 1; ext x; exact real_inner_comm _ _
  have hll : llPairing (fun η x ↦ inner ℝ (Φ x) (∫ y, Φ y ∂(η : Measure X))) μ ν =
      ‖mμ - mν‖ ^ 2 := by
    unfold llPairing
    rw [h1, h2, h3, h4, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm mν mμ]
  rw [hll]
  exact sq_nonneg _

/-- **Monotone density-dependent congestion monotonicity (`20.09`, `[lasry2007]`).**
On any measure space `(X, ref)`, if probabilities in `𝒟` have densities `ρ μ : X → ℝ` wrt
`ref` and `f : ℝ → ℝ` is monotone nondecreasing, then `F μ x := f (ρ μ x)` is Lasry-Lions
monotone with `llPairing F μ ν = ∫ (f(ρ_μ) - f(ρ_ν))(ρ_μ - ρ_ν) dref ≥ 0`.
This differs from `[lasry2007]` by stating the identity abstractly for Radon-Nikodym densities
on an arbitrary measure space `(X, ref)`. -/
@[main_result, cite lasry2007 "Section 2.2 (Local congestion monotonicity)"
  (relation := adapted)]
theorem density_congestion_lasry_lions_monotone {X : Type*} [MeasurableSpace X]
    (ref : Measure X) (ρ : ProbabilityMeasure X → X → ℝ) (f : ℝ → ℝ)
    (𝒟 : Set (ProbabilityMeasure X))
    (hf_mono : Monotone f)
    (hρ_eq : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟,
      ∫ x, f (ρ μ x) ∂(ν : Measure X) = ∫ x, f (ρ μ x) * ρ ν x ∂ref)
    (hint : ∀ μ ∈ 𝒟, ∀ ν ∈ 𝒟, Integrable (fun x ↦ f (ρ μ x) * ρ ν x) ref) :
    IsLasryLionsMonotone (fun μ x ↦ f (ρ μ x)) 𝒟 := by
  intro μ ν hμ hν
  have hll : llPairing (fun η x ↦ f (ρ η x)) μ ν =
      ∫ x, (f (ρ μ x) - f (ρ ν x)) * (ρ μ x - ρ ν x) ∂ref := by
    unfold llPairing
    rw [hρ_eq μ hμ μ hμ, hρ_eq ν hν μ hμ, hρ_eq μ hμ ν hν, hρ_eq ν hν ν hν]
    have hd1 : (∫ x, f (ρ μ x) * ρ μ x ∂ref) - (∫ x, f (ρ ν x) * ρ μ x ∂ref) =
        ∫ x, (f (ρ μ x) * ρ μ x - f (ρ ν x) * ρ μ x) ∂ref :=
      (integral_sub (hint μ hμ μ hμ) (hint ν hν μ hμ)).symm
    have hd2 : (∫ x, f (ρ μ x) * ρ ν x ∂ref) - (∫ x, f (ρ ν x) * ρ ν x ∂ref) =
        ∫ x, (f (ρ μ x) * ρ ν x - f (ρ ν x) * ρ ν x) ∂ref :=
      (integral_sub (hint μ hμ ν hν) (hint ν hν ν hν)).symm
    have hd3 : (∫ x, (f (ρ μ x) * ρ μ x - f (ρ ν x) * ρ μ x) ∂ref) -
          (∫ x, (f (ρ μ x) * ρ ν x - f (ρ ν x) * ρ ν x) ∂ref) =
        ∫ x, ((f (ρ μ x) * ρ μ x - f (ρ ν x) * ρ μ x) -
          (f (ρ μ x) * ρ ν x - f (ρ ν x) * ρ ν x)) ∂ref :=
      (integral_sub ((hint μ hμ μ hμ).sub (hint ν hν μ hμ))
        ((hint μ hμ ν hν).sub (hint ν hν ν hν))).symm
    rw [hd1, hd2, hd3]
    congr 1; ext x; ring
  rw [hll]
  refine integral_nonneg fun x ↦ ?_
  rcases le_total (ρ μ x) (ρ ν x) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono hle)) (sub_nonpos.mpr hle)
  · exact mul_nonneg (sub_nonneg.mpr (hf_mono hle)) (sub_nonneg.mpr hle)

end CanonicalMonotoneCouplings

end OptimizationDynamics.LasryLionsMonotonicity
