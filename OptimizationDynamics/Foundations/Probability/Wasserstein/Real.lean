/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import OptimizationDynamics.Foundations.Probability.Quantile.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# The Wasserstein-1 distance on the real line

For probability measures `μ` and `ν` on `ℝ` with cumulative distribution functions `F` and `G`,

`W₁(μ, ν) = ∫ |F x - G x| dx`

(Vallender's identity). No moment, density or atomlessness assumption is needed when both sides
are read in `ℝ≥0∞`. The proof has two halves.

* *Lower bound.* For every coupling `π` and every level `v`, `|F v - G v|` is at most the
  `π`-mass of the pairs that straddle `v`. Integrating over `v` (Tonelli) gives the expected
  displacement `∫ |x - y| dπ`, since a pair `(x, y)` straddles exactly the levels of an interval
  of length `|x - y|`.
* *Upper bound.* The *quantile coupling* `u ↦ (quantile μ u, quantile ν u)`, `u` uniform on
  `(0, 1)`, puts on the pairs straddling `v` exactly the mass `|F v - G v|`, by the Galois
  connection of the quantile function.

## Main definitions

* `ProbabilityTheory.quantileCoupling μ ν`: the comonotone coupling.

## Main results

* `ProbabilityTheory.lintegral_abs_cdf_sub_le_lintegral`: the lower bound for every coupling.
* `ProbabilityTheory.isCoupling_quantileCoupling`, `ProbabilityTheory.lintegral_quantileCoupling`:
  the quantile coupling is a coupling and attains the bound.
* `ProbabilityTheory.vallenderIdentity`: Vallender's identity.
* `ProbabilityTheory.wassersteinOneDist_eq_integral_abs_cdf_sub`: the real form under finite first
  moments, and `ProbabilityTheory.vallenderIdentity_onInterval` for laws on
  a compact interval.
* `ProbabilityTheory.abs_le_two_mul_sqrt_mul_intervalIntegral`: an `M`-Lipschitz function
  vanishing at the left endpoint is bounded by `2 √(M ∫ |h|)`, and its application
  `ProbabilityTheory.cdfDifference_le_of_wassersteinOneDist`: under a Lipschitz bound
  on `F - G`, the Kolmogorov distance is at most `2 √(M W₁(μ, ν))`.

## References

* [S. S. Vallender, *Calculation of the Wasserstein distance between probability distributions on
  the line*][vallender1974] (paywalled; not checked against its text).
* [V. M. Panaretos and Y. Zemel, *Statistical aspects of Wasserstein distances*][panaretos2019],
  Section 1.2, "Explicit solutions".
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The pairs `(x, y)` that *straddle* the level `v`: `v` lies in `[min x y, max x y)`. -/
def straddleSet (v : ℝ) : Set (ℝ × ℝ) :=
  {p | min p.1 p.2 ≤ v ∧ v < max p.1 p.2}

theorem mem_straddleSet {v : ℝ} {p : ℝ × ℝ} :
    p ∈ straddleSet v ↔ (p.1 ≤ v ∧ v < p.2) ∨ (p.2 ≤ v ∧ v < p.1) := by
  rcases le_total p.1 p.2 with h | h
  · simp only [straddleSet, mem_ofPred_eq, min_eq_left h, max_eq_right h]
    constructor
    · exact fun hv ↦ Or.inl hv
    · rintro (hv | hv)
      · exact hv
      · exact absurd (hv.2.trans_le h) (not_lt.2 hv.1)
  · simp only [straddleSet, mem_ofPred_eq, min_eq_right h, max_eq_left h]
    constructor
    · exact fun hv ↦ Or.inr hv
    · rintro (hv | hv)
      · exact absurd (hv.2.trans_le h) (not_lt.2 hv.1)
      · exact hv

theorem measurableSet_straddleSet (v : ℝ) : MeasurableSet (straddleSet v) :=
  (measurableSet_le (measurable_fst.min measurable_snd) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.max measurable_snd))

/-- **Tonelli for the straddling sets.** For every s-finite measure `π` on `ℝ × ℝ`, integrating
the mass of the pairs straddling `v` over all levels `v` gives the expected displacement. -/
theorem lintegral_measure_straddleSet (π : Measure (ℝ × ℝ)) [SFinite π] :
    ∫⁻ v, π (straddleSet v) = ∫⁻ p, edist p.1 p.2 ∂π := by
  let T : Set (ℝ × (ℝ × ℝ)) := {q | min q.2.1 q.2.2 ≤ q.1 ∧ q.1 < max q.2.1 q.2.2}
  have hT : MeasurableSet T :=
    (measurableSet_le ((measurable_fst.comp measurable_snd).min
      (measurable_snd.comp measurable_snd)) measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_fst.comp measurable_snd).max
        (measurable_snd.comp measurable_snd)))
  let one : ℝ × (ℝ × ℝ) → ℝ≥0∞ := 1
  have hmeas : AEMeasurable (Function.uncurry fun v (p : ℝ × ℝ) ↦ T.indicator one (v, p))
      (volume.prod π) :=
    (measurable_one.indicator hT).aemeasurable
  calc ∫⁻ v, π (straddleSet v)
      = ∫⁻ v, ∫⁻ p, T.indicator one (v, p) ∂π := by
        refine lintegral_congr fun v ↦ ?_
        rw [← lintegral_indicator_one (measurableSet_straddleSet v)]
        rfl
    _ = ∫⁻ p, (∫⁻ v, T.indicator one (v, p)) ∂π := lintegral_lintegral_swap hmeas
    _ = ∫⁻ p, edist p.1 p.2 ∂π := by
        refine lintegral_congr fun p ↦ ?_
        have : (fun v ↦ T.indicator one (v, p)) =
            (Ico (min p.1 p.2) (max p.1 p.2)).indicator 1 := by
          ext v
          simp only [indicator, T, one, mem_ofPred_eq, mem_Ico, Pi.one_apply]
        rw [this, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs,
          edist_dist, Real.dist_eq, abs_sub_comm]

variable {μ ν : Measure ℝ}

/-- **The pointwise coupling estimate.** For a coupling `π` of probability measures `μ` and `ν` on
`ℝ`, the gap of the distribution functions at `v` is at most the `π`-mass of the pairs straddling
`v`. -/
theorem ofReal_abs_cdf_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : IsCoupling π μ ν) (v : ℝ) :
    ENNReal.ofReal |cdf μ v - cdf ν v| ≤ π (straddleSet v) := by
  have := hπ.isProbabilityMeasure
  set A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic v
  set B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic v
  have hA : MeasurableSet A := measurable_fst measurableSet_Iic
  have hB : MeasurableSet B := measurable_snd measurableSet_Iic
  have hFA : cdf μ v = π.real A := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, hπ.measure_preimage_fst measurableSet_Iic]
  have hGB : cdf ν v = π.real B := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, hπ.measure_preimage_snd measurableSet_Iic]
  have hS : straddleSet v = (A \ B) ∪ (B \ A) := by
    ext p
    simp only [mem_straddleSet, mem_union, Set.mem_sdiff, mem_preimage, mem_Iic, not_le, A, B]
  have h1 : π.real (A ∩ B) + π.real (A \ B) = π.real A := measureReal_inter_add_sdiff hB
  have h2 : π.real (B ∩ A) + π.real (B \ A) = π.real B := measureReal_inter_add_sdiff hA
  have hc : π.real (B ∩ A) = π.real (A ∩ B) := by rw [inter_comm]
  have h3 : π.real (straddleSet v) = π.real (A \ B) + π.real (B \ A) := by
    rw [hS]; exact measureReal_union disjoint_sdiff_sdiff (hB.diff hA)
  rw [← ofReal_measureReal (measure_ne_top π _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hFA, hGB, h3, abs_le]
  have := measureReal_nonneg (μ := π) (s := A \ B)
  have := measureReal_nonneg (μ := π) (s := B \ A)
  constructor <;> linarith

/-- **The lower bound.** For every coupling `π` of probability measures `μ` and `ν` on `ℝ`,
`∫ |F - G| ≤ ∫ |x - y| dπ`. -/
theorem lintegral_abs_cdf_sub_le_lintegral [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : IsCoupling π μ ν) :
    ∫⁻ v, ENNReal.ofReal |cdf μ v - cdf ν v| ≤ ∫⁻ p, edist p.1 p.2 ∂π := by
  have := hπ.isProbabilityMeasure
  rw [← lintegral_measure_straddleSet]
  exact lintegral_mono (ofReal_abs_cdf_sub_le hπ)

/-- The *quantile coupling* (comonotone coupling) of two measures on `ℝ`: the law of
`(quantile μ U, quantile ν U)` for `U` uniform on `(0, 1)`. -/
noncomputable def quantileCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦ (quantile μ u, quantile ν u)

theorem measurable_quantile_prodMk (μ ν : Measure ℝ) :
    Measurable fun u ↦ (quantile μ u, quantile ν u) :=
  (measurable_quantile μ).prodMk (measurable_quantile ν)

instance (μ ν : Measure ℝ) : IsProbabilityMeasure (quantileCoupling μ ν) := by
  unfold quantileCoupling; infer_instance

/-- The quantile coupling is a coupling. -/
theorem isCoupling_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCoupling (quantileCoupling μ ν) μ ν := by
  refine ⟨?_, ?_⟩
  · rw [quantileCoupling, Measure.map_map measurable_fst (measurable_quantile_prodMk μ ν)]
    exact map_quantile_volume μ
  · rw [quantileCoupling, Measure.map_map measurable_snd (measurable_quantile_prodMk μ ν)]
    exact map_quantile_volume ν

/-- The quantile coupling puts on the pairs straddling `v` exactly the mass `|F v - G v|`. -/
theorem quantileCoupling_straddleSet (μ ν : Measure ℝ) (v : ℝ) :
    quantileCoupling μ ν (straddleSet v) = ENNReal.ofReal |cdf μ v - cdf ν v| := by
  rw [quantileCoupling, Measure.map_apply (measurable_quantile_prodMk μ ν)
    (measurableSet_straddleSet v), Measure.restrict_apply
    ((measurable_quantile_prodMk μ ν) (measurableSet_straddleSet v))]
  have hset : (fun u ↦ (quantile μ u, quantile ν u)) ⁻¹' straddleSet v ∩ Ioo 0 1 =
      uIoc (cdf μ v) (cdf ν v) ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_straddleSet, mem_uIoc]
    refine and_congr_left fun hu ↦ ?_
    rw [quantile_le_iff hu, quantile_le_iff hu, lt_quantile_iff hu, lt_quantile_iff hu]
    tauto
  rw [hset]
  apply le_antisymm
  · exact (measure_mono inter_subset_left).trans_eq (by rw [Real.volume_uIoc, abs_sub_comm])
  · calc ENNReal.ofReal |cdf μ v - cdf ν v| = volume (uIoc (cdf μ v) (cdf ν v) \ {1}) := by
          rw [measure_sdiff_null (measure_singleton 1), Real.volume_uIoc, abs_sub_comm]
      _ ≤ volume (uIoc (cdf μ v) (cdf ν v) ∩ Ioo 0 1) := by
          refine measure_mono fun u ⟨hu, hu1⟩ ↦ ⟨hu, ?_, ?_⟩
          · exact (le_min (cdf_nonneg μ v) (cdf_nonneg ν v)).trans_lt hu.1
          · exact lt_of_le_of_ne (hu.2.trans (max_le (cdf_le_one μ v) (cdf_le_one ν v))) hu1

/-- The quantile coupling attains `∫ |F - G|`. -/
theorem lintegral_quantileCoupling (μ ν : Measure ℝ) :
    ∫⁻ p, edist p.1 p.2 ∂quantileCoupling μ ν = ∫⁻ v, ENNReal.ofReal |cdf μ v - cdf ν v| := by
  rw [← lintegral_measure_straddleSet]
  exact lintegral_congr (quantileCoupling_straddleSet μ ν)

/-- **Vallender's identity.** The Wasserstein-1 distance of two probability measures on `ℝ` is the
`L¹` distance of their distribution functions, `W₁(μ, ν) = ∫ |F x - G x| dx`, with both sides in
`ℝ≥0∞`. The infimum over couplings is attained by the quantile coupling. [panaretos2019]
(Section 1.2, "Explicit solutions", arXiv v3) states the identity for laws with finite first
moments. The extended-real formulation covers infinite distances and needs no moment
assumption. See also [peyre2019], Remark 2.28, (2.35), for the same CDF formula. The original
source [vallender1974] could not be checked. -/
@[main_result, cite panaretos2019 "Section 1.2 (arXiv v3)" (relation := generalizes)]
theorem vallenderIdentity (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    wassersteinOneEDist μ ν = ∫⁻ v, ENNReal.ofReal |cdf μ v - cdf ν v| :=
  le_antisymm
    ((wassersteinOneEDist_le_lintegral (isCoupling_quantileCoupling μ ν)).trans_eq
      (lintegral_quantileCoupling μ ν))
    (le_wassersteinOneEDist fun _ hπ ↦ lintegral_abs_cdf_sub_le_lintegral hπ)

/-- The quantile coupling is an optimal coupling. -/
theorem wassersteinOneEDist_eq_lintegral_quantileCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOneEDist μ ν = ∫⁻ p, edist p.1 p.2 ∂quantileCoupling μ ν := by
  rw [lintegral_quantileCoupling, vallenderIdentity]

theorem measurable_abs_cdf_sub (μ ν : Measure ℝ) : Measurable fun v ↦ |cdf μ v - cdf ν v| :=
  continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)

/-- The real Wasserstein-1 distance is the `L¹` distance of the distribution functions. Both sides
are `0` when `W₁(μ, ν) = ∞`; see `wassersteinOneEDist_lt_top_of_integrable` for finiteness. -/
theorem wassersteinOneDist_eq_integral_abs_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : wassersteinOneDist μ ν = ∫ v, |cdf μ v - cdf ν v| := by
  rw [wassersteinOneDist, vallenderIdentity,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (measurable_abs_cdf_sub μ ν).aestronglyMeasurable]

/-- Probability measures on `ℝ` with finite first moments are at finite Wasserstein-1
distance. -/
theorem wassersteinOneEDist_lt_top_of_integrable [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    wassersteinOneEDist μ ν < ∞ := by
  refine wassersteinOneEDist_lt_top 0 ?_ ?_
  · simpa [edist_dist, Real.dist_eq, ← Real.enorm_eq_ofReal_abs, HasFiniteIntegral] using hμ.2
  · simpa [edist_dist, Real.dist_eq, ← Real.enorm_eq_ofReal_abs, HasFiniteIntegral] using hν.2

/-- For probability measures with finite first moments, `|F - G|` is integrable. -/
theorem integrable_abs_cdf_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable fun v ↦ |cdf μ v - cdf ν v| := by
  refine ⟨(measurable_abs_cdf_sub μ ν).aestronglyMeasurable, ?_⟩
  have h := wassersteinOneEDist_lt_top_of_integrable hμ hν
  rw [vallenderIdentity] at h
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using h

/-- A probability measure carried by `[a, b]` has distribution function `0` to the left of `a`. -/
theorem cdf_eq_zero_of_lt [IsProbabilityMeasure μ] {a b v : ℝ} (hμ : μ (Icc a b) = 1)
    (hv : v < a) : cdf μ v = 0 := by
  have hc : μ (Icc a b)ᶜ = 0 := by rw [prob_compl_eq_zero_iff measurableSet_Icc, hμ]
  rw [cdf_eq_real, measureReal_eq_zero_iff]
  exact measure_mono_null (fun x hx ↦ fun h ↦ (lt_of_le_of_lt hx hv).not_ge h.1) hc

/-- A probability measure carried by `[a, b]` has distribution function `1` from `b` on. -/
theorem cdf_eq_one_of_le [IsProbabilityMeasure μ] {a b v : ℝ} (hμ : μ (Icc a b) = 1)
    (hv : b ≤ v) : cdf μ v = 1 := by
  refine le_antisymm (cdf_le_one μ v) ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg μ v), ofReal_cdf, ENNReal.ofReal_one, ← hμ]
  exact measure_mono fun x hx ↦ hx.2.trans hv

/-- **Vallender's identity on a compact interval.** For probability measures carried by `[a, b]`,
`W₁(μ, ν) = ∫_[a, b] |F - G|`. -/
theorem wassersteinOneEDist_eq_setLIntegral_Icc [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : μ (Icc a b) = 1) (hν : ν (Icc a b) = 1) :
    wassersteinOneEDist μ ν = ∫⁻ v in Icc a b, ENNReal.ofReal |cdf μ v - cdf ν v| := by
  rw [vallenderIdentity, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  by_cases hv : v ∈ Icc a b
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv]
    simp only
    rcases not_and_or.1 hv with hv | hv
    · rw [cdf_eq_zero_of_lt hμ (not_le.1 hv), cdf_eq_zero_of_lt hν (not_le.1 hv)]; simp
    · rw [cdf_eq_one_of_le hμ (not_le.1 hv).le, cdf_eq_one_of_le hν (not_le.1 hv).le]; simp

/-- **Vallender's identity on a compact interval, real form.** For probability measures carried
by `[a, b]`, `W₁(μ, ν) = ∫_a^b |F - G|`; the case of laws on a compact interval of the identity
of [panaretos2019], Section 1.2. -/
@[main_result, cite panaretos2019 "Section 1.2 (arXiv v3)" (relation := specializes)]
theorem vallenderIdentity_onInterval [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b) = 1)
    (hν : ν (Icc a b) = 1) :
    wassersteinOneDist μ ν = ∫ v in a..b, |cdf μ v - cdf ν v| := by
  have hab : a ≤ b := nonempty_Icc.1 (nonempty_of_measure_ne_zero (by rw [hμ]; exact one_ne_zero))
  rw [wassersteinOneDist, wassersteinOneEDist_eq_setLIntegral_Icc hμ hν,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (measurable_abs_cdf_sub μ ν).aestronglyMeasurable]

/-- Probability measures carried by a compact interval are at finite Wasserstein-1 distance. -/
theorem wassersteinOneEDist_lt_top_of_Icc [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : μ (Icc a b) = 1) (hν : ν (Icc a b) = 1) : wassersteinOneEDist μ ν < ∞ := by
  rw [wassersteinOneEDist_eq_setLIntegral_Icc hμ hν]
  refine (setLIntegral_mono measurable_const fun v _ ↦ ?_).trans_lt
    (by simp : ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) < ∞)
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [cdf_nonneg μ v, cdf_le_one μ v, cdf_nonneg ν v, cdf_le_one ν v]

/-- **Sup-norm by `L¹` norm for Lipschitz functions.** An `M`-Lipschitz function on `[a, b]` that
vanishes at `a` satisfies `|h v| ≤ 2 √(M ∫_a^b |h|)` for every `v ∈ [a, b]`: if `|h v| = δ`, then
`|h| ≥ δ / 2` on the interval `[v - δ / (2M), v] ⊆ [a, v]`. -/
theorem abs_le_two_mul_sqrt_mul_intervalIntegral {h : ℝ → ℝ} {a b v : ℝ} {M : ℝ≥0}
    (hh : LipschitzOnWith M h (Icc a b)) (ha : h a = 0) (hv : v ∈ Icc a b) :
    |h v| ≤ 2 * √(M * ∫ x in a..b, |h x|) := by
  set δ := |h v| with hδ
  rcases (abs_nonneg (h v)).eq_or_lt with h0 | hpos
  · rw [hδ, ← h0]; positivity
  have hab : a ≤ b := hv.1.trans hv.2
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |h x - h y| ≤ M * |x - y| := fun x hx y hy ↦ by
    simpa [Real.dist_eq] using hh.dist_le_mul x hx y hy
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hδM : δ ≤ M * (v - a) := by
    simpa [ha, abs_of_nonneg (sub_nonneg.2 hv.1)] using hlip v hv a haI
  have hM : (0 : ℝ) < M := by
    by_contra! hM0
    have : δ ≤ 0 := hδM.trans (by nlinarith [sub_nonneg.2 hv.1, (M : ℝ≥0).2])
    linarith
  set c := v - δ / (2 * M) with hc
  have hcpos : 0 < δ / (2 * M) := by positivity
  have hac : a ≤ c := by
    have : δ / (2 * M) ≤ (v - a) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hcv : c ≤ v := by linarith
  have hcont : ContinuousOn (fun x ↦ |h x|) (Icc a b) := hh.continuousOn.abs
  have hint : IntervalIntegrable (fun x ↦ |h x|) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hlow : ∀ x ∈ Icc c v, δ / 2 ≤ |h x| := fun x hx ↦ by
    have hxI : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hv.2⟩
    have h1 := hlip v hv x hxI
    have h2 : M * |v - x| ≤ δ / 2 := by
      rw [abs_of_nonneg (sub_nonneg.2 hx.2)]
      have : v - x ≤ δ / (2 * M) := by linarith [hx.1]
      calc (M : ℝ) * (v - x) ≤ M * (δ / (2 * M)) := by gcongr
        _ = δ / 2 := by field_simp
    have h3 := abs_sub_abs_le_abs_sub (h v) (h x)
    linarith
  have hI : δ ^ 2 / (4 * M) ≤ ∫ x in a..b, |h x| := by
    calc δ ^ 2 / (4 * M) = ∫ _ in c..v, δ / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hc]; field_simp; ring
      _ ≤ ∫ x in c..v, |h x| :=
          intervalIntegral.integral_mono_on hcv intervalIntegrable_const
            (hint.mono_set (by rw [uIcc_of_le hcv, uIcc_of_le hab]; exact Icc_subset_Icc hac hv.2))
            hlow
      _ ≤ ∫ x in a..b, |h x| :=
          intervalIntegral.integral_mono_interval hac hcv hv.2
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hint
  have hsq : δ ^ 2 ≤ 4 * (M * ∫ x in a..b, |h x|) := by
    rw [div_le_iff₀ (by positivity)] at hI; linarith
  calc δ = √(δ ^ 2) := (Real.sqrt_sq hpos.le).symm
    _ ≤ √(4 * (M * ∫ x in a..b, |h x|)) := Real.sqrt_le_sqrt hsq
    _ = 2 * √(M * ∫ x in a..b, |h x|) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- **The Wasserstein distance controls the Kolmogorov distance under a Lipschitz bound.** Let `μ`
and `ν` be probability measures carried by `[a, b]` with `F a = G a` (no differing atoms at `a`)
whose distribution functions differ by an `M`-Lipschitz function on `[a, b]` (for instance, both
have densities bounded by `M` on `[a, b]`). Then `|F v - G v| ≤ 2 √(M W₁(μ, ν))` on `[a, b]`. -/
@[main_result, folklore]
theorem cdfDifference_le_of_wassersteinOneDist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b v : ℝ} {M : ℝ≥0} (hμ : μ (Icc a b) = 1)
    (hν : ν (Icc a b) = 1) (hlip : LipschitzOnWith M (fun x ↦ cdf μ x - cdf ν x) (Icc a b))
    (ha : cdf μ a = cdf ν a) (hv : v ∈ Icc a b) :
    |cdf μ v - cdf ν v| ≤ 2 * √(M * wassersteinOneDist μ ν) := by
  rw [vallenderIdentity_onInterval hμ hν]
  exact abs_le_two_mul_sqrt_mul_intervalIntegral hlip (sub_eq_zero.2 ha) hv

end ProbabilityTheory

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.wassersteinOneEDist_eq_lintegral_abs_cdf_sub :=
  ProbabilityTheory.vallenderIdentity

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.wassersteinOneDist_eq_intervalIntegral_abs_cdf_sub :=
  ProbabilityTheory.vallenderIdentity_onInterval

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.abs_cdf_sub_le_two_mul_sqrt_mul_wassersteinOneDist :=
  ProbabilityTheory.cdfDifference_le_of_wassersteinOneDist

end OptimizationDynamics
