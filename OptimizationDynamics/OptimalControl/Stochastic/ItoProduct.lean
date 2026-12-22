/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerIntervals
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin

/-!
# Wiener Itô Product Formula and Time-Dependent Pathwise Itô Formula

This module formalizes the unconditional `L²` Itô product expectation formula for predictable
Itô processes on the constructed Wiener space `wienerMeasure`:

* `wienerItoProduct_expected_eq` / `wienerItoProduct_expected_subinterval`: unconditional Itô
  product expectation formula for arbitrary predictable `L²` Itô processes with `ℱ₀`-measurable
  square-integrable initial data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Predictable slices, martingale orthogonality, and Itô product expectation -/

/-- Freezing the time coordinate of a path maps `(wienerFiltration s)` measurably into the
predictable σ-algebra. -/
theorem predictable_slice_measurable (s : ℝ≥0) :
    Measurable[wienerFiltration s, wienerFiltration.predictable]
      (fun ω : C(ℝ≥0, ℝ) ↦ (s, ω)) := by
  apply Measurable.of_comap_le
  rw [← MathFin.FilteredIto.CommonPredictable.generateFrom_predictableRect]
  refine MeasurableSpace.comap_le_iff_le_map.mpr (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
  change MeasurableSet[wienerFiltration s] ((fun ω ↦ (s, ω)) ⁻¹' S)
  rcases hS with ⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩
  · by_cases hs : s = 0
    · subst hs; convert hF₀; ext ω; simp [Set.mem_singleton_iff]
    · convert MeasurableSet.empty; ext ω; simp [hs]
  · by_cases hmem : a < s ∧ s ≤ b
    · have ha_le : wienerFiltration a ≤ wienerFiltration s := wienerFiltration.mono hmem.1.le
      convert ha_le F hF
      ext ω; simp [Set.mem_Ioc, hmem]
    · convert MeasurableSet.empty
      ext ω; simp [Set.mem_Ioc, hmem]

/-- Every fixed-time slice `ω ↦ φ (s, ω)` of a predictable `L²` element is strongly measurable
for `wienerFiltration s`. -/
theorem predictableL2_slice_stronglyMeasurable {T : ℝ≥0}
    (φ : PredictableL2 wienerMeasure wienerFiltration T) (s : ℝ≥0) :
    StronglyMeasurable[wienerFiltration s] (fun ω ↦ φ (s, ω)) :=
  (Lp.stronglyMeasurable φ).comp_measurable (predictable_slice_measurable s)

/-- Conditional expectation pull-out identity in `L²(wienerMeasure)`. -/
theorem integral_mul_condExp_eq {m : MeasurableSpace C(ℝ≥0, ℝ)}
    (hm : m ≤ ContinuousMap.measurableSpace) {f g : C(ℝ≥0, ℝ) → ℝ}
    (hf_m : StronglyMeasurable[m] f) (hf2 : MemLp f 2 wienerMeasure)
    (hg2 : MemLp g 2 wienerMeasure) :
    ∫ ω, f ω * (wienerMeasure[g | m]) ω ∂wienerMeasure = ∫ ω, f ω * g ω ∂wienerMeasure := by
  have hfg : Integrable (f * g) wienerMeasure := hf2.integrable_mul hg2
  change ∫ ω, f ω * (wienerMeasure[g | m]) ω ∂wienerMeasure = ∫ ω, (f * g) ω ∂wienerMeasure
  rw [← integral_condExp (μ := wienerMeasure) hm (f := f * g)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf_m hfg
    (hg2.integrable one_le_two)).symm

/-- `wienerItoIntegralAt T t γ` agrees in `Lp` with `wienerItoIntegral T` on the band `[0, t]`. -/
theorem wienerItoIntegralAt_eq_band {T t : ℝ≥0} (htT : t ≤ T)
    (γ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralAt T t γ = wienerItoIntegral T (wienerBandIntegrand T 0 t γ) := by
  apply Lp.ext
  have h1 := wienerBandIntegrand_integral T 0 t zero_le htT γ
  have h2 := wienerItoIntegralProcess_modification T γ htT
  have h0 := wienerItoIntegralProcess_zero_time T γ
  filter_upwards [h1, h2, h0] with ω hω1 hω2 hω0
  have h0_pt : wienerItoIntegralProcess T γ 0 ω = 0 := hω0
  have hsub : wienerItoIntegralProcess T γ t ω - wienerItoIntegralProcess T γ 0 ω =
      wienerItoIntegralProcess T γ t ω := by rw [h0_pt, sub_zero]
  exact hω2.symm.trans (hsub.symm.trans hω1.symm)

/-- The expectation of any continuous Wiener Itô integral slice vanishes on `[0, T]`. -/
theorem wienerItoIntegralProcess_integral_eq_zero {T t : ℝ≥0} (htT : t ≤ T)
    (γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, wienerItoIntegralProcess T γ t ω ∂wienerMeasure = 0 := by
  have hm := wienerItoIntegralProcess_modification T γ htT
  rw [integral_congr_ae hm, wienerItoIntegralAt_eq_band htT γ]
  exact wienerItoIntegral_integral_eq_zero T (wienerBandIntegrand T 0 t γ)

/-- Covariance (polarized Itô isometry) between two continuous Wiener Itô integrals at time `t`. -/
theorem wienerItoIntegralProcess_prod_expected_eq {T t : ℝ≥0} (htT : t ≤ T)
    (γ₁ γ₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure =
      ∫ s in Set.Ioc 0 t, (∫ ω, γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
  have hband_add : wienerBandIntegrand T 0 t (γ₁ + γ₂) =
      wienerBandIntegrand T 0 t γ₁ + wienerBandIntegrand T 0 t γ₂ := by
    apply Lp.ext
    filter_upwards [wienerBandIntegrand_ae T 0 t zero_le (γ₁ + γ₂),
      wienerBandIntegrand_ae T 0 t zero_le γ₁,
      wienerBandIntegrand_ae T 0 t zero_le γ₂,
      Lp.coeFn_add (wienerBandIntegrand T 0 t γ₁) (wienerBandIntegrand T 0 t γ₂),
      Lp.coeFn_add γ₁ γ₂] with z h12 h1 h2 hadd hγ
    rw [hadd, Pi.add_apply, h12, h1, h2]
    simp only [Set.indicator_apply]
    split_ifs with hz
    · simpa [Pi.add_apply] using hγ
    · simp
  have hband_sub : wienerBandIntegrand T 0 t (γ₁ - γ₂) =
      wienerBandIntegrand T 0 t γ₁ - wienerBandIntegrand T 0 t γ₂ := by
    apply Lp.ext
    filter_upwards [wienerBandIntegrand_ae T 0 t zero_le (γ₁ - γ₂),
      wienerBandIntegrand_ae T 0 t zero_le γ₁,
      wienerBandIntegrand_ae T 0 t zero_le γ₂,
      Lp.coeFn_sub (wienerBandIntegrand T 0 t γ₁) (wienerBandIntegrand T 0 t γ₂),
      Lp.coeFn_sub γ₁ γ₂] with z h12 h1 h2 hsub hγ
    rw [hsub, Pi.sub_apply, h12, h1, h2]
    simp only [Set.indicator_apply]
    split_ifs with hz
    · simpa [Pi.sub_apply] using hγ
    · simp
  have hM1 := wienerItoIntegralProcess_modification T γ₁ htT
  have hM2 := wienerItoIntegralProcess_modification T γ₂ htT
  have hL1 : MemLp (wienerItoIntegralProcess T γ₁ t) 2 wienerMeasure :=
    (Lp.memLp (wienerItoIntegralAt T t γ₁)).ae_eq hM1.symm
  have hL2 : MemLp (wienerItoIntegralProcess T γ₂ t) 2 wienerMeasure :=
    (Lp.memLp (wienerItoIntegralAt T t γ₂)).ae_eq hM2.symm
  have h_add_sq :
      ∫ ω, (wienerItoIntegralProcess T γ₁ t ω + wienerItoIntegralProcess T γ₂ t ω) ^ 2
        ∂wienerMeasure = ‖wienerBandIntegrand T 0 t (γ₁ + γ₂)‖ ^ 2 := by
    rw [← wienerItoIntegral_norm T (wienerBandIntegrand T 0 t (γ₁ + γ₂)),
      hband_add, map_add, ← wienerItoIntegralAt_eq_band htT γ₁,
      ← wienerItoIntegralAt_eq_band htT γ₂, MathFin.lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [hM1, hM2,
      Lp.coeFn_add (wienerItoIntegralAt T t γ₁) (wienerItoIntegralAt T t γ₂)] with ω h1 h2 hadd
    rw [h1, h2, hadd, Pi.add_apply]
  have h_sub_sq :
      ∫ ω, (wienerItoIntegralProcess T γ₁ t ω - wienerItoIntegralProcess T γ₂ t ω) ^ 2
        ∂wienerMeasure = ‖wienerBandIntegrand T 0 t (γ₁ - γ₂)‖ ^ 2 := by
    rw [← wienerItoIntegral_norm T (wienerBandIntegrand T 0 t (γ₁ - γ₂)),
      hband_sub, map_sub, ← wienerItoIntegralAt_eq_band htT γ₁,
      ← wienerItoIntegralAt_eq_band htT γ₂, MathFin.lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [hM1, hM2,
      Lp.coeFn_sub (wienerItoIntegralAt T t γ₁) (wienerItoIntegralAt T t γ₂)] with ω h1 h2 hsub
    rw [h1, h2, hsub, Pi.sub_apply]
  have hLHS :
      ∫ ω, wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure =
        (‖wienerBandIntegrand T 0 t (γ₁ + γ₂)‖ ^ 2 -
          ‖wienerBandIntegrand T 0 t (γ₁ - γ₂)‖ ^ 2) / 4 := by
    have h_sub :
        (∫ ω, (wienerItoIntegralProcess T γ₁ t ω + wienerItoIntegralProcess T γ₂ t ω) ^ 2
            ∂wienerMeasure) -
          (∫ ω, (wienerItoIntegralProcess T γ₁ t ω - wienerItoIntegralProcess T γ₂ t ω) ^ 2
            ∂wienerMeasure) =
          ∫ ω, ((wienerItoIntegralProcess T γ₁ t ω + wienerItoIntegralProcess T γ₂ t ω) ^ 2 -
            (wienerItoIntegralProcess T γ₁ t ω - wienerItoIntegralProcess T γ₂ t ω) ^ 2)
            ∂wienerMeasure :=
      (integral_sub (hL1.add hL2).integrable_sq (hL1.sub hL2).integrable_sq).symm
    rw [← h_add_sq, ← h_sub_sq, h_sub, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; ring)
  rw [hLHS, wienerBandIntegrand_norm_sq T 0 t zero_le htT (γ₁ + γ₂),
    wienerBandIntegrand_norm_sq T 0 t zero_le htT (γ₁ - γ₂)]
  have h_int_sq (γ : PredictableL2 wienerMeasure wienerFiltration T) :
      Integrable (fun s ↦ ∫ ω, γ (s, ω) ^ 2 ∂wienerMeasure)
        (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
    have hprod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp γ)).integrable_sq
    exact hprod.integral_prod_left.mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  rw [← integral_sub (h_int_sq (γ₁ + γ₂)) (h_int_sq (γ₁ - γ₂)), ← integral_div]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  have h_sub_meas : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
  have h_add_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_add γ₁ γ₂))
  have h_sub_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub γ₁ γ₂))
  have hadd_sq := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp (γ₁ + γ₂))).integrable_sq.prod_right_ae
  have hsub_sq := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp (γ₁ - γ₂))).integrable_sq.prod_right_ae
  filter_upwards [ae_mono h_sub_meas h_add_ae, ae_mono h_sub_meas h_sub_ae,
    ae_mono h_sub_meas hadd_sq, ae_mono h_sub_meas hsub_sq] with s hs_add hs_sub ha hb
  rw [← integral_sub ha hb, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hs_add, hs_sub] with ω hω_add hω_sub
  rw [hω_add, Pi.add_apply, hω_sub, Pi.sub_apply]
  ring

/-- Pathwise integration by parts for Lebesgue integrals on `(0, t]`. -/
theorem drift_integral_mul_eq {t : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) brownianTimeMeasure)
    (hg : IntegrableOn g (Set.Ioc 0 t) brownianTimeMeasure) :
    IntegrableOn (fun s ↦
        (∫ r in Set.Ioc 0 s, g r ∂brownianTimeMeasure) * f s +
          (∫ r in Set.Ioc 0 s, f r ∂brownianTimeMeasure) * g s)
      (Set.Ioc 0 t) brownianTimeMeasure ∧
    (∫ s in Set.Ioc 0 t, f s ∂brownianTimeMeasure) *
        (∫ r in Set.Ioc 0 t, g r ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        ((∫ r in Set.Ioc 0 s, g r ∂brownianTimeMeasure) * f s +
          (∫ r in Set.Ioc 0 s, f r ∂brownianTimeMeasure) * g s) ∂brownianTimeMeasure := by
  let μt : Measure ℝ≥0 := brownianTimeMeasure.restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hf_int : Integrable f μt := hf
  have hg_int : Integrable g μt := hg
  have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μt.prod μt) :=
    hf_int.mul_prod hg_int
  have h_mul : (∫ s, f s ∂μt) * (∫ r, g r ∂μt) = ∫ p, f p.1 * g p.2 ∂(μt.prod μt) :=
    (integral_prod_mul f g).symm
  have hm1 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hm2 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hp1_int := hprod_int.indicator hm1
  have hp2_int := hprod_int.indicator hm2
  have h_split :
      ∫ p : ℝ≥0 × ℝ≥0, f p.1 * g p.2 ∂(μt.prod μt) =
        ∫ p : ℝ≥0 × ℝ≥0, ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator (fun p ↦ f p.1 * g p.2) p
          ∂(μt.prod μt) +
        ∫ p : ℝ≥0 × ℝ≥0, ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator (fun p ↦ f p.1 * g p.2) p
          ∂(μt.prod μt) := by
    rw [← integral_add hp1_int hp2_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases h : p.2 ≤ p.1
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have h_eq1 : (fun s ↦ ∫ r, ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator
      (fun p ↦ f p.1 * g p.2) (s, r) ∂μt) =ᵐ[μt]
      fun s ↦ (∫ r in Set.Ioc 0 s, g r ∂brownianTimeMeasure) * f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h_fn : (fun r ↦ ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator
        (fun p ↦ f p.1 * g p.2) (s, r)) =
        (Set.Iic s).indicator (fun r ↦ f s * g r) := by
      ext r; by_cases hr : r ≤ s <;> simp [Set.mem_Iic, hr]
    have h_inter : Set.Ioc 0 t ∩ Set.Iic s = Set.Ioc 0 s := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [h_fn, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, h_inter, integral_const_mul, mul_comm]
  have hr_null (r : ℝ≥0) : brownianTimeMeasure ({r} : Set ℝ≥0) = 0 := by
    have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ici
    change (volume.comap ((↑) : ℝ≥0 → ℝ)) {r} = 0
    rw [hemb.comap_apply]; simp [Set.image_singleton]
  have h_eq2 : (fun r ↦ ∫ s, ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator
      (fun p ↦ f p.1 * g p.2) (s, r) ∂μt) =ᵐ[μt]
      fun r ↦ (∫ s in Set.Ioc 0 r, f s ∂brownianTimeMeasure) * g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h_fn : (fun s ↦ ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator
        (fun p ↦ f p.1 * g p.2) (s, r)) =
        (Set.Iio r).indicator (fun s ↦ f s * g r) := by
      ext s; by_cases hs : s < r <;> simp [Set.mem_Iio, hs]
    have h_int_eq : (∫ s in Set.Ioc 0 t ∩ Set.Iio r, f s * g r ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc 0 r, f s * g r ∂brownianTimeMeasure := by
      refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      refine ⟨measure_mono_null ?_ (hr_null r), measure_mono_null ?_ (hr_null r)⟩
      · intro s ⟨hs1, hs2⟩
        exact False.elim (hs2 ⟨hs1.1.1, hs1.2.le⟩)
      · intro s ⟨hs1, hs2⟩
        by_contra hne
        have hne' : s ≠ r := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
        have hs1' : s ∈ Set.Ioc 0 r := hs1
        exact hs2 ⟨⟨hs1'.1, hs1'.2.trans hr.2⟩,
          lt_of_le_of_ne hs1'.2 (Subtype.coe_ne_coe.mpr hne')⟩
    rw [h_fn, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm, h_int_eq, integral_mul_const]
  have hint1 : Integrable (fun s ↦ (∫ r in Set.Ioc 0 s, g r ∂brownianTimeMeasure) * f s) μt :=
    hp1_int.integral_prod_left.congr h_eq1
  have hint2 : Integrable (fun s ↦ (∫ r in Set.Ioc 0 s, f r ∂brownianTimeMeasure) * g s) μt :=
    hp2_int.integral_prod_right.congr h_eq2
  refine ⟨hint1.add hint2, ?_⟩
  rw [h_mul, h_split, integral_prod _ hp1_int, integral_prod_symm _ hp2_int,
    integral_congr_ae h_eq1, integral_congr_ae h_eq2]
  exact (integral_add hint1 hint2).symm

/-- Cross-term expectation between a drift integral and a continuous Itô integral. -/
theorem wienerDrift_mul_itoIntegral_expected_eq {T t : ℝ≥0} (htT : t ≤ T)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ ω, wienerDriftProcess T β t ω * wienerItoIntegralProcess T γ t ω ∂wienerMeasure =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, β (s, ω) * wienerItoIntegralProcess T γ s ω ∂wienerMeasure) ∂brownianTimeMeasure := by
  let μs : Measure ℝ≥0 := brownianTimeMeasure.restrict (Set.Ioc 0 t)
  have hfin_s : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hM_eq := wienerItoIntegralProcess_modification T γ htT
  have hM_mem : MemLp (wienerItoIntegralProcess T γ t) 2 wienerMeasure :=
    (Lp.memLp (wienerItoIntegralAt T t γ)).ae_eq hM_eq.symm
  have hD_eq := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β htT
  have hβ_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β))
  have hβ_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β z ^ 2) (μs.prod wienerMeasure) :=
    hβ_prod.integrable_sq.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hM_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerItoIntegralProcess T γ t z.2 ^ 2)
      (μs.prod wienerMeasure) :=
    hM_mem.integrable_sq.comp_snd (μ := μs)
  have hsm_prod : AEStronglyMeasurable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β z * wienerItoIntegralProcess T γ t z.2)
      (μs.prod wienerMeasure) := by
    have h1 : StronglyMeasurable (⇑β) :=
      (Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod
    have h2 : StronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerItoIntegralProcess T γ t z.2) :=
      (((wienerItoIntegralProcess_predictable T γ).stronglyAdapted t).mono
        (wienerFiltration.le t)).comp_measurable measurable_snd
    exact (h1.mul h2).aestronglyMeasurable
  have hprod_int : Integrable
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ β z * wienerItoIntegralProcess T γ t z.2)
      (μs.prod wienerMeasure) := by
    refine ((hβ_sq.add hM_sq).div_const 2).mono' hsm_prod ?_
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have h2ab : 2 * |β z * wienerItoIntegralProcess T γ t z.2| ≤
        β z ^ 2 + wienerItoIntegralProcess T γ t z.2 ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|β z| - |wienerItoIntegralProcess T γ t z.2|),
        sq_abs (β z), sq_abs (wienerItoIntegralProcess T γ t z.2)]
    change |β z * wienerItoIntegralProcess T γ t z.2| ≤
      (β z ^ 2 + wienerItoIntegralProcess T γ t z.2 ^ 2) / 2
    linarith
  have hLHS :
      ∫ ω, wienerDriftProcess T β t ω * wienerItoIntegralProcess T γ t ω ∂wienerMeasure =
        ∫ ω, (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) *
          wienerItoIntegralProcess T γ t ω ∂wienerMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hD_eq] with ω hω
    rw [show wienerDriftProcess T β t ω = ∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure from hω]
  rw [hLHS]
  have h_swap :
      ∫ ω, (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) *
          wienerItoIntegralProcess T γ t ω ∂wienerMeasure =
        ∫ s in Set.Ioc 0 t, (∫ ω, β (s, ω) * wienerItoIntegralProcess T γ t ω ∂wienerMeasure)
          ∂brownianTimeMeasure := by
    have h_mul_eq :
        ∫ ω, (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) *
            wienerItoIntegralProcess T γ t ω ∂wienerMeasure =
          ∫ ω, ∫ s, β (s, ω) * wienerItoIntegralProcess T γ t ω ∂μs ∂wienerMeasure := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact (integral_mul_const _ _).symm
    rw [h_mul_eq]
    exact (integral_integral_swap hprod_int).symm
  rw [h_swap]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  have h_sub_meas : μs ≤ MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
  have h_slice_sq := hβ_prod.integrable_sq.prod_right_ae
  filter_upwards [ae_mono h_sub_meas h_slice_sq, ae_restrict_mem measurableSet_Ioc] with s hs_sq hs
  have hβs_sm : StronglyMeasurable[wienerFiltration s] (fun ω ↦ β (s, ω)) :=
    predictableL2_slice_stronglyMeasurable β s
  have hβs_mem : MemLp (fun ω ↦ β (s, ω)) 2 wienerMeasure :=
    (memLp_two_iff_integrable_sq (hβs_sm.mono (wienerFiltration.le s)).aestronglyMeasurable).2 hs_sq
  have hmart := (wienerItoIntegralProcess_martingale T γ).condExp_ae_eq
    (i := (⟨s, hs.2.trans htT⟩ : Set.Iic T)) (j := ⟨t, htT⟩) (Subtype.mk_le_mk.mpr hs.2)
  have hcond : ∫ ω, β (s, ω) * wienerItoIntegralProcess T γ t ω ∂wienerMeasure =
      ∫ ω, β (s, ω) * (wienerMeasure[wienerItoIntegralProcess T γ t | wienerFiltration s]) ω
        ∂wienerMeasure :=
    (integral_mul_condExp_eq (wienerFiltration.le s) hβs_sm hβs_mem hM_mem).symm
  rw [hcond]
  refine integral_congr_ae ?_
  filter_upwards [hmart] with ω hω
  have hω' : (wienerMeasure[wienerItoIntegralProcess T γ t | wienerFiltration s]) ω =
      wienerItoIntegralProcess T γ s ω := hω
  rw [hω']

/-- **Itô product expectation formula for predictable `L²` Itô processes.**
For two continuous predictable `L²` Itô processes `X_t = X₀ + ∫₀ᵗ β₁ ds + ∫₀ᵗ γ₁ dW_s` and
`Y_t = Y₀ + ∫₀ᵗ β₂ ds + ∫₀ᵗ γ₂ dW_s` with `ℱ₀`-measurable square-integrable initial states
`X₀, Y₀`, the cross-moment satisfies
`E[X_t Y_t] - E[X₀ Y₀] = ∫₀ᵗ E[X_s β₂(s) + Y_s β₁(s) + γ₁(s) γ₂(s)] ds`.

This differs from [yongzhou1999] by deriving the product expectation directly from predictable
slice measurability, martingale pull-out, and polarized Wiener Itô isometry without smoothness
or boundedness assumptions on the coefficients. -/
@[main_result, cite yongzhou1999 "Chapter 1, Theorem 4.1 (Itô product expectation formula)"
  (relation := adapted)]
theorem wienerItoProduct_expected_eq {T t : ℝ≥0} (htT : t ≤ T)
    {X₀ Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hX₀_meas : StronglyMeasurable[wienerFiltration 0] X₀)
    (hY₀_meas : StronglyMeasurable[wienerFiltration 0] Y₀)
    (hX₀_mem : MemLp X₀ 2 wienerMeasure) (hY₀_mem : MemLp Y₀ 2 wienerMeasure)
    (β₁ β₂ γ₁ γ₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      X₀ ω + wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T γ₁ s ω
    let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₀ ω + wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T γ₂ s ω
    (∫ ω, X t ω * Y t ω ∂wienerMeasure) - (∫ ω, X₀ ω * Y₀ ω ∂wienerMeasure) =
      ∫ s in Set.Ioc 0 t, (∫ ω, X s ω * β₂ (s, ω) + Y s ω * β₁ (s, ω) +
        γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
  intro X Y
  let μs : Measure ℝ≥0 := brownianTimeMeasure.restrict (Set.Ioc 0 t)
  have hfin_s : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hD1_mem (s : ℝ≥0) (hsT : s ≤ T) : MemLp (wienerDriftProcess T β₁ s) 2 wienerMeasure :=
    wienerDriftProcess_memLp T β₁ hsT
  have hD2_mem (s : ℝ≥0) (hsT : s ≤ T) : MemLp (wienerDriftProcess T β₂ s) 2 wienerMeasure :=
    wienerDriftProcess_memLp T β₂ hsT
  have hM1_mem (s : ℝ≥0) (hsT : s ≤ T) :
      MemLp (wienerItoIntegralProcess T γ₁ s) 2 wienerMeasure :=
    (Lp.memLp (wienerItoIntegralAt T s γ₁)).ae_eq
      (wienerItoIntegralProcess_modification T γ₁ hsT).symm
  have hM2_mem (s : ℝ≥0) (hsT : s ≤ T) :
      MemLp (wienerItoIntegralProcess T γ₂ s) 2 wienerMeasure :=
    (Lp.memLp (wienerItoIntegralAt T s γ₂)).ae_eq
      (wienerItoIntegralProcess_modification T γ₂ hsT).symm
  have hX_mem (s : ℝ≥0) (hsT : s ≤ T) : MemLp (X s) 2 wienerMeasure :=
    (hX₀_mem.add (hD1_mem s hsT)).add (hM1_mem s hsT)
  have hY_mem (s : ℝ≥0) (hsT : s ≤ T) : MemLp (Y s) 2 wienerMeasure :=
    (hY₀_mem.add (hD2_mem s hsT)).add (hM2_mem s hsT)
  have hA1_mem : MemLp (fun ω ↦ X₀ ω + wienerDriftProcess T β₁ t ω) 2 wienerMeasure :=
    hX₀_mem.add (hD1_mem t htT)
  have hA2_mem : MemLp (fun ω ↦ Y₀ ω + wienerDriftProcess T β₂ t ω) 2 wienerMeasure :=
    hY₀_mem.add (hD2_mem t htT)
  -- Initial cross-term expectations with martingales vanish
  have hX₀M₂ : ∫ ω, X₀ ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure = 0 := by
    have h0_mem : (0 : ℝ≥0) ∈ Set.Iic T := Set.mem_Iic.mpr (zero_le : (0 : ℝ≥0) ≤ T)
    have hmart := (wienerItoIntegralProcess_martingale T γ₂).condExp_ae_eq
      (i := (⟨(0 : ℝ≥0), h0_mem⟩ : Set.Iic T)) (j := ⟨t, htT⟩)
      (Subtype.mk_le_mk.mpr (zero_le : (0 : ℝ≥0) ≤ t))
    rw [← integral_mul_condExp_eq (wienerFiltration.le 0) hX₀_meas hX₀_mem (hM2_mem t htT)]
    refine (integral_congr_ae ?_).trans (by simp : ∫ _ω : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure = 0)
    filter_upwards [hmart, wienerItoIntegralProcess_zero_time T γ₂] with ω hω h0
    have hω' : (wienerMeasure[wienerItoIntegralProcess T γ₂ t | wienerFiltration 0]) ω =
        wienerItoIntegralProcess T γ₂ 0 ω := hω
    have h0' : wienerItoIntegralProcess T γ₂ 0 ω = 0 := h0
    rw [hω', h0', mul_zero]
  have hY₀M₁ : ∫ ω, Y₀ ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure = 0 := by
    have h0_mem : (0 : ℝ≥0) ∈ Set.Iic T := Set.mem_Iic.mpr (zero_le : (0 : ℝ≥0) ≤ T)
    have hmart := (wienerItoIntegralProcess_martingale T γ₁).condExp_ae_eq
      (i := (⟨(0 : ℝ≥0), h0_mem⟩ : Set.Iic T)) (j := ⟨t, htT⟩)
      (Subtype.mk_le_mk.mpr (zero_le : (0 : ℝ≥0) ≤ t))
    rw [← integral_mul_condExp_eq (wienerFiltration.le 0) hY₀_meas hY₀_mem (hM1_mem t htT)]
    refine (integral_congr_ae ?_).trans (by simp : ∫ _ω : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure = 0)
    filter_upwards [hmart, wienerItoIntegralProcess_zero_time T γ₁] with ω hω h0
    have hω' : (wienerMeasure[wienerItoIntegralProcess T γ₁ t | wienerFiltration 0]) ω =
        wienerItoIntegralProcess T γ₁ 0 ω := hω
    have h0' : wienerItoIntegralProcess T γ₁ 0 ω = 0 := h0
    rw [hω', h0', mul_zero]
  -- Split `E[X_t Y_t] - E[X₀ Y₀]` into the four bilinear blocks
  have hsplit_LHS :
      (∫ ω, X t ω * Y t ω ∂wienerMeasure) - (∫ ω, X₀ ω * Y₀ ω ∂wienerMeasure) =
        ((∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) ∂wienerMeasure) -
          ∫ ω, X₀ ω * Y₀ ω ∂wienerMeasure) +
        (∫ ω, wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure) +
        (∫ ω, wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure) +
        (∫ ω, wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω
          ∂wienerMeasure) := by
    have hXY : (fun ω ↦ X t ω * Y t ω) = fun ω ↦
        (X₀ ω + wienerDriftProcess T β₁ t ω) * (Y₀ ω + wienerDriftProcess T β₂ t ω) +
        X₀ ω * wienerItoIntegralProcess T γ₂ t ω +
        wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω +
        Y₀ ω * wienerItoIntegralProcess T γ₁ t ω +
        wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω +
        wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω := by
      ext ω; dsimp only [X, Y]; ring
    have i1 := hA1_mem.integrable_mul hA2_mem
    have i2 := hX₀_mem.integrable_mul (hM2_mem t htT)
    have i3 := (hD1_mem t htT).integrable_mul (hM2_mem t htT)
    have i4 := hY₀_mem.integrable_mul (hM1_mem t htT)
    have i5 := (hD2_mem t htT).integrable_mul (hM1_mem t htT)
    have i6 := (hM1_mem t htT).integrable_mul (hM2_mem t htT)
    have h_int_xy : ∫ ω, X t ω * Y t ω ∂wienerMeasure = ∫ ω,
        ((X₀ ω + wienerDriftProcess T β₁ t ω) * (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω +
          Y₀ ω * wienerItoIntegralProcess T γ₁ t ω +
          wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω +
          wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω)
          ∂wienerMeasure :=
      congrArg (integral wienerMeasure) hXY
    have h123456 : ∫ ω,
        ((X₀ ω + wienerDriftProcess T β₁ t ω) * (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω +
          Y₀ ω * wienerItoIntegralProcess T γ₁ t ω +
          wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω +
          wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω)
          ∂wienerMeasure =
        (∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) ∂wienerMeasure) +
          (∫ ω, X₀ ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure) +
          (∫ ω, wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure) +
          (∫ ω, Y₀ ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure) +
          (∫ ω, wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure) +
          (∫ ω, wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω
            ∂wienerMeasure) := by
      have i12 := i1.add i2
      have i123 := i12.add i3
      have i1234 := i123.add i4
      have i12345 := i1234.add i5
      have s12 : ∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure =
        (∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) ∂wienerMeasure) +
          ∫ ω, X₀ ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure := integral_add i1 i2
      have s123 : ∫ ω, ((X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure =
        (∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) +
            X₀ ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure) +
          ∫ ω, wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure :=
        integral_add i12 i3
      have s1234 : ∫ ω, (((X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω) +
          Y₀ ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure =
        (∫ ω, ((X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) +
            X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
            wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure) +
          ∫ ω, Y₀ ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure :=
        integral_add i123 i4
      have s12345 : ∫ ω, ((((X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω) +
          Y₀ ω * wienerItoIntegralProcess T γ₁ t ω) +
          wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure =
        (∫ ω, (((X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) +
            X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
            wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω) +
            Y₀ ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure) +
          ∫ ω, wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure :=
        integral_add i1234 i5
      have s123456 : ∫ ω, (((((X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) +
          X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
          wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω) +
          Y₀ ω * wienerItoIntegralProcess T γ₁ t ω) +
          wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω) +
          wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω ∂wienerMeasure =
        (∫ ω, ((((X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) +
            X₀ ω * wienerItoIntegralProcess T γ₂ t ω) +
            wienerDriftProcess T β₁ t ω * wienerItoIntegralProcess T γ₂ t ω) +
            Y₀ ω * wienerItoIntegralProcess T γ₁ t ω) +
            wienerDriftProcess T β₂ t ω * wienerItoIntegralProcess T γ₁ t ω ∂wienerMeasure) +
          ∫ ω, wienerItoIntegralProcess T γ₁ t ω * wienerItoIntegralProcess T γ₂ t ω
            ∂wienerMeasure :=
        integral_add i12345 i6
      rw [s123456, s12345, s1234, s123, s12]
    rw [h_int_xy, h123456, hX₀M₂, hY₀M₁]
    ring
  -- Product L² memberships
  have hβ1_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β₁))
  have hβ2_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β₂))
  have h_l2_mem (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
      MemLp (Function.uncurry
        (fun s ω ↦ wienerDriftProcess T β s ω + wienerItoIntegralProcess T γ s ω))
        2 (μs.prod wienerMeasure) := by
    let pLp := MathFin.FilteredIto.l2ItoProcessLp
      isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
      (fun ω ↦ ω.continuous) 0 β γ
    have hcae := ae_of_ae_trim wienerFiltration.predictable_le_prod
      (MathFin.FilteredIto.coeFn_l2ItoProcessLp
        isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
        (fun ω ↦ ω.continuous) 0 β γ)
    have hmem : MemLp (Function.uncurry
        (fun s ω ↦ wienerDriftProcess T β s ω + wienerItoIntegralProcess T γ s ω))
        2 ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) := by
      refine (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp pLp)).ae_eq ?_
      filter_upwards [hcae] with z hz
      rw [hz]
      change 0 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2 = _
      rw [zero_add]
      rfl
    exact hmem.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hX0_prod_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X₀ z.2) 2 (μs.prod wienerMeasure) :=
    hX₀_mem.comp_snd (μ := μs)
  have hY0_prod_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y₀ z.2) 2 (μs.prod wienerMeasure) :=
    hY₀_mem.comp_snd (μ := μs)
  have hM0_prod_ae :
      ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μs.prod wienerMeasure),
        wienerItoIntegralProcess T 0 z.1 z.2 = 0 := by
    have h1 := Measure.quasiMeasurePreserving_snd (μ := μs) (ν := wienerMeasure) |>.ae
      (wienerItoIntegralProcess_zero T)
    filter_upwards [h1, ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz hzt
    exact hz z.1 (hzt.2.trans htT)
  have hD0_ae (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂wienerMeasure, wienerDriftProcess T 0 s ω = 0 := by
    have h0 := wienerDriftProcess_second_moment_le T 0 hs
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h0
    have heq0 : ∫ ω, wienerDriftProcess T 0 s ω ^ 2 ∂wienerMeasure = 0 :=
      le_antisymm h0 (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsq0 : (fun ω ↦ wienerDriftProcess T 0 s ω ^ 2) =ᵐ[wienerMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (wienerDriftProcess_memLp T 0 hs).integrable_sq).mp heq0
    exact hsq0.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
  have hD0_prod_ae :
      ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μs.prod wienerMeasure),
        wienerDriftProcess T 0 z.1 z.2 = 0 := by
    have hsm0 : StronglyMeasurable (Function.uncurry (wienerDriftProcess T 0)) :=
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval 0).mono wienerFiltration.predictable_le_prod
    have hm_set : MeasurableSet {z : ℝ≥0 × C(ℝ≥0, ℝ) | wienerDriftProcess T 0 z.1 z.2 = 0} :=
      hsm0.measurable (measurableSet_singleton 0)
    rw [Measure.ae_prod_iff_ae_ae hm_set]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun s hs ↦ hD0_ae s (hs.2.trans htT))
  have hD1_prod_mem :
      MemLp (Function.uncurry (wienerDriftProcess T β₁)) 2 (μs.prod wienerMeasure) := by
    refine (h_l2_mem β₁ 0).ae_eq ?_
    filter_upwards [hM0_prod_ae] with z hz
    dsimp only [Function.uncurry]; rw [hz, add_zero]
  have hD2_prod_mem :
      MemLp (Function.uncurry (wienerDriftProcess T β₂)) 2 (μs.prod wienerMeasure) := by
    refine (h_l2_mem β₂ 0).ae_eq ?_
    filter_upwards [hM0_prod_ae] with z hz
    dsimp only [Function.uncurry]; rw [hz, add_zero]
  have hM1_prod_mem : MemLp (Function.uncurry (wienerItoIntegralProcess T γ₁)) 2
      (μs.prod wienerMeasure) := by
    refine (h_l2_mem 0 γ₁).ae_eq ?_
    filter_upwards [hD0_prod_ae] with z hz
    dsimp only [Function.uncurry]; rw [hz, zero_add]
  have hM2_prod_mem : MemLp (Function.uncurry (wienerItoIntegralProcess T γ₂)) 2
      (μs.prod wienerMeasure) := by
    refine (h_l2_mem 0 γ₂).ae_eq ?_
    filter_upwards [hD0_prod_ae] with z hz
    dsimp only [Function.uncurry]; rw [hz, zero_add]
  have hβ1_mem : MemLp (⇑β₁) 2 (μs.prod wienerMeasure) :=
    hβ1_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hβ2_mem : MemLp (⇑β₂) 2 (μs.prod wienerMeasure) :=
    hβ2_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hγ1_mem : MemLp (⇑γ₁) 2 (μs.prod wienerMeasure) :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ₁)).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hγ2_mem : MemLp (⇑γ₂) 2 (μs.prod wienerMeasure) :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ₂)).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  -- Drift-drift block via slice-wise substitution + Fubini + pathwise IBP
  let Dtilde (β : PredictableL2 wienerMeasure wienerFiltration T) (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
      ℝ :=
    ∫ r in Set.Ioc 0 s, β (r, ω) ∂brownianTimeMeasure
  have hDtilde_sm (β : PredictableL2 wienerMeasure wienerFiltration T) :
      StronglyMeasurable (Function.uncurry (Dtilde β)) := by
    let F : ℝ≥0 → (ℝ≥0 × C(ℝ≥0, ℝ)) → ℝ := fun r p ↦
      ({q : ℝ≥0 × (ℝ≥0 × C(ℝ≥0, ℝ)) | q.1 ≤ q.2.1}).indicator
        (fun q ↦ β (q.1, q.2.2)) (r, p)
    have hF_sm : StronglyMeasurable (Function.uncurry F) := by
      have hm_set : MeasurableSet {q : ℝ≥0 × (ℝ≥0 × C(ℝ≥0, ℝ)) | q.1 ≤ q.2.1} :=
        measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)
      have hβ_sm : StronglyMeasurable (fun q : ℝ≥0 × (ℝ≥0 × C(ℝ≥0, ℝ)) ↦ β (q.1, q.2.2)) :=
        ((Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod).comp_measurable
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact hβ_sm.indicator hm_set
    have h_eq : Function.uncurry (Dtilde β) =
        fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ∫ r, F r p ∂(brownianTimeMeasure.restrict (Set.Ioi 0)) := by
      ext p
      dsimp only [Function.uncurry, Dtilde, F]
      have h_fn : (fun r ↦ ({q : ℝ≥0 × (ℝ≥0 × C(ℝ≥0, ℝ)) | q.1 ≤ q.2.1}).indicator
          (fun q ↦ β (q.1, q.2.2)) (r, p)) = (Set.Iic p.1).indicator (fun r ↦ β (r, p.2)) := by
        ext r; by_cases hr : r ≤ p.1 <;> simp [Set.mem_Iic, hr]
      have h_set : Set.Ioc 0 p.1 = Set.Iic p.1 ∩ Set.Ioi 0 := by
        ext r; simp [Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi, and_comm]
      rw [h_fn, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        ← h_set]
    rw [h_eq]
    exact hF_sm.integral_prod_left
  have hD_eq_Dtilde (β : PredictableL2 wienerMeasure wienerFiltration T) :
      ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μs.prod wienerMeasure),
        wienerDriftProcess T β z.1 z.2 = Dtilde β z.1 z.2 := by
    have hsm1 : StronglyMeasurable (Function.uncurry (wienerDriftProcess T β)) :=
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β).mono wienerFiltration.predictable_le_prod
    have hm_set : MeasurableSet
        {z : ℝ≥0 × C(ℝ≥0, ℝ) | wienerDriftProcess T β z.1 z.2 = Dtilde β z.1 z.2} :=
      measurableSet_eq_fun hsm1.measurable (hDtilde_sm β).measurable
    rw [Measure.ae_prod_iff_ae_ae hm_set]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    exact MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β (hs.2.trans htT)
  have h_AA_prod_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (X₀ z.2 + wienerDriftProcess T β₁ z.1 z.2) * β₂ z +
        (Y₀ z.2 + wienerDriftProcess T β₂ z.1 z.2) * β₁ z) (μs.prod wienerMeasure) :=
    ((hX0_prod_mem.add hD1_prod_mem).integrable_mul hβ2_mem).add
      ((hY0_prod_mem.add hD2_prod_mem).integrable_mul hβ1_mem)
  have h_AA_tilde_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (X₀ z.2 + Dtilde β₁ z.1 z.2) * β₂ z +
        (Y₀ z.2 + Dtilde β₂ z.1 z.2) * β₁ z) (μs.prod wienerMeasure) := by
    refine h_AA_prod_int.congr ?_
    filter_upwards [hD_eq_Dtilde β₁, hD_eq_Dtilde β₂] with z h1 h2
    rw [h1, h2]
  have h_AA_path : ∀ᵐ ω ∂wienerMeasure,
      (X₀ ω + wienerDriftProcess T β₁ t ω) * (Y₀ ω + wienerDriftProcess T β₂ t ω) -
        X₀ ω * Y₀ ω =
      ∫ s in Set.Ioc 0 t,
        ((X₀ ω + Dtilde β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + Dtilde β₂ s ω) * β₁ (s, ω)) ∂brownianTimeMeasure := by
    have hD1_t := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β₁ htT
    have hD2_t := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β₂ htT
    have hβ1_slice := (hβ1_prod.integrable one_le_two).prod_left_ae
    have hβ2_slice := (hβ2_prod.integrable one_le_two).prod_left_ae
    filter_upwards [hD1_t, hD2_t, hβ1_slice, hβ2_slice] with ω hd1 hd2 hb1 hb2
    have h1_int : IntegrableOn (fun s ↦ β₁ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure :=
      hb1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
    have h2_int : IntegrableOn (fun s ↦ β₂ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure :=
      hb2.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
    obtain ⟨h_ibp_int, h_ibp⟩ := drift_integral_mul_eq h1_int h2_int
    have h_eq_integrand :
        (fun s ↦ (X₀ ω + Dtilde β₁ s ω) * β₂ (s, ω) + (Y₀ ω + Dtilde β₂ s ω) * β₁ (s, ω)) =
          fun s ↦ (X₀ ω * β₂ (s, ω) + Y₀ ω * β₁ (s, ω)) +
            ((∫ r in Set.Ioc 0 s, β₂ (r, ω) ∂brownianTimeMeasure) * β₁ (s, ω) +
              (∫ r in Set.Ioc 0 s, β₁ (r, ω) ∂brownianTimeMeasure) * β₂ (s, ω)) := by
      ext s; dsimp only [Dtilde]; ring
    have h_sum1 :
        ∫ s in Set.Ioc 0 t,
          ((X₀ ω * β₂ (s, ω) + Y₀ ω * β₁ (s, ω)) +
            ((∫ r in Set.Ioc 0 s, β₂ (r, ω) ∂brownianTimeMeasure) * β₁ (s, ω) +
              (∫ r in Set.Ioc 0 s, β₁ (r, ω) ∂brownianTimeMeasure) * β₂ (s, ω)))
            ∂brownianTimeMeasure =
        (∫ s in Set.Ioc 0 t, (X₀ ω * β₂ (s, ω) + Y₀ ω * β₁ (s, ω)) ∂brownianTimeMeasure) +
          ∫ s in Set.Ioc 0 t,
            ((∫ r in Set.Ioc 0 s, β₂ (r, ω) ∂brownianTimeMeasure) * β₁ (s, ω) +
              (∫ r in Set.Ioc 0 s, β₁ (r, ω) ∂brownianTimeMeasure) * β₂ (s, ω))
            ∂brownianTimeMeasure :=
      integral_add ((h2_int.const_mul (X₀ ω)).add (h1_int.const_mul (Y₀ ω))) h_ibp_int
    have h_sum2 :
        ∫ s in Set.Ioc 0 t, (X₀ ω * β₂ (s, ω) + Y₀ ω * β₁ (s, ω)) ∂brownianTimeMeasure =
          (∫ s in Set.Ioc 0 t, X₀ ω * β₂ (s, ω) ∂brownianTimeMeasure) +
            ∫ s in Set.Ioc 0 t, Y₀ ω * β₁ (s, ω) ∂brownianTimeMeasure :=
      integral_add (h2_int.const_mul (X₀ ω)) (h1_int.const_mul (Y₀ ω))
    rw [h_eq_integrand, h_sum1, h_sum2, integral_const_mul, integral_const_mul, ← h_ibp,
      ← show wienerDriftProcess T β₁ t ω = ∫ s in Set.Ioc 0 t, β₁ (s, ω) ∂brownianTimeMeasure
        from hd1,
      ← show wienerDriftProcess T β₂ t ω = ∫ r in Set.Ioc 0 t, β₂ (r, ω) ∂brownianTimeMeasure
        from hd2]
    ring
  have h_AA_exp :
      (∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
          (Y₀ ω + wienerDriftProcess T β₂ t ω) ∂wienerMeasure) -
        (∫ ω, X₀ ω * Y₀ ω ∂wienerMeasure) =
      ∫ s in Set.Ioc 0 t, (∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
        (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure := by
    have h_sub_AA :
        (∫ ω, (X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) ∂wienerMeasure) -
          (∫ ω, X₀ ω * Y₀ ω ∂wienerMeasure) =
          ∫ ω, ((X₀ ω + wienerDriftProcess T β₁ t ω) *
            (Y₀ ω + wienerDriftProcess T β₂ t ω) - X₀ ω * Y₀ ω) ∂wienerMeasure :=
      (integral_sub (hA1_mem.integrable_mul hA2_mem) (hX₀_mem.integrable_mul hY₀_mem)).symm
    have h_swap_AA :
        ∫ ω, (∫ s in Set.Ioc 0 t, ((X₀ ω + Dtilde β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + Dtilde β₂ s ω) * β₁ (s, ω)) ∂brownianTimeMeasure) ∂wienerMeasure =
          ∫ s in Set.Ioc 0 t, (∫ ω, (X₀ ω + Dtilde β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + Dtilde β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure :=
      (integral_integral_swap h_AA_tilde_int).symm
    rw [h_sub_AA, integral_congr_ae h_AA_path, h_swap_AA]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs1 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β₁ (hs.2.trans htT)
    have hs2 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β₂ (hs.2.trans htT)
    refine integral_congr_ae ?_
    filter_upwards [hs1, hs2] with ω h1 h2
    have h1' : wienerDriftProcess T β₁ s ω = Dtilde β₁ s ω := h1
    have h2' : wienerDriftProcess T β₂ s ω = Dtilde β₂ s ω := h2
    rw [h1', h2']
  -- Combine all four blocks
  have h_int_AA : Integrable (fun s ↦ ∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
      (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) μs :=
    h_AA_prod_int.integral_prod_left
  have h_int_DM1 : Integrable
      (fun s ↦ ∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure) μs :=
    (hβ1_mem.integrable_mul hM2_prod_mem).integral_prod_left
  have h_int_DM2 : Integrable
      (fun s ↦ ∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure) μs :=
    (hβ2_mem.integrable_mul hM1_prod_mem).integral_prod_left
  have h_int_MM : Integrable (fun s ↦ ∫ ω, γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure) μs :=
    (hγ1_mem.integrable_mul hγ2_mem).integral_prod_left
  have h_slice_AA := h_AA_prod_int.prod_right_ae
  have h_slice_DM1 := (hβ1_mem.integrable_mul hM2_prod_mem).prod_right_ae
  have h_slice_DM2 := (hβ2_mem.integrable_mul hM1_prod_mem).prod_right_ae
  have h_slice_MM := (hγ1_mem.integrable_mul hγ2_mem).prod_right_ae
  have h_comb_1 :
      (∫ s in Set.Ioc 0 t, (∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure)
          ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 t, (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure)
          ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        ((∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
          (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure))
          ∂brownianTimeMeasure :=
    (integral_add h_int_AA h_int_DM1).symm
  have h_comb_2 :
      (∫ s in Set.Ioc 0 t,
        ((∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
          (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure))
          ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 t, (∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure)
          ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        (((∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
          (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure)) +
          (∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure))
          ∂brownianTimeMeasure :=
    (integral_add (h_int_AA.add h_int_DM1) h_int_DM2).symm
  have h_comb_3 :
      (∫ s in Set.Ioc 0 t,
        (((∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
          (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure)) +
          (∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure))
          ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 t, (∫ ω, γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 t,
        ((((∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
            (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
          (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure)) +
          (∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure)) +
          (∫ ω, γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure))
          ∂brownianTimeMeasure :=
    (integral_add ((h_int_AA.add h_int_DM1).add h_int_DM2) h_int_MM).symm
  rw [hsplit_LHS, h_AA_exp,
    wienerDrift_mul_itoIntegral_expected_eq htT β₁ γ₂,
    wienerDrift_mul_itoIntegral_expected_eq htT β₂ γ₁,
    wienerItoIntegralProcess_prod_expected_eq htT γ₁ γ₂,
    h_comb_1, h_comb_2, h_comb_3]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [h_slice_AA, h_slice_DM1, h_slice_DM2, h_slice_MM] with s haa hdm1 hdm2 hmm
  dsimp only [Pi.mul_apply, Function.uncurry] at hdm1 hdm2 hmm
  have s1 :
      (∫ ω, (X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω) ∂wienerMeasure) +
        (∫ ω, β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure) =
      ∫ ω, ((X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω)) +
        β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure :=
    (integral_add haa hdm1).symm
  have s2 :
      (∫ ω, ((X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω)) +
        β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω ∂wienerMeasure) +
        (∫ ω, β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure) =
      ∫ ω, (((X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω)) +
        β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω) +
        β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure :=
    (integral_add (haa.add hdm1) hdm2).symm
  have s3 :
      (∫ ω, (((X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω)) +
        β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω) +
        β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω ∂wienerMeasure) +
        (∫ ω, γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure) =
      ∫ ω, ((((X₀ ω + wienerDriftProcess T β₁ s ω) * β₂ (s, ω) +
          (Y₀ ω + wienerDriftProcess T β₂ s ω) * β₁ (s, ω)) +
        β₁ (s, ω) * wienerItoIntegralProcess T γ₂ s ω) +
        β₂ (s, ω) * wienerItoIntegralProcess T γ₁ s ω) +
        γ₁ (s, ω) * γ₂ (s, ω) ∂wienerMeasure :=
    (integral_add ((haa.add hdm1).add hdm2) hmm).symm
  rw [s1, s2, s3]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [X, Y]
  ring

/-- Subinterval version of `wienerItoProduct_expected_eq` on `(s, t]` for `s ≤ t ≤ T`. -/
theorem wienerItoProduct_expected_subinterval {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {X₀ Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hX₀_meas : StronglyMeasurable[wienerFiltration 0] X₀)
    (hY₀_meas : StronglyMeasurable[wienerFiltration 0] Y₀)
    (hX₀_mem : MemLp X₀ 2 wienerMeasure) (hY₀_mem : MemLp Y₀ 2 wienerMeasure)
    (β₁ β₂ γ₁ γ₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r ω ↦
      X₀ ω + wienerDriftProcess T β₁ r ω + wienerItoIntegralProcess T γ₁ r ω
    let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r ω ↦
      Y₀ ω + wienerDriftProcess T β₂ r ω + wienerItoIntegralProcess T γ₂ r ω
    (∫ ω, X t ω * Y t ω ∂wienerMeasure) - (∫ ω, X s ω * Y s ω ∂wienerMeasure) =
      ∫ r in Set.Ioc s t, (∫ ω, X r ω * β₂ (r, ω) + Y r ω * β₁ (r, ω) +
        γ₁ (r, ω) * γ₂ (r, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
  intro X Y
  have ht := wienerItoProduct_expected_eq htT hX₀_meas hY₀_meas hX₀_mem hY₀_mem β₁ β₂ γ₁ γ₂
  have hs := wienerItoProduct_expected_eq (hst.trans htT) hX₀_meas hY₀_meas hX₀_mem hY₀_mem
    β₁ β₂ γ₁ γ₂
  dsimp only at ht hs
  let μt := brownianTimeMeasure.restrict (Set.Ioc 0 t)
  have hfin_t : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_prod_int : Integrable (fun r ↦ ∫ ω, X r ω * β₂ (r, ω) + Y r ω * β₁ (r, ω) +
      γ₁ (r, ω) * γ₂ (r, ω) ∂wienerMeasure) (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := by
    have h_l2 (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
        MemLp (Function.uncurry
          (fun r ω ↦ wienerDriftProcess T β r ω + wienerItoIntegralProcess T γ r ω))
          2 (μt.prod wienerMeasure) := by
      let pLp := MathFin.FilteredIto.l2ItoProcessLp
        isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
        (fun ω ↦ ω.continuous) 0 β γ
      have hcae := ae_of_ae_trim wienerFiltration.predictable_le_prod
        (MathFin.FilteredIto.coeFn_l2ItoProcessLp
          isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
          (fun ω ↦ ω.continuous) 0 β γ)
      refine ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp pLp)).ae_eq ?_
        ).mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
      filter_upwards [hcae] with z hz
      rw [hz]
      change 0 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2 = _
      rw [zero_add]
      rfl
    have hXm : MemLp (Function.uncurry X) 2 (μt.prod wienerMeasure) :=
      ((hX₀_mem.comp_snd (μ := μt)).add (h_l2 β₁ γ₁)).ae_eq (ae_of_all _ fun z ↦ by
        change X₀ z.2 + (wienerDriftProcess T β₁ z.1 z.2 + wienerItoIntegralProcess T γ₁ z.1 z.2) =
          X z.1 z.2
        dsimp only [X]; ring)
    have hYm : MemLp (Function.uncurry Y) 2 (μt.prod wienerMeasure) :=
      ((hY₀_mem.comp_snd (μ := μt)).add (h_l2 β₂ γ₂)).ae_eq (ae_of_all _ fun z ↦ by
        change Y₀ z.2 + (wienerDriftProcess T β₂ z.1 z.2 + wienerItoIntegralProcess T γ₂ z.1 z.2) =
          Y z.1 z.2
        dsimp only [Y]; ring)
    have hβ1m : MemLp (⇑β₁) 2 (μt.prod wienerMeasure) :=
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β₁)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hβ2m : MemLp (⇑β₂) 2 (μt.prod wienerMeasure) :=
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β₂)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hγ1m : MemLp (⇑γ₁) 2 (μt.prod wienerMeasure) :=
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ₁)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    have hγ2m : MemLp (⇑γ₂) 2 (μt.prod wienerMeasure) :=
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ₂)).mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
    exact (((hXm.integrable_mul hβ2m).add (hYm.integrable_mul hβ1m)).add
      (hγ1m.integrable_mul hγ2m)).integral_prod_left
  have h_split_int :
      ∫ r in Set.Ioc 0 t, (∫ ω, X r ω * β₂ (r, ω) + Y r ω * β₁ (r, ω) +
        γ₁ (r, ω) * γ₂ (r, ω) ∂wienerMeasure) ∂brownianTimeMeasure =
      (∫ r in Set.Ioc 0 s, (∫ ω, X r ω * β₂ (r, ω) + Y r ω * β₁ (r, ω) +
        γ₁ (r, ω) * γ₂ (r, ω) ∂wienerMeasure) ∂brownianTimeMeasure) +
      ∫ r in Set.Ioc s t, (∫ ω, X r ω * β₂ (r, ω) + Y r ω * β₁ (r, ω) +
        γ₁ (r, ω) * γ₂ (r, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
      (IntegrableOn.mono_set h_prod_int (Set.Ioc_subset_Ioc_right hst))
      (IntegrableOn.mono_set h_prod_int (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s)))
  linarith [ht, hs, h_split_int]

/-! ### 2. Pathwise time-dependent Itô formula -/

/-- Stopping `β, γ` at `a ≤ T` agrees with `wienerItoProcess` on `[0, a]` and freezes at `a`
for `[a, T]`. -/
theorem wienerItoProcess_band_eq {T a : ℝ≥0} (haT : a ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    (∀ᵐ ω ∂wienerMeasure, ∀ s ≤ a,
      wienerItoProcess T x₀ (wienerBandIntegrand T 0 a β) (wienerBandIntegrand T 0 a γ) s ω =
        wienerItoProcess T x₀ β γ s ω) ∧
    (wienerItoProcess T x₀ (wienerBandIntegrand T 0 a β) (wienerBandIntegrand T 0 a γ) T
      =ᵐ[wienerMeasure] wienerItoProcess T x₀ β γ a) := by
  let βa := wienerBandIntegrand T 0 a β
  let γa := wienerBandIntegrand T 0 a γ
  have hba_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod
    (wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) β)
  have h_drift_sub (b_t : ℝ≥0) (hbT : b_t ≤ T) (φ : PredictableL2 wienerMeasure wienerFiltration T)
      (hzero : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc 0 b_t)).prod
        wienerMeasure), φ z = 0) :
      wienerDriftProcess T φ b_t =ᵐ[wienerMeasure] 0 := by
    let μb := brownianTimeMeasure.restrict (Set.Ioc 0 b_t)
    have hfin_b : IsFiniteMeasure μb :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hφ_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |φ z|) (μb.prod wienerMeasure) :=
      ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp φ)).integrable
        one_le_two).mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hbT) le_rfl) le_rfl) |>.abs
    have h_int_zero : ∫ ω, (∫ r in Set.Ioc 0 b_t, |φ (r, ω)| ∂brownianTimeMeasure)
        ∂wienerMeasure = 0 := by
      have hsw : ∫ ω, (∫ r in Set.Ioc 0 b_t, |φ (r, ω)| ∂brownianTimeMeasure) ∂wienerMeasure =
          ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), |φ z| ∂(μb.prod wienerMeasure) :=
        (integral_prod_symm (fun z ↦ |φ z|) hφ_int).symm
      rw [hsw]
      refine (integral_congr_ae (hzero.mono fun z hz ↦ ?_)).trans
        (integral_zero (α := ℝ≥0 × C(ℝ≥0, ℝ)) (G := ℝ) (μ := μb.prod wienerMeasure))
      change |φ z| = 0
      rw [hz, abs_zero]
    have h_ae_zero : (fun ω ↦ ∫ r in Set.Ioc 0 b_t, |φ (r, ω)| ∂brownianTimeMeasure)
        =ᵐ[wienerMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦
        integral_nonneg fun _ ↦ abs_nonneg _) hφ_int.integral_prod_right).mp h_int_zero
    have hD_int :=
      MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
        T ContinuousMap.measurable_eval φ hbT
    filter_upwards [hD_int, h_ae_zero] with ω hD hZ
    have hle : |wienerDriftProcess T φ b_t ω| ≤
        ∫ r in Set.Ioc 0 b_t, |φ (r, ω)| ∂brownianTimeMeasure := by
      rw [show wienerDriftProcess T φ b_t ω = ∫ r in Set.Ioc 0 b_t, φ (r, ω) ∂brownianTimeMeasure
        from hD]
      have hnorm : ‖∫ r in Set.Ioc 0 b_t, φ (r, ω) ∂brownianTimeMeasure‖ ≤
          ∫ r in Set.Ioc 0 b_t, ‖φ (r, ω)‖ ∂brownianTimeMeasure :=
        norm_integral_le_integral_norm _
      simpa only [Real.norm_eq_abs] using hnorm
    have hZ' : (∫ r in Set.Ioc 0 b_t, |φ (r, ω)| ∂brownianTimeMeasure) = 0 := hZ
    exact abs_nonpos_iff.mp (hle.trans_eq hZ')
  have hD_le : ∀ s ≤ a, wienerDriftProcess T βa s =ᵐ[wienerMeasure] wienerDriftProcess T β s := by
    intro s hs
    have hsT : s ≤ T := hs.trans haT
    have hsub := MathFin.FilteredIto.driftContinuousMod_sub_ae T ContinuousMap.measurable_eval
      βa β hsT
    have hzero_sub : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc 0 s)).prod
        wienerMeasure), (βa - β) z = 0 := by
      have h_sub_m : (brownianTimeMeasure.restrict (Set.Ioc 0 s)).prod wienerMeasure ≤
          (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl
      have hba' := ae_mono h_sub_m hba_ae
      have hsub_ae := ae_mono h_sub_m (ae_of_ae_trim wienerFiltration.predictable_le_prod
        (Lp.coeFn_sub βa β))
      filter_upwards [hba', hsub_ae, ae_fst_mem_restrict_prod measurableSet_Ioc] with
        z hz1 hz2 hzs
      have hz_mem : z ∈ Set.Ioc 0 a ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) :=
        ⟨⟨hzs.1, hzs.2.trans hs⟩, trivial⟩
      rw [hz2, Pi.sub_apply, hz1, Set.indicator_of_mem hz_mem, sub_self]
    filter_upwards [hsub, h_drift_sub s hsT (βa - β) hzero_sub] with ω h1 h2
    have h2' : wienerDriftProcess T (βa - β) s ω = 0 := h2
    have h1' : wienerDriftProcess T (βa - β) s ω =
        wienerDriftProcess T βa s ω - wienerDriftProcess T β s ω := h1
    linarith
  have hM_le : ∀ s ≤ a,
      wienerItoIntegralProcess T γa s =ᵐ[wienerMeasure] wienerItoIntegralProcess T γ s := by
    intro s hs
    have hsT : s ≤ T := hs.trans haT
    have hband_eq : wienerBandIntegrand T 0 s γa = wienerBandIntegrand T 0 s γ := by
      apply Lp.ext
      filter_upwards [wienerBandIntegrand_ae T 0 s (zero_le : (0 : ℝ≥0) ≤ s) γa,
        wienerBandIntegrand_ae T 0 s (zero_le : (0 : ℝ≥0) ≤ s) γ,
        wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) γ] with z h1 h2 h3
      rw [h1, h2]
      by_cases hz : z ∈ Set.Ioc 0 s ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
      · have hza : z ∈ Set.Ioc 0 a ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) :=
          ⟨⟨hz.1.1, hz.1.2.trans hs⟩, trivial⟩
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h3, Set.indicator_of_mem hza]
      · simp [Set.indicator_of_notMem hz]
    have hL := wienerItoIntegralProcess_modification T γa hsT
    have hR := wienerItoIntegralProcess_modification T γ hsT
    rw [wienerItoIntegralAt_eq_band hsT γa, hband_eq, ← wienerItoIntegralAt_eq_band hsT γ] at hL
    exact hL.trans hR.symm
  have h_all_le : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ a,
      wienerItoProcess T x₀ βa γa s ω = wienerItoProcess T x₀ β γ s ω := by
    apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn a
    · exact (wienerItoProcess_continuousOn T x₀ βa γa).mono fun ω h ↦
        h.mono (Set.Icc_subset_Icc_right haT)
    · exact (wienerItoProcess_continuousOn T x₀ β γ).mono fun ω h ↦
        h.mono (Set.Icc_subset_Icc_right haT)
    · intro s hs
      filter_upwards [hD_le s hs, hM_le s hs] with ω hd hm
      change x₀ + wienerDriftProcess T βa s ω + wienerItoIntegralProcess T γa s ω =
        x₀ + wienerDriftProcess T β s ω + wienerItoIntegralProcess T γ s ω
      rw [hd, hm]
  refine ⟨h_all_le, ?_⟩
  have hD_T : wienerDriftProcess T βa T =ᵐ[wienerMeasure] wienerDriftProcess T β a := by
    have h1 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval βa haT
    have h1' := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval βa le_rfl
    have h_diff_band : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((brownianTimeMeasure.restrict (Set.Ioc a T)).prod
        wienerMeasure), βa z = 0 := by
      have h_sub_m : (brownianTimeMeasure.restrict (Set.Ioc a T)).prod wienerMeasure ≤
          (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure :=
        Measure.prod_mono (Measure.restrict_mono
          (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a)) le_rfl) le_rfl
      filter_upwards [ae_mono h_sub_m hba_ae,
        ae_fst_mem_restrict_prod measurableSet_Ioc] with z hz hza
      rw [hz, Set.indicator_of_notMem]
      intro hmem
      exact not_lt_of_ge hmem.1.2 hza.1
    let μaT := brownianTimeMeasure.restrict (Set.Ioc a T)
    have hfin_aT : IsFiniteMeasure μaT :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hβa_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |βa z|) (μaT.prod wienerMeasure) :=
      ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp βa)).integrable
        one_le_two).mono_measure (Measure.prod_mono (Measure.restrict_mono
        (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a)) le_rfl) le_rfl) |>.abs
    have h_int_0 : ∫ ω, (∫ r in Set.Ioc a T, |βa (r, ω)| ∂brownianTimeMeasure)
        ∂wienerMeasure = 0 := by
      have hsw : ∫ ω, (∫ r in Set.Ioc a T, |βa (r, ω)| ∂brownianTimeMeasure) ∂wienerMeasure =
          ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), |βa z| ∂(μaT.prod wienerMeasure) :=
        (integral_prod_symm (fun z ↦ |βa z|) hβa_int).symm
      rw [hsw]
      refine (integral_congr_ae (h_diff_band.mono fun z hz ↦ ?_)).trans
        (integral_zero (α := ℝ≥0 × C(ℝ≥0, ℝ)) (G := ℝ) (μ := μaT.prod wienerMeasure))
      change |βa z| = 0
      rw [hz, abs_zero]
    have h_ae_0 : (fun ω ↦ ∫ r in Set.Ioc a T, |βa (r, ω)| ∂brownianTimeMeasure)
        =ᵐ[wienerMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦
        integral_nonneg fun _ ↦ abs_nonneg _) hβa_int.integral_prod_right).mp h_int_0
    have hβa_slice := ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp βa)).integrable one_le_two).prod_left_ae
    filter_upwards [h1, h1', h_ae_0, hD_le a le_rfl, hβa_slice] with ω ha hT hz ha_eq hsl
    have hT_int : IntegrableOn (fun r ↦ βa (r, ω)) (Set.Ioc 0 T) brownianTimeMeasure := hsl
    have hsplit : ∫ r in Set.Ioc 0 T, βa (r, ω) ∂brownianTimeMeasure =
        (∫ r in Set.Ioc 0 a, βa (r, ω) ∂brownianTimeMeasure) +
          ∫ r in Set.Ioc a T, βa (r, ω) ∂brownianTimeMeasure := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ a) haT]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
        (IntegrableOn.mono_set hT_int (Set.Ioc_subset_Ioc_right haT))
        (IntegrableOn.mono_set hT_int (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ a)))
    have h_aT_zero : ∫ r in Set.Ioc a T, βa (r, ω) ∂brownianTimeMeasure = 0 := by
      have hz' : (∫ r in Set.Ioc a T, |βa (r, ω)| ∂brownianTimeMeasure) = 0 := hz
      have hnorm : |∫ r in Set.Ioc a T, βa (r, ω) ∂brownianTimeMeasure| ≤
          ∫ r in Set.Ioc a T, |βa (r, ω)| ∂brownianTimeMeasure := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc a T))
            (fun r ↦ βa (r, ω))
      exact abs_nonpos_iff.mp (hnorm.trans_eq hz')
    change wienerDriftProcess T βa T ω = wienerDriftProcess T β a ω
    rw [show wienerDriftProcess T βa T ω = ∫ r in Set.Ioc 0 T, βa (r, ω) ∂brownianTimeMeasure
        from hT, hsplit, h_aT_zero, add_zero,
      ← show wienerDriftProcess T βa a ω = ∫ r in Set.Ioc 0 a, βa (r, ω) ∂brownianTimeMeasure
        from ha]
    exact ha_eq
  have hM_T : wienerItoIntegralProcess T γa T =ᵐ[wienerMeasure] wienerItoIntegralProcess T γ a := by
    have h1 := wienerItoIntegralProcess_terminal T γa
    have h2 := wienerItoIntegralProcess_modification T γ haT
    rw [wienerItoIntegralAt_eq_band haT γ] at h2
    have heq : wienerItoIntegral T γa = wienerItoIntegral T (wienerBandIntegrand T 0 a γ) := rfl
    rw [heq] at h1
    exact h1.trans h2.symm
  filter_upwards [hD_T, hM_T] with ω hd hm
  change x₀ + wienerDriftProcess T βa T ω + wienerItoIntegralProcess T γa T ω =
    x₀ + wienerDriftProcess T β a ω + wienerItoIntegralProcess T γ a ω
  rw [hd, hm]

/-- Spatial Itô formula on `[a, b_t]` for `C²` functions with bounded derivatives applied to
`wienerItoProcess`. -/
theorem wiener_ito_spatial_subinterval {T a b_t : ℝ≥0} (hab : a ≤ b_t) (hbT : b_t ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') {C₁ C₂ : ℝ} (hf1 : ∀ x, |f' x| ≤ C₁) (hf2 : ∀ x, |f'' x| ≤ C₂)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T)
    (hΓ : ⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f' (wienerItoProcess T x₀ β γ z.1 z.2) * γ z) :
    (fun ω ↦ f (wienerItoProcess T x₀ β γ b_t ω) - f (wienerItoProcess T x₀ β γ a ω))
      =ᵐ[wienerMeasure] fun ω ↦
        wienerItoIntegral T (wienerBandIntegrand T a b_t Γ) ω +
          ∫ s in Set.Ioc a b_t,
            (f' (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
              1 / 2 * (f'' (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
            ∂brownianTimeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  let βa := wienerBandIntegrand T 0 a β
  let γa := wienerBandIntegrand T 0 a γ
  let βb := wienerBandIntegrand T 0 b_t β
  let γb := wienerBandIntegrand T 0 b_t γ
  let Xa := wienerItoProcess T x₀ βa γa
  let Xb := wienerItoProcess T x₀ βb γb
  obtain ⟨Γa, hΓa_raw, hIto_a_raw⟩ := MathFin.FilteredIto.ito_formula_L2
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) x₀ βa γa hf hf' hf'' hf1 hf2
  obtain ⟨Γb, hΓb_raw, hIto_b_raw⟩ := MathFin.FilteredIto.ito_formula_L2
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) x₀ βb γb hf hf' hf'' hf1 hf2
  let Γa' : PredictableL2 wienerMeasure wienerFiltration T := Γa
  let Γb' : PredictableL2 wienerMeasure wienerFiltration T := Γb
  have hΓa : ⇑Γa' =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f' (Xa z.1 z.2) * γa z := hΓa_raw
  have hΓb : ⇑Γb' =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ f' (Xb z.1 z.2) * γb z := hΓb_raw
  have hIto_a : (fun ω ↦ f (Xa T ω) - f x₀) =ᵐ[wienerMeasure] fun ω ↦
      wienerItoIntegral T Γa' ω + ∫ s in Set.Ioc 0 T,
        (f' (Xa s ω) * βa (s, ω) + 1 / 2 * (f'' (Xa s ω) * γa (s, ω) ^ 2))
        ∂brownianTimeMeasure := hIto_a_raw
  have hIto_b : (fun ω ↦ f (Xb T ω) - f x₀) =ᵐ[wienerMeasure] fun ω ↦
      wienerItoIntegral T Γb' ω + ∫ s in Set.Ioc 0 T,
        (f' (Xb s ω) * βb (s, ω) + 1 / 2 * (f'' (Xb s ω) * γb (s, ω) ^ 2))
        ∂brownianTimeMeasure := hIto_b_raw
  obtain ⟨hXa_all, hXa_T⟩ := wienerItoProcess_band_eq (hab.trans hbT) x₀ β γ
  obtain ⟨hXb_all, hXb_T⟩ := wienerItoProcess_band_eq hbT x₀ β γ
  have hX_pred := wienerItoProcess_predictable T x₀ β γ
  have h_eq_trim (c : ℝ≥0) (βc γc : PredictableL2 wienerMeasure wienerFiltration T)
      (hc_all : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ c, wienerItoProcess T x₀ βc γc s ω = X s ω) :
      ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration),
        z.1 ≤ c → wienerItoProcess T x₀ βc γc z.1 z.2 = X z.1 z.2 := by
    let C : Set (ℝ≥0 × C(ℝ≥0, ℝ)) :=
      {z | z.1 ≤ c → wienerItoProcess T x₀ βc γc z.1 z.2 = X z.1 z.2}
    have hC_meas : MeasurableSet[wienerFiltration.predictable] C := by
      have hm_le : MeasurableSet[wienerFiltration.predictable]
          (Set.Iic c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))) :=
        MeasureTheory.measurableSet_predictable_Iic_prod MeasurableSet.univ
      have hm_eq : MeasurableSet[wienerFiltration.predictable]
          {z : ℝ≥0 × C(ℝ≥0, ℝ) | wienerItoProcess T x₀ βc γc z.1 z.2 = X z.1 z.2} :=
        measurableSet_eq_fun (wienerItoProcess_predictable T x₀ βc γc).measurable hX_pred.measurable
      have hC_eq : C = (Set.Iic c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)))ᶜ ∪
          {z : ℝ≥0 × C(ℝ≥0, ℝ) | wienerItoProcess T x₀ βc γc z.1 z.2 = X z.1 z.2} := by
        ext z; simp [C, imp_iff_not_or]
      rw [hC_eq]
      exact hm_le.compl.union hm_eq
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      hC_meas ?_
    have h_snd := (Measure.quasiMeasurePreserving_snd (μ :=
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T) (ν := wienerMeasure)).ae hc_all
    exact h_snd.mono fun z hz hle ↦ hz z.1 hle
  have hΓ_band : Γb' - Γa' = wienerBandIntegrand T a b_t Γ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub Γb' Γa', hΓa, hΓb, hΓ,
      wienerBandIntegrand_ae T a b_t hab Γ,
      wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) γ,
      wienerBandIntegrand_ae T 0 b_t (zero_le : (0 : ℝ≥0) ≤ b_t) γ,
      h_eq_trim a βa γa hXa_all, h_eq_trim b_t βb γb hXb_all,
      MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT T wienerFiltration] with
      z hsub hga hgb hg hband hγa hγb hxa hxb hzT
    rw [hsub, Pi.sub_apply, hgb, hga, hband]
    dsimp only [Xa, Xb] at *
    change f' (wienerItoProcess T x₀ βb γb z.1 z.2) * γb z -
        f' (wienerItoProcess T x₀ βa γa z.1 z.2) * γa z =
      (Set.Ioc a b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).indicator (fun z ↦ Γ z) z
    by_cases h1 : z.1 ≤ a
    · have h2 : z.1 ≤ b_t := h1.trans hab
      have hza : z ∈ Set.Ioc 0 a ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨⟨hzT.1, h1⟩, trivial⟩
      have hzb : z ∈ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨⟨hzT.1, h2⟩, trivial⟩
      have hzab : z ∉ Set.Ioc a b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := by
        intro hmem; exact not_lt_of_ge h1 hmem.1.1
      rw [hxa h1, hxb h2, hγa, hγb, Set.indicator_of_mem hza, Set.indicator_of_mem hzb,
        Set.indicator_of_notMem hzab, sub_self]
    · have ha_lt : a < z.1 := lt_of_not_ge h1
      have hza : z ∉ Set.Ioc 0 a ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := by
        intro hmem; exact h1 hmem.1.2
      rw [hγa, Set.indicator_of_notMem hza, mul_zero, sub_zero]
      by_cases h2 : z.1 ≤ b_t
      · have hzb : z ∈ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨⟨hzT.1, h2⟩, trivial⟩
        have hzab : z ∈ Set.Ioc a b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨⟨ha_lt, h2⟩, trivial⟩
        rw [hxb h2, hγb, Set.indicator_of_mem hzb, Set.indicator_of_mem hzab, hg]
      · have hzb : z ∉ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := by
          intro hmem; exact h2 hmem.1.2
        have hzab : z ∉ Set.Ioc a b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := by
          intro hmem; exact h2 hmem.1.2
        rw [hγb, Set.indicator_of_notMem hzb, Set.indicator_of_notMem hzab, mul_zero]
  -- Compare drift integrals on `[0, T]` via `L¹` Fubini zero difference
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hγ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ)
  have hf'_cont : Continuous f' := Differentiable.continuous fun x ↦ (hf' x).differentiableAt
  have h_drift_eq (c : ℝ≥0) (hcT : c ≤ T)
      (βc γc : PredictableL2 wienerMeasure wienerFiltration T)
      (hβc : ⇑βc =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
        (Set.Ioc 0 c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).indicator (fun z ↦ β z))
      (hγc : ⇑γc =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
        (Set.Ioc 0 c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).indicator (fun z ↦ γ z))
      (hc_all : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ c, wienerItoProcess T x₀ βc γc s ω = X s ω) :
      ∀ᵐ ω ∂wienerMeasure,
        ∫ s in Set.Ioc 0 T,
          (f' (wienerItoProcess T x₀ βc γc s ω) * βc (s, ω) +
            1 / 2 * (f'' (wienerItoProcess T x₀ βc γc s ω) * γc (s, ω) ^ 2))
          ∂brownianTimeMeasure =
        ∫ s in Set.Ioc 0 c,
          (f' (X s ω) * β (s, ω) + 1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure := by
    let Dc : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
      f' (wienerItoProcess T x₀ βc γc z.1 z.2) * βc z +
        1 / 2 * (f'' (wienerItoProcess T x₀ βc γc z.1 z.2) * γc z ^ 2)
    let Dtrue : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
      f' (X z.1 z.2) * β z + 1 / 2 * (f'' (X z.1 z.2) * γ z ^ 2)
    let Dind : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ :=
      (Set.Ioc 0 c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).indicator Dtrue
    have hXc_sm : StronglyMeasurable (Function.uncurry (wienerItoProcess T x₀ βc γc)) :=
      (wienerItoProcess_predictable T x₀ βc γc).mono wienerFiltration.predictable_le_prod
    have hX_sm : StronglyMeasurable (Function.uncurry X) :=
      hX_pred.mono wienerFiltration.predictable_le_prod
    have hDc_sm : StronglyMeasurable Dc :=
      ((hf'_cont.comp_stronglyMeasurable hXc_sm).mul
        ((Lp.stronglyMeasurable βc).mono wienerFiltration.predictable_le_prod)).add
        (stronglyMeasurable_const.mul ((hf''.comp_stronglyMeasurable hXc_sm).mul
          (((Lp.stronglyMeasurable γc).mono wienerFiltration.predictable_le_prod).pow 2)))
    have hDt_sm : StronglyMeasurable Dtrue :=
      ((hf'_cont.comp_stronglyMeasurable hX_sm).mul
        ((Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod)).add
        (stronglyMeasurable_const.mul ((hf''.comp_stronglyMeasurable hX_sm).mul
          (((Lp.stronglyMeasurable γ).mono wienerFiltration.predictable_le_prod).pow 2)))
    have hm_ind : MeasurableSet (Set.Ioc 0 c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hDc_int : Integrable Dc (μT.prod wienerMeasure) := by
      have hβc_m := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp βc)
      have hγc_m := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γc)
      have hdom : Integrable (fun z ↦ |C₁| * |βc z| + 1 / 2 * |C₂| * γc z ^ 2)
          (μT.prod wienerMeasure) :=
        ((hβc_m.integrable one_le_two).abs.const_mul |C₁|).add
          (hγc_m.integrable_sq.const_mul (1 / 2 * |C₂|))
      refine hdom.mono' hDc_sm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |f' (wienerItoProcess T x₀ βc γc z.1 z.2) * βc z| ≤ |C₁| * |βc z| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hf1 _).trans (le_abs_self C₁)) (abs_nonneg _)
      have h2 : |1 / 2 * (f'' (wienerItoProcess T x₀ βc γc z.1 z.2) * γc z ^ 2)| ≤
          1 / 2 * |C₂| * γc z ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
          abs_of_nonneg (sq_nonneg (γc z))]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hf2 _).trans (le_abs_self C₂)) (sq_nonneg _))
          (by norm_num)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hDt_int : Integrable Dtrue (μT.prod wienerMeasure) := by
      have hdom : Integrable (fun z ↦ |C₁| * |β z| + 1 / 2 * |C₂| * γ z ^ 2)
          (μT.prod wienerMeasure) :=
        ((hβ_mem.integrable one_le_two).abs.const_mul |C₁|).add
          (hγ_mem.integrable_sq.const_mul (1 / 2 * |C₂|))
      refine hdom.mono' hDt_sm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |f' (X z.1 z.2) * β z| ≤ |C₁| * |β z| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hf1 _).trans (le_abs_self C₁)) (abs_nonneg _)
      have h2 : |1 / 2 * (f'' (X z.1 z.2) * γ z ^ 2)| ≤ 1 / 2 * |C₂| * γ z ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
          abs_of_nonneg (sq_nonneg (γ z))]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hf2 _).trans (le_abs_self C₂)) (sq_nonneg _))
          (by norm_num)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hDind_int : Integrable Dind (μT.prod wienerMeasure) := hDt_int.indicator hm_ind
    have h_ae_diff : (fun z ↦ |Dc z - Dind z|) =ᵐ[μT.prod wienerMeasure] 0 := by
      have h_snd := (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := wienerMeasure)).ae hc_all
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod hβc,
        ae_of_ae_trim wienerFiltration.predictable_le_prod hγc, h_snd] with z hbz hgz hxz
      dsimp only [Dc, Dind]
      by_cases hz : z ∈ Set.Ioc 0 c ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
      · rw [Set.indicator_of_mem hz]
        dsimp only [Dtrue]
        rw [hbz, hgz, Set.indicator_of_mem hz, Set.indicator_of_mem hz, hxz z.1 hz.1.2, sub_self,
          abs_zero]
        rfl
      · rw [Set.indicator_of_notMem hz, hbz, hgz, Set.indicator_of_notMem hz,
          Set.indicator_of_notMem hz]
        simp
    have h_swap_zero :
        ∫ ω, (∫ s in Set.Ioc 0 T, |Dc (s, ω) - Dind (s, ω)| ∂brownianTimeMeasure)
          ∂wienerMeasure = 0 := by
      have hsw : ∫ ω, (∫ s in Set.Ioc 0 T, |Dc (s, ω) - Dind (s, ω)| ∂brownianTimeMeasure)
          ∂wienerMeasure = ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), |Dc z - Dind z| ∂(μT.prod wienerMeasure) :=
        (integral_prod_symm (fun z ↦ |Dc z - Dind z|) (hDc_int.sub hDind_int).abs).symm
      rw [hsw]
      exact (integral_congr_ae h_ae_diff).trans
        (integral_zero (α := ℝ≥0 × C(ℝ≥0, ℝ)) (G := ℝ) (μ := μT.prod wienerMeasure))
    have h_ae_zero :
        (fun ω ↦ ∫ s in Set.Ioc 0 T, |Dc (s, ω) - Dind (s, ω)| ∂brownianTimeMeasure)
          =ᵐ[wienerMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦ abs_nonneg _)
        (hDc_int.sub hDind_int).abs.integral_prod_right).mp h_swap_zero
    have hDc_slice := hDc_int.prod_left_ae
    have hDind_slice := hDind_int.prod_left_ae
    filter_upwards [h_ae_zero, hDc_slice, hDind_slice] with ω hz h1 h2
    have h_eq1 : ∫ s in Set.Ioc 0 T, Dc (s, ω) ∂brownianTimeMeasure =
        ∫ s in Set.Ioc 0 T, Dind (s, ω) ∂brownianTimeMeasure := by
      have hsub_le : |∫ s in Set.Ioc 0 T, (Dc (s, ω) - Dind (s, ω)) ∂brownianTimeMeasure| ≤
          ∫ s in Set.Ioc 0 T, |Dc (s, ω) - Dind (s, ω)| ∂brownianTimeMeasure := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc 0 T))
            (fun s ↦ Dc (s, ω) - Dind (s, ω))
      have hz' : (∫ s in Set.Ioc 0 T, |Dc (s, ω) - Dind (s, ω)| ∂brownianTimeMeasure) = 0 := hz
      have h_diff0 := abs_nonpos_iff.mp (hsub_le.trans_eq hz')
      change Integrable (fun s ↦ Dc (s, ω)) (brownianTimeMeasure.restrict (Set.Ioc 0 T)) at h1
      change Integrable (fun s ↦ Dind (s, ω)) (brownianTimeMeasure.restrict (Set.Ioc 0 T)) at h2
      rw [integral_sub h1 h2] at h_diff0
      linarith
    have h_eq2 : ∫ s in Set.Ioc 0 T, Dind (s, ω) ∂brownianTimeMeasure =
        ∫ s in Set.Ioc 0 c, Dtrue (s, ω) ∂brownianTimeMeasure := by
      have h_fn : (fun s ↦ Dind (s, ω)) = (Set.Ioc 0 c).indicator (fun s ↦ Dtrue (s, ω)) := by
        ext s; by_cases hs : s ∈ Set.Ioc 0 c <;> simp [Dind, Set.mem_prod, hs]
      rw [h_fn, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hcT)]
    exact h_eq1.trans h_eq2
  have hDa_eq := h_drift_eq a (hab.trans hbT) βa γa
    (wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) β)
    (wienerBandIntegrand_ae T 0 a (zero_le : (0 : ℝ≥0) ≤ a) γ) hXa_all
  have hDb_eq := h_drift_eq b_t hbT βb γb
    (wienerBandIntegrand_ae T 0 b_t (zero_le : (0 : ℝ≥0) ≤ b_t) β)
    (wienerBandIntegrand_ae T 0 b_t (zero_le : (0 : ℝ≥0) ≤ b_t) γ) hXb_all
  have hDt_slice := by
    have hdom : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |C₁| * |β z| + 1 / 2 * |C₂| * γ z ^ 2)
        (μT.prod wienerMeasure) :=
      ((hβ_mem.integrable one_le_two).abs.const_mul |C₁|).add
        (hγ_mem.integrable_sq.const_mul (1 / 2 * |C₂|))
    have hX_sm : StronglyMeasurable (Function.uncurry X) :=
      hX_pred.mono wienerFiltration.predictable_le_prod
    have hDt_sm : StronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        f' (X z.1 z.2) * β z + 1 / 2 * (f'' (X z.1 z.2) * γ z ^ 2)) :=
      ((hf'_cont.comp_stronglyMeasurable hX_sm).mul
        ((Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod)).add
        (stronglyMeasurable_const.mul ((hf''.comp_stronglyMeasurable hX_sm).mul
          (((Lp.stronglyMeasurable γ).mono wienerFiltration.predictable_le_prod).pow 2)))
    refine (hdom.mono' hDt_sm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)).prod_left_ae
    rw [Real.norm_eq_abs]
    have h1 : |f' (X z.1 z.2) * β z| ≤ |C₁| * |β z| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hf1 _).trans (le_abs_self C₁)) (abs_nonneg _)
    have h2 : |1 / 2 * (f'' (X z.1 z.2) * γ z ^ 2)| ≤ 1 / 2 * |C₂| * γ z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
        abs_of_nonneg (sq_nonneg (γ z))]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((hf2 _).trans (le_abs_self C₂)) (sq_nonneg _))
        (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hM_sub : (fun ω ↦ wienerItoIntegral T Γb' ω - wienerItoIntegral T Γa' ω) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegral T (wienerBandIntegrand T a b_t Γ) ω := by
    rw [← hΓ_band, map_sub]
    filter_upwards [Lp.coeFn_sub (wienerItoIntegral T Γb') (wienerItoIntegral T Γa')] with ω hω
    exact hω.symm
  filter_upwards [hIto_a, hIto_b, hXa_T, hXb_T, hDa_eq, hDb_eq, hDt_slice, hM_sub] with
    ω hia hib hxa hxb hda hdb hd_sl hm_sub
  have h_eq_a : f (X a ω) - f x₀ = wienerItoIntegral T Γa' ω +
      ∫ s in Set.Ioc 0 a, (f' (X s ω) * β (s, ω) + 1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2))
        ∂brownianTimeMeasure := by
    have hxa' : Xa T ω = X a ω := hxa
    have hia' : f (Xa T ω) - f x₀ = wienerItoIntegral T Γa' ω + _ := hia
    rw [hxa'] at hia'
    rw [hia', hda]
  have h_eq_b : f (X b_t ω) - f x₀ = wienerItoIntegral T Γb' ω +
      ∫ s in Set.Ioc 0 b_t, (f' (X s ω) * β (s, ω) + 1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2))
        ∂brownianTimeMeasure := by
    have hxb' : Xb T ω = X b_t ω := hxb
    have hib' : f (Xb T ω) - f x₀ = wienerItoIntegral T Γb' ω + _ := hib
    rw [hxb'] at hib'
    rw [hib', hdb]
  have h_split : ∫ s in Set.Ioc 0 b_t, (f' (X s ω) * β (s, ω) +
        1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2)) ∂brownianTimeMeasure =
      (∫ s in Set.Ioc 0 a, (f' (X s ω) * β (s, ω) +
        1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2)) ∂brownianTimeMeasure) +
      ∫ s in Set.Ioc a b_t, (f' (X s ω) * β (s, ω) +
        1 / 2 * (f'' (X s ω) * γ (s, ω) ^ 2)) ∂brownianTimeMeasure := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hab]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
      (IntegrableOn.mono_set hd_sl (Set.Ioc_subset_Ioc_right (hab.trans hbT)))
      (IntegrableOn.mono_set hd_sl (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ a) hbT))
  have hm_sub' : wienerItoIntegral T Γb' ω - wienerItoIntegral T Γa' ω =
      wienerItoIntegral T (wienerBandIntegrand T a b_t Γ) ω := hm_sub
  linarith [h_eq_a, h_eq_b, h_split, hm_sub']

end OptimizationDynamics.OptimalControl.Stochastic
