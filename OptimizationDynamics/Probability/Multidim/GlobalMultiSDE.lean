/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping

/-! # Global Continuation and Stability of Multidimensional Nonautonomous SDEs (`4.21`)

This module extends the finite-horizon multidimensional nonautonomous Lipschitz SDE solver
(`NonautonomousSDE`) to global solutions on `[0, ∞)` and proves `L²` moment bounds and
continuous `L²` dependence on `ℱ₀`-measurable `L²` initial data.

## Main definitions

* `restrictBand`, `extendByZero`: predictable `L²` horizon restriction and zero-extension maps.
* `multiHorizonGlue`: countable horizon-gluing combinator `t ↦ X ⌈t⌉₊ t ω`.
* `IsGlobalMultiSDESolution`: global strong solution on `[0, ∞)`.

## Main results

* `itoContinuousMod_restrictBand`: horizon compatibility for continuous scalar Itô integrals.
* `IsMultiSDESolution.restrict_horizon`, `IsMultiSDESolution.congr_pathwise`: restriction and
  pathwise invariance of finite-horizon SDE solutions.
* `existsUnique_global_multi_nonautonomous_sde`: global `[0, ∞)` existence and pathwise uniqueness
  for multidimensional nonautonomous Lipschitz SDEs with `ℱ₀`-measurable `L²` initial states.
* `multi_sde_l2_moment_bound`, `multi_sde_l2_diff_le`: exponential `L²` moment growth and `L²`
  Lipschitz stability with respect to initial states via Grönwall's inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonStopping
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section HorizonRestriction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

lemma trimMeasureT_eq_restrict_of_le {T N : ℝ≥0} (hTN : T ≤ N) :
    trimMeasureT (μ := μ) T ℱ =
      (trimMeasureT (μ := μ) N ℱ).restrict (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) := by
  have hm : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hinter : (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) ∩
      (Set.Ioc (0 : ℝ≥0) N ×ˢ (Set.univ : Set Ω)) = Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := by
    rw [Set.prod_inter_prod, Set.univ_inter, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hTN)]
  rw [trimMeasureT_eq_restrict, trimMeasureT_eq_restrict, Measure.restrict_restrict hm, hinter]

lemma trimMeasureT_le_of_le {T N : ℝ≥0} (hTN : T ≤ N) :
    trimMeasureT (μ := μ) T ℱ ≤ trimMeasureT (μ := μ) N ℱ := by
  rw [trimMeasureT_eq_restrict_of_le hTN]
  exact Measure.restrict_le_self

private lemma ae_indicator_eq_of_restrict {T N : ℝ≥0} (hTN : T ≤ N)
    {f g : ℝ≥0 × Ω → ℝ} (h : f =ᵐ[trimMeasureT (μ := μ) T ℱ] g) :
    (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator f =ᵐ[trimMeasureT (μ := μ) N ℱ]
      (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator g := by
  have hm : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  dsimp only [Filter.EventuallyEq]
  rw [ae_iff]
  have hsub : {z | (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator f z ≠
      (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator g z} ⊆
      {z | f z ≠ g z} ∩ (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) := by
    intro z hz
    by_cases hmem : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hmem] at hz
      exact ⟨hz, hmem⟩
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hmem, ne_eq, not_true_eq_false] at hz
  refine measure_mono_null hsub ?_
  rw [← Measure.restrict_apply' hm, ← trimMeasureT_eq_restrict_of_le hTN]
  exact ae_iff.mp h

/-- Restriction of a predictable `L²` integrand from horizon `N` to `T ≤ N`. -/
def restrictBand {T N : ℝ≥0} (hTN : T ≤ N) :
    PredictableL2 μ ℱ N →L[ℝ] PredictableL2 μ ℱ T :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).toLp ⇑φ
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        have h_ae : (⇑(φ + ψ) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ φ z + ψ z :=
          ae_mono (trimMeasureT_le_of_le hTN) (Lp.coeFn_add φ ψ)
        filter_upwards
          [((Lp.memLp (φ + ψ)).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).toLp ⇑φ)
            (((Lp.memLp ψ).mono_measure (trimMeasureT_le_of_le hTN)).toLp ⇑ψ),
          ((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp,
          ((Lp.memLp ψ).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp,
          h_ae] with z h0 hadd h1 h2 h3
        rw [h0, hadd, Pi.add_apply, h1, h2, h3]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        have h_ae : (⇑(c • φ) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ c • φ z :=
          ae_mono (trimMeasureT_le_of_le hTN) (Lp.coeFn_smul c φ)
        filter_upwards
          [((Lp.memLp (c • φ)).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).toLp ⇑φ),
          ((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp,
          h_ae] with z h0 hsmul h1 h2
        simp only [RingHom.id_apply]
        rw [h0, hsmul, Pi.smul_apply, h1, h2] }
    1
    (fun φ ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ) ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae
        ((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp]
      exact eLpNorm_mono_measure _ (trimMeasureT_le_of_le hTN))

lemma coeFn_restrictBand {T N : ℝ≥0} (hTN : T ≤ N) (φ : PredictableL2 μ ℱ N) :
    ⇑(restrictBand hTN φ) =ᵐ[trimMeasureT (μ := μ) T ℱ] ⇑φ :=
  ((Lp.memLp φ).mono_measure (trimMeasureT_le_of_le hTN)).coeFn_toLp

lemma memLp_extendByZero {T N : ℝ≥0} (hTN : T ≤ N) (φ : PredictableL2 μ ℱ T) :
    MemLp ((Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator ⇑φ) 2
      (trimMeasureT (μ := μ) N ℱ) := by
  have hm : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hsm : AEStronglyMeasurable[ℱ.predictable]
      ((Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator ⇑φ)
      (trimMeasureT (μ := μ) N ℱ) :=
    ((Lp.stronglyMeasurable φ).indicator hm).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hm, ← trimMeasureT_eq_restrict_of_le hTN]
  exact Lp.eLpNorm_lt_top φ

/-- Isometric zero-extension of a predictable `L²` integrand from `[0, T]` to `[0, N]` (`T ≤ N`). -/
def extendByZero {T N : ℝ≥0} (hTN : T ≤ N) :
    PredictableL2 μ ℱ T →L[ℝ] PredictableL2 μ ℱ N :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (memLp_extendByZero hTN φ).toLp
          ((Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator ⇑φ)
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_extendByZero hTN (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendByZero hTN φ).toLp _) ((memLp_extendByZero hTN ψ).toLp _),
          (memLp_extendByZero hTN φ).coeFn_toLp, (memLp_extendByZero hTN ψ).coeFn_toLp,
          ae_indicator_eq_of_restrict hTN (Lp.coeFn_add φ ψ)] with z h0 hadd h1 h2 hind
        rw [h0, hadd, Pi.add_apply, h1, h2, hind]
        by_cases hmem : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_extendByZero hTN (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendByZero hTN φ).toLp _),
          (memLp_extendByZero hTN φ).coeFn_toLp,
          ae_indicator_eq_of_restrict hTN (Lp.coeFn_smul c φ)] with z h0 hsmul h1 hind
        simp only [RingHom.id_apply]
        rw [h0, hsmul, Pi.smul_apply, h1, hind]
        by_cases hmem : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem] }
    1
    (fun φ ↦ by
      have hm : MeasurableSet[ℱ.predictable] (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_extendByZero hTN φ).coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict hm, ← trimMeasureT_eq_restrict_of_le hTN])

lemma coeFn_extendByZero {T N : ℝ≥0} (hTN : T ≤ N) (φ : PredictableL2 μ ℱ T) :
    ⇑(extendByZero hTN φ) =ᵐ[trimMeasureT (μ := μ) N ℱ]
      (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator ⇑φ :=
  (memLp_extendByZero hTN φ).coeFn_toLp

private lemma isStop_const (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsStop ℱ (fun _ : Ω ↦ T) := by
  intro r
  by_cases h : T ≤ r
  · simp [h]
  · simp [h]

private lemma extendByZero_restrictBand {T N : ℝ≥0} (hTN : T ≤ N) (ψ : PredictableL2 μ ℱ N) :
    extendByZero hTN (restrictBand hTN ψ) = stopKernel N (isStop_const ℱ T) ψ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_extendByZero hTN (restrictBand hTN ψ),
    ae_indicator_eq_of_restrict hTN (coeFn_restrictBand hTN ψ),
    coeFn_stopKernel N (isStop_const ℱ T) ψ,
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) N ℱ] with z h1 h2 h3 hzN
  rw [h1, h2, h3, stopFactor_apply]
  by_cases htT : z.1 ≤ T
  · have hmem : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := ⟨⟨hzN.1, htT⟩, Set.mem_univ _⟩
    simp [Set.indicator_of_mem hmem, htT]
  · have hmem : z ∉ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := fun h ↦ htT h.1.2
    rw [Set.indicator_of_notMem hmem]
    simp [htT]

private lemma extendByZero_simpleAssemblyT {T N : ℝ≥0} (hTN : T ≤ N) (V : TBoundedSP T ℱ) :
    extendByZero hTN (simpleAssemblyT (μ := μ) T ℱ V) =
      simpleAssemblyT (μ := μ) N ℱ ⟨V.val, fun p hp ↦ (V.property p hp).trans hTN⟩ := by
  refine Lp.ext ?_
  have hT_coe : ⇑(simpleAssemblyT (μ := μ) T ℱ V) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry ⇑V.val :=
    (memLp_uncurry_trimMeasureT T ℱ V.val).coeFn_toLp
  have hN_coe : ⇑(simpleAssemblyT (μ := μ) N ℱ
      ⟨V.val, fun p hp ↦ (V.property p hp).trans hTN⟩) =ᵐ[trimMeasureT (μ := μ) N ℱ]
      Function.uncurry ⇑V.val :=
    (memLp_uncurry_trimMeasureT N ℱ V.val).coeFn_toLp
  filter_upwards [coeFn_extendByZero hTN (simpleAssemblyT (μ := μ) T ℱ V),
    ae_indicator_eq_of_restrict hTN hT_coe, hN_coe,
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) N ℱ] with z h1 h2 h3 hzN
  rw [h1, h2, h3]
  by_cases htT : z.1 ≤ T
  · have hmem : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := ⟨⟨hzN.1, htT⟩, Set.mem_univ _⟩
    rw [Set.indicator_of_mem hmem]
  · have hmem : z ∉ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := fun h ↦ htT h.1.2
    rw [Set.indicator_of_notMem hmem]
    exact (uncurry_eq_zero_of_lt V (lt_of_not_ge htT) z.2).symm

private lemma itoProcessCLM_extendByZero (hB : IsFilteredPreBrownian B ℱ μ)
    {T N : ℝ≥0} (hTN : T ≤ N) (hBmeas : ∀ u, Measurable (B u)) (t : ℝ≥0)
    (φ : PredictableL2 μ ℱ T) :
    itoProcessCLM hB T t hBmeas φ = itoProcessCLM hB N t hBmeas (extendByZero hTN φ) := by
  have heq : (fun φ : PredictableL2 μ ℱ T ↦ itoProcessCLM hB T t hBmeas φ) =
      fun φ ↦ itoProcessCLM hB N t hBmeas (extendByZero hTN φ) := by
    refine DenseRange.equalizer (simpleAssemblyT_denseRange (μ := μ) T ℱ)
      (itoProcessCLM hB T t hBmeas).continuous
      ((itoProcessCLM hB N t hBmeas).continuous.comp (extendByZero hTN).continuous) ?_
    funext V
    dsimp only [Function.comp_apply]
    let V' : TBoundedSP N ℱ := ⟨V.val, fun p hp ↦ (V.property p hp).trans hTN⟩
    rw [extendByZero_simpleAssemblyT hTN V,
      itoProcessCLM_simpleAssemblyT hB T t hBmeas V,
      itoProcessCLM_simpleAssemblyT hB N t hBmeas V']
  exact congrFun heq φ

/-- Horizon compatibility for continuous scalar Itô integrals: restricting a predictable
`L²` kernel from `[0, N]` to `[0, T]` (`T ≤ N`) preserves the continuous integral on `[0, T]`. -/
theorem itoContinuousMod_restrictBand (hB : IsFilteredPreBrownian B ℱ μ)
    {T N : ℝ≥0} (hTN : T ≤ N) (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω) (ψ : PredictableL2 μ ℱ N) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoContinuousMod T hBmeas (restrictBand hTN ψ) t ω = itoContinuousMod N hBmeas ψ t ω := by
  refine MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (X := fun t ω ↦ itoContinuousMod T hBmeas (restrictBand hTN ψ) t ω)
    (Y := fun t ω ↦ itoContinuousMod N hBmeas ψ t ω)
    (itoContinuousMod_continuousOn hB T hBmeas hBcont _) ?_ ?_
  · filter_upwards [itoContinuousMod_continuousOn hB N hBmeas hBcont ψ] with ω hω
    exact hω.mono (Set.Icc_subset_Icc_right hTN)
  · intro t htT
    have hmodT := itoContinuousMod_modification hB T hBmeas hBcont (restrictBand hTN ψ) htT
    have hclm := itoProcessCLM_extendByZero hB hTN hBmeas t (restrictBand hTN ψ)
    rw [extendByZero_restrictBand hTN ψ] at hclm
    have hstop := itoProcessCLM_stopKernel hB N t (htT.trans hTN) hBmeas hBcont
      (isStop_const ℱ T) ψ
    filter_upwards [hmodT, hstop] with ω h1 h2
    rw [h1, hclm]
    simpa [min_eq_left htT] using h2

end HorizonRestriction

section SolutionCompatibility

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma multiItoIntegralAt_restrictBand (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T N : ℝ≥0} (hTN : T ≤ N) (H : Fin d → Fin m → PredictableL2 μ ℱ N) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiItoIntegralAt hW T (fun a j ↦ restrictBand hTN (H a j)) t ω =
        multiItoIntegralAt hW N H t ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m, ∀ t ≤ T,
      itoContinuousMod T (hW.measurable j) (restrictBand hTN (H a j)) t ω =
        itoContinuousMod N (hW.measurable j) (H a j) t ω :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      itoContinuousMod_restrictBand (hW.brownian j) hTN (hW.measurable j) (hW.continuous_eval j)
        (H a j)
  filter_upwards [hall] with ω hω t htT
  ext a
  simp only [multiItoIntegralAt_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω a j t htT

lemma multiDriftProcess_restrictBand {T N : ℝ≥0} (hTN : T ≤ N) (ℱ : Filtration ℝ≥0 mΩ)
    (b : Fin d → PredictableL2 μ ℱ N) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiDriftProcess T ℱ (fun a ↦ restrictBand hTN (b a)) t ω =
        multiDriftProcess N ℱ b t ω := by
  have hall : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ t ≤ T,
      scalarDriftMod T ℱ (restrictBand hTN (b a)) t ω = scalarDriftMod N ℱ (b a) t ω := by
    intro a
    have h_ae_prod : (fun z : ℝ≥0 × Ω ↦ (restrictBand hTN (b a)) z) =ᵐ[(timeMeasureT T).prod μ]
        fun z ↦ (b a) z :=
      ae_eq_of_ae_eq_trim (coeFn_restrictBand hTN (b a))
    have h_swap : (fun p : Ω × ℝ≥0 ↦ (restrictBand hTN (b a)) (p.2, p.1))
        =ᵐ[μ.prod (timeMeasureT T)] fun p ↦ (b a) (p.2, p.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_ae_prod
    have h_fub := Measure.ae_ae_of_ae_prod h_swap
    filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (restrictBand hTN (b a)),
      scalarDriftMod_eq_setIntegral_all N ℱ (b a), h_fub] with ω hT hN hω t htT
    rw [hT t htT, hN t (htT.trans hTN)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h_Ioc : ∀ᵐ s ∂timeMeasure.restrict (Set.Ioc 0 T),
        (restrictBand hTN (b a)) (s, ω) = (b a) (s, ω) := hω
    have h_mono : timeMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasure.restrict (Set.Ioc 0 T) :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
    exact (ae_restrict_iff' measurableSet_Ioc).mp (ae_mono h_mono h_Ioc)
  filter_upwards [ae_all_iff.mpr hall] with ω hω t htT
  ext a
  exact hω a t htT

/-- Restricting a finite-horizon SDE solution on `[0, N]` to `T ≤ N` yields a strong solution
on `[0, T]`. -/
lemma IsMultiSDESolution.restrict_horizon
    {hW : IsOrthogonalFilteredBrownian W ℱ μ} {T N : ℝ≥0} (hTN : T ≤ N)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    {X : ℝ≥0 → Ω → MultiState d} {bZ : Fin d → PredictableL2 μ ℱ N}
    {HZ : Fin d → Fin m → PredictableL2 μ ℱ N}
    (hX : IsMultiSDESolution hW N S X₀ X bZ HZ) :
    IsMultiSDESolution hW T S X₀ X
      (fun a ↦ restrictBand hTN (bZ a)) (fun a j ↦ restrictBand hTN (HZ a j)) := by
  refine ⟨hX.predictable, hX.memLp.mono_measure (trimMeasureT_le_of_le hTN),
    fun a ↦ (coeFn_restrictBand hTN (bZ a)).trans (ae_mono (trimMeasureT_le_of_le hTN)
      (hX.drift_ae a)),
    fun a j ↦ (coeFn_restrictBand hTN (HZ a j)).trans (ae_mono (trimMeasureT_le_of_le hTN)
      (hX.diff_ae a j)), ?_⟩
  filter_upwards [hX.equation, multiDriftProcess_restrictBand hTN ℱ bZ,
    multiItoIntegralAt_restrictBand hW hTN HZ] with ω hx hd hi t htT
  unfold multiItoProcess
  rw [hd t htT, hi t htT]
  exact hx t (htT.trans hTN)

/-- Any strongly predictable process indistinguishable from an SDE solution on `[0, T]` is
again a strong solution on `[0, T]`. -/
lemma IsMultiSDESolution.congr_pathwise
    {hW : IsOrthogonalFilteredBrownian W ℱ μ} (T : ℝ≥0)
    {S : NonautonomousMultiSDEData ℱ μ d m} {X₀ : Ω → MultiState d}
    {X Y : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) (hY : IsStronglyPredictable ℱ Y)
    (hXY : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω) :
    IsMultiSDESolution hW T S X₀ Y bZ HZ := by
  have heq_set : MeasurableSet[ℱ.predictable]
      {z : ℝ≥0 × Ω | Function.uncurry X z = Function.uncurry Y z} :=
    measurableSet_eq_fun hX.predictable.measurable hY.measurable
  have htrim : Function.uncurry X =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry Y := by
    refine ae_trimMeasureT_of_ae_prod T ℱ heq_set ?_
    have heq_amb : MeasurableSet {z : ℝ≥0 × Ω | Function.uncurry X z = Function.uncurry Y z} :=
      ℱ.predictable_le_prod _ heq_set
    have h_swap_ae : ∀ᵐ p ∂(μ.prod (timeMeasureT T)), X p.2 p.1 = Y p.2 p.1 :=
      (Measure.ae_prod_iff_ae_ae (heq_amb.preimage measurable_swap)).mpr
        (hXY.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hω t ht.2)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_swap_ae
  refine ⟨hY, hX.memLp.ae_eq htrim,
    fun a ↦ (hX.drift_ae a).trans (htrim.mono fun z hz ↦ congrArg (fun x ↦ S.drift z.1 z.2 x a) hz),
    fun a j ↦
      (hX.diff_ae a j).trans (htrim.mono fun z hz ↦ congrArg (fun x ↦ S.diff z.1 z.2 x j a) hz),
    ?_⟩
  filter_upwards [hX.equation, hXY] with ω hx hxy t htT
  rw [← hxy t htT]
  exact hx t htT

end SolutionCompatibility

section GlobalExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Countable horizon gluing `t ↦ X ⌈t⌉₊ t ω` for arbitrary filtered spaces. -/
noncomputable def multiHorizonGlue (X : ℕ → ℝ≥0 → Ω → MultiState d) :
    ℝ≥0 → Ω → MultiState d := fun t ω ↦ X ⌈t⌉₊ t ω

private lemma predictable_fst_measurable (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable inferInstance Prod.fst := by
  apply measurable_of_Ioi
  intro a
  have heq : Prod.fst ⁻¹' Set.Ioi a = (Set.Ioi a ×ˢ (Set.univ : Set Ω)) := by
    ext z; simp
  rw [heq]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- Countable horizon selection preserves strong predictability in `ℱ`. -/
lemma multiHorizonGlue_predictable (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℕ → ℝ≥0 → Ω → MultiState d) (hX : ∀ n, IsStronglyPredictable ℱ (X n)) :
    IsStronglyPredictable ℱ (multiHorizonGlue X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hlookup : Measurable (fun p : ℕ × (ℝ≥0 × Ω) ↦ X p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (fun n ↦ (hX n).measurable)
  have hfst : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable inferInstance Prod.fst :=
    predictable_fst_measurable ℱ
  exact (hlookup.comp
    (hfst.nat_ceil.prodMk measurable_id)).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
/-- Countable overlap agreement yields one full-measure set where `multiHorizonGlue X`
agrees with every horizon component `X n` on `[0, n + 1]`. -/
lemma multiHorizonGlue_agree (X : ℕ → ℝ≥0 → Ω → MultiState d)
    (hpair : ∀ n k : ℕ, n ≤ k → ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0) + 1, X n t ω = X k t ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0) + 1, multiHorizonGlue X t ω = X n t ω := by
  have hcoh : ∀ᵐ ω ∂μ, ∀ n k : ℕ, n ≤ k → ∀ t ≤ (n : ℝ≥0) + 1, X n t ω = X k t ω := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ?_
    by_cases hnk : n ≤ k
    · filter_upwards [hpair n k hnk] with ω hω
      exact fun _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ (hnk h).elim
  filter_upwards [hcoh] with ω hω n t ht
  change X ⌈t⌉₊ t ω = X n t ω
  rcases le_total n ⌈t⌉₊ with hn | hn
  · exact (hω n ⌈t⌉₊ hn t ht).symm
  · exact hω ⌈t⌉₊ n hn t ((Nat.le_ceil t).trans (le_add_of_nonneg_right (by positivity)))

private noncomputable def finiteMultiSolution
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n : ℕ) : ℝ≥0 → Ω → MultiState d :=
  (existsUnique_multi_nonautonomous_sde hW ((n : ℝ≥0) + 1) S hX₀ hX₀_mem).choose

private noncomputable def finiteMultiDrift
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n : ℕ) : Fin d → PredictableL2 μ ℱ ((n : ℝ≥0) + 1) :=
  (existsUnique_multi_nonautonomous_sde hW ((n : ℝ≥0) + 1) S hX₀ hX₀_mem).choose_spec.choose

private noncomputable def finiteMultiDiff
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n : ℕ) : Fin d → Fin m → PredictableL2 μ ℱ ((n : ℝ≥0) + 1) :=
  (existsUnique_multi_nonautonomous_sde hW ((n : ℝ≥0) + 1) S
    hX₀ hX₀_mem).choose_spec.choose_spec.choose

private lemma finiteMultiSolution_spec
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n : ℕ) :
    IsMultiSDESolution hW ((n : ℝ≥0) + 1) S X₀
      (finiteMultiSolution hW S hX₀ hX₀_mem n)
      (finiteMultiDrift hW S hX₀ hX₀_mem n)
      (finiteMultiDiff hW S hX₀ hX₀_mem n) :=
  (existsUnique_multi_nonautonomous_sde hW ((n : ℝ≥0) + 1) S hX₀
    hX₀_mem).choose_spec.choose_spec.choose_spec.1

private lemma finiteMultiSolution_continuousOn
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n : ℕ) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ finiteMultiSolution hW S hX₀ hX₀_mem n t ω)
      (Set.Icc 0 ((n : ℝ≥0) + 1)) :=
  (existsUnique_multi_nonautonomous_sde hW ((n : ℝ≥0) + 1) S hX₀
    hX₀_mem).choose_spec.choose_spec.choose_spec.2.1

private lemma finiteMultiSolution_agree
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (n k : ℕ) (hnk : n ≤ k) :
    ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0) + 1,
      finiteMultiSolution hW S hX₀ hX₀_mem n t ω = finiteMultiSolution hW S hX₀ hX₀_mem k t ω := by
  have hNM : (n : ℝ≥0) + 1 ≤ (k : ℝ≥0) + 1 := add_le_add (by exact_mod_cast hnk) le_rfl
  exact IsMultiSDESolution.indistinguishable hW ((n : ℝ≥0) + 1) S hX₀ hX₀_mem
    (finiteMultiSolution_spec hW S hX₀ hX₀_mem n)
    ((finiteMultiSolution_spec hW S hX₀ hX₀_mem k).restrict_horizon hNM)

/-- A global strong solution on `[0, ∞)` of a multidimensional nonautonomous Lipschitz SDE:
on every finite horizon `[0, T]`, `X` restricts to a finite-horizon strong solution, and its
sample paths are continuous on all of `[0, ∞)`. -/
structure IsGlobalMultiSDESolution (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (S : NonautonomousMultiSDEData ℱ μ d m) (X₀ : Ω → MultiState d)
    (X : ℝ≥0 → Ω → MultiState d) : Prop where
  /-- On each finite horizon `[0, T]`, `(X, bT, HT)` is a strong solution. -/
  horizon_solution : ∀ T : ℝ≥0,
    ∃ (bT : Fin d → PredictableL2 μ ℱ T) (HT : Fin d → Fin m → PredictableL2 μ ℱ T),
      IsMultiSDESolution hW T S X₀ X bT HT
  /-- Almost all sample paths are globally continuous on `[0, ∞)`. -/
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t : ℝ≥0 ↦ X t ω)

/-- **Global `[0, ∞)` existence and pathwise uniqueness (`4.21`):**
For any orthogonal filtered Brownian system `(W, ℱ, μ)`, any `NonautonomousMultiSDEData S`,
and any `ℱ₀`-measurable `L²` initial state `X₀`, there exists a globally path-continuous
solution `X : ℝ≥0 → Ω → MultiState d` on `[0, ∞)`, and any two global solutions are globally
indistinguishable.

Adapted from [mathfin2026calculus]: differs from `GlobalWienerSDE` by gluing `d`-dimensional
nonautonomous predictable solutions across arbitrary `[0, n + 1]` horizons with general `L²`
initial state `X₀`. -/
@[main_result, cite mathfin2026calculus "GlobalWienerSDE: global horizon gluing"
  (relation := adapted)]
theorem existsUnique_global_multi_nonautonomous_sde
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → MultiState d,
      IsGlobalMultiSDESolution hW S X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → MultiState d, IsGlobalMultiSDESolution hW S X₀ Y →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Y t ω = X t ω := by
  let Xn := finiteMultiSolution hW S hX₀ hX₀_mem
  let X := multiHorizonGlue Xn
  have hpred : IsStronglyPredictable ℱ X :=
    multiHorizonGlue_predictable ℱ Xn
      fun n ↦ (finiteMultiSolution_spec hW S hX₀ hX₀_mem n).predictable
  have hagree : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0) + 1, X t ω = Xn n t ω :=
    multiHorizonGlue_agree Xn (finiteMultiSolution_agree hW S hX₀ hX₀_mem)
  have hcont_all : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      ContinuousOn (fun t : ℝ≥0 ↦ Xn n t ω) (Set.Icc 0 ((n : ℝ≥0) + 1)) :=
    ae_all_iff.mpr fun n ↦ finiteMultiSolution_continuousOn hW S hX₀ hX₀_mem n
  have hglob : IsGlobalMultiSDESolution hW S X₀ X := by
    refine ⟨fun T ↦ ?_, ?_⟩
    · let n := ⌈T⌉₊
      have hTn : T ≤ (n : ℝ≥0) + 1 :=
        (Nat.le_ceil T).trans (le_add_of_nonneg_right (by positivity))
      have hXY : ∀ᵐ ω ∂μ, ∀ t ≤ T, Xn n t ω = X t ω :=
        hagree.mono fun ω hω t htT ↦ (hω n t (htT.trans hTn)).symm
      exact ⟨fun a ↦ restrictBand hTn (finiteMultiDrift hW S hX₀ hX₀_mem n a),
        fun a j ↦ restrictBand hTn (finiteMultiDiff hW S hX₀ hX₀_mem n a j),
        ((finiteMultiSolution_spec hW S hX₀ hX₀_mem n).restrict_horizon hTn).congr_pathwise
          T hpred hXY⟩
    · filter_upwards [hagree, hcont_all] with ω hωagree hωcont
      rw [continuous_iff_continuousAt]
      intro t
      let n := ⌈t⌉₊
      have ht_lt : t < (n : ℝ≥0) + 1 := lt_of_le_of_lt (Nat.le_ceil t) (lt_add_one _)
      have hnhds : Set.Iio ((n : ℝ≥0) + 1) ∈ 𝓝 t := Iio_mem_nhds ht_lt
      have hloc_eq : (fun s ↦ X s ω) =ᶠ[𝓝 t] fun s ↦ Xn n s ω :=
        Filter.eventually_of_mem hnhds fun s hs ↦ hωagree n s (le_of_lt hs)
      have hsub : Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1) ∈ 𝓝 t := by
        refine Filter.mem_of_superset hnhds fun s hs ↦ ⟨zero_le, le_of_lt hs⟩
      exact ((hωcont n t ⟨zero_le, ht_lt.le⟩).continuousAt hsub).congr hloc_eq.symm
  refine ⟨X, hglob, fun Y hY ↦ ?_⟩
  have huniq_n : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0) + 1, Y t ω = X t ω := by
    intro n
    obtain ⟨bY, HY, hYn⟩ := hY.horizon_solution ((n : ℝ≥0) + 1)
    obtain ⟨bX, HX, hXn⟩ := hglob.horizon_solution ((n : ℝ≥0) + 1)
    exact IsMultiSDESolution.indistinguishable hW ((n : ℝ≥0) + 1) S hX₀ hX₀_mem hYn hXn
  filter_upwards [ae_all_iff.mpr huniq_n] with ω hω t
  exact hω ⌈t⌉₊ t ((Nat.le_ceil t).trans (le_add_of_nonneg_right (by positivity)))

end GlobalExistence

section StabilityAndMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma setIntegral_timeMeasure_eq_volume {f : ℝ → ℝ} (t : ℝ≥0) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure) = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) :=
    fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext r; simp
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂timeMeasure
      = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ), f s ∂timeMeasure := by rw [hpre]
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) :=
        (measurableEmbedding_nnrealCoe.setIntegral_map (s := Set.Ioc (0 : ℝ) (t : ℝ)) f).symm
    _ = ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x := by
        rw [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_volume_of_timeMeasure {f : ℝ → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 T) timeMeasure) :
    IntegrableOn f (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT T) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs, Measure.restrict_apply hs,
      timeMeasureT, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      timeMeasure, measurableEmbedding_nnrealCoe.comap_apply]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hr, hrT⟩, rfl⟩; exact ⟨hr, hrT.1, hrT.2⟩
    · rintro ⟨hxs, hx0, hxT⟩; exact ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxT⟩, rfl⟩
  rw [IntegrableOn, ← hmap, measurableEmbedding_nnrealCoe.integrable_map_iff]
  exact hf

/-- **`L²` moment bound for multidimensional nonautonomous SDEs (`4.21`):**
Any strong solution `(X, bZ, HZ)` on `[0, T]` satisfies an exponential `L²` bound
`𝔼‖X_t‖² ≤ A * exp(K * t)` for all `t ≤ T`. -/
theorem multi_sde_l2_moment_bound
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m) {X₀ : Ω → MultiState d}
    (_hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) :
    ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) * ∫ z, ‖S.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
          ∑ j : Fin m, ∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
        Real.exp (6 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) * t) := by
  let ZX : PredictableMultiL2 μ ℱ T d := hX.memLp.toLp (Function.uncurry X)
  let b₀ : ℝ := ∫ z, ‖S.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  let σ₀ : ℝ := ∑ j : Fin m, ∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  have hb₀_nn : 0 ≤ b₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ₀_nn : 0 ≤ σ₀ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let A : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 6 * ((T : ℝ) * b₀ + σ₀)
  let K : ℝ := 6 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2)
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg T.coe_nonneg hb₀_nn) hσ₀_nn))
  let M : ℝ := 3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (T : ℝ) * ∑ a : Fin d, ‖bZ a‖ ^ 2 +
    ∑ a : Fin d, ∑ j : Fin m, ‖HZ a j‖ ^ 2)
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖X (Real.toNNReal s) ω‖ ^ 2 ∂μ
  have h_pt_ineq : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ A + K * multiBandEnergy T t ZX := by
    intro t htT
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ bZ (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T HZ htT).norm.integrable_sq
    have hiX : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T X₀ bZ HZ t ω‖ ^ 2 :=
        hX.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hX₀_mem bZ HZ htT).norm.integrable_sq.congr h_eq.symm
    have h_three : ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := by
      have hsum_int : Integrable (fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
          3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) μ :=
        ((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3)
      have h_int_eq : ∫ ω, (3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) ∂μ =
          3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2)
          ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2)
          (hi0.const_mul 3) (hid.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [← h_int_eq]
      refine integral_mono_ae hiX hsum_int (hX.equation.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω t htT]
      have htri : ‖X₀ ω + multiDriftProcess T ℱ bZ t ω + multiItoIntegralAt hW T HZ t ω‖ ≤
          ‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ + ‖multiItoIntegralAt hW T HZ t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ +
          ‖multiItoIntegralAt hW T HZ t ω‖) ^ 2 ≤ 3 * ‖X₀ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 + 3 * ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ bZ t ω‖),
          sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ bZ t ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)).trans hsq
    have hZX_ae : ⇑ZX =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry X := hX.memLp.coeFn_toLp
    have hb_band : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (bZ a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * b₀ + 2 * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t ZX := by
      have hi_ba : ∀ a : Fin d, IntegrableOn (fun z ↦ (bZ a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
        (Lp.memLp (bZ a)).integrable_sq.integrableOn
      have h_rhs_int : IntegrableOn (fun z ↦ 2 * ‖S.drift z.1 z.2 0‖ ^ 2 +
          2 * (S.driftLip : ℝ) ^ 2 * ‖ZX z‖ ^ 2) (Set.Ioc 0 t ×ˢ Set.univ)
          (trimMeasureT (μ := μ) T ℱ) :=
        (((S.drift_zero_memLp T).norm.integrable_sq.const_mul 2).add
          (((Lp.memLp ZX).norm.integrable_sq).const_mul _)).integrableOn
      have h_sum_le : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (bZ a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
            (2 * ‖S.drift z.1 z.2 0‖ ^ 2 + 2 * (S.driftLip : ℝ) ^ 2 * ‖ZX z‖ ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ) := by
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_ba a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_ba a)
          h_rhs_int (ae_restrict_of_ae ?_)
        filter_upwards [ae_all_iff.mpr hX.drift_ae, hZX_ae] with z hbz hzx
        have hsum : ∑ a : Fin d, (bZ a z) ^ 2 = ‖S.drift z.1 z.2 (X z.1 z.2)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hbz a]
        rw [hsum]
        have hlip := (S.drift_lipschitz z.1 z.2).dist_le_mul (X z.1 z.2) 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
        have htri : ‖S.drift z.1 z.2 (X z.1 z.2)‖ ≤
            ‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖X z.1 z.2‖ := by
          calc ‖S.drift z.1 z.2 (X z.1 z.2)‖
              = ‖S.drift z.1 z.2 0 + (S.drift z.1 z.2 (X z.1 z.2) - S.drift z.1 z.2 0)‖ := by
                abel_nf
            _ ≤ ‖S.drift z.1 z.2 0‖ + ‖S.drift z.1 z.2 (X z.1 z.2) - S.drift z.1 z.2 0‖ :=
                norm_add_le _ _
            _ ≤ ‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖X z.1 z.2‖ := add_le_add le_rfl hlip
        have hsq : (‖S.drift z.1 z.2 0‖ + (S.driftLip : ℝ) * ‖X z.1 z.2‖) ^ 2 ≤
            2 * ‖S.drift z.1 z.2 0‖ ^ 2 + 2 * (S.driftLip : ℝ) ^ 2 * ‖X z.1 z.2‖ ^ 2 := by
          nlinarith [sq_nonneg (‖S.drift z.1 z.2 0‖ - (S.driftLip : ℝ) * ‖X z.1 z.2‖)]
        have hxz : ‖X z.1 z.2‖ = ‖ZX z‖ := by rw [hzx]; rfl
        rw [hxz] at htri hsq
        exact (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact htri)).trans hsq
      refine h_sum_le.trans ?_
      rw [integral_add ((S.drift_zero_memLp T).norm.integrable_sq.const_mul 2).integrableOn
          (((Lp.memLp ZX).norm.integrable_sq).const_mul _).integrableOn,
        integral_const_mul, integral_const_mul]
      have h0_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ, ‖S.drift z.1 z.2 0‖ ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ b₀ :=
        setIntegral_le_integral (S.drift_zero_memLp T).norm.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left h0_le (by norm_num)) le_rfl
    have hH_band : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (HZ a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        2 * σ₀ + 2 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX := by
      have hi_Ha : ∀ j a, IntegrableOn (fun z ↦ (HZ a j z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun j a ↦
        (Lp.memLp (HZ a j)).integrable_sq.integrableOn
      rw [Finset.sum_comm]
      have h_each_j : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (HZ a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
          2 * (∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) +
            2 * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX := by
        intro j
        have h_rhs_int : IntegrableOn (fun z ↦ 2 * ‖S.diff z.1 z.2 0 j‖ ^ 2 +
            2 * (S.diffLip : ℝ) ^ 2 * ‖ZX z‖ ^ 2) (Set.Ioc 0 t ×ˢ Set.univ)
            (trimMeasureT (μ := μ) T ℱ) :=
          (((S.diff_zero_memLp T j).norm.integrable_sq.const_mul 2).add
            (((Lp.memLp ZX).norm.integrable_sq).const_mul _)).integrableOn
        have h_sum_le : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) ≤
            ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
              (2 * ‖S.diff z.1 z.2 0 j‖ ^ 2 + 2 * (S.diffLip : ℝ) ^ 2 * ‖ZX z‖ ^ 2)
              ∂(trimMeasureT (μ := μ) T ℱ) := by
          rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_Ha j a]
          refine setIntegral_mono_ae_restrict
            (integrable_finsetSum Finset.univ fun a _ ↦ hi_Ha j a)
            h_rhs_int (ae_restrict_of_ae ?_)
          filter_upwards [ae_all_iff.mpr fun a ↦ hX.diff_ae a j, hZX_ae] with z hHz hzx
          have hsum : ∑ a : Fin d, (HZ a j z) ^ 2 = ‖S.diff z.1 z.2 (X z.1 z.2) j‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hHz a]
          rw [hsum]
          have hlip := (S.diff_lipschitz z.1 z.2 j).dist_le_mul (X z.1 z.2) 0
          rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
          have htri : ‖S.diff z.1 z.2 (X z.1 z.2) j‖ ≤
              ‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖X z.1 z.2‖ := by
            calc ‖S.diff z.1 z.2 (X z.1 z.2) j‖
                = ‖S.diff z.1 z.2 0 j + (S.diff z.1 z.2 (X z.1 z.2) j -
                    S.diff z.1 z.2 0 j)‖ := by abel_nf
              _ ≤ ‖S.diff z.1 z.2 0 j‖ + ‖S.diff z.1 z.2 (X z.1 z.2) j -
                    S.diff z.1 z.2 0 j‖ := norm_add_le _ _
              _ ≤ ‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖X z.1 z.2‖ := add_le_add le_rfl hlip
          have hsq : (‖S.diff z.1 z.2 0 j‖ + (S.diffLip : ℝ) * ‖X z.1 z.2‖) ^ 2 ≤
              2 * ‖S.diff z.1 z.2 0 j‖ ^ 2 + 2 * (S.diffLip : ℝ) ^ 2 * ‖X z.1 z.2‖ ^ 2 := by
            nlinarith [sq_nonneg (‖S.diff z.1 z.2 0 j‖ - (S.diffLip : ℝ) * ‖X z.1 z.2‖)]
          have hxz : ‖X z.1 z.2‖ = ‖ZX z‖ := by rw [hzx]; rfl
          rw [hxz] at htri hsq
          exact (sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact htri)).trans hsq
        refine h_sum_le.trans ?_
        rw [integral_add ((S.diff_zero_memLp T j).norm.integrable_sq.const_mul 2).integrableOn
            (((Lp.memLp ZX).norm.integrable_sq).const_mul _).integrableOn,
          integral_const_mul, integral_const_mul]
        have h0_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ, ‖S.diff z.1 z.2 0 j‖ ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) ≤
            ∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
          setIntegral_le_integral (S.diff_zero_memLp T j).norm.integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left h0_le (by norm_num)) le_rfl
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (HZ a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ j : Fin m, (2 * (∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) +
              2 * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX) :=
            Finset.sum_le_sum fun j _ ↦ h_each_j j
        _ = 2 * σ₀ + 2 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            simp only [σ₀]; ring
    have hd_bnd : ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (2 * b₀ + 2 * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t ZX) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ bZ (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have h_sum_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (bZ a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_sum_nn).trans
        (mul_le_mul_of_nonneg_left hb_band (by positivity)))
    have hi_bnd : ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ ≤
        2 * σ₀ + 2 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX := by
      rw [multiItoIntegralAt_isometry hW T HZ htT]
      exact hH_band
    calc ∫ ω, ‖X t ω‖ ^ 2 ∂μ
        ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 3 * ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ := h_three
      _ ≤ 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
            3 * ((T : ℝ) * (2 * b₀ + 2 * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t ZX)) +
            3 * (2 * σ₀ + 2 * (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t ZX) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_bnd (by norm_num)))
            (mul_le_mul_of_nonneg_left hi_bnd (by norm_num))
      _ = A + K * multiBandEnergy T t ZX := by simp only [A, K]; ring
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ M := by
    intro t htT
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ bZ (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T HZ htT).norm.integrable_sq
    have hiX : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T X₀ bZ HZ t ω‖ ^ 2 :=
        hX.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hX₀_mem bZ HZ htT).norm.integrable_sq.congr h_eq.symm
    have h_three : ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ 3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ) +
        ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ) := by
      have hsum_int : Integrable (fun ω ↦ 3 * (‖X₀ ω‖ ^ 2 + ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
          ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2)) μ :=
        ((hi0.add hid).add hii).const_mul 3
      have heq : ∫ ω, 3 * (‖X₀ ω‖ ^ 2 + ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 +
            ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) ∂μ =
          3 * ((∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + (∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ) +
            ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ) := by
        rw [integral_const_mul,
          integral_add (f := fun ω ↦ ‖X₀ ω‖ ^ 2 + ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2)
          (g := fun ω ↦ ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) (hi0.add hid) hii,
          integral_add (f := fun ω ↦ ‖X₀ ω‖ ^ 2)
          (g := fun ω ↦ ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2) hi0 hid]
      rw [← heq]
      refine integral_mono_ae hiX hsum_int (hX.equation.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω t htT]
      have htri : ‖X₀ ω + multiDriftProcess T ℱ bZ t ω + multiItoIntegralAt hW T HZ t ω‖ ≤
          ‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ + ‖multiItoIntegralAt hW T HZ t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ bZ t ω‖ +
          ‖multiItoIntegralAt hW T HZ t ω‖) ^ 2 ≤ 3 * (‖X₀ ω‖ ^ 2 +
          ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 + ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ bZ t ω‖),
          sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ bZ t ω‖ - ‖multiItoIntegralAt hW T HZ t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)).trans hsq
    have hd_le : ∫ ω, ‖multiDriftProcess T ℱ bZ t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * ∑ a : Fin d, ‖bZ a‖ ^ 2 := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ bZ (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      refine h0.trans (mul_le_mul (by exact_mod_cast htT) (Finset.sum_le_sum fun a _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 t
          MeasurableSet.univ) fun _ _ ↦ sq_nonneg _) (by positivity))
      exact (setIntegral_le_integral (Lp.memLp (bZ a)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq (MathFin.lp_two_norm_sq (bZ a)).symm
    have hi_le : ∫ ω, ‖multiItoIntegralAt hW T HZ t ω‖ ^ 2 ∂μ ≤
        ∑ a : Fin d, ∑ j : Fin m, ‖HZ a j‖ ^ 2 := by
      rw [multiItoIntegralAt_isometry hW T HZ htT]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact (setIntegral_le_integral (Lp.memLp (HZ a j)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq (MathFin.lp_two_norm_sq (HZ a j)).symm
    exact h_three.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hd_le) hi_le)
      (by norm_num))
  have hZX_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp ZX)).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hX.memLp.coeFn_toLp).mono fun z hz ↦ by
        change ZX z = Function.uncurry X z at hz
        dsimp only [Function.uncurry] at hz
        dsimp only
        rw [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 := hZX_prod.integral_prod_left
    change IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω‖ ^ 2 ∂μ) (Set.Ioc 0 T) timeMeasure at h1
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
    simp [φ]
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn (by positivity) (integrableOn_volume_of_timeMeasure h_time_int)
    (fun s hs ↦ by
      simp only [φ]
      exact h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      simp only [φ]
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hsT : s' ≤ T := hs.2
      have hband : multiBandEnergy T s' ZX = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hsT ZX hX.memLp.coeFn_toLp,
          ← setIntegral_timeMeasure_eq_volume (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      have hrew : Real.toNNReal s = s' := Real.toNNReal_of_nonneg hs.1
      change ∫ ω, ‖X (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤
        A + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [hrew, ← hband]
      exact h_pt_ineq s' hsT)
  intro t htT
  have hgt := h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩
  simpa [φ] using hgt

/-- **`L²` Lipschitz stability in the initial state (`4.21`):**
For any two strong solutions `(X, bX, HX)` and `(Y, bY, HY)` of the same SDE `S` on `[0, T]`
starting at `X₀` and `Y₀`,
`𝔼‖X_t - Y_t‖² ≤ 3 * 𝔼‖X₀ - Y₀‖² * exp(3 * (T * L_b² + m * L_σ²) * t)` for all `t ≤ T`. -/
theorem multi_sde_l2_diff_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀ Y₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    {X Y : ℝ≥0 → Ω → MultiState d}
    {bX bY : Fin d → PredictableL2 μ ℱ T} {HX HY : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bX HX)
    (hY : IsMultiSDESolution hW T S Y₀ Y bY HY) :
    ∀ t ≤ T, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ ≤
      (3 * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂μ) *
        Real.exp (3 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) * t) := by
  let ZX := hX.memLp.toLp (Function.uncurry X)
  let ZY := hY.memLp.toLp (Function.uncurry Y)
  let Δb := bX - bY
  let ΔH := HX - HY
  let A : ℝ := 3 * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂μ
  have hA_nn : 0 ≤ A := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  let K : ℝ := 3 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2)
  let MX : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
      6 * ((T : ℝ) * ∫ z, ‖S.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
        ∑ j : Fin m, ∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) * T)
  let MY : ℝ := (3 * (∫ ω, ‖Y₀ ω‖ ^ 2 ∂μ) +
      6 * ((T : ℝ) * ∫ z, ‖S.drift z.1 z.2 0‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
        ∑ j : Fin m, ∫ z, ‖S.diff z.1 z.2 0 j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
    Real.exp (6 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2) * T)
  let M : ℝ := 2 * MX + 2 * MY
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖X (Real.toNNReal s) ω - Y (Real.toNNReal s) ω‖ ^ 2 ∂μ
  have hXY_ae : ⇑(ZX - ZY) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry fun t ω ↦ X t ω - Y t ω := by
    filter_upwards [Lp.coeFn_sub ZX ZY, hX.memLp.coeFn_toLp, hY.memLp.coeFn_toLp] with z hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]; rfl
  have h_pt_ineq : ∀ t ≤ T, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ ≤
      A + K * multiBandEnergy T t (ZX - ZY) := by
    intro t htT
    have h_ae_diff : (fun ω ↦ X t ω - Y t ω) =ᵐ[μ] fun ω ↦
        (X₀ ω - Y₀ ω) + multiDriftProcess T ℱ Δb t ω + multiItoIntegralAt hW T ΔH t ω := by
      filter_upwards [hX.equation, hY.equation,
        multiDriftProcess_sub_ae T ℱ bX bY, multiItoIntegralAt_sub_ae hW T HX HY]
        with ω hx hy hd hi
      rw [hx t htT, hy t htT]
      unfold multiItoProcess
      have h1 : (X₀ ω + multiDriftProcess T ℱ bX t ω + multiItoIntegralAt hW T HX t ω) -
          (Y₀ ω + multiDriftProcess T ℱ bY t ω + multiItoIntegralAt hW T HY t ω) =
          (X₀ ω - Y₀ ω) + (multiDriftProcess T ℱ bX t ω - multiDriftProcess T ℱ bY t ω) +
            (multiItoIntegralAt hW T HX t ω - multiItoIntegralAt hW T HY t ω) := by abel
      rw [h1, hd t htT, hi t htT]
    have hi0 := (hX₀_mem.sub hY₀_mem).norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T ΔH htT).norm.integrable_sq
    have hiX : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T X₀ bX HX t ω‖ ^ 2 :=
        hX.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hX₀_mem bX HX htT).norm.integrable_sq.congr h_eq.symm
    have hiY : Integrable (fun ω ↦ ‖Y t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖Y t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T Y₀ bY HY t ω‖ ^ 2 :=
        hY.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hY₀_mem bY HY htT).norm.integrable_sq.congr h_eq.symm
    have hiXY : Integrable (fun ω ↦ ‖X t ω - Y t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω - Y t ω‖ ^ 2) =ᵐ[μ] fun ω ↦
          ‖(X₀ ω - Y₀ ω) + multiDriftProcess T ℱ Δb t ω +
            multiItoIntegralAt hW T ΔH t ω‖ ^ 2 :=
        h_ae_diff.mono fun ω hω ↦ by simp only [hω]
      have hmem : MemLp (fun ω ↦ (X₀ ω - Y₀ ω) + multiDriftProcess T ℱ Δb t ω +
          multiItoIntegralAt hW T ΔH t ω) 2 μ := by
        have hdm : MemLp (multiDriftProcess T ℱ Δb t) 2 μ := by
          simpa [multiDriftProcess_zero] using
            multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT
        exact ((hX₀_mem.sub hY₀_mem).add hdm).add (multiItoIntegralAt_memLp hW T ΔH htT)
      exact hmem.norm.integrable_sq.congr h_eq.symm
    have h_three : ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ ≤ A +
        3 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
      have hsum_int : Integrable (fun ω ↦ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 +
          3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2) μ :=
        ((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3)
      have heq : ∫ ω, (3 * ‖X₀ ω - Y₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2) ∂μ =
          A + 3 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2)
          ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2)
          (hi0.const_mul 3) (hid.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [← heq]
      refine integral_mono_ae hiXY hsum_int (h_ae_diff.mono fun ω hω ↦ ?_)
      dsimp only at hω ⊢
      rw [hω]
      have htri : ‖(X₀ ω - Y₀ ω) + multiDriftProcess T ℱ Δb t ω +
          multiItoIntegralAt hW T ΔH t ω‖ ≤
          ‖X₀ ω - Y₀ ω‖ + ‖multiDriftProcess T ℱ Δb t ω‖ + ‖multiItoIntegralAt hW T ΔH t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω - Y₀ ω‖ + ‖multiDriftProcess T ℱ Δb t ω‖ +
          ‖multiItoIntegralAt hW T ΔH t ω‖) ^ 2 ≤ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 + 3 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X₀ ω - Y₀ ω‖ - ‖multiDriftProcess T ℱ Δb t ω‖),
          sq_nonneg (‖X₀ ω - Y₀ ω‖ - ‖multiItoIntegralAt hW T ΔH t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ Δb t ω‖ - ‖multiItoIntegralAt hW T ΔH t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)).trans hsq
    have hZ_sub := hXY_ae
    have hb_band : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
      have hi_ba : ∀ a : Fin d, IntegrableOn (fun z ↦ (Δb a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
        (Lp.memLp (Δb a)).integrable_sq.integrableOn
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_ba a, multiBandEnergy, ← integral_const_mul]
      refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_ba a)
        ((Lp.memLp (ZX - ZY)).norm.integrable_sq.const_mul _).integrableOn
        (ae_restrict_of_ae ?_)
      have hb_ae : ∀ a : Fin d, ⇑(Δb a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ S.drift z.1 z.2 (X z.1 z.2) a - S.drift z.1 z.2 (Y z.1 z.2) a := by
        intro a
        filter_upwards [Lp.coeFn_sub (bX a) (bY a), hX.drift_ae a, hY.drift_ae a] with
            z hs h1 h2
        dsimp only [Δb, Pi.sub_apply]
        rw [hs, Pi.sub_apply, h1, h2]
      filter_upwards [ae_all_iff.mpr hb_ae, hZ_sub] with z hbz hz
      have hsum : ∑ a : Fin d, (Δb a z) ^ 2 =
          ‖S.drift z.1 z.2 (X z.1 z.2) - S.drift z.1 z.2 (Y z.1 z.2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hbz a, PiLp.sub_apply]
      rw [hsum, hz]
      have hlip := (S.drift_lipschitz z.1 z.2).dist_le_mul (X z.1 z.2) (Y z.1 z.2)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      have hnorm : ‖X z.1 z.2 - Y z.1 z.2‖ = ‖(fun t ω ↦ X t ω - Y t ω) z.1 z.2‖ := rfl
      calc ‖S.drift z.1 z.2 (X z.1 z.2) - S.drift z.1 z.2 (Y z.1 z.2)‖ ^ 2
          ≤ ((S.driftLip : ℝ) * ‖X z.1 z.2 - Y z.1 z.2‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hlip)
        _ = (S.driftLip : ℝ) ^ 2 * ‖Function.uncurry (fun t ω ↦ X t ω - Y t ω) z‖ ^ 2 := by
            dsimp only [Function.uncurry]; rw [hnorm]; ring
    have hH_band : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
      have hi_Ha : ∀ j a, IntegrableOn (fun z ↦ (ΔH a j z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun j a ↦
        (Lp.memLp (ΔH a j)).integrable_sq.integrableOn
      rw [Finset.sum_comm]
      have h_each_j : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
        intro j
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_Ha j a, multiBandEnergy,
          ← integral_const_mul]
        refine setIntegral_mono_ae_restrict
          (integrable_finsetSum Finset.univ fun a _ ↦ hi_Ha j a)
          ((Lp.memLp (ZX - ZY)).norm.integrable_sq.const_mul _).integrableOn
          (ae_restrict_of_ae ?_)
        have hH_ae : ∀ a : Fin d, ⇑(ΔH a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ S.diff z.1 z.2 (X z.1 z.2) j a - S.diff z.1 z.2 (Y z.1 z.2) j a := by
          intro a
          filter_upwards [Lp.coeFn_sub (HX a j) (HY a j), hX.diff_ae a j, hY.diff_ae a j]
            with z hs h1 h2
          dsimp only [ΔH, Pi.sub_apply]
          rw [hs, Pi.sub_apply, h1, h2]
        filter_upwards [ae_all_iff.mpr hH_ae, hZ_sub] with z hHz hz
        have hsum : ∑ a : Fin d, (ΔH a j z) ^ 2 =
            ‖S.diff z.1 z.2 (X z.1 z.2) j - S.diff z.1 z.2 (Y z.1 z.2) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hHz a, PiLp.sub_apply]
        rw [hsum, hz]
        have hlip := (S.diff_lipschitz z.1 z.2 j).dist_le_mul (X z.1 z.2) (Y z.1 z.2)
        rw [dist_eq_norm, dist_eq_norm] at hlip
        have hnorm : ‖X z.1 z.2 - Y z.1 z.2‖ = ‖(fun t ω ↦ X t ω - Y t ω) z.1 z.2‖ := rfl
        calc ‖S.diff z.1 z.2 (X z.1 z.2) j - S.diff z.1 z.2 (Y z.1 z.2) j‖ ^ 2
            ≤ ((S.diffLip : ℝ) * ‖X z.1 z.2 - Y z.1 z.2‖) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                exact hlip)
          _ = (S.diffLip : ℝ) ^ 2 * ‖Function.uncurry (fun t ω ↦ X t ω - Y t ω) z‖ ^ 2 := by
              dsimp only [Function.uncurry]; rw [hnorm]; ring
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
            (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) :=
            Finset.sum_le_sum fun j _ ↦ h_each_j j
        _ = (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd_bnd : ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ Δb (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have h_sum_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
          (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      calc ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ
          ≤ (t : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
              (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := h0
        _ ≤ (T : ℝ) * ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
              (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_sum_nn
        _ ≤ (T : ℝ) * ((S.driftLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY)) :=
            mul_le_mul_of_nonneg_left hb_band (by positivity)
        _ = (T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by ring
    have hi_bnd : ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY) := by
      rw [multiItoIntegralAt_isometry hW T ΔH htT]
      exact hH_band
    calc ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ
        ≤ A + 3 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := h_three
      _ ≤ A + 3 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY)) +
            3 * ((m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T t (ZX - ZY)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_bnd (by norm_num)))
            (mul_le_mul_of_nonneg_left hi_bnd (by norm_num))
      _ = A + K * multiBandEnergy T t (ZX - ZY) := by simp only [K]; ring
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ ≤ M := by
    intro t htT
    have hiX : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T X₀ bX HX t ω‖ ^ 2 :=
        hX.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hX₀_mem bX HX htT).norm.integrable_sq.congr h_eq.symm
    have hiY : Integrable (fun ω ↦ ‖Y t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖Y t ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖multiItoProcess hW T Y₀ bY HY t ω‖ ^ 2 :=
        hY.equation.mono fun ω hω ↦ by simp only [multiItoProcess, hω t htT]
      exact (multiItoProcess_memLp hW T hY₀_mem bY HY htT).norm.integrable_sq.congr h_eq.symm
    have hiXY : Integrable (fun ω ↦ ‖X t ω - Y t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖X t ω - Y t ω‖ ^ 2) =ᵐ[μ] fun ω ↦
          ‖multiItoProcess hW T X₀ bX HX t ω - multiItoProcess hW T Y₀ bY HY t ω‖ ^ 2 := by
        filter_upwards [hX.equation, hY.equation] with ω hx hy
        simp only [multiItoProcess, hx t htT, hy t htT]
      exact ((multiItoProcess_memLp hW T hX₀_mem bX HX htT).sub
        (multiItoProcess_memLp hW T hY₀_mem bY HY htT)).norm.integrable_sq.congr h_eq.symm
    have h_two : ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂μ ≤
        2 * ∫ ω, ‖X t ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖Y t ω‖ ^ 2 ∂μ := by
      have heq : ∫ ω, (2 * ‖X t ω‖ ^ 2 + 2 * ‖Y t ω‖ ^ 2) ∂μ =
          2 * ∫ ω, ‖X t ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖Y t ω‖ ^ 2 ∂μ := by
        rw [integral_add (f := fun ω ↦ 2 * ‖X t ω‖ ^ 2) (g := fun ω ↦ 2 * ‖Y t ω‖ ^ 2)
          (hiX.const_mul 2) (hiY.const_mul 2), integral_const_mul, integral_const_mul]
      rw [← heq]
      refine integral_mono hiXY ((hiX.const_mul 2).add (hiY.const_mul 2)) fun ω ↦ ?_
      have htri := norm_sub_le (X t ω) (Y t ω)
      have hsq : (‖X t ω‖ + ‖Y t ω‖) ^ 2 ≤ 2 * ‖X t ω‖ ^ 2 + 2 * ‖Y t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X t ω‖ - ‖Y t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)).trans hsq
    have hX_bnd : ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤ MX :=
      (multi_sde_l2_moment_bound hW T S hX₀ hX₀_mem hX t htT).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (by positivity))) (by positivity))
    have hY_bnd : ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ MY :=
      (multi_sde_l2_moment_bound hW T S hY₀ hY₀_mem hY t htT).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (by positivity))) (by positivity))
    exact h_two.trans (add_le_add (mul_le_mul_of_nonneg_left hX_bnd (by norm_num))
      (mul_le_mul_of_nonneg_left hY_bnd (by norm_num)))
  have h_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2 - Y z.1 z.2‖ ^ 2)
      ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (ZX - ZY))).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hXY_ae).mono fun z hz ↦ by
        dsimp only [Function.uncurry] at hz; simp only [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 := h_prod.integral_prod_left
    change IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂μ) (Set.Ioc 0 T) timeMeasure
      at h1
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
    simp [φ]
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn (by positivity) (integrableOn_volume_of_timeMeasure h_time_int)
    (fun s hs ↦ by
      simp only [φ]
      exact h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      simp only [φ]
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hsT : s' ≤ T := hs.2
      have hband : multiBandEnergy T s' (ZX - ZY) = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hsT (ZX - ZY) hXY_ae,
          ← setIntegral_timeMeasure_eq_volume (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      have hrew : Real.toNNReal s = s' := Real.toNNReal_of_nonneg hs.1
      change ∫ ω, ‖X (Real.toNNReal s) ω - Y (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤
        A + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [hrew, ← hband]
      exact h_pt_ineq s' hsT)
  intro t htT
  have hgt := h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩
  simpa [φ] using hgt

end StabilityAndMomentBounds

end OptimizationDynamics.Probability.Multidim
