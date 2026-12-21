/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.EulerGrid
public import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE
import OptimizationDynamics.Probability.Multidim.StrongMarkov

/-! # Time-Shift Invariance of the Filtered Multidimensional Itô Integral (`4.06`)

This module proves deterministic time-shift invariance of the filtered `L²` Itô integral, its
continuous modification, and global strong solutions of autonomous globally Lipschitz
multidimensional SDEs on the canonical `m`-dimensional continuous Wiener space
`(MultiWienerPath m, multiWienerFiltration m, multiWienerMeasure m)`.

## Main definitions and results

* `shiftFiltration`, `shiftBrownian`, `isOrthogonalFilteredBrownian_multiWiener_shift`:
  deterministic time shifting on the canonical `m`-dimensional Wiener space.
* `timeShiftMap`, `shiftPredictableL2`, `itoProcessCLM_shift`, `itoContinuousMod_shift_ae`:
  shift invariance of the filtered `L²` Itô integral and its continuous modification.
* `autoMultiSDEData`, `IsGlobalMultiSDESolution.shift_multiWiener`: deterministic time shift of a
  global autonomous SDE solution on the canonical Wiener space.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set Function
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace OptimizationDynamics.Probability.Multidim

section ShiftIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Shifted filtration `ℱ_d(s) := ℱ(d + s)`. -/
def shiftFiltration (ℱ : Filtration ℝ≥0 mΩ) (d : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq s := ℱ (d + s)
  mono' _ _ hst := ℱ.mono (add_le_add_right hst d)
  le' s := ℱ.le (d + s)

/-- Shifted Brownian motion `W_d(j, s, ω) := W(j, d + s, ω) - W(j, d, ω)`. -/
def shiftBrownian {m : ℕ} (W : Fin m → ℝ≥0 → Ω → ℝ) (d : ℝ≥0) :
    Fin m → ℝ≥0 → Ω → ℝ :=
  fun j s ω ↦ W j (d + s) ω - W j d ω

/-- Shifted scalar filtered pre-Brownian motion on the canonical `m`-dimensional Wiener space. -/
theorem isOrthogonalFilteredBrownian_multiWiener_shift (m : ℕ) (d : ℝ≥0) :
    IsOrthogonalFilteredBrownian (shiftBrownian (multiWienerCoord m) d)
      (shiftFiltration (multiWienerFiltration m) d) (multiWienerMeasure m) := by
  have hW := isOrthogonalFilteredBrownian_multiWiener m
  have hmp : MeasurePreserving (multiWienerDetShift (m := m) d)
      (multiWienerMeasure m) (multiWienerMeasure m) :=
    ⟨measurable_multiWienerDetShift d, by
      simpa [Measure.restrict_univ, measure_univ] using
        multiWiener_det_shift_restrict_map (m := m) d MeasurableSet.univ⟩
  refine { brownian := fun j ↦ ?_, continuous := fun j ω ↦ ?_, cross_orthog := ?_ }
  · exact
      { hasLaw I := by
          have hcomp := (hW.brownian j).toIsPreBrownianReal.hasLaw I
          have h_eq : (fun ω : MultiWienerPath m ↦ I.restrict
              (fun x ↦ shiftBrownian (multiWienerCoord m) d j x ω)) =
              (fun ω : MultiWienerPath m ↦ I.restrict
                (fun x ↦ multiWienerCoord m j x ω)) ∘ multiWienerDetShift d := rfl
          rw [h_eq]
          exact hcomp.comp hmp.hasLaw
        stronglyAdapted s := by
          have h1 : StronglyMeasurable[multiWienerFiltration m (d + s)]
              (multiWienerCoord m j (d + s)) :=
            (hW.brownian j).stronglyAdapted (d + s)
          have h2 : StronglyMeasurable[multiWienerFiltration m (d + s)]
              (multiWienerCoord m j d) :=
            ((hW.brownian j).stronglyAdapted d).mono
              ((multiWienerFiltration m).mono (le_add_of_nonneg_right bot_le))
          exact h1.sub h2
        indep s t hst := by
          have h_eq : (shiftBrownian (multiWienerCoord m) d j t -
                shiftBrownian (multiWienerCoord m) d j s) =
              fun ω ↦ multiWienerCoord m j (d + t) ω - multiWienerCoord m j (d + s) ω := by
            ext ω; dsimp only [shiftBrownian, Pi.sub_apply]; ring
          rw [h_eq]
          exact (hW.brownian j).indep (d + s) (d + t) (add_le_add_right hst d) }
  · have hc := hW.continuous j ω
    dsimp only [shiftBrownian]
    fun_prop
  · intro i j hij u v huv A hA
    simpa only [shiftBrownian, sub_sub_sub_cancel_right] using
      hW.cross_orthog hij (add_le_add_right huv d) hA

/-- Time-shift map `(r, ω) ↦ (d + r, ω)` on `ℝ≥0 × Ω`. -/
def timeShiftMap (d : ℝ≥0) (z : ℝ≥0 × Ω) : ℝ≥0 × Ω := (d + z.1, z.2)

lemma measurable_timeShiftMap (ℱ : Filtration ℝ≥0 mΩ) (d : ℝ≥0) :
    Measurable[(shiftFiltration ℱ d).predictable, ℱ.predictable] (timeShiftMap (Ω := Ω) d) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (shiftFiltration ℱ d).predictable
  rw [measurable_iff_comap_le]
  unfold Filtration.predictable
  rw [MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨R, hR, rfl⟩
  rcases hR with ⟨F₀, hF₀, rfl⟩ | ⟨a, F, hF, rfl⟩
  · by_cases hd0 : d = 0
    · subst hd0
      have hpre : timeShiftMap (Ω := Ω) 0 ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ F₀) = {(⊥ : ℝ≥0)} ×ˢ F₀ := by
        ext ⟨r, ω⟩; simp [timeShiftMap]
      rw [hpre]
      exact MeasureTheory.measurableSet_predictable_singleton_bot_prod
        (𝓕 := shiftFiltration ℱ 0) (by change MeasurableSet[ℱ (0 + ⊥)] F₀; rwa [zero_add])
    · have hpre : timeShiftMap (Ω := Ω) d ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ F₀) = ∅ := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, timeShiftMap,
          NNReal.bot_eq_zero, add_eq_zero, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hd, _⟩, _⟩
        exact hd0 hd
      rw [hpre]; exact @MeasurableSet.empty _ (shiftFiltration ℱ d).predictable
  · by_cases had : a < d
    · have hFd : MeasurableSet[(shiftFiltration ℱ d) 0] F := by
        change MeasurableSet[ℱ (d + 0)] F
        rw [add_zero]
        exact ℱ.mono had.le F hF
      have hpre : timeShiftMap (Ω := Ω) d ⁻¹' (Set.Ioi a ×ˢ F) = Set.univ ×ˢ F := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, timeShiftMap, Set.mem_univ,
          true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨had.trans_le (le_add_of_nonneg_right bot_le), h⟩⟩
      rw [hpre]
      have huniv : Set.univ ×ˢ F = ({(⊥ : ℝ≥0)} ×ˢ F) ∪ (Set.Ioi (⊥ : ℝ≥0) ×ˢ F) := by
        ext ⟨r, ω⟩
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_Ioi, NNReal.bot_eq_zero]
        constructor
        · intro hω
          rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with rfl | hrpos
          · exact Or.inl ⟨rfl, hω⟩
          · exact Or.inr ⟨hrpos, hω⟩
        · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω
      rw [huniv]
      exact (MeasureTheory.measurableSet_predictable_singleton_bot_prod
          (𝓕 := shiftFiltration ℱ d) hFd).union
        (MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := shiftFiltration ℱ d) hFd)
    · have hda : d ≤ a := le_of_not_gt had
      have hFa : MeasurableSet[(shiftFiltration ℱ d) (a - d)] F := by
        change MeasurableSet[ℱ (d + (a - d))] F
        rwa [add_tsub_cancel_of_le hda]
      have hpre : timeShiftMap (Ω := Ω) d ⁻¹' (Set.Ioi a ×ˢ F) = Set.Ioi (a - d) ×ˢ F := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, timeShiftMap]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(tsub_lt_iff_left hda).mpr h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(tsub_lt_iff_left hda).mp h1, h2⟩⟩
      rw [hpre]
      exact MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := shiftFiltration ℱ d) hFa

lemma timeShiftMap_measure_le (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0) :
    @Measure.map _ _ (shiftFiltration ℱ d).predictable ℱ.predictable (timeShiftMap d)
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) ≤
      trimMeasureT (μ := μ) (d + T) ℱ := by
  have hm := measurable_timeShiftMap ℱ d
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.map_apply (μ := trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) hm hS,
    trimMeasureT, trimMeasureT,
    trim_measurableSet_eq (shiftFiltration ℱ d).predictable_le_prod (hm hS),
    trim_measurableSet_eq ℱ.predictable_le_prod hS]
  have h_time : (timeMeasureT T).map (fun r : ℝ≥0 ↦ d + r) ≤ timeMeasureT (d + T) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.map_apply (measurable_const_add d) hA, timeMeasureT, timeMeasureT,
      Measure.restrict_apply ((measurable_const_add d) hA),
      Measure.restrict_apply hA]
    -- Use translation invariance of Lebesgue measure on `ℝ`: `r ↦ (d + r : ℝ)`!
    have h_coe : ∀ (B : Set ℝ≥0), MeasurableSet B →
        timeMeasure B = volume ((NNReal.toReal) '' B) := fun B hB ↦ by
      rw [timeMeasure, Measure.comap_apply NNReal.toReal NNReal.coe_injective
        (fun s hs ↦ (NNReal.isClosedEmbedding_coe.measurableEmbedding).measurableSet_image.mpr hs)
        _ hB]
    have h_pre_eq : ((fun r : ℝ≥0 ↦ d + r) ⁻¹' A ∩ Set.Ioc 0 T) =
        (fun r : ℝ≥0 ↦ d + r) ⁻¹' (A ∩ Set.Ioc d (d + T)) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨ha, h1, h2⟩
        exact ⟨ha, lt_add_of_pos_right d h1, add_le_add_right h2 d⟩
      · rintro ⟨ha, h1, h2⟩
        exact ⟨ha, by
          by_contra hr0
          have : r = 0 := le_antisymm (le_of_not_gt hr0) bot_le
          subst this; simp at h1, le_of_add_le_add_left h2⟩
    have h_im_eq : NNReal.toReal '' ((fun r : ℝ≥0 ↦ d + r) ⁻¹' (A ∩ Set.Ioc d (d + T))) =
        (fun x : ℝ ↦ (d : ℝ) + x) ⁻¹' (NNReal.toReal '' (A ∩ Set.Ioc d (d + T))) := by
      ext x
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨d + r, hr, by push_cast; rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hdy : d ≤ y := by
          have : d < y := hy.2.1
          exact this.le
        refine ⟨y - d, ?_, ?_⟩
        · simpa [add_tsub_cancel_of_le hdy] using hy
        · rw [NNReal.coe_sub hdy]; linarith
    have h_meas_im : MeasurableSet (NNReal.toReal '' (A ∩ Set.Ioc d (d + T))) :=
      NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
        (hA.inter measurableSet_Ioc)
    rw [h_pre_eq, h_coe _ ((measurable_const_add d) (hA.inter measurableSet_Ioc)),
      h_im_eq, measure_preimage_add volume (d : ℝ) _, ← h_coe _ (hA.inter measurableSet_Ioc)]
    exact measure_mono (Set.inter_subset_inter_right A
      (Set.Ioc_subset_Ioc_left (zero_le (a := d))))
  have hS0 : MeasurableSet S := ℱ.predictable_le_prod S hS
  have h_prod : ((timeMeasureT T).prod μ).map (timeShiftMap d) ≤ (timeMeasureT (d + T)).prod μ := by
    have h_map_prod : ((timeMeasureT T).prod μ).map (timeShiftMap d) =
        ((timeMeasureT T).map (fun r : ℝ≥0 ↦ d + r)).prod μ := by
      have : IsFiniteMeasure (timeMeasureT T) := inferInstance
      have : IsFiniteMeasure ((timeMeasureT T).map (fun r : ℝ≥0 ↦ d + r)) :=
        Measure.isFiniteMeasure_map _ _
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      have hm_shift : Measurable (timeShiftMap (Ω := Ω) d) :=
        ((measurable_const_add d).comp measurable_fst).prodMk measurable_snd
      rw [Measure.map_apply hm_shift (hU.prod hV),
        Measure.map_apply (measurable_const_add d) hU]
      have hpre : timeShiftMap (Ω := Ω) d ⁻¹' (U ×ˢ V) =
          ((fun r : ℝ≥0 ↦ d + r) ⁻¹' U) ×ˢ V := by
        ext ⟨r, ω⟩; simp [timeShiftMap]
      rw [hpre, Measure.prod_prod]
    rw [h_map_prod]
    exact Measure.prod_mono h_time le_rfl
  calc ((timeMeasureT T).prod μ) (timeShiftMap d ⁻¹' S)
      = (((timeMeasureT T).prod μ).map (timeShiftMap d)) S := by
        have hm_shift : Measurable (timeShiftMap (Ω := Ω) d) :=
          ((measurable_const_add d).comp measurable_fst).prodMk measurable_snd
        rw [Measure.map_apply hm_shift hS0]
    _ ≤ ((timeMeasureT (d + T)).prod μ) S := h_prod S

private lemma qmp_timeShiftMap (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0) :
    @Measure.QuasiMeasurePreserving (ℝ≥0 × Ω) (ℝ≥0 × Ω)
      ℱ.predictable (shiftFiltration ℱ d).predictable (timeShiftMap (Ω := Ω) d)
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d))
      (trimMeasureT (μ := μ) (d + T) ℱ) :=
  { measurable := measurable_timeShiftMap ℱ d
    absolutelyContinuous :=
      Measure.absolutelyContinuous_of_le (timeShiftMap_measure_le (μ := μ) ℱ d T) }

private lemma lintegral_map_meas {α β : Type*} (mα : MeasurableSpace α) (mβ : MeasurableSpace β)
    (ν : @Measure α mα) (g : α → β) (f : β → ℝ≥0∞)
    (hf : @AEMeasurable β ℝ≥0∞ _ mβ f (@Measure.map α β mα mβ g ν))
    (hg : @AEMeasurable α β mβ mα g ν) :
    ∫⁻ z, f (g z) ∂ν = ∫⁻ w, f w ∂(@Measure.map α β mα mβ g ν) :=
  (@lintegral_map' α β mα mβ ν f g hf hg).symm

private lemma eLpNorm_shift_le (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ)) :
    eLpNorm (fun z : ℝ≥0 × Ω ↦ φ (timeShiftMap d z)) 2
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) ≤
      eLpNorm φ 2 (trimMeasureT (μ := μ) (d + T) ℱ) := by
  have hm := measurable_timeShiftMap ℱ d
  have hle_m := timeShiftMap_measure_le (μ := μ) ℱ d T
  have h_ac := Measure.absolutelyContinuous_of_le hle_m
  have hqmp := qmp_timeShiftMap μ ℱ d T
  have hsm_pred : @AEStronglyMeasurable (ℝ≥0 × Ω) ℝ _ (shiftFiltration ℱ d).predictable
      (shiftFiltration ℱ d).predictable (fun z ↦ φ (timeShiftMap d z))
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving hqmp
  have h_eq1 : eLpNorm (fun z : ℝ≥0 × Ω ↦ φ (timeShiftMap d z)) 2
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) =
      (∫⁻ z, ‖φ (timeShiftMap d z)‖ₑ ^ (2 : ℝ)
        ∂(trimMeasureT (μ := μ) T (shiftFiltration ℱ d))) ^ ((1 : ℝ) / 2) := by
    have h := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (μ := trimMeasureT (μ := μ) T (shiftFiltration ℱ d))
      (f := fun z ↦ φ (timeShiftMap d z)) (p := 2) (by norm_num) (by norm_num) hsm_pred
    simpa [ENNReal.toReal_ofNat] using h
  have h_eq2 : eLpNorm φ 2 (trimMeasureT (μ := μ) (d + T) ℱ) =
      (∫⁻ w, ‖φ w‖ₑ ^ (2 : ℝ) ∂(trimMeasureT (μ := μ) (d + T) ℱ)) ^ ((1 : ℝ) / 2) := by
    have h := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (μ := trimMeasureT (μ := μ) (d + T) ℱ)
      (f := ⇑φ) (p := 2) (by norm_num) (by norm_num) (Lp.aestronglyMeasurable φ)
    simpa [ENNReal.toReal_ofNat] using h
  rw [h_eq1, h_eq2]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hφ_aem : @AEMeasurable (ℝ≥0 × Ω) ℝ≥0∞ _ ℱ.predictable (fun w ↦ ‖φ w‖ₑ ^ (2 : ℝ))
      (trimMeasureT (μ := μ) (d + T) ℱ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.aestronglyMeasurable φ).enorm.pow_const (2 : ℝ)
  have h_l_eq := lintegral_map_meas (shiftFiltration ℱ d).predictable ℱ.predictable
    (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) (timeShiftMap d)
    (fun w ↦ ‖φ w‖ₑ ^ (2 : ℝ)) (hφ_aem.mono_ac h_ac)
    (@Measurable.aemeasurable _ _ (shiftFiltration ℱ d).predictable ℱ.predictable
      (timeShiftMap d) _ hm)
  rw [h_l_eq]
  exact lintegral_mono' hle_m le_rfl

lemma memLp_shift_aux (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ)) :
    MemLp (fun z : ℝ≥0 × Ω ↦ φ (timeShiftMap d z)) 2
      (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) := by
  exact (eLpNorm_shift_le ℱ d T φ).trans_lt (Lp.memLp φ).eLpNorm_lt_top

/-- Linear contraction pulling predictable `L²` processes on `[0, d + T]` back to `[0, T]`
in the shifted filtration `shiftFiltration ℱ d`. -/
noncomputable def shiftPredictableL2 (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ) →L[ℝ]
      Lp ℝ 2 (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) :=
  let lm : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ) →ₗ[ℝ]
      Lp ℝ 2 (trimMeasureT (μ := μ) T (shiftFiltration ℱ d)) :=
    { toFun := fun φ ↦ (memLp_shift_aux ℱ d T φ).toLp (fun z ↦ φ (timeShiftMap d z))
      map_add' := fun φ ψ ↦ by
        have hqmp := qmp_timeShiftMap μ ℱ d T
        refine Lp.ext ?_
        filter_upwards [(memLp_shift_aux ℱ d T (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_shift_aux ℱ d T φ).toLp _) ((memLp_shift_aux ℱ d T ψ).toLp _),
          (memLp_shift_aux ℱ d T φ).coeFn_toLp, (memLp_shift_aux ℱ d T ψ).coeFn_toLp,
          hqmp.ae (Lp.coeFn_add φ ψ)] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c φ ↦ by
        have hqmp := qmp_timeShiftMap μ ℱ d T
        refine Lp.ext ?_
        filter_upwards [(memLp_shift_aux ℱ d T (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_shift_aux ℱ d T φ).toLp _),
          (memLp_shift_aux ℱ d T φ).coeFn_toLp,
          hqmp.ae (Lp.coeFn_smul c φ)] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
  lm.mkContinuous 1 fun φ ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp φ).eLpNorm_lt_top.ne ?_
    rw [show lm φ = (memLp_shift_aux ℱ d T φ).toLp (fun z ↦ φ (timeShiftMap d z)) from rfl,
      eLpNorm_congr_ae (memLp_shift_aux ℱ d T φ).coeFn_toLp]
    exact eLpNorm_shift_le ℱ d T φ

lemma coeFn_shiftPredictableL2 (ℱ : Filtration ℝ≥0 mΩ) (d T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ)) :
    ⇑(shiftPredictableL2 ℱ d T φ) =ᵐ[trimMeasureT (μ := μ) T (shiftFiltration ℱ d)]
      fun z ↦ φ (timeShiftMap d z) := by
  exact (memLp_shift_aux ℱ d T φ).coeFn_toLp

/-- **Shift identity for the general filtered Itô integral (`4.06`):**
For any filtered pre-Brownian motion `(B, ℱ, μ)` such that `B_d(s) = B(d + s) - B(d)` is a filtered
pre-Brownian motion for `shiftFiltration ℱ d`, and any predictable integrand `φ` on `[0, d + T]`,
`∫₀ˢ φ(d + r) dB_d(r) = ∫₀^{d+s} φ dB - ∫₀^d φ dB` in `L²(μ)`. -/
theorem itoProcessCLM_shift {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBmeas : ∀ u, Measurable (B u))
    (d T s : ℝ≥0)
    (hBd : IsFilteredPreBrownian (fun r ω ↦ B (d + r) ω - B d ω) (shiftFiltration ℱ d) μ) :
    ∀ φ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ),
      itoProcessCLM hBd T s (fun u ↦ (hBmeas (d + u)).sub (hBmeas d))
          (shiftPredictableL2 ℱ d T φ) =
        itoProcessCLM hB (d + T) (d + s) hBmeas φ - itoProcessCLM hB (d + T) d hBmeas φ := by
  let hBd_m : ∀ u, Measurable (fun ω ↦ B (d + u) ω - B d ω) :=
    fun u ↦ (hBmeas (d + u)).sub (hBmeas d)
  let L₁ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ) →L[ℝ] Lp ℝ 2 μ :=
    (itoProcessCLM hBd T s hBd_m).comp (shiftPredictableL2 ℱ d T)
  let L₂ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ) →L[ℝ] Lp ℝ 2 μ :=
    itoProcessCLM hB (d + T) (d + s) hBmeas - itoProcessCLM hB (d + T) d hBmeas
  suffices hL : L₁ = L₂ from fun φ ↦ congrFun (congrArg DFunLike.coe hL) φ
  refine ext_rectangleIndicators fun f hf ↦ ?_
  obtain ⟨a, b, hab, hbT, F, hF, rfl⟩ := hf
  have hF0 : MeasurableSet F := ℱ.le a F hF
  have hqmp := qmp_timeShiftMap μ ℱ d T
  have hF_sh : MeasurableSet[(shiftFiltration ℱ d) (a - d)] F := by
    change MeasurableSet[ℱ (d + (a - d))] F
    exact ℱ.mono (by
      by_cases had : a ≤ d
      · simp [tsub_eq_zero_of_le had, had]
      · rw [add_tsub_cancel_of_le (le_of_not_ge had)]) F hF
  have hab' : a - d ≤ b - d := tsub_le_tsub_right hab d
  have hbT' : b - d ≤ T := by
    have : b ≤ d + T := hbT
    exact tsub_le_iff_left.mpr this
  have h_shift_rect : shiftPredictableL2 ℱ d T (simpleAssemblyT (μ := μ) (d + T) ℱ
        (iocSPT ℱ hab hbT hF)) =
      simpleAssemblyT (μ := μ) T (shiftFiltration ℱ d)
        (iocSPT (shiftFiltration ℱ d) hab' hbT' hF_sh) := by
    refine Lp.ext ?_
    have h_nz : ∀ᵐ z : ℝ≥0 × Ω ∂(trimMeasureT (μ := μ) T (shiftFiltration ℱ d)),
        z.1 ≠ 0 := by
      have hsub : {z : ℝ≥0 × Ω | z.1 = 0} ⊆ {(⊥ : ℝ≥0)} ×ˢ Set.univ := fun ⟨r, ω⟩ hr ↦
        ⟨by simpa [NNReal.bot_eq_zero] using hr, trivial⟩
      have h_t0 : timeMeasureT T {(⊥ : ℝ≥0)} = 0 := by
        rw [timeMeasureT, Measure.restrict_apply (measurableSet_singleton _)]
        have : {(⊥ : ℝ≥0)} ∩ Set.Ioc 0 T = ∅ := by ext x; simp
        rw [this, measure_empty]
      have hnull : trimMeasureT (μ := μ) T (shiftFiltration ℱ d) ({(⊥ : ℝ≥0)} ×ˢ Set.univ) = 0 :=
        trim_singleton_zero_prod_eq_zero (μ := μ) h_t0
          (shiftFiltration ℱ d) MeasurableSet.univ
      exact ae_iff.mpr (measure_mono_null (fun z hz ↦ hsub (not_not.mp hz)) hnull)
    filter_upwards [coeFn_shiftPredictableL2 ℱ d T _,
      hqmp.ae (ae_simpleAssemblyT_iocSPT (μ := μ) ℱ hab hbT hF),
      ae_simpleAssemblyT_iocSPT (μ := μ) (shiftFiltration ℱ d) hab' hbT' hF_sh,
      h_nz] with z h1 h2 h3 hnz
    rw [h1, h2, h3]
    have hmem_iff : timeShiftMap d z ∈ Set.Ioc a b ×ˢ F ↔ z ∈ Set.Ioc (a - d) (b - d) ×ˢ F := by
      have hpos : 0 < z.1 := pos_iff_ne_zero.mpr hnz
      simp only [Set.mem_prod, Set.mem_Ioc, timeShiftMap]
      refine and_congr_left fun _ ↦ ?_
      constructor
      · rintro ⟨h_a, h_b⟩
        refine ⟨?_, le_tsub_of_add_le_left h_b⟩
        by_cases had : a ≤ d
        · rwa [tsub_eq_zero_of_le had]
        · exact (tsub_lt_iff_left (le_of_not_ge had)).mpr h_a
      · rintro ⟨h_a, h_b⟩
        refine ⟨?_, ?_⟩
        · by_cases had : a ≤ d
          · exact had.trans_lt (lt_add_of_pos_right d hpos)
          · exact (tsub_lt_iff_left (le_of_not_ge had)).mp h_a
        · by_cases hdb : b ≤ d
          · rw [tsub_eq_zero_of_le hdb] at h_b
            exact absurd (h_a.trans_le h_b) (by simp)
          · exact add_le_of_le_tsub_left_of_le (le_of_not_ge hdb) h_b
    by_cases hm : z ∈ Set.Ioc (a - d) (b - d) ×ˢ F
    · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
  -- Evaluate both sides on the indicator rectangle.
  change itoProcessCLM hBd T s hBd_m (shiftPredictableL2 ℱ d T _) =
    itoProcessCLM hB (d + T) (d + s) hBmeas _ - itoProcessCLM hB (d + T) d hBmeas _
  rw [h_shift_rect, itoProcessCLM_simpleAssemblyT, itoProcessCLM_simpleAssemblyT,
    itoProcessCLM_simpleAssemblyT]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub
      (itoSimpleProcessLp hB hBmeas (iocSPT ℱ hab hbT hF).val (d + s))
      (itoSimpleProcessLp hB hBmeas (iocSPT ℱ hab hbT hF).val d),
    (memLp_itoSimpleProcess hBd hBd_m
      (iocSPT (shiftFiltration ℱ d) hab' hbT' hF_sh).val s).coeFn_toLp,
    (memLp_itoSimpleProcess hB hBmeas (iocSPT ℱ hab hbT hF).val (d + s)).coeFn_toLp,
    (memLp_itoSimpleProcess hB hBmeas (iocSPT ℱ hab hbT hF).val d).coeFn_toLp]
    with ω hsub hL hR1 hR2
  rw [hsub, Pi.sub_apply]
  simp only [itoSimpleProcessLp] at hL hR1 hR2 ⊢
  rw [hL, hR1, hR2]
  have h_eval_ioc : ∀ {G : Filtration ℝ≥0 mΩ} {H : ℝ≥0} {g : ℝ≥0 → Ω → ℝ}
      (hg : ∀ u, Measurable (g u)) {x y : ℝ≥0} (hxy : x ≤ y) (hyH : y ≤ H)
      {E : Set Ω} (hE : MeasurableSet[G x] E) (t : ℝ≥0) (ω : Ω),
      itoSimpleProcess hg (iocSPT G hxy hyH hE).val t ω =
        E.indicator (fun ω ↦ g (min y t) ω - g (min x t) ω) ω := by
    intro G H g hg x y hxy hyH E hE t ω
    rw [itoSimpleProcess_apply]
    have h_val : (iocSPT G hxy hyH hE).val.value =
        Finsupp.single (x, y) (E.indicator (fun _ ↦ (1 : ℝ))) := by
      ext p ω'
      change ((ElementaryPredictableSet.IocProd x y hE).indicator 1).value p ω' = _
      simp only [ElementaryPredictableSet.indicator, Finsupp.onFinset_apply, Finsupp.single_apply]
      have h_I : (ElementaryPredictableSet.IocProd x y hE).I = {(x, y)} := by
        change (if x ≤ y then ({(x, y)} : Finset _) else ∅) = _
        rw [ite_eq_left hxy]
      by_cases hp : p = (x, y)
      · subst hp
        simp [ElementaryPredictableSet.IocProd, hxy]
      · simp [h_I, hp, Ne.symm hp]
    rw [h_val, Finsupp.sum_single_index (by simp)]
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [h_eval_ioc hBd_m hab' hbT' hF_sh s ω,
    h_eval_ioc hBmeas hab hbT hF (d + s) ω,
    h_eval_ioc hBmeas hab hbT hF d ω]
  by_cases hω : ω ∈ F
  · simp only [Set.indicator_of_mem hω]
    by_cases hbd : b ≤ d
    · have had : a ≤ d := hab.trans hbd
      simp [tsub_eq_zero_of_le hbd, tsub_eq_zero_of_le had,
        min_eq_left (hbd.trans (le_add_of_nonneg_right bot_le)),
        min_eq_left (had.trans (le_add_of_nonneg_right bot_le)),
        min_eq_left hbd, min_eq_left had]
    · have hdb : d < b := lt_of_not_ge hbd
      by_cases had : a ≤ d
      · simp only [tsub_eq_zero_of_le had]
        have hm1 : min b (d + s) = d + min (b - d) s := by
          rw [← min_add_add_left, add_tsub_cancel_of_le hdb.le]
        have hm2 : min a (d + s) = a := min_eq_left (had.trans (le_add_of_nonneg_right bot_le))
        have hm3 : min b d = d := min_eq_right hdb.le
        have hm4 : min a d = a := min_eq_left had
        rw [hm1, hm2, hm3, hm4, min_eq_left (zero_le (a := s)), add_zero]
        ring
      · have hda : d < a := lt_of_not_ge had
        have hm1 : min b (d + s) = d + min (b - d) s := by
          rw [← min_add_add_left, add_tsub_cancel_of_le hdb.le]
        have hm2 : min a (d + s) = d + min (a - d) s := by
          rw [← min_add_add_left, add_tsub_cancel_of_le hda.le]
        have hm3 : min b d = d := min_eq_right hdb.le
        have hm4 : min a d = d := min_eq_right hda.le
        rw [hm1, hm2, hm3, hm4]
        ring
  · simp [Set.indicator_of_notMem hω]

end ShiftIto

section MultiSDEStrongMarkov

variable {m d : ℕ}

/-- Canonical autonomous `NonautonomousMultiSDEData` from globally Lipschitz `b` and `σ`. -/
def autoMultiSDEData {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j)) :
    NonautonomousMultiSDEData ℱ μ d m :=
  (MultiSDEEulerTimeData.ofAutonomous b σ hb hσ).toSDEData ℱ μ

/-- Continuous-path shift of `itoContinuousMod` along deterministic time `d`. -/
lemma itoContinuousMod_shift_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω)
    (d T : ℝ≥0)
    (hBd : IsFilteredPreBrownian (fun r ω ↦ B (d + r) ω - B d ω) (shiftFiltration ℱ d) μ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) (d + T) ℱ)) :
    ∀ᵐ ω ∂μ, ∀ s ≤ T,
      itoContinuousMod T (fun u ↦ (hBmeas (d + u)).sub (hBmeas d))
        (shiftPredictableL2 ℱ d T φ) s ω =
      itoContinuousMod (d + T) hBmeas φ (d + s) ω - itoContinuousMod (d + T) hBmeas φ d ω := by
  let hBd_m : ∀ u, Measurable (fun ω ↦ B (d + u) ω - B d ω) :=
    fun u ↦ (hBmeas (d + u)).sub (hBmeas d)
  have hBd_c : ∀ ω, Continuous fun r : ℝ≥0 ↦ B (d + r) ω - B d ω := fun ω ↦ by
    have := hBcont ω; fun_prop
  -- Agree a.e. at every nonnegative rational `q ≤ T`.
  let toNN : ℚ → ℝ≥0 := fun q ↦ (q : ℝ).toNNReal
  have h_rat : ∀ q : ℚ, ∀ᵐ ω ∂μ, toNN q ≤ T →
      itoContinuousMod T hBd_m (shiftPredictableL2 ℱ d T φ) (toNN q) ω =
      itoContinuousMod (d + T) hBmeas φ (d + toNN q) ω -
        itoContinuousMod (d + T) hBmeas φ d ω := fun q ↦ by
    by_cases hqT : toNN q ≤ T
    · have h1 := itoContinuousMod_modification hBd T hBd_m hBd_c
        (shiftPredictableL2 ℱ d T φ) hqT
      have h2 := itoContinuousMod_modification hB (d + T) hBmeas hBcont φ
        (add_le_add_right hqT d)
      have h3 := itoContinuousMod_modification hB (d + T) hBmeas hBcont φ
        (le_add_of_nonneg_right bot_le)
      have hsh := itoProcessCLM_shift hB hBmeas d T (toNN q) hBd φ
      have hsub := Lp.coeFn_sub
        (itoProcessCLM hB (d + T) (d + toNN q) hBmeas φ)
        (itoProcessCLM hB (d + T) d hBmeas φ)
      filter_upwards [h1, h2, h3, hsub] with ω h1ω h2ω h3ω hsubω _
      rw [h1ω, hsh, hsubω, Pi.sub_apply, ← h2ω, ← h3ω]
    · exact ae_of_all _ fun _ h ↦ absurd h hqT
  have h_rat_all : ∀ᵐ ω ∂μ, ∀ q : ℚ, toNN q ≤ T →
      itoContinuousMod T hBd_m (shiftPredictableL2 ℱ d T φ) (toNN q) ω =
      itoContinuousMod (d + T) hBmeas φ (d + toNN q) ω -
        itoContinuousMod (d + T) hBmeas φ d ω := ae_all_iff.mpr h_rat
  have hcont_L := itoContinuousMod_continuousOn hBd T hBd_m hBd_c (shiftPredictableL2 ℱ d T φ)
  have hcont_R := itoContinuousMod_continuousOn hB (d + T) hBmeas hBcont φ
  filter_upwards [h_rat_all, hcont_L, hcont_R] with ω hq hL hR s hsT
  have h_eq_on : Set.EqOn
      (fun r : ℝ≥0 ↦ itoContinuousMod T hBd_m (shiftPredictableL2 ℱ d T φ) r ω)
      (fun r : ℝ≥0 ↦ itoContinuousMod (d + T) hBmeas φ (d + r) ω -
        itoContinuousMod (d + T) hBmeas φ d ω) (Set.Icc 0 T) := by
    have hR_sh : ContinuousOn (fun r : ℝ≥0 ↦ itoContinuousMod (d + T) hBmeas φ (d + r) ω -
        itoContinuousMod (d + T) hBmeas φ d ω) (Set.Icc 0 T) :=
      (hR.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
        ⟨bot_le, add_le_add_right hr.2 d⟩).sub continuousOn_const
    intro r hr
    by_cases hT0 : T = 0
    · subst hT0
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      simpa [toNN] using hq 0 (by simp [toNN])
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      have h_seq : ∃ u : ℕ → ℚ, (∀ n, toNN (u n) ≤ T) ∧
          Tendsto (fun n ↦ toNN (u n)) atTop (𝓝 r) := by
        have : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
            |(q : ℝ) - (r : ℝ)| < 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
          let ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
          have hε : 0 < ε := by positivity
          let lo : ℝ := max 0 ((r : ℝ) - ε / 2)
          let hi : ℝ := min (T : ℝ) ((r : ℝ) + ε / 2)
          have hlt : lo < hi := by
            have h1 : (0 : ℝ) < min (T : ℝ) ((r : ℝ) + ε / 2) :=
              lt_min hTpos (by linarith [r.coe_nonneg])
            have h2 : (r : ℝ) - ε / 2 < (T : ℝ) := by linarith [NNReal.coe_le_coe.mpr hr.2]
            have h3 : (r : ℝ) - ε / 2 < (r : ℝ) + ε / 2 := by linarith
            exact max_lt h1 (lt_min h2 h3)
          obtain ⟨q, hql, hqh⟩ := exists_rat_btwn hlt
          refine ⟨q, ⟨(le_max_left _ _).trans hql.le, hqh.le.trans (min_le_left _ _)⟩, ?_⟩
          rw [abs_lt]
          constructor
          · linarith [(le_max_right 0 ((r : ℝ) - ε / 2)).trans hql.le]
          · linarith [hqh.le.trans (min_le_right (T : ℝ) ((r : ℝ) + ε / 2))]
        choose u hu_mem hu_dist using this
        refine ⟨u, fun n ↦ ?_, ?_⟩
        · rw [← NNReal.coe_le_coe]
          dsimp only [toNN]
          rw [Real.coe_toNNReal _ (hu_mem n).1]
          exact (hu_mem n).2
        · rw [← NNReal.tendsto_coe]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun n : ℕ ↦ (r : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
            (h := fun n : ℕ ↦ (r : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) ?_ ?_ ?_ ?_
          · simpa using (tendsto_const_nhds (x := (r : ℝ))).sub
              tendsto_one_div_add_atTop_nhds_zero_nat
          · simpa using (tendsto_const_nhds (x := (r : ℝ))).add
              tendsto_one_div_add_atTop_nhds_zero_nat
          · intro n
            dsimp only [toNN]
            rw [Real.coe_toNNReal _ (hu_mem n).1]
            linarith [(abs_lt.mp (hu_dist n)).1]
          · intro n
            dsimp only [toNN]
            rw [Real.coe_toNNReal _ (hu_mem n).1]
            linarith [(abs_lt.mp (hu_dist n)).2]
      obtain ⟨u, huT, hu_tend⟩ := h_seq
      have htL : Tendsto (fun n ↦ itoContinuousMod T hBd_m (shiftPredictableL2 ℱ d T φ)
            (toNN (u n)) ω) atTop
          (𝓝 (itoContinuousMod T hBd_m (shiftPredictableL2 ℱ d T φ) r ω)) :=
        (hL.continuousWithinAt hr).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun n ↦ ⟨bot_le, huT n⟩))
      have htR : Tendsto (fun n ↦ itoContinuousMod (d + T) hBmeas φ (d + toNN (u n)) ω -
            itoContinuousMod (d + T) hBmeas φ d ω) atTop
          (𝓝 (itoContinuousMod (d + T) hBmeas φ (d + r) ω -
            itoContinuousMod (d + T) hBmeas φ d ω)) :=
        (hR_sh.continuousWithinAt hr).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun n ↦ ⟨bot_le, huT n⟩))
      exact tendsto_nhds_unique htL (htR.congr fun n ↦ (hq (u n) (huT n)).symm)
  exact h_eq_on ⟨bot_le, hsT⟩

/-- Deterministic time shift of a global autonomous SDE solution on the canonical Wiener space. -/
theorem IsGlobalMultiSDESolution.shift_multiWiener
    {b : MultiState d → MultiState d} {σ : MultiState d → Fin m → MultiState d}
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j))
    {X₀ : MultiWienerPath m → MultiState d} {X : ℝ≥0 → MultiWienerPath m → MultiState d}
    (hX : IsGlobalMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
      (autoMultiSDEData (multiWienerFiltration m) (multiWienerMeasure m) b σ hb hσ) X₀ X)
    (d₀ T : ℝ≥0) :
    ∃ (b' : Fin d → PredictableL2 (multiWienerMeasure m)
        (shiftFiltration (multiWienerFiltration m) d₀) T)
      (H' : Fin d → Fin m → PredictableL2 (multiWienerMeasure m)
        (shiftFiltration (multiWienerFiltration m) d₀) T),
      IsMultiSDESolution (isOrthogonalFilteredBrownian_multiWiener_shift m d₀) T
        (autoMultiSDEData (shiftFiltration (multiWienerFiltration m) d₀)
          (multiWienerMeasure m) b σ hb hσ)
        (X d₀) (fun s ω ↦ X (d₀ + s) ω) b' H' := by
  let μ := multiWienerMeasure m
  let ℱ := multiWienerFiltration m
  let ℱd := shiftFiltration ℱ d₀
  let hW := isOrthogonalFilteredBrownian_multiWiener m
  let hWd := isOrthogonalFilteredBrownian_multiWiener_shift m d₀
  obtain ⟨bT, HT, hsol⟩ := hX.horizon_solution (d₀ + T)
  let b' : Fin d → PredictableL2 μ ℱd T := fun a ↦ shiftPredictableL2 ℱ d₀ T (bT a)
  let H' : Fin d → Fin m → PredictableL2 μ ℱd T :=
    fun a j ↦ shiftPredictableL2 ℱ d₀ T (HT a j)
  have hpred_sh : IsStronglyPredictable ℱd (fun s ω ↦ X (d₀ + s) ω) :=
    hsol.predictable.comp_measurable (measurable_timeShiftMap ℱ d₀)
  have hqmp := qmp_timeShiftMap μ ℱ d₀ T
  have hmem_sh : MemLp (Function.uncurry fun s ω ↦ X (d₀ + s) ω) 2
      (trimMeasureT (μ := μ) T ℱd) := by
    have hsm : AEStronglyMeasurable (Function.uncurry fun s ω ↦ X (d₀ + s) ω)
        (trimMeasureT (μ := μ) T ℱd) :=
      hpred_sh.aestronglyMeasurable.mono ℱd.predictable_le_prod
    have heq : eLpNorm (Function.uncurry fun s ω ↦ X (d₀ + s) ω) 2 (trimMeasureT (μ := μ) T ℱd) ≤
        eLpNorm (Function.uncurry X) 2 (trimMeasureT (μ := μ) (d₀ + T) ℱ) := by
      have h1 : eLpNorm (Function.uncurry fun s ω ↦ X (d₀ + s) ω) 2 (trimMeasureT (μ := μ) T ℱd) =
          (∫⁻ z, ‖Function.uncurry X (timeShiftMap d₀ z)‖ₑ ^ (2 : ℝ)
            ∂(trimMeasureT (μ := μ) T ℱd)) ^ ((1 : ℝ) / 2) := by
        simpa [ENNReal.toReal_ofNat, Function.uncurry, timeShiftMap] using
          eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
            hpred_sh.aestronglyMeasurable
      have h2 : eLpNorm (Function.uncurry X) 2 (trimMeasureT (μ := μ) (d₀ + T) ℱ) =
          (∫⁻ w, ‖Function.uncurry X w‖ₑ ^ (2 : ℝ)
            ∂(trimMeasureT (μ := μ) (d₀ + T) ℱ)) ^ ((1 : ℝ) / 2) := by
        simpa [ENNReal.toReal_ofNat] using
          eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
            hsol.memLp.aestronglyMeasurable
      rw [h1, h2]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hm := measurable_timeShiftMap ℱ d₀
      have hle_m := timeShiftMap_measure_le (μ := μ) ℱ d₀ T
      have h_aem : @AEMeasurable (ℝ≥0 × MultiWienerPath m) ℝ≥0∞ _ ℱ.predictable
          (fun w ↦ ‖Function.uncurry X w‖ₑ ^ (2 : ℝ))
          (trimMeasureT (μ := μ) (d₀ + T) ℱ) := by
        let : MeasurableSpace (ℝ≥0 × MultiWienerPath m) := ℱ.predictable
        exact hsol.predictable.aestronglyMeasurable.enorm.pow_const (2 : ℝ)
      rw [lintegral_map_meas ℱd.predictable ℱ.predictable (trimMeasureT (μ := μ) T ℱd)
        (timeShiftMap d₀) (fun w ↦ ‖Function.uncurry X w‖ₑ ^ (2 : ℝ))
        (h_aem.mono_ac (Measure.absolutelyContinuous_of_le hle_m))
        (@Measurable.aemeasurable _ _ ℱd.predictable ℱ.predictable _ _ hm)]
      exact lintegral_mono' hle_m le_rfl
    exact heq.trans_lt hsol.memLp.eLpNorm_lt_top
  refine ⟨b', H', hpred_sh, hmem_sh, fun a ↦ ?_, fun a j ↦ ?_, ?_⟩
  · filter_upwards [coeFn_shiftPredictableL2 ℱ d₀ T (bT a),
      hqmp.ae (hsol.drift_ae a)] with z h1 h2
    rw [h1, h2]; rfl
  · filter_upwards [coeFn_shiftPredictableL2 ℱ d₀ T (HT a j),
      hqmp.ae (hsol.diff_ae a j)] with z h1 h2
    rw [h1, h2]; rfl
  · have h_int_eq := hsol.integral_equation
    have h_ito_sh : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m, ∀ s ≤ T,
        itoContinuousMod T (hWd.measurable j) (H' a j) s ω =
        itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) (d₀ + s) ω -
          itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) d₀ ω :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
        itoContinuousMod_shift_ae (hW.brownian j) (hW.measurable j) (hW.continuous_eval j)
          d₀ T (hWd.brownian j) (HT a j)
    have h_drift_sh : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ s ≤ T,
        scalarDriftMod T ℱd (b' a) s ω =
        (∫ u in Set.Ioc (0 : ℝ≥0) (d₀ + s), b (X u ω) a ∂timeMeasure) -
          (∫ u in Set.Ioc (0 : ℝ≥0) d₀, b (X u ω) a ∂timeMeasure) := by
      refine ae_all_iff.mpr fun a ↦ ?_
      have hGprod : ⇑(b' a) =ᵐ[(timeMeasureT T).prod μ]
          Function.uncurry fun s ω ↦ b (X (d₀ + s) ω) a := by
        refine ae_eq_of_ae_eq_trim (hm := ℱd.predictable_le_prod) ?_
        filter_upwards [coeFn_shiftPredictableL2 ℱ d₀ T (bT a),
          hqmp.ae (hsol.drift_ae a)] with z h1 h2
        rw [h1, h2]; rfl
      have hGswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGprod
      have hGprod0 : ⇑(bT a) =ᵐ[(timeMeasureT (d₀ + T)).prod μ]
          Function.uncurry fun u ω ↦ b (X u ω) a :=
        ae_eq_of_ae_eq_trim (hsol.drift_ae a)
      have hGswap0 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hGprod0
      filter_upwards [Measure.ae_ae_of_ae_prod hGswap,
        Measure.ae_ae_of_ae_prod hGswap0,
        scalarDriftMod_eq_setIntegral_all T ℱd (b' a),
        hX.continuous] with ω hc hc0 hd hcont s hsT
      have h_fin_ioc : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) (d₀ + s))) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          have h1 : timeMeasure (Set.Ioc (0 : ℝ≥0) (d₀ + s)) = timeMeasureT (d₀ + s) Set.univ := by
            rw [timeMeasureT, Measure.restrict_apply_univ]
          rw [h1]
          exact measure_lt_top _ _⟩
      have h_int_d : IntegrableOn (fun u : ℝ≥0 ↦ b (X u ω) a) (Set.Ioc 0 (d₀ + s)) timeMeasure := by
        have hcb : ContinuousOn (fun u : ℝ≥0 ↦ b (X u ω) a) (Set.Icc 0 (d₀ + s)) :=
          ((EuclideanSpace.proj a).continuous.comp (hb.continuous.comp hcont)).continuousOn
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcb
        refine Integrable.of_bound
          (hcb.aestronglyMeasurable measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self) C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hC u (Set.Ioc_subset_Icc_self hu)
      have h1 : scalarDriftMod T ℱd (b' a) s ω =
          ∫ r in Set.Ioc (0 : ℝ≥0) s, b (X (d₀ + r) ω) a ∂timeMeasure := by
        rw [hd s hsT]
        have h_res : (timeMeasureT T).restrict (Set.Ioc (0 : ℝ≥0) s) =
            timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s) := by
          rw [timeMeasureT, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hsT)]
        rw [← h_res]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hc] with r hr
        exact hr
      rw [h1]
      have h_split : Set.Ioc (0 : ℝ≥0) (d₀ + s) = Set.Ioc 0 d₀ ∪ Set.Ioc d₀ (d₀ + s) := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h0, hle⟩
          rcases le_or_gt u d₀ with hud | hdu
          · exact Or.inl ⟨h0, hud⟩
          · exact Or.inr ⟨hdu, hle⟩
        · rintro (⟨h0, hle⟩ | ⟨hdu, hle⟩)
          · exact ⟨h0, hle.trans (le_add_of_nonneg_right bot_le)⟩
          · exact ⟨(zero_le (a := d₀)).trans_lt hdu, hle⟩
      have h_disj : Disjoint (Set.Ioc (0 : ℝ≥0) d₀) (Set.Ioc d₀ (d₀ + s)) :=
        Set.disjoint_left.mpr fun u h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      rw [h_split, setIntegral_union h_disj measurableSet_Ioc
        (h_int_d.mono_set (Set.Ioc_subset_Ioc_right (le_add_of_nonneg_right bot_le)))
        (h_int_d.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := d₀)))), add_sub_cancel_left]
      have h_map_t : timeMeasure.map (fun r : ℝ≥0 ↦ d₀ + r) =
          timeMeasure.restrict (Set.Ioi d₀) := by
        refine Measure.ext fun A hA ↦ ?_
        rw [Measure.map_apply (measurable_const_add d₀) hA,
          Measure.restrict_apply hA]
        have h_coe : ∀ (B : Set ℝ≥0), MeasurableSet B →
            timeMeasure B = volume (NNReal.toReal '' B) := fun B hB ↦ by
          rw [timeMeasure, Measure.comap_apply NNReal.toReal NNReal.coe_injective
            (fun u hu ↦
              (NNReal.isClosedEmbedding_coe.measurableEmbedding).measurableSet_image.mpr hu)
            _ hB]
        have h_im : NNReal.toReal '' ((fun r : ℝ≥0 ↦ d₀ + r) ⁻¹' A) =
            (fun x : ℝ ↦ (d₀ : ℝ) + x) ⁻¹' (NNReal.toReal '' (A ∩ Set.Ici d₀)) := by
          ext x; constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨d₀ + r, ⟨hr, le_add_of_nonneg_right (zero_le (a := r))⟩, by push_cast; rfl⟩
          · rintro ⟨y, ⟨hyA, hyd⟩, hyx⟩
            refine ⟨y - d₀, ?_, ?_⟩
            · change d₀ + (y - d₀) ∈ A
              rwa [add_tsub_cancel_of_le (Set.mem_Ici.mp hyd)]
            · rw [NNReal.coe_sub hyd]; linarith
        have h_diff_eq : timeMeasure (A ∩ Set.Ici d₀) = timeMeasure (A ∩ Set.Ioi d₀) := by
          have hsub : A ∩ Set.Ici d₀ = (A ∩ Set.Ioi d₀) ∪ (A ∩ {d₀}) := by
            ext u; simp [le_iff_lt_or_eq, and_or_left, eq_comm]
          rw [hsub, measure_union (Set.disjoint_left.mpr fun u h1 h2 ↦
            ne_of_gt h1.2 (Set.mem_singleton_iff.mp h2.2))
            (hA.inter (measurableSet_singleton d₀))]
          have hs0 : timeMeasure {d₀} = 0 := by
            rw [h_coe {d₀} (measurableSet_singleton d₀), Set.image_singleton, Real.volume_singleton]
          rw [measure_mono_null Set.inter_subset_right hs0, add_zero]
        rw [h_coe _ ((measurable_const_add d₀) hA), h_im,
          measure_preimage_add volume (d₀ : ℝ) _, ← h_coe _ (hA.inter measurableSet_Ici),
          h_diff_eq]
      have h_res_eq : (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)).map (fun r : ℝ≥0 ↦ d₀ + r) =
          timeMeasure.restrict (Set.Ioc d₀ (d₀ + s)) := by
        refine Measure.ext fun A hA ↦ ?_
        rw [Measure.map_apply (measurable_const_add d₀) hA,
          Measure.restrict_apply ((measurable_const_add d₀) hA),
          Measure.restrict_apply hA]
        have h_pre : (fun r : ℝ≥0 ↦ d₀ + r) ⁻¹' A ∩ Set.Ioc 0 s =
            (fun r : ℝ≥0 ↦ d₀ + r) ⁻¹' (A ∩ Set.Ioc d₀ (d₀ + s)) := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
          constructor
          · rintro ⟨ha, h1, h2⟩; exact ⟨ha, lt_add_of_pos_right d₀ h1, add_le_add_right h2 d₀⟩
          · rintro ⟨ha, h1, h2⟩
            exact ⟨ha, pos_iff_ne_zero.mpr fun h0 ↦ by subst h0; simp at h1,
              le_of_add_le_add_left h2⟩
        rw [h_pre, ← Measure.map_apply (measurable_const_add d₀) (hA.inter measurableSet_Ioc),
          h_map_t, Measure.restrict_apply (hA.inter measurableSet_Ioc),
          show (A ∩ Set.Ioc d₀ (d₀ + s)) ∩ Set.Ioi d₀ = A ∩ Set.Ioc d₀ (d₀ + s) by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; tauto]
      have h_im_eq := integral_map
        (μ := timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s))
        (φ := fun r : ℝ≥0 ↦ d₀ + r) (measurable_const_add d₀).aemeasurable
        (f := fun u : ℝ≥0 ↦ b (X u ω) a)
        (((EuclideanSpace.proj a).continuous.comp (hb.continuous.comp hcont)).aestronglyMeasurable)
      rw [h_res_eq] at h_im_eq
      exact h_im_eq.symm
    filter_upwards [h_int_eq, h_ito_sh, h_drift_sh] with ω hω hito hdr s hsT
    ext a
    have ha_s := hω (d₀ + s) (add_le_add_right hsT d₀) a
    have ha_0 := hω d₀ (le_add_of_nonneg_right bot_le) a
    simp only [multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      WithLp.ofLp_add, Pi.add_apply]
    have h_it_sum : ∑ j : Fin m, itoContinuousMod T (hWd.measurable j) (H' a j) s ω =
        (∑ j : Fin m, itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) (d₀ + s) ω) -
        ∑ j : Fin m, itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) d₀ ω := by
      simp_rw [hito a _ s hsT, Finset.sum_sub_distrib]
    rw [h_it_sum, hdr a s hsT]
    change (X (d₀ + s) ω).ofLp a =
      (X d₀ ω).ofLp a + _ + _
    change (X (d₀ + s) ω).ofLp a = (X₀ ω).ofLp a +
      (∫ u in Set.Ioc (0 : ℝ≥0) (d₀ + s), b (X u ω) a ∂timeMeasure) +
      ∑ j : Fin m, itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) (d₀ + s) ω at ha_s
    change (X d₀ ω).ofLp a = (X₀ ω).ofLp a +
      (∫ u in Set.Ioc (0 : ℝ≥0) d₀, b (X u ω) a ∂timeMeasure) +
      ∑ j : Fin m, itoContinuousMod (d₀ + T) (hW.measurable j) (HT a j) d₀ ω at ha_0
    linarith

end MultiSDEStrongMarkov

end OptimizationDynamics.Probability.Multidim
