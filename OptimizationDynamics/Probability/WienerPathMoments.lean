/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.Foundations.MeasureTheory.Function.ContinuousSupremum
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Probability.WienerMaximal
/-! # Actual original drift and centered Ito path-maximum moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- **Original drift path-maximum L2 bound.**
This differs from [mathfin2026calculus] by deriving square integrability of the
actual continuous drift supremum and its original energy bound simultaneously
over the full horizon, using the proved common-null-set time-integral identity.
-/
@[main_result, cite mathfin2026calculus "DriftContinuous: common-null-set drift integral"
  (relation := adapted)]
theorem wienerDriftProcess_max_l2 (T : ℝ≥0)
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun ω ↦ ⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|) ^ 2 ∂wienerMeasure)
        ≤ (T : ℝ) * ‖β‖ ^ 2 := by
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext t
    simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
  let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
  let : Nonempty (Set.Iic T) := ⟨⟨T, show T ≤ T from le_rfl⟩⟩
  have hm : AEStronglyMeasurable (fun ω ↦ ⨆ t : Set.Iic T,
      |wienerDriftProcess T β t ω|) wienerMeasure := by
    apply aestronglyMeasurable_iSup_of_ae_continuous
    · intro t
      exact ((MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_stronglyAdapted
        T ContinuousMap.measurable_eval β t).mono (wienerFiltration.le t)).norm
    · filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
        T ContinuousMap.measurable_eval β] with ω hω
      exact (hω.comp_continuous continuous_subtype_val (fun t ↦ ⟨zero_le, t.property⟩)).abs
  have hβprod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hint : Integrable (fun z ↦ β z ^ 2)
      ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) :=
    hβprod.integrable_sq
  let R (ω : C(ℝ≥0, ℝ)) := (T : ℝ) *
    ∫ u, β (u, ω) ^ 2 ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hR0 (ω : C(ℝ≥0, ℝ)) : 0 ≤ R ω := by dsimp [R]; positivity
  have hiR : Integrable R wienerMeasure := hint.integral_prod_right.const_mul (T : ℝ)
  have hpt : ∀ᵐ ω ∂wienerMeasure,
      (⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|) ^ 2 ≤ R ω := by
    filter_upwards [MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval β, hint.prod_left_ae] with ω hd hsl
    have hbound (t : Set.Iic T) : wienerDriftProcess T β t ω ^ 2 ≤ R ω := by
      rw [show wienerDriftProcess T β t ω = ∫ u in Set.Ioc 0 (t : ℝ≥0),
        β (u, ω) ∂brownianTimeMeasure from hd t t.property]
      have hmeas : StronglyMeasurable (fun u ↦ β (u, ω)) :=
        ((Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod).comp_measurable
          measurable_prodMk_right
      have hmem : MemLp (fun u ↦ β (u, ω)) 2
          (brownianTimeMeasure.restrict (Set.Ioc 0 (t : ℝ≥0))) := by
        rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable,
          ← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T t.property]
        exact hsl.restrict
      let : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 (t : ℝ≥0))) :=
        ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      have hcs := MathFin.sq_integral_le_measureReal_mul hmem
      rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact t.val.coe_nonneg),
        NNReal.coe_zero, sub_zero] at hcs
      have hsub : (∫ u in Set.Ioc 0 (t : ℝ≥0), β (u, ω) ^ 2 ∂brownianTimeMeasure) ≤
          ∫ u, β (u, ω) ^ 2 ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T t.property]
        exact setIntegral_le_integral hsl (ae_of_all _ fun _ ↦ sq_nonneg _)
      exact hcs.trans ((mul_le_mul_of_nonneg_right
        (show ((t : ℝ≥0) : ℝ) ≤ T from t.property)
        (integral_nonneg fun _ ↦ sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hsub T.coe_nonneg))
    have hsqrt : (⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|) ≤ Real.sqrt (R ω) := by
      apply ciSup_le
      intro t
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs] using hbound t
    have hnonneg : 0 ≤ ⨆ t : Set.Iic T, |wienerDriftProcess T β t ω| :=
      Real.iSup_nonneg (fun _ ↦ abs_nonneg _)
    exact (pow_le_pow_left₀ hnonneg hsqrt 2).trans_eq (Real.sq_sqrt (hR0 ω))
  have hsint : Integrable (fun ω ↦ (⨆ t : Set.Iic T,
      |wienerDriftProcess T β t ω|) ^ 2) wienerMeasure := by
    apply hiR.mono' (hm.pow 2)
    filter_upwards [hpt] with ω hω
    change |(⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|) ^ 2| ≤ R ω
    simpa only [abs_pow, sq_abs] using hω
  have henergy : (∫ ω, ∫ u, β (u, ω) ^ 2
      ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T ∂wienerMeasure) = ‖β‖ ^ 2 := by
    calc
      _ = ∫ z, β z ^ 2 ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod
          wienerMeasure) := (integral_prod_symm _ hint).symm
      _ = ∫ z, β z ^ 2 ∂MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration :=
        integral_trim wienerFiltration.predictable_le_prod ((Lp.stronglyMeasurable β).pow 2)
      _ = ‖β‖ ^ 2 := (MathFin.lp_two_norm_sq β).symm
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsint, ?_⟩
  have h := integral_mono_ae hsint hiR hpt
  simpa only [R, integral_const_mul, henergy] using h

/-- **Original centered Ito path-maximum L2 bound.**
This differs from [mathfin2026calculus] by combining the actual drift and
stochastic path maxima to derive genuine L2 membership and the explicit bound
`2 T ‖β‖² + 8 ‖γ‖²` for the centered original Ito process.
-/
@[main_result, cite mathfin2026calculus "Filtered Ito process and original predictable energies"
  (relation := adapted)]
theorem wienerItoProcess_centered_max_l2 (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun ω ↦ ⨆ t : Set.Iic T, |wienerItoProcess T x₀ β γ t ω - x₀|)
      2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic T, |wienerItoProcess T x₀ β γ t ω - x₀|) ^ 2 ∂wienerMeasure)
        ≤ 2 * (T : ℝ) * ‖β‖ ^ 2 + 8 * ‖γ‖ ^ 2 := by
  have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
    ext t
    simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
  let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
  let : Nonempty (Set.Iic T) := ⟨⟨T, show T ≤ T from le_rfl⟩⟩
  let D (ω : C(ℝ≥0, ℝ)) := ⨆ t : Set.Iic T, |wienerDriftProcess T β t ω|
  let M (ω : C(ℝ≥0, ℝ)) := ⨆ t : Set.Iic T, |wienerItoIntegralProcess T γ t ω|
  let S (ω : C(ℝ≥0, ℝ)) := ⨆ t : Set.Iic T, |wienerItoProcess T x₀ β γ t ω - x₀|
  have hD := wienerDriftProcess_max_l2 T β
  have hM := wienerItoIntegralProcess_doob_l2 T γ
  have hD0 (ω) : 0 ≤ D ω := Real.iSup_nonneg (fun _ ↦ abs_nonneg _)
  have hM0 (ω) : 0 ≤ M ω := Real.iSup_nonneg (fun _ ↦ abs_nonneg _)
  have hS0 (ω) : 0 ≤ S ω := Real.iSup_nonneg (fun _ ↦ abs_nonneg _)
  have hSm : AEStronglyMeasurable S wienerMeasure := by
    apply aestronglyMeasurable_iSup_of_ae_continuous
    · intro t
      exact (((wienerItoProcess_predictable T x₀ β γ).stronglyAdapted t).mono
        (wienerFiltration.le t)).sub stronglyMeasurable_const |>.norm
    · filter_upwards [wienerItoProcess_continuousOn T x₀ β γ] with ω hω
      exact ((hω.comp_continuous continuous_subtype_val
        (fun t ↦ ⟨zero_le, t.property⟩)).sub continuous_const).abs
  have hle : ∀ᵐ ω ∂wienerMeasure, S ω ≤ D ω + M ω := by
    filter_upwards [MathFin.FilteredIto.driftContinuousMod_continuousOn
      T ContinuousMap.measurable_eval β, wienerItoIntegralProcess_continuousOn T γ]
      with ω hd hm
    have hdb : BddAbove (Set.range (fun (t : Set.Iic T) ↦ |wienerDriftProcess T β t ω|)) :=
      (isCompact_range ((hd.comp_continuous continuous_subtype_val
        (fun t ↦ ⟨zero_le, t.property⟩)).abs)).bddAbove
    have hmb : BddAbove (Set.range (fun (t : Set.Iic T) ↦ |wienerItoIntegralProcess T γ t ω|)) :=
      (isCompact_range ((hm.comp_continuous continuous_subtype_val
        (fun t ↦ ⟨zero_le, t.property⟩)).abs)).bddAbove
    apply ciSup_le
    intro t
    change |x₀ + wienerDriftProcess T β t ω + wienerItoIntegralProcess T γ t ω - x₀| ≤ _
    rw [show x₀ + wienerDriftProcess T β t ω + wienerItoIntegralProcess T γ t ω - x₀ =
      wienerDriftProcess T β t ω + wienerItoIntegralProcess T γ t ω by ring]
    exact (abs_add_le _ _).trans (add_le_add (le_ciSup hdb t) (le_ciSup hmb t))
  have hLp : MemLp S 2 wienerMeasure := by
    apply (hD.1.add hM.1).of_le hSm
    filter_upwards [hle] with ω hω
    change |S ω| ≤ |D ω + M ω|
    rwa [abs_of_nonneg (hS0 ω), abs_of_nonneg (add_nonneg (hD0 ω) (hM0 ω))]
  have hpt : ∀ᵐ ω ∂wienerMeasure, S ω ^ 2 ≤ 2 * D ω ^ 2 + 2 * M ω ^ 2 := by
    filter_upwards [hle] with ω hω
    have hsq := pow_le_pow_left₀ (hS0 ω) hω 2
    nlinarith [sq_nonneg (D ω - M ω)]
  have hiR : Integrable (fun ω ↦ 2 * D ω ^ 2 + 2 * M ω ^ 2) wienerMeasure :=
    (hD.1.integrable_sq.const_mul 2).add (hM.1.integrable_sq.const_mul 2)
  have h := integral_mono_ae hLp.integrable_sq hiR hpt
  rw [integral_add (f := fun ω ↦ 2 * D ω ^ 2) (g := fun ω ↦ 2 * M ω ^ 2)
    (hD.1.integrable_sq.const_mul 2) (hM.1.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h
  refine ⟨hLp, ?_⟩
  dsimp only [D, M, S] at h
  linarith [hD.2, hM.2]

end OptimizationDynamics
