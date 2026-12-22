/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ItoIntegral
public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Auxiliary.Filtration
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess

/-! # The constructed continuous Wiener integral process

The actual predictable L2 integral has a predictable continuous version on each
finite horizon. Its original prefix integrals give the native martingale law,
and continuity makes the version unique up to indistinguishability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The actual original integral up to a time within a fixed integrand horizon. -/
noncomputable def wienerItoIntegralAt (T t : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] Lp ℝ 2 wienerMeasure :=
  MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM
    isFilteredPreBrownian_wienerMeasure T t ContinuousMap.measurable_eval

/-- At the terminal time the original prefix operator is the original terminal integral. -/
theorem wienerItoIntegralAt_terminal (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralAt T T φ = wienerItoIntegral T φ :=
  MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM_terminal_eq
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval φ

/-- An original predictable rectangle integrates up to time `t` to its original stopped
increment. -/
theorem wienerItoIntegralAt_predictableIndicator (T t a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (F : Set C(ℝ≥0, ℝ)) (hF : MeasurableSet[wienerFiltration a] F) :
    (fun ω ↦ wienerItoIntegralAt T t
      (predictableIndicator wienerMeasure wienerFiltration T a b hab hbT F hF) ω)
      =ᵐ[wienerMeasure] F.indicator (fun ω ↦ ω (min b t) - ω (min a t)) := by
  let V := MathFin.FilteredIto.CommonPredictable.iocSPT wienerFiltration hab hbT hF
  change (fun ω ↦ MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM
    isFilteredPreBrownian_wienerMeasure T t ContinuousMap.measurable_eval
      (MathFin.FilteredIto.CommonPredictable.simpleAssemblyT T wienerFiltration V) ω) =ᵐ[_] _
  rw [MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM_simpleAssemblyT]
  have hproc : MathFin.FilteredIto.CommonProcess.itoSimpleProcess
      ContinuousMap.measurable_eval V.val t =
      MathFin.FilteredIto.CommonL2.itoSimple
        (fun s ↦ ContinuousMap.measurable_eval (min s t)) V.val := by
    funext ω
    rw [MathFin.FilteredIto.CommonProcess.itoSimpleProcess_apply,
      MathFin.FilteredIto.CommonL2.itoSimple_apply]
  have hrect := MathFin.FilteredIto.CommonL2.itoSimple_iocSPT wienerFiltration
    (fun s ↦ ContinuousMap.measurable_eval (min s t)) hab hbT hF
  have hae := MemLp.coeFn_toLp
    (MathFin.FilteredIto.CommonProcess.memLp_itoSimpleProcess
      isFilteredPreBrownian_wienerMeasure ContinuousMap.measurable_eval V.val t)
  filter_upwards [hae] with ω hω
  exact hω.trans (congrFun (hproc.trans hrect) ω)

/-- The actual continuous version of the original Wiener integral on the finite horizon. -/
noncomputable def wienerItoIntegralProcess (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  MathFin.FilteredIto.CommonContinuous.itoContinuousMod T ContinuousMap.measurable_eval φ

/-- The constructed integral process is predictable for the original natural filtration. -/
theorem wienerItoIntegralProcess_predictable (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    IsStronglyPredictable wienerFiltration (wienerItoIntegralProcess T φ) :=
  MathFin.FilteredIto.CommonContinuous.itoContinuousMod_isStronglyPredictable
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ

/-- Almost every actual integral path is continuous throughout the finite horizon. -/
theorem wienerItoIntegralProcess_continuousOn (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ wienerItoIntegralProcess T φ t ω)
      (Set.Icc 0 T) :=
  MathFin.FilteredIto.CommonContinuous.itoContinuousMod_continuousOn
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ

/-- Every original prefix integral agrees with the constructed continuous version. -/
theorem wienerItoIntegralProcess_modification (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) {t : ℝ≥0} (ht : t ≤ T) :
    wienerItoIntegralProcess T φ t =ᵐ[wienerMeasure] (wienerItoIntegralAt T t φ : C(ℝ≥0, ℝ) → ℝ) :=
  MathFin.FilteredIto.CommonContinuous.itoContinuousMod_modification
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ ht

/-- The continuous version at the horizon is the original constructed terminal integral. -/
theorem wienerItoIntegralProcess_terminal (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralProcess T φ T =ᵐ[wienerMeasure] (wienerItoIntegral T φ : C(ℝ≥0, ℝ) → ℝ) := by
  rw [← wienerItoIntegralAt_terminal T φ]
  exact wienerItoIntegralProcess_modification T φ le_rfl

/-- The original coordinate filtration indexed by times within the given horizon. -/
noncomputable def wienerHorizonFiltration (T : ℝ≥0) :
    Filtration (Set.Iic T) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  wienerFiltration.indexComap (fun _ _ h ↦ h)

/-- The actual continuous integral is a native martingale on the entire finite horizon. -/
theorem wienerItoIntegralProcess_martingale (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    Martingale (fun (t : Set.Iic T) ↦ wienerItoIntegralProcess T φ t)
      (wienerHorizonFiltration T) wienerMeasure := by
  refine ⟨fun t ↦ (wienerItoIntegralProcess_predictable T φ).stronglyAdapted t, ?_⟩
  intro i j hij
  have h := MathFin.FilteredIto.CommonProcessGeneral.itoIntegralProcessGen_isMartingale
    isFilteredPreBrownian_wienerMeasure T ContinuousMap.measurable_eval φ hij
  exact (condExp_congr_ae (wienerItoIntegralProcess_modification T φ j.property)).trans
    (h.trans (wienerItoIntegralProcess_modification T φ i.property).symm)

/-- An original prefix-integral version with almost surely continuous paths on the horizon. -/
def IsWienerItoIntegralProcess (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T)
    (M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) : Prop :=
  IsStronglyPredictable wienerFiltration M ∧
    (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T)) ∧
      ∀ t ≤ T, M t =ᵐ[wienerMeasure] (wienerItoIntegralAt T t φ : C(ℝ≥0, ℝ) → ℝ)

/-- The constructed original integral process satisfies the full continuous-version
specification. -/
theorem isWienerItoIntegralProcess_wienerItoIntegralProcess (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    IsWienerItoIntegralProcess T φ (wienerItoIntegralProcess T φ) :=
  ⟨wienerItoIntegralProcess_predictable T φ, wienerItoIntegralProcess_continuousOn T φ,
    fun _ ht ↦ wienerItoIntegralProcess_modification T φ ht⟩

/-- Continuity upgrades agreement of every original time slice to indistinguishability. -/
theorem wienerItoIntegralProcess_unique (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T)
    {M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hM : IsWienerItoIntegralProcess T φ M) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, M t ω = wienerItoIntegralProcess T φ t ω :=
  MathFin.FilteredIto.ae_forall_eq_of_continuousOn T hM.2.1
    (wienerItoIntegralProcess_continuousOn T φ)
    (fun t ht ↦ (hM.2.2 t ht).trans (wienerItoIntegralProcess_modification T φ ht).symm)

/-- The actual continuous integral of the zero integrand vanishes simultaneously at all times. -/
theorem wienerItoIntegralProcess_zero (T : ℝ≥0) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) t ω = 0 := by
  apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (wienerItoIntegralProcess_continuousOn T 0) (ae_of_all _ fun _ ↦ continuousOn_const)
  intro t ht
  have h := wienerItoIntegralProcess_modification T 0 ht
  rw [map_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 wienerMeasure)

/-- **A constructed continuous Wiener integral martingale, unique up to indistinguishability.**
This differs from [mathfin2026calculus] by connecting its actual continuous modification to the
original unique terminal Wiener operator, the native horizon martingale and an explicit
continuous-version uniqueness specification on the constructed original probability.
-/
@[main_result, cite mathfin2026calculus "Filtered.CommonContinuous and CommonProcessGeneral"
  (relation := adapted)]
theorem exists_wiener_ito_integral_process (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∃ M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ, IsWienerItoIntegralProcess T φ M ∧
      Martingale (fun (t : Set.Iic T) ↦ M t) (wienerHorizonFiltration T) wienerMeasure ∧
        ∀ N, IsWienerItoIntegralProcess T φ N →
          ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, N t ω = M t ω :=
  ⟨wienerItoIntegralProcess T φ, isWienerItoIntegralProcess_wienerItoIntegralProcess T φ,
    wienerItoIntegralProcess_martingale T φ, fun _ hN ↦ wienerItoIntegralProcess_unique T φ hN⟩

end OptimizationDynamics
