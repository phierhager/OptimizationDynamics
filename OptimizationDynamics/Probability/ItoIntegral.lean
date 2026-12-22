/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianMotion
import OptimizationDynamics.Meta.Provenance

public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonIntegral

/-! # A unique predictable square-integrable Brownian integral

The actual operator extends original Brownian increment sums along the proved dense predictable
rectangle span. Its original integrator is specified by native filtered Brownian data; no
integral, variance or approximation certificate is supplied.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The native predictable square-integrable functions on a finite time horizon. -/
noncomputable abbrev PredictableL2 (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :=
  Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The native predictable L2 class of the actual indicator of `(a,b] × F`.
The event is measurable at the left endpoint and the interval lies within the horizon. -/
noncomputable def predictableIndicator (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (F : Set Ω) (hF : MeasurableSet[ℱ a] F) : PredictableL2 μ ℱ T :=
  simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF)

/-- The predictable indicator is almost everywhere its original rectangle indicator. -/
theorem predictableIndicator_ae (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (F : Set Ω) (hF : MeasurableSet[ℱ a] F) :
    (predictableIndicator μ ℱ T a b hab hbT F hF : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) :=
  ae_simpleAssemblyT_iocSPT ℱ hab hbT hF

/-- The actual integral constructed by extending original Brownian increment sums. -/
noncomputable def brownianItoIntegral (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    PredictableL2 μ ℱ T →L[ℝ] Lp ℝ 2 μ :=
  itoIntegralCLMT hB T

/-- Original Brownian increments determine the integral on predictable rectangles;
the norm equality is the square-integrable isometry. -/
def IsBrownianItoIntegral (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (I : PredictableL2 μ ℱ T →L[ℝ] Lp ℝ 2 μ) : Prop :=
  (∀ f, ‖I f‖ = ‖f‖) ∧
    ∀ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
      (fun ω ↦ I (simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF)) ω) =ᵐ[μ]
        F.indicator (fun ω ↦ B b ω - B a ω)

/-- The constructed integral preserves the original predictable L2 norm. -/
theorem brownianItoIntegral_norm (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (f : PredictableL2 μ ℱ T) : ‖brownianItoIntegral hB T f‖ = ‖f‖ :=
  itoIntegralCLMT_norm hB T f

/-- The constructed integral of an original predictable rectangle is its original
event-weighted Brownian increment. -/
theorem brownianItoIntegral_rectangle (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω) (hF : MeasurableSet[ℱ a] F) :
    (fun ω ↦ brownianItoIntegral hB T
      (simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF)) ω) =ᵐ[μ]
        F.indicator (fun ω ↦ B b ω - B a ω) := by
  change (fun ω ↦ itoIntegralCLMT hB T
    (simpleAssemblyT (μ := μ) T ℱ (iocSPT ℱ hab hbT hF)) ω) =ᵐ[μ] _
  rw [itoIntegralCLMT_simpleAssembly]
  have hae := MemLp.coeFn_toLp
    (MathFin.FilteredIto.CommonL2.memLp_itoSimple hB hB.measurable_eval (iocSPT ℱ hab hbT hF).val)
  have he := MathFin.FilteredIto.CommonL2.itoSimple_iocSPT ℱ hB.measurable_eval hab hbT hF
  filter_upwards [hae] with ω hω
  exact hω.trans (congrFun he ω)

/-- Integration of an original predictable indicator gives the original event-weighted increment. -/
theorem brownianItoIntegral_predictableIndicator (hB : IsFilteredPreBrownian B ℱ μ)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω)
    (hF : MeasurableSet[ℱ a] F) :
    (fun ω ↦ brownianItoIntegral hB T (predictableIndicator μ ℱ T a b hab hbT F hF) ω)
      =ᵐ[μ] F.indicator (fun ω ↦ B b ω - B a ω) :=
  brownianItoIntegral_rectangle hB T a b hab hbT F hF

/-- The constructed original operator satisfies both the isometry and elementary laws. -/
theorem isBrownianItoIntegral_brownianItoIntegral (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    IsBrownianItoIntegral B T (brownianItoIntegral hB T) :=
  ⟨brownianItoIntegral_norm hB T, brownianItoIntegral_rectangle hB T⟩

/-- The proved dense predictable rectangle span gives uniqueness of the integral. -/
theorem brownianItoIntegral_unique (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0)
    {I : PredictableL2 μ ℱ T →L[ℝ] Lp ℝ 2 μ} (hI : IsBrownianItoIntegral B T I) :
    I = brownianItoIntegral hB T := by
  apply ext_rectangleIndicators
  rintro f ⟨a, b, hab, hbT, F, hF, rfl⟩
  apply Lp.ext
  exact (hI.2 a b hab hbT F hF).trans (brownianItoIntegral_rectangle hB T a b hab hbT F hF).symm

/-- **A constructed unique square-integrable Brownian Ito integral.** Original filtered Brownian
data construct the unique predictable L2 integral, including zero horizon, with its actual
increment law and norm isometry. This differs from [mathfin2026ito] by exposing the existing
dense-completion construction as a unique native operator determined by original predictable
rectangles, and specializing it to the constructed Wiener probability. -/
@[main_result, cite mathfin2026ito "Filtered.CommonIntegral: dense predictable completion"
  (relation := adapted)]
theorem existsUnique_brownian_ito_integral (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    ∃! I : PredictableL2 μ ℱ T →L[ℝ] Lp ℝ 2 μ, IsBrownianItoIntegral B T I :=
  ⟨brownianItoIntegral hB T, isBrownianItoIntegral_brownianItoIntegral hB T,
    fun _ hI ↦ brownianItoIntegral_unique hB T hI⟩

/-- The constructed Wiener coordinates satisfy the original filtered Brownian hypotheses. -/
theorem isFilteredPreBrownian_wienerMeasure :
    IsFilteredPreBrownian (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) wienerFiltration wienerMeasure :=
  isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
    ContinuousMap.measurable_eval

/-- The actual predictable L2 integral on the constructed continuous-path Wiener probability. -/
noncomputable def wienerItoIntegral (T : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] Lp ℝ 2 wienerMeasure :=
  brownianItoIntegral isFilteredPreBrownian_wienerMeasure T

/-- The actual Wiener integral satisfies the original isometry and rectangle laws. -/
theorem isBrownianItoIntegral_wienerItoIntegral (T : ℝ≥0) :
    IsBrownianItoIntegral (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) T (wienerItoIntegral T) :=
  isBrownianItoIntegral_brownianItoIntegral isFilteredPreBrownian_wienerMeasure T

/-- The constructed Wiener integral preserves the actual predictable L2 norm. -/
theorem wienerItoIntegral_norm (T : ℝ≥0) (f : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖wienerItoIntegral T f‖ = ‖f‖ :=
  brownianItoIntegral_norm isFilteredPreBrownian_wienerMeasure T f

/-- The constructed Wiener integral of an actual predictable rectangle is its coordinate
increment. -/
theorem wienerItoIntegral_predictableIndicator (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (F : Set C(ℝ≥0, ℝ)) (hF : MeasurableSet[wienerFiltration a] F) :
    (fun ω ↦ wienerItoIntegral T
      (predictableIndicator wienerMeasure wienerFiltration T a b hab hbT F hF) ω)
      =ᵐ[wienerMeasure] F.indicator (fun ω ↦ ω b - ω a) :=
  brownianItoIntegral_predictableIndicator isFilteredPreBrownian_wienerMeasure T a b hab hbT F hF

/-- **A constructed unique Ito integral on the actual Wiener probability.**
No process, law, filtered Brownian certificate or integral is supplied. This differs from
[mathfin2026ito] by specializing its dense predictable completion to the original
constructed continuous-path Wiener probability and proving uniqueness from the original
coordinate increments. -/
@[main_result, cite mathfin2026ito "Filtered.CommonIntegral on constructed Wiener space"
  (relation := adapted)]
theorem existsUnique_wiener_ito_integral (T : ℝ≥0) :
    ∃! I : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] Lp ℝ 2 wienerMeasure,
      IsBrownianItoIntegral (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) T I :=
  existsUnique_brownian_ito_integral isFilteredPreBrownian_wienerMeasure T

end OptimizationDynamics
