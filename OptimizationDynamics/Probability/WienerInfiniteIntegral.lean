/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerItoProcess
import OptimizationDynamics.Foundations.Probability.BrownianMotion.Gaussian.StochasticProcesses
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.ItoIntegralProcessL2Infinite
public import OptimizationDynamics.Foundations.Probability.Ito.ItoIntegralProcessLocalMartingaleInfinite -- shake: keep

/-! # Original Wiener integrals on the whole half-line

Globally square-integrable predictable data construct the actual global terminal
integral and its conditional-expectation process. Horizon consistency glues the
finite continuous versions into one continuous global martingale on the
null-augmented original Wiener filtration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Native predictable L2 classes with finite total energy on the whole half-line. -/
noncomputable abbrev PredictableL2Infinite (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) :=
  Lp ℝ 2 ((MathFin.ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod)

private theorem predictable_fst_measurable (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable inferInstance Prod.fst := by
  apply measurable_of_Ioi
  intro a
  have heq : Prod.fst ⁻¹' Set.Ioi a = (Set.Ioi a ×ˢ (Set.univ : Set Ω)) := by
    ext z
    simp
  rw [heq]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- A continuous deterministic time coefficient with finite original L2 energy
is integrable in the full predictable measure. -/
theorem predictableTime_memLpInfinite {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hL2 : MemLp g 2 MathFin.ItoIntegralL2.timeMeasure) :
    MemLp (fun z : ℝ≥0 × Ω ↦ g z.1) 2
      ((MathFin.ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod) := by
  rw [memLp_iff, eLpNorm_trim ℱ.predictable_le_prod
    (hg.comp_stronglyMeasurable (predictable_fst_measurable ℱ).stronglyMeasurable)]
  exact hL2.comp_fst μ

/-- The actual original predictable L2 class of a deterministic continuous time
coefficient with finite total energy. -/
noncomputable def predictableTimeL2Infinite {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → ℝ) (hg : Continuous g)
    (hL2 : MemLp g 2 MathFin.ItoIntegralL2.timeMeasure) : PredictableL2Infinite μ ℱ :=
  (predictableTime_memLpInfinite ℱ hg hL2).toLp (fun z ↦ g z.1)

/-- The constructed full-time deterministic class represents the original coefficient. -/
theorem predictableTimeL2Infinite_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → ℝ) (hg : Continuous g)
    (hL2 : MemLp g 2 MathFin.ItoIntegralL2.timeMeasure) :
    ⇑(predictableTimeL2Infinite (μ := μ) ℱ g hg hL2)
      =ᵐ[(MathFin.ItoIntegralL2.timeMeasure.prod μ).trim ℱ.predictable_le_prod]
        fun z ↦ g z.1 :=
  (predictableTime_memLpInfinite ℱ hg hL2).coeFn_toLp

/-- The actual global terminal integral, constructed by dense completion of
original predictable simple-process increment sums. -/
noncomputable def wienerItoIntegralInfinite :
    PredictableL2Infinite wienerMeasure wienerFiltration →L[ℝ] Lp ℝ 2 wienerMeasure :=
  MathFin.ItoIntegralL2.itoIntegralL2 isBrownianReal_wienerMeasure.toIsPreBrownianReal
    ContinuousMap.measurable_eval

/-- Restriction of the original full-time predictable class to a finite horizon. -/
noncomputable def wienerRestrictIntegrand (T : ℝ≥0) :
    PredictableL2Infinite wienerMeasure wienerFiltration →L[ℝ]
      PredictableL2 wienerMeasure wienerFiltration T :=
  MathFin.ItoIntegralCLM.restrictToBand T ContinuousMap.measurable_eval

/-- The actual global L2 process at each time, projected from the original terminal integral. -/
noncomputable def wienerItoIntegralInfiniteAt (t : ℝ≥0) :
    PredictableL2Infinite wienerMeasure wienerFiltration →L[ℝ] Lp ℝ 2 wienerMeasure :=
  MathFin.ItoIntegralProcessL2Infinite.itoProcessL2Inf
    isBrownianReal_wienerMeasure.toIsPreBrownianReal t ContinuousMap.measurable_eval

/-- The full-time integral retains the exact original predictable L2 norm. -/
theorem wienerItoIntegralInfinite_norm
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    ‖wienerItoIntegralInfinite φ‖ = ‖φ‖ :=
  MathFin.ItoIntegralL2.itoIntegralL2_norm isBrownianReal_wienerMeasure.toIsPreBrownianReal
    ContinuousMap.measurable_eval φ

/-- The original restricted coefficient is almost everywhere the same function
on the restricted predictable measure. -/
theorem wienerRestrictIntegrand_ae (T : ℝ≥0)
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    ⇑(wienerRestrictIntegrand T φ) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] ⇑φ :=
  MathFin.ItoIntegralCLM.restrictToBand_coeFn T ContinuousMap.measurable_eval φ

/-- Every original finite-horizon prefix is the same global L2 integral value. -/
theorem wienerItoIntegralInfiniteAt_eq_finite (T t : ℝ≥0) (ht : t ≤ T)
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    wienerItoIntegralInfiniteAt t φ = wienerItoIntegralAt T t (wienerRestrictIntegrand T φ) :=
  MathFin.ItoIntegralProcessL2Infinite.itoProcessL2Inf_eq_itoProcessCLM
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T t ContinuousMap.measurable_eval ht φ

/-- The global process starts at zero for every original full-time integrand. -/
theorem wienerItoIntegralInfiniteAt_zero
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    wienerItoIntegralInfiniteAt 0 φ = 0 :=
  MathFin.ItoIntegralProcessL2Infinite.itoProcessL2Inf_zero_time
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ContinuousMap.measurable_eval φ

/-- The actual global process is the original conditional expectation of its
constructed terminal integral. -/
theorem wienerItoIntegralInfiniteAt_condExp (t : ℝ≥0)
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    (fun ω ↦ wienerItoIntegralInfiniteAt t φ ω) =ᵐ[wienerMeasure]
      wienerMeasure[wienerItoIntegralInfinite φ | wienerFiltration t] := by
  have h := (Lp.memLp (wienerItoIntegralInfinite φ)).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) (wienerFiltration.le t)
  rwa [Lp.toLp_coeFn] at h

/-- The actual global terminal integral is centered, with integrability from L2. -/
theorem wienerItoIntegralInfinite_integral_eq_zero
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    (∫ ω, wienerItoIntegralInfinite φ ω ∂wienerMeasure) = 0 := by
  have hz : (fun ω ↦ wienerItoIntegralInfiniteAt 0 φ ω) =ᵐ[wienerMeasure] 0 := by
    rw [wienerItoIntegralInfiniteAt_zero]
    exact Lp.coeFn_zero ℝ 2 wienerMeasure
  have hc := (wienerItoIntegralInfiniteAt_condExp 0 φ).symm.trans hz
  rw [← integral_condExp (wienerFiltration.le 0) (f := ⇑(wienerItoIntegralInfinite φ)),
    integral_congr_ae hc]
  simp only [Pi.zero_apply, integral_zero]

private theorem real_lp2_norm_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The actual global terminal integral has variance equal to the original full-time
predictable energy, with its centering and integrability derived from the construction. -/
theorem wienerItoIntegralInfinite_variance
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    variance (fun ω ↦ wienerItoIntegralInfinite φ ω) wienerMeasure =
      ∫ z, φ z ^ 2 ∂(MathFin.ItoIntegralL2.timeMeasure.prod wienerMeasure).trim
        wienerFiltration.predictable_le_prod := by
  rw [variance_of_integral_eq_zero (Lp.memLp _).aemeasurable
    (wienerItoIntegralInfinite_integral_eq_zero φ), ← real_lp2_norm_sq,
    wienerItoIntegralInfinite_norm, real_lp2_norm_sq]

/-- The original coordinate filtration with its measurable Wiener-null sets
adjoined at every time. No right-continuous augmentation is imposed. -/
noncomputable def wienerNullAugmentedFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  MathFin.ItoIntegralProcessLocalMartingaleGeneral.augFiltration
    (μ := wienerMeasure) ContinuousMap.measurable_eval

/-- The actual glued continuous global version of the original full-time integral. -/
noncomputable def wienerItoIntegralInfiniteProcess
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  (MathFin.ItoLocalMartingaleInfinite.exists_continuous_martingale_modification_infinite
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ).choose

/-- The single global version agrees with the original L2 process at every time. -/
theorem wienerItoIntegralInfiniteProcess_modification
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) (t : ℝ≥0) :
    wienerItoIntegralInfiniteProcess φ t =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralInfiniteAt t φ ω :=
  (MathFin.ItoLocalMartingaleInfinite.exists_continuous_martingale_modification_infinite
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ).choose_spec.1 t

/-- Every path of the constructed global version is continuous on the whole half-line. -/
theorem wienerItoIntegralInfiniteProcess_continuous
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun t ↦ wienerItoIntegralInfiniteProcess φ t ω) :=
  (MathFin.ItoLocalMartingaleInfinite.exists_continuous_martingale_modification_infinite
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ).choose_spec.2.1 ω

/-- The constructed version is a genuine global martingale in the stated augmentation. -/
theorem wienerItoIntegralInfiniteProcess_martingale
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    Martingale (wienerItoIntegralInfiniteProcess φ) wienerNullAugmentedFiltration wienerMeasure :=
  (MathFin.ItoLocalMartingaleInfinite.exists_continuous_martingale_modification_infinite
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) φ).choose_spec.2.2

/-- One global continuous path restricts to the existing original finite-horizon
continuous integral, simultaneously at every time of each finite horizon. -/
theorem wienerItoIntegralInfiniteProcess_finite (T : ℝ≥0)
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, wienerItoIntegralInfiniteProcess φ t ω =
      wienerItoIntegralProcess T (wienerRestrictIntegrand T φ) t ω := by
  apply MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (ae_of_all _ fun ω ↦ (wienerItoIntegralInfiniteProcess_continuous φ ω).continuousOn)
    (wienerItoIntegralProcess_continuousOn T _)
  intro t ht
  have h := wienerItoIntegralInfiniteProcess_modification φ t
  rw [wienerItoIntegralInfiniteAt_eq_finite T t ht φ] at h
  exact h.trans (wienerItoIntegralProcess_modification T _ ht).symm

/-- Almost sure path continuity upgrades every-slice agreement with the original
global integral to agreement simultaneously at every time. -/
theorem wienerItoIntegralInfiniteProcess_unique
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration)
    {N : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hN : ∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ N t ω))
    (hmod : ∀ t, N t =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegralInfiniteAt t φ ω) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t, N t ω = wienerItoIntegralInfiniteProcess φ t ω :=
  indistinguishable_of_modification hN
    (ae_of_all _ (wienerItoIntegralInfiniteProcess_continuous φ))
    (fun t ↦ (hmod t).trans (wienerItoIntegralInfiniteProcess_modification φ t).symm)

/-- **A constructed continuous Wiener integral martingale on the whole half-line.**
This differs from [mathfin2026calculus] by connecting its global L2 horizon and
gluing proofs to the original Wiener terminal integral and every existing
finite-horizon continuous integral. The construction uses finite total
predictable L2 energy and the null-augmented original coordinate filtration;
almost surely continuous versions are unique up to global indistinguishability.
-/
@[main_result, cite mathfin2026calculus "ItoIntegralProcessLocalMartingaleInfinite: global gluing"
  (relation := adapted)]
theorem exists_wiener_infinite_integral_process
    (φ : PredictableL2Infinite wienerMeasure wienerFiltration) :
    ∃ M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      Martingale M wienerNullAugmentedFiltration wienerMeasure ∧
      (∀ t, M t =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegralInfiniteAt t φ ω) ∧
      (∀ T, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        M t ω = wienerItoIntegralProcess T (wienerRestrictIntegrand T φ) t ω) ∧
      ∀ N : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
        (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ N t ω)) →
        (∀ t, N t =ᵐ[wienerMeasure] fun ω ↦ wienerItoIntegralInfiniteAt t φ ω) →
        ∀ᵐ ω ∂wienerMeasure, ∀ t, N t ω = M t ω :=
  ⟨wienerItoIntegralInfiniteProcess φ, wienerItoIntegralInfiniteProcess_continuous φ,
    wienerItoIntegralInfiniteProcess_martingale φ,
    wienerItoIntegralInfiniteProcess_modification φ,
    fun T ↦ wienerItoIntegralInfiniteProcess_finite T φ,
    fun _ hN hmod ↦ wienerItoIntegralInfiniteProcess_unique φ hN hmod⟩

end OptimizationDynamics
