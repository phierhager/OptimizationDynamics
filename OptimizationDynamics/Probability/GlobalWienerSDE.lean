/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerInfiniteIntegral
public import OptimizationDynamics.Probability.LipschitzSDE
import Mathlib.MeasureTheory.Function.Floor
import OptimizationDynamics.Meta.Provenance

/-! # Global original Wiener solutions from consistent finite horizons

The original finite-horizon diffusion integrands extend and restrict through
the full predictable L2 space. Their actual continuous integral processes agree
on overlaps, allowing restriction of the original strong-solution equations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- Zero extension of an original finite-horizon predictable coefficient. -/
noncomputable def wienerExtendIntegrand (T : ℝ≥0) :
    PredictableL2 wienerMeasure wienerFiltration T →L[ℝ]
      PredictableL2Infinite wienerMeasure wienerFiltration :=
  (MathFin.ItoIntegralCLM.bandExtend T ContinuousMap.measurable_eval).toContinuousLinearMap

/-- Original restriction is a left inverse of zero extension. -/
theorem wienerRestrictIntegrand_extend (T : ℝ≥0)
    (H : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerRestrictIntegrand T (wienerExtendIntegrand T H) = H :=
  MathFin.ItoIntegralCLM.restrictToBand_bandExtend T ContinuousMap.measurable_eval H

/-- Restriction between two finite original horizons through actual zero extension. -/
noncomputable def wienerRestrictBetweenIntegrand (T N : ℝ≥0)
    (H : PredictableL2 wienerMeasure wienerFiltration N) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  wienerRestrictIntegrand T (wienerExtendIntegrand N H)

/-- The original predictable measure increases with the finite time horizon. -/
theorem wienerTrimMeasure_mono {T N : ℝ≥0} (hTN : T ≤ N) :
    MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T wienerFiltration ≤
      MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) N
        wienerFiltration := by
  rw [MathFin.FilteredIto.CommonPredictable.trimMeasureT_eq_restrict,
    MathFin.FilteredIto.CommonPredictable.trimMeasureT_eq_restrict]
  exact Measure.restrict_mono
    (Set.prod_mono (Set.Ioc_subset_Ioc_right hTN) Set.Subset.rfl) le_rfl

/-- Finite-horizon restriction retains the original coefficient representative. -/
theorem wienerRestrictBetweenIntegrand_ae {T N : ℝ≥0} (hTN : T ≤ N)
    (H : PredictableL2 wienerMeasure wienerFiltration N) :
    ⇑(wienerRestrictBetweenIntegrand T N H)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] ⇑H := by
  have hN := wienerRestrictIntegrand_ae N (wienerExtendIntegrand N H)
  rw [wienerRestrictIntegrand_extend] at hN
  exact (wienerRestrictIntegrand_ae T (wienerExtendIntegrand N H)).trans
    (ae_mono (wienerTrimMeasure_mono hTN) hN.symm)

/-- The actual continuous original integrals agree on every overlap, for all
times in that overlap on one full-measure set. -/
theorem wienerItoIntegralProcess_restrict_horizon {T N : ℝ≥0} (hTN : T ≤ N)
    (H : PredictableL2 wienerMeasure wienerFiltration N) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, wienerItoIntegralProcess N H t ω =
      wienerItoIntegralProcess T (wienerRestrictBetweenIntegrand T N H) t ω := by
  have hN := wienerItoIntegralInfiniteProcess_finite N (wienerExtendIntegrand N H)
  rw [wienerRestrictIntegrand_extend] at hN
  filter_upwards [hN,
    wienerItoIntegralInfiniteProcess_finite T (wienerExtendIntegrand N H)]
    with ω hN hT t ht
  exact (hN t (ht.trans hTN)).symm.trans (hT t ht)

/-- Restricting a strong solution restricts its original diffusion integrand
and original continuous integral, without a horizon-coherence assumption. -/
theorem IsWienerSDESolution.restrict_horizon {T N : ℝ≥0} (hTN : T ≤ N)
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration N}
    (hX : IsWienerSDESolution N b σ x₀ X H) :
    IsWienerSDESolution T b σ x₀ X (wienerRestrictBetweenIntegrand T N H) := by
  refine ⟨hX.predictable, hX.memLp.mono_measure (wienerTrimMeasure_mono hTN),
    (wienerRestrictBetweenIntegrand_ae hTN H).trans
      (ae_mono (wienerTrimMeasure_mono hTN) hX.diffusion), ?_⟩
  filter_upwards [hX.integral_equation, wienerItoIntegralProcess_restrict_horizon hTN H]
    with ω he hnoise t ht
  change X t ω = x₀ + (∫ s in Set.Ioc 0 t, b (X s ω) ∂MathFin.ItoIntegralL2.timeMeasure) +
    wienerItoIntegralProcess T (wienerRestrictBetweenIntegrand T N H) t ω
  rw [← hnoise t ht]
  exact he t (ht.trans hTN)

/-- A predictable pathwise representative retains the original solution and
diffusion integrand on its horizon. -/
theorem IsWienerSDESolution.congr_pathwise {T : ℝ≥0}
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H)
    (hY : IsStronglyPredictable wienerFiltration Y)
    (hXY : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X t ω = Y t ω) :
    IsWienerSDESolution T b σ x₀ Y H := by
  have htrim := MathFin.FilteredIto.ae_eq_trim_of_pathwise T ContinuousMap.measurable_eval
    hX.predictable hY hXY
  refine ⟨hY, hX.memLp.ae_eq htrim, hX.diffusion.trans (htrim.fun_comp σ), ?_⟩
  filter_upwards [hX.integral_equation, hXY] with ω hx hxy t ht
  change Y t ω = x₀ + (∫ s in Set.Ioc 0 t, b (Y s ω) ∂MathFin.ItoIntegralL2.timeMeasure) +
    wienerItoIntegralProcess T H t ω
  rw [← hxy t ht, hx t ht]
  have hI : (∫ s in Set.Ioc 0 t, b (X s ω) ∂MathFin.ItoIntegralL2.timeMeasure) =
      ∫ s in Set.Ioc 0 t, b (Y s ω) ∂MathFin.ItoIntegralL2.timeMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact congrArg b (hxy s (hs.2.trans ht))
  rw [hI]

/-- Select a member of a countable family using the deterministic upper time index. -/
noncomputable def wienerHorizonGlue (X : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) :
    ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ X ⌈t⌉₊ t ω

private theorem wiener_predictable_fst_measurable :
    @Measurable (ℝ≥0 × C(ℝ≥0, ℝ)) ℝ≥0 wienerFiltration.predictable inferInstance Prod.fst := by
  apply measurable_of_Ioi
  intro a
  have heq : Prod.fst ⁻¹' Set.Ioi a =
      (Set.Ioi a ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))) := by
    ext z
    simp
  rw [heq]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- Deterministic countable horizon selection preserves predictability in the
original unaugmented coordinate filtration. -/
theorem wienerHorizonGlue_predictable (X : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hX : ∀ n, IsStronglyPredictable wienerFiltration (X n)) :
    IsStronglyPredictable wienerFiltration (wienerHorizonGlue X) := by
  let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  have hlookup : Measurable (fun p : ℕ × (ℝ≥0 × C(ℝ≥0, ℝ)) ↦ X p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (fun n ↦ (hX n).measurable)
  exact (hlookup.comp
    (wiener_predictable_fst_measurable.nat_ceil.prodMk measurable_id)).stronglyMeasurable

/-- Countably many almost sure overlap identities give one full-measure set on
which the glued path agrees with each original horizon path. -/
theorem wienerHorizonGlue_agree (X : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hpair : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (n : ℝ≥0) + 1,
      X n t ω = X m t ω) :
    ∀ᵐ ω ∂wienerMeasure, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0) + 1,
      wienerHorizonGlue X t ω = X n t ω := by
  have hcoh : ∀ᵐ ω ∂wienerMeasure, ∀ n m : ℕ, n ≤ m →
      ∀ t ≤ (n : ℝ≥0) + 1, X n t ω = X m t ω := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ ?_
    by_cases hnm : n ≤ m
    · filter_upwards [hpair n m hnm] with ω hω
      exact fun _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ (hnm h).elim
  filter_upwards [hcoh] with ω hω n t ht
  change X ⌈t⌉₊ t ω = X n t ω
  rcases le_total n ⌈t⌉₊ with hn | hn
  · exact (hω n ⌈t⌉₊ hn t ht).symm
  · exact hω ⌈t⌉₊ n hn t
      ((Nat.le_ceil t).trans (le_add_of_nonneg_right (by positivity)))

private noncomputable def finiteWienerSolution {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) (n : ℕ) :
    ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  (exists_unique_wiener_lipschitz_sde ((n : ℝ≥0) + 1) hb hσ x₀).choose

private noncomputable def finiteWienerDiffusion {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) (n : ℕ) :
    PredictableL2 wienerMeasure wienerFiltration ((n : ℝ≥0) + 1) :=
  (exists_unique_wiener_lipschitz_sde ((n : ℝ≥0) + 1) hb hσ x₀).choose_spec.choose

private theorem finiteWienerSolution_spec {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) (n : ℕ) :
    IsWienerSDESolution ((n : ℝ≥0) + 1) b σ x₀ (finiteWienerSolution hb hσ x₀ n)
      (finiteWienerDiffusion hb hσ x₀ n) :=
  (exists_unique_wiener_lipschitz_sde ((n : ℝ≥0) + 1) hb hσ x₀).choose_spec.choose_spec.1

private theorem finiteWienerSolution_continuousOn {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂wienerMeasure,
      ContinuousOn (fun t ↦ finiteWienerSolution hb hσ x₀ n t ω)
        (Set.Icc 0 ((n : ℝ≥0) + 1)) :=
  (exists_unique_wiener_lipschitz_sde ((n : ℝ≥0) + 1) hb hσ x₀).choose_spec.choose_spec.2.1

private theorem finiteWienerSolution_agree {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (n : ℝ≥0) + 1,
      finiteWienerSolution hb hσ x₀ n t ω = finiteWienerSolution hb hσ x₀ m t ω := by
  have hNM : (n : ℝ≥0) + 1 ≤ (m : ℝ≥0) + 1 :=
    add_le_add (by exact_mod_cast hnm) le_rfl
  exact MathFin.FilteredIto.IsLipschitzSDESolution.indistinguishable
    isBrownianReal_wienerMeasure.toIsPreBrownianReal ((n : ℝ≥0) + 1)
    ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) hb hσ
    (finiteWienerSolution_spec hb hσ x₀ n)
    ((finiteWienerSolution_spec hb hσ x₀ m).restrict_horizon hNM)

/-- Almost sure continuity on the consistent horizon paths gives almost sure
continuity of one globally defined original process. -/
theorem wienerHorizonGlue_continuous (X : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ)
    (hpair : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (n : ℝ≥0) + 1,
      X n t ω = X m t ω)
    (hcont : ∀ n : ℕ, ∀ᵐ ω ∂wienerMeasure,
      ContinuousOn (fun t ↦ X n t ω) (Set.Icc 0 ((n : ℝ≥0) + 1))) :
    ∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ wienerHorizonGlue X t ω) := by
  filter_upwards [wienerHorizonGlue_agree X hpair, ae_all_iff.mpr hcont]
    with ω hA hC
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let n := ⌈t₀⌉₊
  have htn : t₀ < (n : ℝ≥0) + 1 :=
    lt_of_le_of_lt (Nat.le_ceil t₀) (by exact_mod_cast Nat.lt_succ_self n)
  have hOn : ContinuousOn (fun t ↦ X n t ω) (Set.Iio ((n : ℝ≥0) + 1)) :=
    (hC n).mono fun _ ht ↦ ⟨zero_le, ht.le⟩
  refine (hOn.continuousAt (Iio_mem_nhds htn)).congr ?_
  exact (Filter.eventuallyEq_of_mem (Iio_mem_nhds htn)
    (fun t ht ↦ hA n t ht.le)).symm

/-- One original process solves the actual SDE on every finite horizon. The
diffusion representatives may be horizon-specific L2 classes of the same
original coefficient; no finite total energy is required on the whole half-line. -/
def IsGlobalWienerSDESolution (b σ : ℝ → ℝ) (x₀ : ℝ)
    (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ H : PredictableL2 wienerMeasure wienerFiltration T,
    IsWienerSDESolution T b σ x₀ X H

/-- A global solution is predictable in the original unaugmented coordinate filtration. -/
theorem IsGlobalWienerSDESolution.predictable {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hX : IsGlobalWienerSDESolution b σ x₀ X) :
    IsStronglyPredictable wienerFiltration X :=
  (hX 0).choose_spec.predictable

/-- Global solutions have the original local predictable L2 integrability on every horizon. -/
theorem IsGlobalWienerSDESolution.memLp {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hX : IsGlobalWienerSDESolution b σ x₀ X) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) :=
  (hX T).choose_spec.memLp

/-- Finite-horizon pathwise uniqueness on countably many exhausting horizons gives
global indistinguishability on one full-measure set. -/
theorem IsGlobalWienerSDESolution.indistinguishable
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) (hY : IsGlobalWienerSDESolution b σ x₀ Y)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t, X t ω = Y t ω := by
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (n : ℝ≥0) + 1, X t ω = Y t ω := by
    intro n
    obtain ⟨H, hXn⟩ := hX ((n : ℝ≥0) + 1)
    obtain ⟨K, hYn⟩ := hY ((n : ℝ≥0) + 1)
    exact MathFin.FilteredIto.IsLipschitzSDESolution.indistinguishable
      isBrownianReal_wienerMeasure.toIsPreBrownianReal ((n : ℝ≥0) + 1)
      ContinuousMap.measurable_eval (fun ω ↦ ω.continuous) hb hσ hXn hYn
  filter_upwards [ae_all_iff.mpr hn] with ω hω t
  exact hω ⌈t⌉₊ t ((Nat.le_ceil t).trans (le_add_of_nonneg_right (by positivity)))

/-- **One pathwise-unique scalar Lipschitz solution on the whole original Wiener time axis.**
This differs from [mathfin2026calculus] by assembling a single predictable
process before quantifying over all finite horizons. Actual coefficient
restriction and continuous-integral coherence derive the overlap identities;
finite-horizon pathwise uniqueness then gives global indistinguishability.
Only local predictable L2 energy is required, with no finite total energy
assumption on the whole half-line and no filtration augmentation.
-/
@[main_result, cite mathfin2026calculus "SDEGlobal: consistent whole-line assembly"
  (relation := adapted)]
theorem exists_unique_global_wiener_lipschitz_sde
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution b σ x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      ∀ Y, IsGlobalWienerSDESolution b σ x₀ Y →
        ∀ᵐ ω ∂wienerMeasure, ∀ t, Y t ω = X t ω := by
  let F := finiteWienerSolution hb hσ x₀
  let X := wienerHorizonGlue F
  have hpair := finiteWienerSolution_agree hb hσ x₀
  have hPred : IsStronglyPredictable wienerFiltration X :=
    wienerHorizonGlue_predictable F (fun n ↦ (finiteWienerSolution_spec hb hσ x₀ n).predictable)
  have hCont : ∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω) :=
    wienerHorizonGlue_continuous F hpair (finiteWienerSolution_continuousOn hb hσ x₀)
  have hAgree := wienerHorizonGlue_agree F hpair
  have hGlobal : IsGlobalWienerSDESolution b σ x₀ X := by
    intro T
    let n := ⌈T⌉₊
    have hTN : T ≤ (n : ℝ≥0) + 1 :=
      (Nat.le_ceil T).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨wienerRestrictBetweenIntegrand T ((n : ℝ≥0) + 1)
      (finiteWienerDiffusion hb hσ x₀ n),
      ((finiteWienerSolution_spec hb hσ x₀ n).restrict_horizon hTN).congr_pathwise hPred ?_⟩
    filter_upwards [hAgree] with ω hω t ht
    exact (hω n t (ht.trans hTN)).symm
  exact ⟨X, hGlobal, hCont, fun _ hY ↦ hY.indistinguishable hGlobal hb hσ⟩

end OptimizationDynamics
