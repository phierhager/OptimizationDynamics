/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEuler
public import OptimizationDynamics.Probability.WienerPredictableSteps
import Mathlib.Tactic.NormNum.RealSqrt
public import OptimizationDynamics.Probability.WienerMoments

/-! # Original Euler states as original predictable integrals

The original filtered stochastic-calculus components are the attributed
proved [mathfin2026calculus] ports; all finite Euler classes and comparisons
are formed on the original Wiener probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The actual drift of an original unbounded predictable step has the simultaneous clipped-time
formula.
-/
theorem wienerStepIntegrand_drift_process (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (Z : C(ℝ≥0, ℝ) → ℝ) (hZm : Measurable[wienerFiltration a] Z)
    (hZ : MemLp Z 2 wienerMeasure) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerDriftProcess T (wienerStepIntegrand T a b hab hbT Z hZm hZ) t ω =
        Z ω * ((min b t : ℝ≥0) - (min a t : ℝ≥0) : ℝ) := by
  have hrep : ⇑(wienerStepIntegrand T a b hab hbT Z hZm hZ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      Function.uncurry (fun s ω ↦ (Set.Ioc a b).indicator (fun _ ↦ Z ω) s) := by
    filter_upwards [wienerStepIntegrand_ae T a b hab hbT Z hZm hZ] with z hz
    rw [hz]
    simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval hrep
  filter_upwards [hd] with ω hd t ht
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval _ t ω = _
  rw [hd t ht]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_eq_left (show (0 : ℝ≥0) ≤ a from zero_le),
    integral_const, measureReal_def, Measure.restrict_apply_univ,
    MathFin.ItoIntegralL2.timeMeasure_Ioc]
  by_cases hat : a ≤ t
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
      (show (a : ℝ) ≤ min b t from le_min hab hat)), min_eq_left hat, smul_eq_mul]
    ring
  · have hta : t ≤ a := (lt_of_not_ge hat).le
    have hba : ((min b t : ℝ≥0) : ℝ) - a ≤ 0 :=
      sub_nonpos.mpr (show ((min b t : ℝ≥0) : ℝ) ≤ a from (min_le_right b t).trans hta)
    rw [ENNReal.ofReal_eq_zero.mpr hba, ENNReal.toReal_zero,
      min_eq_right hta, min_eq_right (hta.trans hab)]
    simp

/-- The actual original continuous stochastic integral is additive at each prefix time. -/
theorem wienerItoIntegralProcess_add_ae (T : ℝ≥0)
    (φ ψ : PredictableL2 wienerMeasure wienerFiltration T) (t : ℝ≥0) (ht : t ≤ T) :
    wienerItoIntegralProcess T (φ + ψ) t =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralProcess T φ t ω + wienerItoIntegralProcess T ψ t ω := by
  have hLP : wienerItoIntegralAt T t (φ + ψ) =
      wienerItoIntegralAt T t φ + wienerItoIntegralAt T t ψ := map_add _ φ ψ
  filter_upwards [wienerItoIntegralProcess_modification T (φ + ψ) ht,
    wienerItoIntegralProcess_modification T φ ht,
    wienerItoIntegralProcess_modification T ψ ht,
    Lp.coeFn_add (wienerItoIntegralAt T t φ) (wienerItoIntegralAt T t ψ)] with ω ha hφ hψ hs
  rw [ha, hLP, hs, Pi.add_apply, hφ, hψ]

/-- The actual original drift is additive, with original slice integrability derived before
integrating.
-/
theorem wienerDriftProcess_add_ae (T : ℝ≥0)
    (φ ψ : PredictableL2 wienerMeasure wienerFiltration T) (t : ℝ≥0) (ht : t ≤ T) :
    wienerDriftProcess T (φ + ψ) t =ᵐ[wienerMeasure]
      fun ω ↦ wienerDriftProcess T φ t ω + wienerDriftProcess T ψ t ω := by
  have hraw : ⇑(φ + ψ) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      Function.uncurry (fun s ω ↦ φ (s, ω) + ψ (s, ω)) := Lp.coeFn_add φ ψ
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval hraw
  have hφ := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := φ) (f := fun s ω ↦ φ (s, ω))
    (Filter.EventuallyEq.refl _ _)
  have hψ := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := ψ) (f := fun s ω ↦ ψ (s, ω))
    (Filter.EventuallyEq.refl _ _)
  have hmem (φ : PredictableL2 wienerMeasure wienerFiltration T) :
      ∀ᵐ ω ∂wienerMeasure, Integrable (fun s ↦ φ (s, ω))
        (MathFin.FilteredIto.CommonPredictable.timeMeasureT T) := by
    exact ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp φ)).integrable (by norm_num)).prod_left_ae
  filter_upwards [hd, hφ, hψ, hmem φ, hmem ψ] with ω hd hφ hψ hφi hψi
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval (φ + ψ) t ω = _
  rw [hd t ht]
  have hsub : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
  calc
    _ = (∫ s in Set.Ioc 0 t, φ (s, ω) ∂brownianTimeMeasure) +
        ∫ s in Set.Ioc 0 t, ψ (s, ω) ∂brownianTimeMeasure :=
      integral_add (hφi.mono_measure hsub) (hψi.mono_measure hsub)
    _ = _ := congrArg₂ (fun x y : ℝ ↦ x + y) (hφ t ht).symm (hψ t ht).symm

/-- The actual zero-integrand drift vanishes, by its genuine L2 membership and zero second moment.
-/
theorem wienerDriftProcess_zero_ae (T t : ℝ≥0) (ht : t ≤ T) :
    wienerDriftProcess T 0 t =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
  have hm := wienerDriftProcess_memLp T 0 ht
  have hb := wienerDriftProcess_second_moment_le T 0 ht
  norm_num at hb
  have heq : (∫ ω, wienerDriftProcess T 0 t ω ^ 2 ∂wienerMeasure) = 0 :=
    le_antisymm hb (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all wienerMeasure fun ω ↦ sq_nonneg (wienerDriftProcess T 0 t ω))
    hm.integrable_sq).1 heq
  filter_upwards [hae] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- A finite sum of actual original predictable classes gives the sum of their continuous integrals.
-/
theorem wienerItoIntegralProcess_sum_ae {ι : Type*} (T : ℝ≥0) (s : Finset ι)
    (φ : ι → PredictableL2 wienerMeasure wienerFiltration T) (t : ℝ≥0) (ht : t ≤ T) :
    wienerItoIntegralProcess T (∑ i ∈ s, φ i) t =ᵐ[wienerMeasure]
      fun ω ↦ ∑ i ∈ s, wienerItoIntegralProcess T (φ i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [wienerItoIntegralProcess_zero T] with ω hω
    exact hω t ht
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [wienerItoIntegralProcess_add_ae T (φ i) (∑ j ∈ s, φ j) t ht, ih]
      with ω ha hs
    rw [ha, hs]

/-- Finite summation commutes with the actual original drift at every prefix time. -/
theorem wienerDriftProcess_sum_ae {ι : Type*} (T : ℝ≥0) (s : Finset ι)
    (φ : ι → PredictableL2 wienerMeasure wienerFiltration T) (t : ℝ≥0) (ht : t ≤ T) :
    wienerDriftProcess T (∑ i ∈ s, φ i) t =ᵐ[wienerMeasure]
      fun ω ↦ ∑ i ∈ s, wienerDriftProcess T (φ i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using wienerDriftProcess_zero_ae T t ht
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [wienerDriftProcess_add_ae T (φ i) (∑ j ∈ s, φ j) t ht, ih]
      with ω ha hs
    rw [ha, hs]

/-- The original raw Euler recursion telescopes to its finite sum of original drift and noise steps.
-/
theorem wienerEulerState_eq_sum (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (N : ℕ) (ω : C(ℝ≥0, ℝ)) :
    wienerEulerState b σ h x₀ N ω =
      x₀ + ∑ k ∈ Finset.range N, ((h : ℝ) * b (wienerEulerState b σ h x₀ k ω) +
        σ (wienerEulerState b σ h x₀ k ω) *
          (ω (wienerEulerTime h (k + 1)) - ω (wienerEulerTime h k))) := by
  induction N with
  | zero => simp [wienerEulerState]
  | succ N hn => rw [wienerEulerState, Finset.sum_range_succ, hn]; ring

/-- The actual predictable time-band class of a Lipschitz coefficient of the original Euler state.
Past measurability and L2 membership are derived from the original coefficients. -/
noncomputable def wienerEulerCoefficientStep (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) : PredictableL2 wienerMeasure wienerFiltration T := by
  let hZm := wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n
  let hZ := wienerEulerState_memLp hb hσ h x₀ n
  exact wienerStepIntegrand T (wienerEulerTime h n) (wienerEulerTime h (n + 1))
    (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω)) (hg.continuous.measurable.comp hZm)
    (wiener_lipschitz_comp_moments hg
      (hZm.stronglyMeasurable.mono (wienerFiltration.le _)) hZ).1

/-- The actual predictable frozen coefficient formed from the original finite Euler grid states. -/
noncomputable def wienerEulerIntegrand (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) : PredictableL2 wienerMeasure wienerFiltration T :=
  ∑ k : Fin N, wienerEulerCoefficientStep T hb hσ h x₀ k.val
    ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg

/-- The original coefficient-step integral is its actual past coefficient times the original
increment.
-/
theorem wienerEulerCoefficientStep_integral (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    (fun ω ↦ wienerItoIntegral T (wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg) ω)
      =ᵐ[wienerMeasure] fun ω ↦ g (wienerEulerState b σ h x₀ n ω) *
        (ω (wienerEulerTime h (n + 1)) - ω (wienerEulerTime h n)) := by
  exact wienerStepIntegrand_integral T (wienerEulerTime h n) (wienerEulerTime h (n + 1))
    (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω))
    (hg.continuous.measurable.comp
      (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n))
    (wiener_lipschitz_comp_moments hg
      ((wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
        h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _))
      (wienerEulerState_memLp hb hσ h x₀ n)).1

/-- The actual coefficient-step drift is the original step size times the original past coefficient.
-/
theorem wienerEulerCoefficientStep_drift (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    wienerDriftProcess T (wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg) T
      =ᵐ[wienerMeasure] fun ω ↦ (h : ℝ) * g (wienerEulerState b σ h x₀ n ω) := by
  have hd := wienerStepIntegrand_drift_process T (wienerEulerTime h n)
    (wienerEulerTime h (n + 1)) (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω))
    (hg.continuous.measurable.comp
      (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n))
    (wiener_lipschitz_comp_moments hg
      ((wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
        h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _))
      (wienerEulerState_memLp hb hσ h x₀ n)).1
  filter_upwards [hd] with ω hd
  have hval := hd T le_rfl
  rw [min_eq_left hnT, min_eq_left
    ((wienerEulerTime_mono h (Nat.le_succ n)).trans hnT)] at hval
  refine hval.trans ?_
  rw [wienerEulerTime_succ, NNReal.coe_add]
  ring

/-- The original terminal stochastic integral commutes with finite summation of native predictable
classes.
-/
theorem wienerItoIntegral_sum_ae {ι : Type*} (T : ℝ≥0) (s : Finset ι)
    (φ : ι → PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerItoIntegral T (∑ i ∈ s, φ i) ω) =ᵐ[wienerMeasure]
      fun ω ↦ ∑ i ∈ s, wienerItoIntegral T (φ i) ω := by
  have hLP : wienerItoIntegral T (∑ i ∈ s, φ i) = ∑ i ∈ s, wienerItoIntegral T (φ i) :=
    map_sum _ _ _
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ wienerItoIntegral T (φ i))] with ω hω
  rw [hLP]
  exact hω

/-- The actual frozen-coefficient drift equals the raw finite Euler drift sum. -/
theorem wienerEulerIntegrand_drift (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    wienerDriftProcess T (wienerEulerIntegrand T hb hσ h x₀ N hNT hg) T
      =ᵐ[wienerMeasure] fun ω ↦ ∑ k : Fin N, (h : ℝ) * g (wienerEulerState b σ h x₀ k.val ω) := by
  let φ := fun k : Fin N ↦ wienerEulerCoefficientStep T hb hσ h x₀ k.val
    ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg
  have hsteps : ∀ k : Fin N, ∀ᵐ ω ∂wienerMeasure,
      wienerDriftProcess T (φ k) T ω = (h : ℝ) * g (wienerEulerState b σ h x₀ k.val ω) :=
    fun k ↦ wienerEulerCoefficientStep_drift T hb hσ h x₀ k.val
      ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg
  filter_upwards [wienerDriftProcess_sum_ae T Finset.univ φ T le_rfl,
    ae_all_iff.mpr hsteps] with ω hd hs
  exact hd.trans (Finset.sum_congr rfl fun k _ ↦ hs k)

/-- The original frozen-coefficient stochastic integral equals the raw original-coordinate Euler
noise sum.
-/
theorem wienerEulerIntegrand_integral (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    (fun ω ↦ wienerItoIntegral T (wienerEulerIntegrand T hb hσ h x₀ N hNT hg) ω)
      =ᵐ[wienerMeasure] fun ω ↦ ∑ k : Fin N, g (wienerEulerState b σ h x₀ k.val ω) *
        (ω (wienerEulerTime h (k.val + 1)) - ω (wienerEulerTime h k.val)) := by
  let φ := fun k : Fin N ↦ wienerEulerCoefficientStep T hb hσ h x₀ k.val
    ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg
  have hsteps : ∀ k : Fin N, ∀ᵐ ω ∂wienerMeasure,
      wienerItoIntegral T (φ k) ω = g (wienerEulerState b σ h x₀ k.val ω) *
        (ω (wienerEulerTime h (k.val + 1)) - ω (wienerEulerTime h k.val)) :=
    fun k ↦ wienerEulerCoefficientStep_integral T hb hσ h x₀ k.val
      ((wienerEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) hg
  filter_upwards [wienerItoIntegral_sum_ae T Finset.univ φ, ae_all_iff.mpr hsteps] with ω hd hs
  exact hd.trans (Finset.sum_congr rfl fun k _ ↦ hs k)

/-- The actual raw Euler state is its finite original drift-plus-noise sum, indexed by the grid
cells.
-/
theorem wienerEulerState_eq_fin_sum (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (N : ℕ) (ω : C(ℝ≥0, ℝ)) :
    wienerEulerState b σ h x₀ N ω =
      x₀ + ∑ k : Fin N, ((h : ℝ) * b (wienerEulerState b σ h x₀ k.val ω) +
        σ (wienerEulerState b σ h x₀ k.val ω) *
          (ω (wienerEulerTime h (k.val + 1)) - ω (wienerEulerTime h k.val))) := by
  induction N with
  | zero => simp [wienerEulerState]
  | succ N hn =>
    rw [wienerEulerState, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hn]
    ring

/-- The actual original Euler state is the original Ito process formed from its constructed frozen
classes. The whole finite grid lies inside the original horizon; zero steps and empty grids are
included.
-/
theorem wienerEulerState_eq_original_ito (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ)
    (hNT : wienerEulerTime h N ≤ T) :
    wienerEulerState b σ h x₀ N =ᵐ[wienerMeasure]
      wienerItoProcess T x₀ (wienerEulerIntegrand T hb hσ h x₀ N hNT hb)
        (wienerEulerIntegrand T hb hσ h x₀ N hNT hσ) T := by
  filter_upwards [wienerEulerIntegrand_drift T hb hσ h x₀ N hNT hb,
    wienerEulerIntegrand_integral T hb hσ h x₀ N hNT hσ,
    wienerItoIntegralProcess_terminal T (wienerEulerIntegrand T hb hσ h x₀ N hNT hσ)]
    with ω hd hi hm
  change wienerEulerState b σ h x₀ N ω = x₀ +
    wienerDriftProcess T (wienerEulerIntegrand T hb hσ h x₀ N hNT hb) T ω +
    wienerItoIntegralProcess T (wienerEulerIntegrand T hb hσ h x₀ N hNT hσ) T ω
  rw [hd, hm, hi]
  simpa only [Finset.sum_add_distrib, add_assoc] using wienerEulerState_eq_fin_sum b σ h x₀ N ω

/-- The constructed original Euler coefficient class is the raw frozen time-band coefficient. -/
theorem wienerEulerCoefficientStep_ae (T : ℝ≥0) {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hnT : wienerEulerTime h (n + 1) ≤ T) {g : ℝ → ℝ} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) :
    ⇑(wienerEulerCoefficientStep T hb hσ h x₀ n hnT hg)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      (Set.Ioc (wienerEulerTime h n) (wienerEulerTime h (n + 1)) ×ˢ Set.univ).indicator
        (fun z ↦ g (wienerEulerState b σ h x₀ n z.2)) := by
  exact wienerStepIntegrand_ae T (wienerEulerTime h n) (wienerEulerTime h (n + 1))
    (wienerEulerTime_mono h (Nat.le_succ n)) hnT
    (fun ω ↦ g (wienerEulerState b σ h x₀ n ω))
    (hg.continuous.measurable.comp
      (wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable h x₀ n))
    (wiener_lipschitz_comp_moments hg
      ((wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
        h x₀ n).stronglyMeasurable.mono (wienerFiltration.le _))
      (wienerEulerState_memLp hb hσ h x₀ n)).1

/-- The actual original drift preserves differences, with time-slice integrability derived. -/
theorem wienerDriftProcess_sub_ae (T : ℝ≥0)
    (φ ψ : PredictableL2 wienerMeasure wienerFiltration T) (t : ℝ≥0) (ht : t ≤ T) :
    wienerDriftProcess T (φ - ψ) t =ᵐ[wienerMeasure]
      fun ω ↦ wienerDriftProcess T φ t ω - wienerDriftProcess T ψ t ω := by
  have hraw : ⇑(φ - ψ) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      Function.uncurry (fun s ω ↦ φ (s, ω) - ψ (s, ω)) := Lp.coeFn_sub φ ψ
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval hraw
  have hφ := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := φ) (f := fun s ω ↦ φ (s, ω))
    (Filter.EventuallyEq.refl _ _)
  have hψ := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := ψ) (f := fun s ω ↦ ψ (s, ω))
    (Filter.EventuallyEq.refl _ _)
  have hmem (φ : PredictableL2 wienerMeasure wienerFiltration T) :
      ∀ᵐ ω ∂wienerMeasure, Integrable (fun s ↦ φ (s, ω))
        (MathFin.FilteredIto.CommonPredictable.timeMeasureT T) :=
    ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp φ)).integrable (by norm_num)).prod_left_ae
  filter_upwards [hd, hφ, hψ, hmem φ, hmem ψ] with ω hd hφ hψ hφi hψi
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval (φ - ψ) t ω = _
  rw [hd t ht]
  have hsub : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤
      MathFin.FilteredIto.CommonPredictable.timeMeasureT T :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
  calc
    _ = (∫ s in Set.Ioc 0 t, φ (s, ω) ∂brownianTimeMeasure) -
        ∫ s in Set.Ioc 0 t, ψ (s, ω) ∂brownianTimeMeasure :=
      integral_sub (hφi.mono_measure hsub) (hψi.mono_measure hsub)
    _ = _ := congrArg₂ (fun x y : ℝ ↦ x - y) (hφ t ht).symm (hψ t ht).symm

/-- The actual original terminal stochastic integral preserves differences of native predictable
classes.
-/
theorem wienerItoIntegral_sub_ae (T : ℝ≥0)
    (φ ψ : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerItoIntegral T (φ - ψ) ω) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegral T φ ω - wienerItoIntegral T ψ ω := by
  have hLP : wienerItoIntegral T (φ - ψ) = wienerItoIntegral T φ - wienerItoIntegral T ψ :=
    map_sub _ φ ψ
  filter_upwards [Lp.coeFn_sub (wienerItoIntegral T φ) (wienerItoIntegral T ψ)] with ω hω
  rw [hLP, hω, Pi.sub_apply]

/-- Every actual original predictable drift starts at zero. -/
theorem wienerDriftProcess_zero_time_ae (T : ℝ≥0)
    (φ : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerDriftProcess T φ 0 =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
  have hd := MathFin.FilteredIto.driftContinuousMod_ae_eq_integral
    T ContinuousMap.measurable_eval (G := φ) (f := fun s ω ↦ φ (s, ω))
    (Filter.EventuallyEq.refl _ _)
  filter_upwards [hd] with ω hω
  simpa [wienerDriftProcess] using hω 0 zero_le

end OptimizationDynamics
