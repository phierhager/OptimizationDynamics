/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
public import OptimizationDynamics.Probability.LipschitzSDE
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Probability.WienerForwardEquation

/-! # Derived original Wiener drift, integral and solution moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The original continuous drift modification of a predictable L2 integrand. -/
noncomputable def wienerDriftProcess (T : ℝ≥0)
    (β : PredictableL2 wienerMeasure wienerFiltration T) : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
  MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval β

/-- Each actual drift slice is square-integrable, by pathwise Cauchy–Schwarz
and an integrable original time-energy envelope. -/
theorem wienerDriftProcess_memLp (T : ℝ≥0)
    (β : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    MemLp (wienerDriftProcess T β s) 2 wienerMeasure := by
  have hβprod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hint : Integrable (fun z ↦ β z ^ 2)
      ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) :=
    hβprod.integrable_sq
  have hslice := hint.prod_left_ae
  have hmeas_slice (ω : C(ℝ≥0, ℝ)) : StronglyMeasurable (fun u ↦ β (u, ω)) :=
    ((Lp.stronglyMeasurable β).mono wienerFiltration.predictable_le_prod).comp_measurable
      measurable_prodMk_right
  have hpt : ∀ᵐ ω ∂wienerMeasure, (wienerDriftProcess T β s ω) ^ 2 ≤
      (T : ℝ) * ∫ u, β (u, ω) ^ 2 ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T := by
    have hd := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
      T ContinuousMap.measurable_eval β hsT
    filter_upwards [hd, hslice] with ω hd hsl
    rw [show wienerDriftProcess T β s ω = ∫ u in Set.Ioc 0 s,
      β (u, ω) ∂brownianTimeMeasure from hd]
    have hmemω : MemLp (fun u ↦ β (u, ω)) 2
        (brownianTimeMeasure.restrict (Set.Ioc 0 s)) := by
      rw [memLp_two_iff_integrable_sq (hmeas_slice ω).aestronglyMeasurable]
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hsT]
      exact hsl.restrict
    let : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 s)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hCS := MathFin.sq_integral_le_measureReal_mul hmemω
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact s.coe_nonneg),
      NNReal.coe_zero, sub_zero] at hCS
    have hsub : (∫ u in Set.Ioc 0 s, β (u, ω) ^ 2 ∂brownianTimeMeasure) ≤
        ∫ u, β (u, ω) ^ 2 ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T := by
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hsT]
      exact setIntegral_le_integral hsl (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact hCS.trans ((mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ T from hsT)
      (integral_nonneg fun _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsub T.coe_nonneg))
  have hm : StronglyMeasurable (wienerDriftProcess T β s) :=
    (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_stronglyAdapted
      T ContinuousMap.measurable_eval β s).mono (wienerFiltration.le s)
  have hsq : Integrable (fun ω ↦ (wienerDriftProcess T β s ω) ^ 2) wienerMeasure := by
    apply (hint.integral_prod_right.const_mul (T : ℝ)).mono' (hm.pow 2).aestronglyMeasurable
    filter_upwards [hpt] with ω hω
    change |wienerDriftProcess T β s ω ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg (wienerDriftProcess T β s ω))]
    exact hω
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq

/-- Original drift energy bounds every actual prefix second moment. -/
theorem wienerDriftProcess_second_moment_le (T : ℝ≥0)
    (β : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    (∫ ω, wienerDriftProcess T β s ω ^ 2 ∂wienerMeasure) ≤ (T : ℝ) * ‖β‖ ^ 2 :=
  (MathFin.FilteredIto.integral_driftSlice_sq_le T ContinuousMap.measurable_eval β hsT).trans
    (mul_le_mul_of_nonneg_left
      (MathFin.SDEExistence.bandEnergy_le_norm_sq T s ContinuousMap.measurable_eval β)
      T.coe_nonneg)

/-- The actual continuous integral slice inherits its original prefix L2 class. -/
theorem wienerItoIntegralProcess_memLp (T : ℝ≥0)
    (γ : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    MemLp (wienerItoIntegralProcess T γ s) 2 wienerMeasure :=
  (Lp.memLp (wienerItoIntegralAt T s γ)).ae_eq
    (wienerItoIntegralProcess_modification T γ hsT).symm

/-- The original conditional-expectation contraction bounds each integral second moment. -/
theorem wienerItoIntegralProcess_second_moment_le (T : ℝ≥0)
    (γ : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    (∫ ω, wienerItoIntegralProcess T γ s ω ^ 2 ∂wienerMeasure) ≤ ‖γ‖ ^ 2 := by
  have heq : (∫ ω, wienerItoIntegralProcess T γ s ω ^ 2 ∂wienerMeasure) =
      ‖wienerItoIntegralAt T s γ‖ ^ 2 := by
    rw [MathFin.lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [wienerItoIntegralProcess_modification T γ hsT] with ω hω
    rw [hω]
  rw [heq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (MathFin.FilteredIto.CommonProcessGeneral.itoProcessCLM_norm_le
      isFilteredPreBrownian_wienerMeasure T s ContinuousMap.measurable_eval γ) 2

/-- Original predictable L2 drift and diffusion give L2 membership at every actual process time. -/
theorem wienerItoProcess_memLp (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    MemLp (wienerItoProcess T x₀ β γ s) 2 wienerMeasure :=
  ((memLp_const x₀).add (wienerDriftProcess_memLp T β hsT)).add
    (wienerItoIntegralProcess_memLp T γ hsT)

/-- The same initial value and original coefficient energies bound every prefix second moment. -/
theorem wienerItoProcess_second_moment_le (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) {s : ℝ≥0} (hsT : s ≤ T) :
    (∫ ω, wienerItoProcess T x₀ β γ s ω ^ 2 ∂wienerMeasure) ≤
      3 * (x₀ ^ 2 + (T : ℝ) * ‖β‖ ^ 2 + ‖γ‖ ^ 2) := by
  have hD := wienerDriftProcess_memLp T β hsT
  have hM := wienerItoIntegralProcess_memLp T γ hsT
  have hR : Integrable (fun ω ↦ 3 *
      (x₀ ^ 2 + wienerDriftProcess T β s ω ^ 2 +
        wienerItoIntegralProcess T γ s ω ^ 2)) wienerMeasure :=
    (((integrable_const (x₀ ^ 2)).add hD.integrable_sq).add hM.integrable_sq).const_mul 3
  have hpt : ∀ᵐ ω ∂wienerMeasure, wienerItoProcess T x₀ β γ s ω ^ 2 ≤
      3 * (x₀ ^ 2 + wienerDriftProcess T β s ω ^ 2 +
        wienerItoIntegralProcess T γ s ω ^ 2) := by
    apply ae_of_all
    intro ω
    change (x₀ + wienerDriftProcess T β s ω + wienerItoIntegralProcess T γ s ω) ^ 2 ≤ _
    nlinarith [sq_nonneg (x₀ - wienerDriftProcess T β s ω),
      sq_nonneg (x₀ - wienerItoIntegralProcess T γ s ω),
      sq_nonneg (wienerDriftProcess T β s ω - wienerItoIntegralProcess T γ s ω)]
  calc
    _ ≤ ∫ ω, 3 * (x₀ ^ 2 + wienerDriftProcess T β s ω ^ 2 +
        wienerItoIntegralProcess T γ s ω ^ 2) ∂wienerMeasure :=
      integral_mono_ae (wienerItoProcess_memLp T x₀ β γ hsT).integrable_sq hR hpt
    _ = 3 * (x₀ ^ 2 + (∫ ω, wienerDriftProcess T β s ω ^ 2 ∂wienerMeasure) +
        ∫ ω, wienerItoIntegralProcess T γ s ω ^ 2 ∂wienerMeasure) := by
      rw [integral_const_mul]
      congr 1
      calc
        _ = (∫ ω, x₀ ^ 2 + wienerDriftProcess T β s ω ^ 2 ∂wienerMeasure) +
            ∫ ω, wienerItoIntegralProcess T γ s ω ^ 2 ∂wienerMeasure :=
          integral_add ((integrable_const (x₀ ^ 2)).add hD.integrable_sq) hM.integrable_sq
        _ = _ := by
          congr 1
          calc
            _ = (∫ _ω : C(ℝ≥0, ℝ), x₀ ^ 2 ∂wienerMeasure) +
                ∫ ω, wienerDriftProcess T β s ω ^ 2 ∂wienerMeasure :=
              integral_add (integrable_const (x₀ ^ 2)) hD.integrable_sq
            _ = _ := by simp
    _ ≤ _ := by
      have hd := wienerDriftProcess_second_moment_le T β hsT
      have hm := wienerItoIntegralProcess_second_moment_le T γ hsT
      linarith

/-- The actual original SDE equation derives one uniform second-moment bound
and genuine square integrability at every time of the fixed horizon. -/
theorem IsWienerSDESolution.exists_uniform_second_moment {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb : ℝ≥0} (hb : LipschitzWith Lb b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ T, MemLp (X s) 2 wienerMeasure ∧
      (∫ ω, X s ω ^ 2 ∂wienerMeasure) ≤ K := by
  obtain ⟨β, _hβ, hpath⟩ := hX.exists_ito_representation hb
  refine ⟨3 * (x₀ ^ 2 + (T : ℝ) * ‖β‖ ^ 2 + ‖H‖ ^ 2), by positivity, ?_⟩
  intro s hsT
  have heq : X s =ᵐ[wienerMeasure] wienerItoProcess T x₀ β H s :=
    hpath.mono fun ω hω ↦ hω s hsT
  refine ⟨(wienerItoProcess_memLp T x₀ β H hsT).ae_eq heq.symm, ?_⟩
  have hsq : (∫ ω, X s ω ^ 2 ∂wienerMeasure) =
      ∫ ω, wienerItoProcess T x₀ β H s ω ^ 2 ∂wienerMeasure := by
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [hω]
  rw [hsq]
  exact wienerItoProcess_second_moment_le T x₀ β H hsT

private theorem lipschitz_sq_le {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (x : ℝ) :
    g x ^ 2 ≤ 2 * g 0 ^ 2 + 2 * (L : ℝ) ^ 2 * x ^ 2 := by
  have hdist : |g x - g 0| ≤ (L : ℝ) * |x| := by
    simpa only [Real.dist_eq, sub_zero] using hg.dist_le_mul x 0
  have hsq : (g x - g 0) ^ 2 ≤ (L : ℝ) ^ 2 * x ^ 2 := by
    calc
      _ = |g x - g 0| ^ 2 := (sq_abs _).symm
      _ ≤ ((L : ℝ) * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
      _ = _ := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (g x - 2 * g 0)]

/-- A globally Lipschitz function with an arbitrary origin value preserves actual
Wiener L2 membership and gives an explicit original second-moment bound. -/
theorem wiener_lipschitz_comp_moments {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {Z : C(ℝ≥0, ℝ) → ℝ} (hZm : StronglyMeasurable Z) (hZ : MemLp Z 2 wienerMeasure) :
    MemLp (fun ω ↦ g (Z ω)) 2 wienerMeasure ∧
      (∫ ω, g (Z ω) ^ 2 ∂wienerMeasure) ≤
        2 * g 0 ^ 2 + 2 * (L : ℝ) ^ 2 * ∫ ω, Z ω ^ 2 ∂wienerMeasure := by
  have hm : StronglyMeasurable (fun ω ↦ g (Z ω)) := hg.continuous.comp_stronglyMeasurable hZm
  have hi : Integrable (fun ω ↦ 2 * g 0 ^ 2 + 2 * (L : ℝ) ^ 2 * Z ω ^ 2) wienerMeasure :=
    (integrable_const _).add (hZ.integrable_sq.const_mul _)
  have hpt : ∀ᵐ ω ∂wienerMeasure, g (Z ω) ^ 2 ≤
      2 * g 0 ^ 2 + 2 * (L : ℝ) ^ 2 * Z ω ^ 2 :=
    ae_of_all _ fun ω ↦ lipschitz_sq_le hg (Z ω)
  have hisq : Integrable (fun ω ↦ g (Z ω) ^ 2) wienerMeasure :=
    hi.mono_nonneg (hm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ sq_nonneg (g (Z ω))) hpt
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hisq, ?_⟩
  calc
    _ ≤ ∫ ω, 2 * g 0 ^ 2 + 2 * (L : ℝ) ^ 2 * Z ω ^ 2 ∂wienerMeasure :=
      integral_mono_ae hisq hi hpt
    _ = _ := by
      rw [integral_add (integrable_const (2 * g 0 ^ 2)) (hZ.integrable_sq.const_mul _)]
      simp only [integral_const_mul]
      simp

end OptimizationDynamics
