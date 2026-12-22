/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
public import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.Probability.WienerPathMoments

/-!
# Backward Stochastic Differential Equations (`16.15`)

This module formalizes backward stochastic differential equations (BSDEs) driven by the canonical
Wiener filtration on `wienerMeasure`:

* `IsWienerBSDESolution` and `IsWienerBSDESolution.backward_eq`: strong predictable `L²` BSDE
  solutions `(Y, Z, β, Y₀)` satisfying `Y_t = Y_T + ∫_t^T f(s, Y_s, Z_s) ds - ∫_t^T Z_s dW_s`.
* `HasMartingaleRepresentation`: Brownian martingale representation predicate on `[0, T]`.
* `bsde_stability_le` and `bsde_uniqueness_of_lipschitz`: unconditional `L²` stability and
  uniqueness via an exponentially weighted Itô energy identity.
* `existsUnique_wiener_bsde_of_mrt`: Pardoux–Peng existence and uniqueness theorem for Lipschitz
  BSDEs via a `1/2`-contraction on `PredictableL2 × PredictableL2`.
* `exists_markovian_bsde_from_pde`: Markovian Feynman–Kac representation of BSDEs from `C^{1,2}`
  semilinear PDE solutions via `wiener_ito_formula_td`.
* `linear_bsde_zero_z_nonneg`: positivity comparison for `Z`-independent linear BSDEs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Predictable `L²` composition and time-measure exponential helpers -/

private theorem timeMeasure_Ioo_integral_exp (γ : ℝ) (s : ℝ≥0) :
    ∫ t in Set.Ioo (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure =
      Real.exp (γ * (s : ℝ)) - 1 := by
  have hemb := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [show brownianTimeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume from rfl]
    exact hemb.map_comap volume
  have h_sub : Set.Ioo (0 : ℝ) (s : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := by
    intro x hx; exact ⟨⟨x, hx.1.le⟩, rfl⟩
  have h1 : ∫ t in Set.Ioo (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure =
      ∫ x in Set.Ioo (0 : ℝ) (s : ℝ), γ * Real.exp (γ * x) := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ γ * Real.exp (γ * x))
        (Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    have hsm_pre : ∫ x in Set.Ioo (0 : ℝ) (s : ℝ), γ * Real.exp (γ * x)
          ∂Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure =
        ∫ t in Set.Ioo (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure :=
      setIntegral_map measurableSet_Ioo hsm hemb.measurable.aemeasurable
    rw [← hsm_pre, hmap, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr h_sub]
  rw [h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.exp (γ * u)) (γ * Real.exp (γ * x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_mul γ).exp
    simpa [mul_comm] using h
  have hcont : IntervalIntegrable (fun x ↦ γ * Real.exp (γ * x)) volume 0 (s : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp

theorem timeMeasure_Ioc_integral_exp (γ : ℝ) (s : ℝ≥0) :
    ∫ t in Set.Ioc (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure =
      Real.exp (γ * (s : ℝ)) - 1 := by
  have hemb := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [show brownianTimeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume from rfl]
    exact hemb.map_comap volume
  have h_sub : Set.Ioc (0 : ℝ) (s : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := by
    intro x hx; exact ⟨⟨x, hx.1.le⟩, rfl⟩
  have h1 : ∫ t in Set.Ioc (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure =
      ∫ x in Set.Ioc (0 : ℝ) (s : ℝ), γ * Real.exp (γ * x) := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ γ * Real.exp (γ * x))
        (Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    have hsm_pre : ∫ x in Set.Ioc (0 : ℝ) (s : ℝ), γ * Real.exp (γ * x)
          ∂Measure.map ((↑) : ℝ≥0 → ℝ) brownianTimeMeasure =
        ∫ t in Set.Ioc (0 : ℝ≥0) s, γ * Real.exp (γ * (t : ℝ)) ∂brownianTimeMeasure :=
      setIntegral_map measurableSet_Ioc hsm hemb.measurable.aemeasurable
    rw [← hsm_pre, hmap, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr h_sub]
  rw [h1, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.exp (γ * u)) (γ * Real.exp (γ * x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_mul γ).exp
    simpa [mul_comm] using h
  have hcont : IntervalIntegrable (fun x ↦ γ * Real.exp (γ * x)) volume 0 (s : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp

theorem wienerDriftProcess_neg_ae {T t : ℝ≥0} (htT : t ≤ T)
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerDriftProcess T (-β) t =ᵐ[wienerMeasure] fun ω ↦ -wienerDriftProcess T β t ω := by
  have h1 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval (-β) htT
  have h2 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β htT
  let μP := (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure
  have hneg : ⇑(-β) =ᵐ[μP] fun z ↦ -(β z) :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_neg β)
  have hneg_zero : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |(-β) z + β z|) =ᵐ[μP] 0 :=
    hneg.mono fun z hz ↦ by dsimp only; rw [hz]; simp
  have h_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |(-β) z + β z|) μP :=
    (((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (-β))).integrable
      one_le_two).add
      ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)).integrable
        one_le_two)).abs
  have h_swap0 : ∫ ω, (∫ s in Set.Ioc 0 T, |(-β) (s, ω) + β (s, ω)| ∂brownianTimeMeasure)
      ∂wienerMeasure = 0 := by
    have hsw : ∫ ω, (∫ s in Set.Ioc 0 T, |(-β) (s, ω) + β (s, ω)| ∂brownianTimeMeasure)
          ∂wienerMeasure =
        ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), |(-β) z + β z| ∂μP :=
      (integral_prod_symm (fun z ↦ |(-β) z + β z|) h_int).symm
    rw [hsw]
    exact (integral_congr_ae hneg_zero).trans
      (integral_zero (α := ℝ≥0 × C(ℝ≥0, ℝ)) (G := ℝ) (μ := μP))
  have h_ae0 : (fun ω ↦ ∫ s in Set.Ioc 0 T, |(-β) (s, ω) + β (s, ω)| ∂brownianTimeMeasure)
      =ᵐ[wienerMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      h_int.integral_prod_right).mp h_swap0
  have h_b1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp (-β))).integrable one_le_two |>.prod_left_ae
  have h_b2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
  filter_upwards [h1, h2, h_ae0, h_b1, h_b2] with ω hω1 hω2 hωz hb1ω hb2ω
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval (-β) t ω =
      -(MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
        T ContinuousMap.measurable_eval β t ω)
  rw [hω1, hω2]
  have hb1 : IntegrableOn (fun s ↦ (-β) (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hb1ω.restrict
  have hb2 : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hb2ω.restrict
  have h_le : |∫ s in Set.Ioc 0 t, ((-β) (s, ω) + β (s, ω)) ∂brownianTimeMeasure| ≤ 0 := by
    calc |∫ s in Set.Ioc 0 t, ((-β) (s, ω) + β (s, ω)) ∂brownianTimeMeasure|
        ≤ ∫ s in Set.Ioc 0 t, |(-β) (s, ω) + β (s, ω)| ∂brownianTimeMeasure := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc 0 t))
              (fun s ↦ (-β) (s, ω) + β (s, ω))
      _ ≤ ∫ s in Set.Ioc 0 T, |(-β) (s, ω) + β (s, ω)| ∂brownianTimeMeasure := by
          apply setIntegral_mono_set
          · exact hb1ω.add hb2ω |>.abs
          · exact ae_of_all _ fun _ ↦ abs_nonneg _
          · exact (Set.Ioc_subset_Ioc_right htT).eventuallyLE
      _ = 0 := hωz
  have h_add0 := abs_nonpos_iff.mp h_le
  rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl] at hb1 hb2
  rw [integral_add hb1 hb2] at h_add0
  exact eq_neg_of_add_eq_zero_left h_add0

theorem wienerDriftProcess_sub_ae {T t : ℝ≥0} (htT : t ≤ T)
    (β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerDriftProcess T β₁ t ω - wienerDriftProcess T β₂ t ω) =ᵐ[wienerMeasure]
      wienerDriftProcess T (β₁ - β₂) t := by
  have h1 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β₁ htT
  have h2 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β₂ htT
  have h12 := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval (β₁ - β₂) htT
  let μP := (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure
  have hsub : ⇑(β₁ - β₂) =ᵐ[μP] fun z ↦ β₁ z - β₂ z :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β₁ β₂)
  have h_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |β₁ z - β₂ z - (β₁ - β₂) z|) μP := by
    have h1m := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β₁)).integrable one_le_two
    have h2m := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β₂)).integrable one_le_two
    have h12m := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (β₁ - β₂))).integrable one_le_two
    exact ((h1m.sub h2m).sub h12m).abs
  have h_swap0 : ∫ ω, (∫ s in Set.Ioc 0 T, |β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω)|
      ∂brownianTimeMeasure) ∂wienerMeasure = 0 := by
    have hsw : ∫ ω, (∫ s in Set.Ioc 0 T, |β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω)|
          ∂brownianTimeMeasure) ∂wienerMeasure =
        ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), |β₁ z - β₂ z - (β₁ - β₂) z| ∂μP :=
      (integral_prod_symm (fun z ↦ |β₁ z - β₂ z - (β₁ - β₂) z|) h_int).symm
    rw [hsw]
    exact (integral_congr_ae (hsub.mono fun z hz ↦ by
      rw [hz]; change |β₁ z - β₂ z - (β₁ z - β₂ z)| = 0; simp)).trans
      (integral_zero (α := ℝ≥0 × C(ℝ≥0, ℝ)) (G := ℝ) (μ := μP))
  have h_ae0 : (fun ω ↦ ∫ s in Set.Ioc 0 T, |β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω)|
      ∂brownianTimeMeasure) =ᵐ[wienerMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      h_int.integral_prod_right).mp h_swap0
  have hb1_s := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β₁)).integrable one_le_two |>.prod_left_ae
  have hb2_s := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β₂)).integrable one_le_two |>.prod_left_ae
  have hb12_s := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp (β₁ - β₂))).integrable one_le_two |>.prod_left_ae
  filter_upwards [h1, h2, h12, h_ae0, hb1_s, hb2_s, hb12_s] with
    ω hω1 hω2 hω12 hωz hb1ω hb2ω hb12ω
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval β₁ t ω -
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval β₂ t ω =
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval (β₁ - β₂) t ω
  rw [hω1, hω2, hω12]
  have hb1 : IntegrableOn (fun s ↦ β₁ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hb1ω.restrict
  have hb2 : IntegrableOn (fun s ↦ β₂ (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hb2ω.restrict
  have hb12 : IntegrableOn (fun s ↦ (β₁ - β₂) (s, ω)) (Set.Ioc 0 t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact hb12ω.restrict
  have h_le : |∫ s in Set.Ioc 0 t, (β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω))
      ∂brownianTimeMeasure| ≤ 0 := by
    calc |∫ s in Set.Ioc 0 t, (β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω))
          ∂brownianTimeMeasure|
        ≤ ∫ s in Set.Ioc 0 t, |β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω)|
            ∂brownianTimeMeasure := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc 0 t))
              (fun s ↦ β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω))
      _ ≤ ∫ s in Set.Ioc 0 T, |β₁ (s, ω) - β₂ (s, ω) - (β₁ - β₂) (s, ω)|
            ∂brownianTimeMeasure := by
          apply setIntegral_mono_set
          · exact ((hb1ω.sub hb2ω).sub hb12ω).abs
          · exact ae_of_all _ fun _ ↦ abs_nonneg _
          · exact (Set.Ioc_subset_Ioc_right htT).eventuallyLE
      _ = 0 := hωz
  have h_sub0 := abs_nonpos_iff.mp h_le
  rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl] at hb1 hb2 hb12
  change ∫ s in Set.Ioc 0 t, ((β₁ (s, ω) - β₂ (s, ω)) - (β₁ - β₂) (s, ω))
      ∂MathFin.ItoIntegralL2.timeMeasure = 0 at h_sub0
  have h_int_sub : (∫ s in Set.Ioc 0 t, ((β₁ (s, ω) - β₂ (s, ω)) - (β₁ - β₂) (s, ω))
        ∂MathFin.ItoIntegralL2.timeMeasure) =
      (∫ s in Set.Ioc 0 t, β₁ (s, ω) ∂MathFin.ItoIntegralL2.timeMeasure) -
        (∫ s in Set.Ioc 0 t, β₂ (s, ω) ∂MathFin.ItoIntegralL2.timeMeasure) -
        (∫ s in Set.Ioc 0 t, (β₁ - β₂) (s, ω) ∂MathFin.ItoIntegralL2.timeMeasure) := by
    have h12' : ∫ s in Set.Ioc 0 t, (β₁ (s, ω) - β₂ (s, ω)) ∂MathFin.ItoIntegralL2.timeMeasure =
        (∫ s in Set.Ioc 0 t, β₁ (s, ω) ∂MathFin.ItoIntegralL2.timeMeasure) -
          ∫ s in Set.Ioc 0 t, β₂ (s, ω) ∂MathFin.ItoIntegralL2.timeMeasure := integral_sub hb1 hb2
    rw [← h12']
    exact integral_sub (hb1.sub hb2) hb12
  rw [h_int_sub] at h_sub0
  rw [sub_eq_zero] at h_sub0
  exact h_sub0

theorem wienerItoIntegralProcess_sub_ae {T t : ℝ≥0} (htT : t ≤ T)
    (γ₁ γ₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerItoIntegralProcess T γ₁ t ω - wienerItoIntegralProcess T γ₂ t ω)
      =ᵐ[wienerMeasure] wienerItoIntegralProcess T (γ₁ - γ₂) t := by
  have h1 := wienerItoIntegralProcess_modification T γ₁ htT
  have h2 := wienerItoIntegralProcess_modification T γ₂ htT
  have h12 := wienerItoIntegralProcess_modification T (γ₁ - γ₂) htT
  have hsub : ⇑(wienerItoIntegralAt T t γ₁ - wienerItoIntegralAt T t γ₂) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralAt T t γ₁ ω - wienerItoIntegralAt T t γ₂ ω :=
    Lp.coeFn_sub _ _
  rw [← map_sub] at hsub
  filter_upwards [h1, h2, h12, hsub] with ω hω1 hω2 hω12 hωsub
  rw [hω1, hω2, hω12, ← hωsub]

theorem isStronglyPredictable_init {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₀ : StronglyMeasurable[wienerFiltration 0] Y₀) :
    IsStronglyPredictable wienerFiltration (fun _ ω ↦ Y₀ ω) := by
  refine StronglyAdapted.isStronglyPredictable_of_leftContinuous ?_
    (fun _ _ ↦ continuousWithinAt_const)
  intro t
  exact hY₀.mono (wienerFiltration.mono (zero_le : (0 : ℝ≥0) ≤ t))

theorem memLp_trim_of_ito_process (T : ℝ≥0) {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₀_meas : StronglyMeasurable[wienerFiltration 0] Y₀)
    (hY₀_mem : MemLp Y₀ 2 wienerMeasure)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Y₀ z.2 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  let μT := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μP := (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure
  have hY₀_pred : IsStronglyPredictable wienerFiltration (fun _ ω ↦ Y₀ ω) :=
    isStronglyPredictable_init hY₀_meas
  have hD_pred : IsStronglyPredictable wienerFiltration (wienerDriftProcess T β) :=
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval β
  have hM_pred : IsStronglyPredictable wienerFiltration (wienerItoIntegralProcess T γ) :=
    wienerItoIntegralProcess_predictable T γ
  have hsum_pred : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Y₀ z.2 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) :=
    (hY₀_pred.add hD_pred).add hM_pred
  have hY₀_P : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y₀ z.2) 2 μP :=
    hY₀_mem.comp_snd (μ := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)
  obtain ⟨hS_mem, _⟩ := wienerItoProcess_centered_max_l2 T 0 β γ
  let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ⨆ t : Set.Iic T, |wienerItoProcess T 0 β γ t ω - 0|
  have hS_P : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S z.2) 2 μP :=
    hS_mem.comp_snd (μ := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)
  have h_ae_cont := wienerItoProcess_continuousOn T 0 β γ
  have h_snd := (Measure.quasiMeasurePreserving_snd
    (μ := MathFin.FilteredIto.CommonPredictable.timeMeasureT T) (ν := wienerMeasure)).ae h_ae_cont
  have h_ae_T : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂μP, z.1 ∈ Set.Ioc 0 T := by
    have ht : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T), s ∈ Set.Ioc 0 T :=
      ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst
      (μ := MathFin.FilteredIto.CommonPredictable.timeMeasureT T) (ν := wienerMeasure)).ae ht
  have hDM_pred : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) :=
    hD_pred.add hM_pred
  have hDM_P : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) 2 μP := by
    refine hS_P.mono' (hDM_pred.mono wienerFiltration.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards [h_snd, h_ae_T] with z hcont hzT
    have hzIcc : z.1 ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hzT.2⟩
    have hbdd :
        BddAbove (Set.range (fun t : Set.Iic T ↦ |wienerItoProcess T 0 β γ t z.2 - 0|)) := by
      have himg : ContinuousOn (fun t ↦ |wienerItoProcess T 0 β γ t z.2 - 0|) (Set.Icc 0 T) :=
        (hcont.sub continuousOn_const).abs
      obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image himg)
      refine ⟨M, ?_⟩
      rintro y ⟨t, rfl⟩
      exact hM ⟨t, ⟨zero_le, t.property⟩, rfl⟩
    have hle : |wienerItoProcess T 0 β γ z.1 z.2 - 0| ≤ S z.2 :=
      le_ciSup hbdd ⟨z.1, hzT.2⟩
    have h_eq : wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2 =
        wienerItoProcess T 0 β γ z.1 z.2 - 0 := by
      change wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2 =
        (0 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) - 0
      ring
    rw [Real.norm_eq_abs, h_eq]
    exact hle
  have hsum_P : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      Y₀ z.2 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) 2 μP := by
    have hrw : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Y₀ z.2 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) =
        fun z ↦ Y₀ z.2 +
          (wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) := by
      ext z; ring
    rw [hrw]
    exact hY₀_P.add hDM_P
  change eLpNorm (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      Y₀ z.2 + wienerDriftProcess T β z.1 z.2 + wienerItoIntegralProcess T γ z.1 z.2) 2
      (μP.trim wienerFiltration.predictable_le_prod) < ⊤
  rw [eLpNorm_trim wienerFiltration.predictable_le_prod hsum_pred]
  exact hsum_P.eLpNorm_lt_top

theorem randLipComp2_memLp (T : ℝ≥0) (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    {Ly Lz : ℝ≥0}
    (hf_meas : ∀ y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (Y Z : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun p ↦ f p.1 p.2 (Y p) (Z p)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  let μT := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μP := (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure
  have : IsFiniteMeasure μT := by
    change IsFiniteMeasure (μP.trim wienerFiltration.predictable_le_prod)
    exact isFiniteMeasure_trim wienerFiltration.predictable_le_prod
  have hY_sm : ∀ z₀ : ℝ,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 (Y p) z₀) := by
    intro z₀
    let approx : ℕ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun n p ↦
      ∑ k ∈ Finset.Icc (-((n : ℤ) * (2 : ℤ) ^ n)) ((n : ℤ) * (2 : ℤ) ^ n),
        ({q : ℝ≥0 × C(ℝ≥0, ℝ) | ⌊(2 : ℝ) ^ n * Y q⌋ = k}).indicator
          (fun q ↦ f q.1 q.2 ((k : ℝ) / (2 : ℝ) ^ n) z₀) p
    have h_approx_sm (n : ℕ) : StronglyMeasurable[wienerFiltration.predictable] (approx n) := by
      have h_fn : approx n =
          ∑ k ∈ Finset.Icc (-((n : ℤ) * (2 : ℤ) ^ n)) ((n : ℤ) * (2 : ℤ) ^ n),
            ({q : ℝ≥0 × C(ℝ≥0, ℝ) | ⌊(2 : ℝ) ^ n * Y q⌋ = k}).indicator
              (fun q ↦ f q.1 q.2 ((k : ℝ) / (2 : ℝ) ^ n) z₀) := by
        ext p; simp only [approx, Finset.sum_apply]
      rw [h_fn]
      refine Finset.stronglyMeasurable_sum _ fun k _ ↦ ?_
      have h_set : MeasurableSet[wienerFiltration.predictable]
          {q : ℝ≥0 × C(ℝ≥0, ℝ) | ⌊(2 : ℝ) ^ n * Y q⌋ = k} := by
        have heq : {q : ℝ≥0 × C(ℝ≥0, ℝ) | ⌊(2 : ℝ) ^ n * Y q⌋ = k} =
            (fun q : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (2 : ℝ) ^ n * Y q) ⁻¹'
              Set.Ico (k : ℝ) (k + 1 : ℝ) := by
          ext q; simp [Int.floor_eq_iff]
        rw [heq]
        exact measurableSet_Ico.preimage (measurable_const.mul (Lp.stronglyMeasurable Y).measurable)
      exact (hf_meas ((k : ℝ) / (2 : ℝ) ^ n) z₀).indicator h_set
    have h_tend (p : ℝ≥0 × C(ℝ≥0, ℝ)) :
        Tendsto (fun n ↦ approx n p) atTop (𝓝 (f p.1 p.2 (Y p) z₀)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h_ev : ∀ᶠ n in atTop,
          ‖approx n p - f p.1 p.2 (Y p) z₀‖ ≤ (Ly : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        rw [eventually_atTop]
        refine ⟨⌈|Y p|⌉₊ + 1, fun n hn ↦ ?_⟩
        let k₀ : ℤ := ⌊(2 : ℝ) ^ n * Y p⌋
        have hk₀_mem :
            k₀ ∈ Finset.Icc (-((n : ℤ) * (2 : ℤ) ^ n)) ((n : ℤ) * (2 : ℤ) ^ n) := by
          rw [Finset.mem_Icc]
          have hnR : |Y p| + 1 ≤ (n : ℝ) := by
            have h1 : (⌈|Y p|⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
            linarith [Nat.le_ceil |Y p|]
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hk_le : (k₀ : ℝ) ≤ ((n : ℤ) * (2 : ℤ) ^ n : ℤ) := by
            have h1 : (k₀ : ℝ) ≤ (2 : ℝ) ^ n * Y p := Int.floor_le _
            have h2 : (2 : ℝ) ^ n * Y p ≤ (2 : ℝ) ^ n * |Y p| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) h2n_pos.le
            have h3 : (2 : ℝ) ^ n * |Y p| ≤ (2 : ℝ) ^ n * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) h2n_pos.le
            push_cast
            nlinarith
          have hk_ge : (-((n : ℤ) * (2 : ℤ) ^ n) : ℤ) ≤ (k₀ : ℝ) := by
            have h1 : (2 : ℝ) ^ n * Y p - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
            have h2 : -(2 : ℝ) ^ n * |Y p| ≤ (2 : ℝ) ^ n * Y p := by
              nlinarith [neg_abs_le (Y p), h2n_pos.le]
            have h3 : -(2 : ℝ) ^ n * (n : ℝ) ≤ -(2 : ℝ) ^ n * |Y p| - 1 := by
              have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              nlinarith
            push_cast
            linarith
          exact ⟨by exact_mod_cast hk_ge, by exact_mod_cast hk_le⟩
        have h_approx_eq : approx n p = f p.1 p.2 ((k₀ : ℝ) / (2 : ℝ) ^ n) z₀ := by
          dsimp only [approx]
          rw [Finset.sum_eq_single k₀]
          · simp [k₀]
          · intro k _ hkne
            rw [Set.indicator_of_notMem]
            intro hmem
            exact hkne (Eq.symm hmem)
          · intro hbad; exact False.elim (hbad hk₀_mem)
        rw [h_approx_eq, Real.norm_eq_abs]
        have hlip := hf_lip p.1 p.2 ((k₀ : ℝ) / (2 : ℝ) ^ n) (Y p) z₀ z₀
        have h_diff_y : |((k₀ : ℝ) / (2 : ℝ) ^ n) - Y p| ≤ ((2 : ℝ) ^ n)⁻¹ := by
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h1 : (k₀ : ℝ) ≤ (2 : ℝ) ^ n * Y p := Int.floor_le _
          have h2 : (2 : ℝ) ^ n * Y p - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
          rw [abs_le]
          constructor
          · have h_num : (2 : ℝ) ^ n * Y p - 1 ≤ (k₀ : ℝ) := h2.le
            have h_div : ((2 : ℝ) ^ n * Y p - 1) / (2 : ℝ) ^ n ≤ (k₀ : ℝ) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right h_num h2n_pos.le
            have h_rw : ((2 : ℝ) ^ n * Y p - 1) / (2 : ℝ) ^ n = Y p - ((2 : ℝ) ^ n)⁻¹ := by
              field_simp [h2n_pos.ne']
            linarith
          · have h_div : (k₀ : ℝ) / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n * Y p) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right h1 h2n_pos.le
            have h_rw : ((2 : ℝ) ^ n * Y p) / (2 : ℝ) ^ n = Y p := by
              field_simp [h2n_pos.ne']
            have h_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
            linarith
        have h_sim : |f p.1 p.2 ((k₀ : ℝ) / (2 : ℝ) ^ n) z₀ - f p.1 p.2 (Y p) z₀| ≤
            (Ly : ℝ) * |((k₀ : ℝ) / (2 : ℝ) ^ n) - Y p| := by
          simpa using hlip
        exact h_sim.trans (mul_le_mul_of_nonneg_left h_diff_y Ly.coe_nonneg)
      have h_lim_zero : Tendsto (fun n : ℕ ↦ (Ly : ℝ) * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
        have h_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
            (by norm_num : (1 : ℝ) < 2))
        simpa using (tendsto_const_nhds (x := (Ly : ℝ))).mul h_pow
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev h_lim_zero
    exact stronglyMeasurable_of_tendsto atTop h_approx_sm (tendsto_pi_nhds.mpr h_tend)
  have hY_mem : ∀ z₀ : ℝ, MemLp (fun p ↦ f p.1 p.2 (Y p) z₀) 2 μT := by
    intro z₀
    have hf_z0 : MemLp (fun p ↦ f p.1 p.2 0 z₀) 2 μT := by
      have h_est : ∀ p : ℝ≥0 × C(ℝ≥0, ℝ),
          ‖f p.1 p.2 0 z₀‖ ≤ ‖f p.1 p.2 0 0‖ + (Lz : ℝ) * |z₀| := by
        intro p
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |f p.1 p.2 0 z₀ - f p.1 p.2 0 0| ≤ (Lz : ℝ) * |z₀| := by
          have := hf_lip p.1 p.2 0 0 z₀ 0
          simpa using this
        linarith [abs_sub_abs_le_abs_sub (f p.1 p.2 0 z₀) (f p.1 p.2 0 0)]
      exact (hf0.norm.add (memLp_const ((Lz : ℝ) * |z₀|))).mono'
        (hf_meas 0 z₀).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          dsimp only [Pi.add_apply]
          exact h_est p)
    have h_lip_y : ∀ t ω, LipschitzWith Ly (fun y ↦ f t ω y z₀) := by
      intro t ω
      rw [lipschitzWith_iff_dist_le_mul]
      intro y₁ y₂
      rw [Real.dist_eq, Real.dist_eq]
      simpa using hf_lip t ω y₁ y₂ z₀ z₀
    exact randLipComp_memLp T ContinuousMap.measurable_eval (fun t ω y ↦ f t ω y z₀)
      (fun y ↦ hf_meas y z₀) h_lip_y hf_z0 Y
  have h_lip_z : ∀ t ω, LipschitzWith Lz (fun z ↦ f t ω (Y (t, ω)) z) := by
    intro t ω
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hf_lip t ω (Y (t, ω)) (Y (t, ω)) z₁ z₂
  exact randLipComp_memLp T ContinuousMap.measurable_eval (fun t ω z ↦ f t ω (Y (t, ω)) z)
    hY_sm h_lip_z (hY_mem 0) Z

/-! ### 2. BSDE Solution Specification and Exponential Itô Identity -/

/-- A strong predictable `L²` solution `(Y, Z, β, Y₀)` to the backward stochastic differential
equation `Y_t = ξ + ∫_t^T f(s, Y_s, Z_s) ds - ∫_t^T Z_s dW_s` on `[0, T]`. -/
structure IsWienerBSDESolution (T : ℝ≥0)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ) (ξ : C(ℝ≥0, ℝ) → ℝ)
    (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (Z β : PredictableL2 wienerMeasure wienerFiltration T)
    (Y₀ : C(ℝ≥0, ℝ) → ℝ) : Prop where
  init_meas : StronglyMeasurable[wienerFiltration 0] Y₀
  init_memLp : MemLp Y₀ 2 wienerMeasure
  process_eq : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
    Y t ω = Y₀ ω - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω
  driver_ae : ⇑β =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration] fun z ↦ f z.1 z.2 (Y z.1 z.2) (Z z)
  terminal_ae : Y T =ᵐ[wienerMeasure] ξ

/-- Backward integral equation on every subinterval `[t, T]` (`t ≤ T`) for a BSDE solution. -/
theorem IsWienerBSDESolution.backward_eq {T t : ℝ≥0} (htT : t ≤ T)
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ} (hsol : IsWienerBSDESolution T f ξ Y Z β Y₀) :
    (fun ω ↦ Y t ω) =ᵐ[wienerMeasure] fun ω ↦
      ξ ω + (∫ s in Set.Ioc t T, β (s, ω) ∂brownianTimeMeasure) -
        (wienerItoIntegralProcess T Z T ω - wienerItoIntegralProcess T Z t ω) := by
  have hDt := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β htT
  have hDT := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β le_rfl
  have hβ_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
  filter_upwards [hsol.process_eq, hsol.terminal_ae, hDt, hDT, hβ_slice] with
    ω hω hT hdt hdT hbω
  have ht_eq := hω t htT
  have hT_eq := hω T le_rfl
  have h_split : (∫ s in Set.Ioc 0 T, β (s, ω) ∂brownianTimeMeasure) =
      (∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc t T, β (s, ω) ∂brownianTimeMeasure) := by
    have hI : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 T) brownianTimeMeasure := by
      dsimp only [IntegrableOn]; rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T le_rfl]
      exact hbω.restrict
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) htT]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl t)) measurableSet_Ioc
      (hI.mono_set (Set.Ioc_subset_Ioc_right htT))
      (hI.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))
  have hDt' : wienerDriftProcess T β t ω = ∫ s in Set.Ioc 0 t, β (s, ω) ∂brownianTimeMeasure :=
    hdt
  have hDT' : wienerDriftProcess T β T ω = ∫ s in Set.Ioc 0 T, β (s, ω) ∂brownianTimeMeasure :=
    hdT
  rw [← hT, hT_eq, ht_eq, hDT', hDt', h_split]
  ring

/-- Brownian martingale representation property on `[0, T]` in `L²(wienerMeasure)`. -/
def HasMartingaleRepresentation (T : ℝ≥0) : Prop :=
  ∀ F : C(ℝ≥0, ℝ) → ℝ, StronglyMeasurable[wienerFiltration T] F → MemLp F 2 wienerMeasure →
    ∃ (Y₀ : C(ℝ≥0, ℝ) → ℝ) (Z : PredictableL2 wienerMeasure wienerFiltration T),
      StronglyMeasurable[wienerFiltration 0] Y₀ ∧ MemLp Y₀ 2 wienerMeasure ∧
      F =ᵐ[wienerMeasure] fun ω ↦ Y₀ ω + wienerItoIntegral T Z ω

/-- Subinterval `[t, T]` `L²` Itô identity for the difference of two backward Itô processes
`Y_i t ω = Y_{i0} ω - wienerDriftProcess T β_i t ω + wienerItoIntegralProcess T Z_i t ω`. -/
theorem bsde_diff_subinterval_identity {T t : ℝ≥0} (htT : t ≤ T)
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₁₀_meas : StronglyMeasurable[wienerFiltration 0] Y₁₀)
    (hY₂₀_meas : StronglyMeasurable[wienerFiltration 0] Y₂₀)
    (hY₁₀_mem : MemLp Y₁₀ 2 wienerMeasure) (hY₂₀_mem : MemLp Y₂₀ 2 wienerMeasure)
    (β₁ β₂ Z₁ Z₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    let Y₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
    let Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
    (∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc t T, (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure =
      (∫ ω, (Y₁ T ω - Y₂ T ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc t T,
          (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure)
          ∂brownianTimeMeasure := by
  intro Y₁ Y₂
  let ΔY₀ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Y₁₀ ω - Y₂₀ ω
  let Δβ := β₁ - β₂
  let ΔZ := Z₁ - Z₂
  let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    ΔY₀ ω + wienerDriftProcess T (-Δβ) s ω + wienerItoIntegralProcess T ΔZ s ω
  have hΔX_eq {s : ℝ≥0} (hsT : s ≤ T) :
      (fun ω ↦ Y₁ s ω - Y₂ s ω) =ᵐ[wienerMeasure] ΔX s := by
    have hDsub := wienerDriftProcess_sub_ae hsT β₁ β₂
    have hDneg := wienerDriftProcess_neg_ae hsT Δβ
    have hMsub := wienerItoIntegralProcess_sub_ae hsT Z₁ Z₂
    filter_upwards [hDsub, hDneg, hMsub] with ω hd1 hd2 hm
    have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
        wienerDriftProcess T Δβ s ω := hd1
    have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
    have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
        wienerItoIntegralProcess T ΔZ s ω := hm
    dsimp only [Y₁, Y₂, ΔX, ΔY₀]
    linarith
  have h_prod := wienerItoProduct_expected_subinterval htT le_rfl
    (hY₁₀_meas.sub hY₂₀_meas) (hY₁₀_meas.sub hY₂₀_meas)
    (hY₁₀_mem.sub hY₂₀_mem) (hY₁₀_mem.sub hY₂₀_mem) (-Δβ) (-Δβ) ΔZ ΔZ
  dsimp only at h_prod
  have h1_int : (∫ ω, (Y₁ T ω - Y₂ T ω) ^ 2 ∂wienerMeasure) =
      ∫ ω, ΔX T ω * ΔX T ω ∂wienerMeasure :=
    integral_congr_ae ((hΔX_eq le_rfl).mono fun ω h ↦ by dsimp only at h ⊢; rw [h, sq])
  have h2_int : (∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure) =
      ∫ ω, ΔX t ω * ΔX t ω ∂wienerMeasure :=
    integral_congr_ae ((hΔX_eq htT).mono fun ω h ↦ by dsimp only at h ⊢; rw [h, sq])
  have hLHS : (∫ ω, (Y₁ T ω - Y₂ T ω) ^ 2 ∂wienerMeasure) -
        (∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure) =
      (∫ ω, ΔX T ω * ΔX T ω ∂wienerMeasure) - (∫ ω, ΔX t ω * ΔX t ω ∂wienerMeasure) := by
    rw [h1_int, h2_int]
  change (∫ ω, ΔX T ω * ΔX T ω ∂wienerMeasure) - (∫ ω, ΔX t ω * ΔX t ω ∂wienerMeasure) = _ at h_prod
  rw [← hLHS] at h_prod
  have h_neg_ae : ⇑(-Δβ) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦ -(Δβ z) := Lp.coeFn_neg Δβ
  have h_neg_prod : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
      ∀ᵐ ω ∂wienerMeasure, (-Δβ) (s, ω) = -(Δβ (s, ω)) :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_trim wienerFiltration.predictable_le_prod h_neg_ae)
  let μs := brownianTimeMeasure.restrict (Set.Ioc t T)
  have hfin_s : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_int_z : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ΔZ z ^ 2) (μs.prod wienerMeasure) :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp ΔZ)).integrable_sq.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
        le_rfl) le_rfl)
  have hΔX_trim : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ΔX z.1 z.2) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) :=
    memLp_trim_of_ito_process T (hY₁₀_meas.sub hY₂₀_meas) (hY₁₀_mem.sub hY₂₀_mem) (-Δβ) ΔZ
  have h_int_xy : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * ΔX z.1 z.2 * Δβ z)
      (μs.prod wienerMeasure) := by
    have h1 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hΔX_trim
    have h2 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
    exact ((h1.integrable_mul h2).const_mul 2).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
        le_rfl) le_rfl) |>.congr (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply]; ring)
  have h_int_neg : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * ΔX z.1 z.2 * (-Δβ) z + ΔZ z ^ 2)
      (μs.prod wienerMeasure) := by
    have h1 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hΔX_trim
    have h2 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (-Δβ))
    exact (((h1.integrable_mul h2).const_mul 2).add
      (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (Lp.memLp ΔZ)).integrable_sq).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))
        le_rfl) le_rfl) |>.congr
          (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
  have h_int_y_left : Integrable (fun s ↦ ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure)
      μs := by
    refine h_int_xy.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_congr_ae ((hΔX_eq hs.2).symm.mono fun ω h ↦ by dsimp only at h ⊢; rw [h])
  have h_rhs_eq : ∫ s in Set.Ioc t T, (∫ ω, ΔX s ω * (-Δβ) (s, ω) +
        ΔX s ω * (-Δβ) (s, ω) + ΔZ (s, ω) * ΔZ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure =
      (∫ s in Set.Ioc t T, (∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) -
      ∫ s in Set.Ioc t T, (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure)
        ∂brownianTimeMeasure := by
    have h_diff_slice : ∀ᵐ s ∂μs,
        (∫ ω, ΔX s ω * (-Δβ) (s, ω) + ΔX s ω * (-Δβ) (s, ω) + ΔZ (s, ω) * ΔZ (s, ω)
          ∂wienerMeasure) =
        (∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) -
          ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure := by
      have h_slice_prod : ∀ᵐ s ∂μs,
          (∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) -
              (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure) =
            ∫ ω, ΔZ (s, ω) ^ 2 - 2 * ΔX s ω * Δβ (s, ω) ∂wienerMeasure := by
        have hiz := h_int_z.prod_right_ae
        have hixy := h_int_xy.prod_right_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hiz, hixy] with s hs hzs hxys
        have hsT : s ≤ T := hs.2
        have h_y : (fun ω ↦ 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω)) =ᵐ[wienerMeasure]
            fun ω ↦ 2 * ΔX s ω * Δβ (s, ω) :=
          (hΔX_eq hsT).mono fun ω h ↦ by dsimp only at h ⊢; rw [h]
        rw [integral_congr_ae h_y, ← integral_sub hzs hxys]
      have h_slice_neg : ∀ᵐ s ∂μs,
          (∫ ω, ΔX s ω * (-Δβ) (s, ω) + ΔX s ω * (-Δβ) (s, ω) + ΔZ (s, ω) * ΔZ (s, ω)
            ∂wienerMeasure) =
          ∫ ω, ΔZ (s, ω) ^ 2 - 2 * ΔX s ω * Δβ (s, ω) ∂wienerMeasure := by
        have h_neg_s : ∀ᵐ s ∂μs, ∀ᵐ ω ∂wienerMeasure, (-Δβ) (s, ω) = -(Δβ (s, ω)) := by
          have h1 := (ae_restrict_iff' measurableSet_Ioc).mp h_neg_prod
          exact (ae_restrict_iff' measurableSet_Ioc).mpr
            (h1.mono fun s hs hs2 ↦ hs ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ t) hs2.1, hs2.2⟩)
        filter_upwards [h_neg_s] with s hs
        refine integral_congr_ae (hs.mono fun ω hω ↦ ?_)
        dsimp only at hω ⊢; rw [hω]; ring
      filter_upwards [h_slice_prod, h_slice_neg] with s hp hn
      exact hn.trans hp.symm
    have h_lhs_sub : (∫ s in Set.Ioc t T,
          (∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) -
        (∫ s in Set.Ioc t T,
          (∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc t T, ((∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) -
          ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * Δβ (s, ω) ∂wienerMeasure) ∂brownianTimeMeasure := by
      have h1 : Integrable (fun s ↦ ∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure) μs :=
        h_int_z.integral_prod_left
      exact (integral_sub h1 h_int_y_left).symm
    rw [setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp h_diff_slice), h_lhs_sub]
  change (∫ ω, (Y₁ T ω - Y₂ T ω) ^ 2 ∂wienerMeasure) -
      (∫ ω, (Y₁ t ω - Y₂ t ω) ^ 2 ∂wienerMeasure) =
    ∫ r in Set.Ioc t T, ∫ ω, ΔX r ω * (-Δβ) (r, ω) + ΔX r ω * (-Δβ) (r, ω) +
      ΔZ (r, ω) * ΔZ (r, ω) ∂wienerMeasure ∂brownianTimeMeasure at h_prod
  rw [h_rhs_eq] at h_prod
  linarith

/-- Exact exponentially weighted `L²` Itô identity for any two backward Itô processes on `[0, T]`.
For every `γ > 0`, integrating `γ e^{γ t}` over `(0, T]` and adding the `t = 0` identity turns
the subinterval equation into a global identity canceling `(e^{γ s} - 1) + 1 = e^{γ s}`. -/
theorem bsde_exponential_identity {T : ℝ≥0} {γ : ℝ} (hγ : 0 < γ)
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₁₀_meas : StronglyMeasurable[wienerFiltration 0] Y₁₀)
    (hY₂₀_meas : StronglyMeasurable[wienerFiltration 0] Y₂₀)
    (hY₁₀_mem : MemLp Y₁₀ 2 wienerMeasure) (hY₂₀_mem : MemLp Y₂₀ 2 wienerMeasure)
    (β₁ β₂ Z₁ Z₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    let Y₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
    let Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
    let φ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure
    let ψ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure
    let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure
    φ 0 + (∫ t in Set.Ioc 0 T, γ * Real.exp (γ * (t : ℝ)) * φ t ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) =
      Real.exp (γ * (T : ℝ)) * φ T +
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * g s ∂brownianTimeMeasure := by
  intro Y₁ Y₂ φ ψ g
  let ΔY₀ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Y₁₀ ω - Y₂₀ ω
  let Δβ := β₁ - β₂
  let ΔZ := Z₁ - Z₂
  let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    ΔY₀ ω + wienerDriftProcess T (-Δβ) s ω + wienerItoIntegralProcess T ΔZ s ω
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have h_sub_id (t : ℝ≥0) (htT : t ≤ T) :=
    bsde_diff_subinterval_identity htT hY₁₀_meas hY₂₀_meas hY₁₀_mem hY₂₀_mem β₁ β₂ Z₁ Z₂
  have h_id0 := h_sub_id 0 (zero_le : (0 : ℝ≥0) ≤ T)
  -- Express `φ, ψ, g` in terms of `ΔX` so integrability follows from `memLp_trim_of_ito_process`
  have hΔX_eq {s : ℝ≥0} (hsT : s ≤ T) : (fun ω ↦ Y₁ s ω - Y₂ s ω) =ᵐ[wienerMeasure] ΔX s := by
    have hDsub := wienerDriftProcess_sub_ae hsT β₁ β₂
    have hDneg := wienerDriftProcess_neg_ae hsT Δβ
    have hMsub := wienerItoIntegralProcess_sub_ae hsT Z₁ Z₂
    filter_upwards [hDsub, hDneg, hMsub] with ω hd1 hd2 hm
    have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
        wienerDriftProcess T Δβ s ω := hd1
    have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
    have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
        wienerItoIntegralProcess T ΔZ s ω := hm
    dsimp only [Y₁, Y₂, ΔX, ΔY₀]
    linarith
  have hΔX_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T (hY₁₀_meas.sub hY₂₀_meas) (hY₁₀_mem.sub hY₂₀_mem) (-Δβ) ΔZ)
  have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp ΔZ)
  have hφ_int : Integrable φ μT := by
    have hcon : (fun s ↦ ∫ ω, ΔX s ω ^ 2 ∂wienerMeasure) =ᵐ[μT] φ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact integral_congr_ae ((hΔX_eq hs.2).symm.mono fun ω h ↦ by simp [h, sq])
    exact hΔX_mem.integrable_sq.integral_prod_left.congr hcon
  have hψ_int : Integrable ψ μT := hΔZ_mem.integrable_sq.integral_prod_left
  have hg_int : Integrable g μT := by
    have h2_raw : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        2 * (((Y₁₀ - Y₂₀) z.2 + wienerDriftProcess T (-Δβ) z.1 z.2 +
          wienerItoIntegralProcess T ΔZ z.1 z.2) * Δβ z)) (μT.prod wienerMeasure) :=
      (hΔX_mem.integrable_mul hΔβ_mem).const_mul 2
    have h2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * ΔX z.1 z.2 * Δβ z)
        (μT.prod wienerMeasure) := by
      refine h2_raw.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [ΔX, ΔY₀]; simp [mul_assoc]
    have hcon : (fun s ↦ ∫ ω, 2 * ΔX s ω * Δβ (s, ω) ∂wienerMeasure) =ᵐ[μT] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine integral_congr_ae ((hΔX_eq hs.2).symm.mono fun ω h ↦ ?_)
      dsimp only [Δβ]; simp [h]
    exact h2.integral_prod_left.congr hcon
  -- Helper Fubini identity for `h ∈ {ψ, g}` on `Ioc 0 T × Ioc 0 T`
  have h_fubini (h : ℝ≥0 → ℝ) (hh_int : Integrable h μT) :
      (∫ t in Set.Ioc 0 T, γ * Real.exp (γ * (t : ℝ)) *
        (∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * h s ∂brownianTimeMeasure := by
    let w : ℝ≥0 → ℝ := fun t ↦ γ * Real.exp (γ * (t : ℝ))
    let K : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ if p.1 < p.2 then w p.1 * h p.2 else 0
    have hw_cont : Continuous w :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtype_val))
    have hK_meas : AEStronglyMeasurable K (μT.prod μT) := by
      have hset : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact ((hw_cont.comp continuous_fst).aestronglyMeasurable.mul
        hh_int.aestronglyMeasurable.comp_snd).indicator hset |>.congr
        (ae_of_all _ fun p ↦ by simp [K, Set.indicator])
    have hK_int : Integrable K (μT.prod μT) := by
      have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (γ * Real.exp (γ * (T : ℝ))) * |h p.2|)
          (μT.prod μT) :=
        (hh_int.abs.comp_snd (μ := μT)).const_mul _
      refine hdom.mono' hK_meas ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT) (ν := μT)).ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp1
      dsimp only [K]
      split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_mul]
        have hw_le : |w p.1| ≤ γ * Real.exp (γ * (T : ℝ)) := by
          dsimp only [w]
          rw [abs_of_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp1.2) hγ.le)) hγ.le
        exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le) (abs_nonneg _)
    have h1 : (∫ t in Set.Ioc 0 T, w t * (∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure)
          ∂brownianTimeMeasure) =
        ∫ t in Set.Ioc 0 T, (∫ s in Set.Ioc 0 T, K (t, s) ∂brownianTimeMeasure)
          ∂brownianTimeMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have h_eq : ∀ᵐ s ∂μT, K (t, s) = (Set.Ioc t T).indicator (fun s ↦ w t * h s) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hts : t < s
        · have hm : s ∈ Set.Ioc t T := ⟨hts, hs.2⟩
          simp [K, hts, hm]
        · simp [K, hts, Set.mem_Ioc]
      change w t * (∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) = ∫ s, K (t, s) ∂μT
      have h_sub_ioc : Set.Ioc t T ⊆ Set.Ioc 0 T :=
        Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)
      rw [integral_congr_ae h_eq, integral_indicator measurableSet_Ioc,
        show μT.restrict (Set.Ioc t T) = brownianTimeMeasure.restrict (Set.Ioc t T) by
          dsimp only [μT]
          rw [MathFin.FilteredIto.CommonPredictable.timeMeasureT,
            Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr h_sub_ioc],
        integral_const_mul]
    have h2 : (∫ s in Set.Ioc 0 T, (∫ t in Set.Ioc 0 T, K (t, s) ∂brownianTimeMeasure)
          ∂brownianTimeMeasure) =
        ∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * h s ∂brownianTimeMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h_eq : ∀ᵐ t ∂μT, K (t, s) = (Set.Ioo (0 : ℝ≥0) s).indicator (fun t ↦ w t * h s) t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t < s
        · have hm : t ∈ Set.Ioo (0 : ℝ≥0) s := ⟨ht.1, hts⟩
          simp [K, hts, hm]
        · simp [K, hts, Set.mem_Ioo]
      change (∫ t, K (t, s) ∂μT) = (Real.exp (γ * (s : ℝ)) - 1) * h s
      have h_sub_ioo : Set.Ioo (0 : ℝ≥0) s ⊆ Set.Ioc 0 T := by
        intro r hr; exact ⟨hr.1, hr.2.le.trans hs.2⟩
      rw [integral_congr_ae h_eq, integral_indicator measurableSet_Ioo,
        show μT.restrict (Set.Ioo (0 : ℝ≥0) s) =
            brownianTimeMeasure.restrict (Set.Ioo (0 : ℝ≥0) s) by
          dsimp only [μT]
          rw [MathFin.FilteredIto.CommonPredictable.timeMeasureT,
            Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr h_sub_ioo],
        integral_mul_const, timeMeasure_Ioo_integral_exp γ s]
    rw [h1]
    calc ∫ t in Set.Ioc 0 T, (∫ s in Set.Ioc 0 T, K (t, s) ∂brownianTimeMeasure)
          ∂brownianTimeMeasure
        = ∫ p : ℝ≥0 × ℝ≥0, K p ∂(μT.prod μT) := (integral_prod K hK_int).symm
      _ = ∫ s in Set.Ioc 0 T, (∫ t in Set.Ioc 0 T, K (t, s) ∂brownianTimeMeasure)
          ∂brownianTimeMeasure := integral_prod_symm K hK_int
      _ = _ := h2
  -- Combine `h_id0` and weighted `∫ t in Ioc 0 T, w t * (h_sub_id t ht.2)`
  let w : ℝ≥0 → ℝ := fun t ↦ γ * Real.exp (γ * (t : ℝ))
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val))
  have hw_int : Integrable w μT :=
    (integrable_const (γ * Real.exp (γ * (T : ℝ)))).mono' hw_cont.aestronglyMeasurable
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ by
        dsimp only [w]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hγ.le)) hγ.le)
  have hφ_w_int : Integrable (fun t ↦ w t * φ t) μT :=
    hφ_int.bdd_mul hw_cont.aestronglyMeasurable
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ by
        dsimp only [w]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hγ.le)) hγ.le)
  have h_w_tail_int (h : ℝ≥0 → ℝ) (hh_int : Integrable h μT) :
      Integrable (fun t ↦ w t * ∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) μT := by
    have h_dom : Integrable (fun _t : ℝ≥0 ↦ (γ * Real.exp (γ * (T : ℝ))) *
        ∫ s in Set.Ioc 0 T, |h s| ∂brownianTimeMeasure) μT := integrable_const _
    have h_sm : AEStronglyMeasurable (fun t ↦ w t * ∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure)
        μT := by
      have h_int_meas : AEStronglyMeasurable
          (fun t ↦ ∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) μT := by
        have h_eq : (fun t ↦ ∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) =ᵐ[μT]
            fun t ↦ ∫ s in Set.Ioc 0 T, (if t < s then h s else 0) ∂brownianTimeMeasure := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have h_ind : ∀ᵐ s ∂μT, (if t < s then h s else 0) = (Set.Ioc t T).indicator h s := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            by_cases hts : t < s
            · simp [hts, Set.mem_Ioc, hs.2]
            · simp [hts, Set.mem_Ioc]
          change (∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure) =
            ∫ s, (if t < s then h s else 0) ∂μT
          rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioc,
            show μT.restrict (Set.Ioc t T) = brownianTimeMeasure.restrict (Set.Ioc t T) by
              dsimp only [μT]
              rw [MathFin.FilteredIto.CommonPredictable.timeMeasureT,
                Measure.restrict_restrict measurableSet_Ioc,
                Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t))]]
        refine AEStronglyMeasurable.congr ?_ h_eq.symm
        have h_joint : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ if p.1 < p.2 then h p.2 else 0)
            (μT.prod μT) := by
          have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ if p.1 < p.2 then h p.2 else 0)
              (μT.prod μT) :=
            ((hh_int.aestronglyMeasurable.comp_snd).indicator
              (measurableSet_lt measurable_fst measurable_snd)).congr
              (ae_of_all _ fun p ↦ by simp [Set.indicator])
          exact (hh_int.abs.comp_snd (μ := μT)).mono' hmeas (ae_of_all _ fun p ↦ by
            split_ifs <;> simp [Real.norm_eq_abs])
        exact h_joint.integral_prod_left.aestronglyMeasurable
      exact hw_cont.aestronglyMeasurable.mul h_int_meas
    refine h_dom.mono' h_sm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hw_le : |w t| ≤ γ * Real.exp (γ * (T : ℝ)) := by
      dsimp only [w]
      rw [abs_of_nonneg (mul_nonneg hγ.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) hγ.le)) hγ.le
    have hi_le : |∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure| ≤
        ∫ s in Set.Ioc 0 T, |h s| ∂brownianTimeMeasure := by
      calc |∫ s in Set.Ioc t T, h s ∂brownianTimeMeasure|
          ≤ ∫ s in Set.Ioc t T, |h s| ∂brownianTimeMeasure := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc t T)) h
        _ ≤ ∫ s in Set.Ioc 0 T, |h s| ∂brownianTimeMeasure :=
            setIntegral_mono_set hh_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)).eventuallyLE
    exact mul_le_mul hw_le hi_le (abs_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  have hψ_w_int := h_w_tail_int ψ hψ_int
  have hg_w_int := h_w_tail_int g hg_int
  have h_weighted_eq :
      (∫ t in Set.Ioc 0 T, w t * φ t ∂brownianTimeMeasure) +
        (∫ t in Set.Ioc 0 T, w t * (∫ s in Set.Ioc t T, ψ s ∂brownianTimeMeasure)
          ∂brownianTimeMeasure) =
      (∫ t in Set.Ioc 0 T, w t * φ T ∂brownianTimeMeasure) +
        ∫ t in Set.Ioc 0 T, w t * (∫ s in Set.Ioc t T, g s ∂brownianTimeMeasure)
          ∂brownianTimeMeasure := by
    change (∫ t, w t * φ t ∂μT) + (∫ t, w t * ∫ s in Set.Ioc t T, ψ s ∂brownianTimeMeasure ∂μT) =
      (∫ t, w t * φ T ∂μT) + ∫ t, w t * ∫ s in Set.Ioc t T, g s ∂brownianTimeMeasure ∂μT
    rw [← integral_add hφ_w_int hψ_w_int, ← integral_add (hw_int.mul_const (φ T)) hg_w_int]
    refine integral_congr_ae (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ ?_)
    have hid := h_sub_id t ht.2
    linear_combination w t * hid
  have h_exp_sm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))) μT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe) :
      Continuous fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))).aestronglyMeasurable
  have hψ_e_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * ψ s) μT :=
    hψ_int.bdd_mul h_exp_sm
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ.le))
  have hg_e_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * g s) μT :=
    hg_int.bdd_mul h_exp_sm
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ.le))
  rw [h_fubini ψ hψ_int, h_fubini g hg_int, integral_mul_const, timeMeasure_Ioc_integral_exp]
    at h_weighted_eq
  have h_sum_eq :
      (φ 0 + ∫ s in Set.Ioc 0 T, ψ s ∂brownianTimeMeasure) +
        ((∫ t in Set.Ioc 0 T, w t * φ t ∂brownianTimeMeasure) +
          ∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * ψ s ∂brownianTimeMeasure) =
      (φ T + ∫ s in Set.Ioc 0 T, g s ∂brownianTimeMeasure) +
        ((Real.exp (γ * (T : ℝ)) - 1) * φ T +
          ∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * g s ∂brownianTimeMeasure) := by
    rw [h_id0, h_weighted_eq]
  have hψ_combine : (∫ s in Set.Ioc 0 T, ψ s ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * ψ s ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure := by
    change (∫ s, ψ s ∂μT) + (∫ s, (Real.exp (γ * (s : ℝ)) - 1) * ψ s ∂μT) =
      ∫ s, Real.exp (γ * (s : ℝ)) * ψ s ∂μT
    rw [← integral_add hψ_int
      ((hψ_e_int.sub hψ_int).congr (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring))]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  have hg_combine : (∫ s in Set.Ioc 0 T, g s ∂brownianTimeMeasure) +
        (∫ s in Set.Ioc 0 T, (Real.exp (γ * (s : ℝ)) - 1) * g s ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * g s ∂brownianTimeMeasure := by
    change (∫ s, g s ∂μT) + (∫ s, (Real.exp (γ * (s : ℝ)) - 1) * g s ∂μT) =
      ∫ s, Real.exp (γ * (s : ℝ)) * g s ∂μT
    rw [← integral_add hg_int
      ((hg_e_int.sub hg_int).congr (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring))]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  have hw_eq : (∫ t in Set.Ioc 0 T, w t * φ t ∂brownianTimeMeasure) =
      ∫ t in Set.Ioc 0 T, γ * Real.exp (γ * (t : ℝ)) * φ t ∂brownianTimeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ rfl
  have hφT : φ T + (Real.exp (γ * (T : ℝ)) - 1) * φ T = Real.exp (γ * (T : ℝ)) * φ T := by ring
  rw [hw_eq] at h_sum_eq
  linarith [h_sum_eq, hψ_combine, hg_combine, hφT]

/-- The drift process vanishes almost surely at `t = 0`. -/
theorem wienerDriftProcess_at_zero_ae {T : ℝ≥0}
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun ω ↦ wienerDriftProcess T β 0 ω) =ᵐ[wienerMeasure] 0 := by
  have h := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β (zero_le : (0 : ℝ≥0) ≤ T)
  filter_upwards [h] with ω hω
  change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
    T ContinuousMap.measurable_eval β 0 ω = 0
  rw [hω, Set.Ioc_self, setIntegral_empty]

end OptimizationDynamics.OptimalControl.Stochastic
