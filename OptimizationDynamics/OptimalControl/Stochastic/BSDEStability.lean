/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance

/-!
# BSDE Stability and Uniqueness (`16.15`)

This module proves exponential `L²` a priori estimates, stability, and uniqueness for Lipschitz
backward stochastic differential equations on `[0, T]`:

* `bsde_exponential_bound`: general exponentially weighted `L²` energy bound for differences of
  backward Itô processes.
* `bsde_weighted_stability_le` and `bsde_stability_le`: weighted and unweighted `L²` stability
  estimates for Lipschitz BSDEs.
* `bsde_uniqueness_of_lipschitz`: pathwise uniqueness of `IsWienerBSDESolution`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

private theorem bsde_pointwise_cross_le (Ly Lz : ℝ≥0) (x z d w : ℝ)
    (hw : |w| ≤ (Ly : ℝ) * |x| + (Lz : ℝ) * |z| + |d|) :
    2 * x * w ≤
      (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * x ^ 2 + (1 / 2 : ℝ) * z ^ 2 + d ^ 2 := by
  have h1 : 2 * x * w ≤ 2 * |x| * |w| := by
    calc 2 * x * w ≤ |2 * x * w| := le_abs_self _
      _ = 2 * |x| * |w| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : 2 * |x| * |w| ≤ 2 * (Ly : ℝ) * |x| ^ 2 + 2 * (Lz : ℝ) * |x| * |z| +
      2 * |x| * |d| := by nlinarith [abs_nonneg x, hw]
  have h3 : 2 * (Lz : ℝ) * |x| * |z| ≤ 2 * (Lz : ℝ) ^ 2 * x ^ 2 + (1 / 2 : ℝ) * z ^ 2 := by
    have hsq := sq_nonneg (2 * (Lz : ℝ) * |x| - |z|)
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith
  have h4 : 2 * |x| * |d| ≤ x ^ 2 + d ^ 2 := by
    have hsq := sq_nonneg (|x| - |d|)
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have hd2 : |d| ^ 2 = d ^ 2 := sq_abs d
    nlinarith
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [hx2] at h2
  have hexp : (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * x ^ 2 =
      2 * (Ly : ℝ) * x ^ 2 + 2 * (Lz : ℝ) ^ 2 * x ^ 2 + x ^ 2 := by ring
  linarith

/-- General exponentially weighted `L²` a priori bound for differences of backward Itô processes
under a pointwise-in-time upper bound on the cross term `g s`. -/
theorem bsde_exponential_bound {T : ℝ≥0} {γ α θ : ℝ} (hγ : 0 < γ)
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (hY₁₀_meas : StronglyMeasurable[wienerFiltration 0] Y₁₀)
    (hY₂₀_meas : StronglyMeasurable[wienerFiltration 0] Y₂₀)
    (hY₁₀_mem : MemLp Y₁₀ 2 wienerMeasure) (hY₂₀_mem : MemLp Y₂₀ 2 wienerMeasure)
    (β₁ β₂ Z₁ Z₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (r : ℝ≥0 → ℝ) (hr_int : Integrable r (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    (hr_bound : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
      ∫ ω, 2 * ((Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω) -
          (Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω)) *
        (β₁ - β₂) (s, ω) ∂wienerMeasure ≤
        α * ∫ ω, ((Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω) -
          (Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω)) ^ 2
          ∂wienerMeasure +
        θ * ∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure + r s) :
    let Y₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
    let Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
    let φ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure
    let ψ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure
    φ 0 + (γ - α) * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure) +
        (1 - θ) * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) ≤
      Real.exp (γ * (T : ℝ)) * φ T +
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure := by
  intro Y₁ Y₂ φ ψ
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure
  have hid := bsde_exponential_identity hγ hY₁₀_meas hY₂₀_meas hY₁₀_mem hY₂₀_mem β₁ β₂ Z₁ Z₂
  dsimp only at hid
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let Δβ := β₁ - β₂
  let ΔZ := Z₁ - Z₂
  let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    (Y₁₀ ω - Y₂₀ ω) + wienerDriftProcess T (-Δβ) s ω + wienerItoIntegralProcess T ΔZ s ω
  have hΔX_eq {s : ℝ≥0} (hsT : s ≤ T) : (fun ω ↦ Y₁ s ω - Y₂ s ω) =ᵐ[wienerMeasure] ΔX s := by
    filter_upwards [wienerDriftProcess_sub_ae hsT β₁ β₂, wienerDriftProcess_neg_ae hsT Δβ,
      wienerItoIntegralProcess_sub_ae hsT Z₁ Z₂] with ω hd1 hd2 hm
    have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
        wienerDriftProcess T Δβ s ω := hd1
    have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
    have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
        wienerItoIntegralProcess T ΔZ s ω := hm
    dsimp only [Y₁, Y₂, ΔX]; linarith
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
    have h2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * ΔX z.1 z.2 * Δβ z)
        (μT.prod wienerMeasure) :=
      ((hΔX_mem.integrable_mul hΔβ_mem).const_mul 2).congr
        (ae_of_all _ fun z ↦ by dsimp only [ΔX, Pi.mul_apply, Pi.sub_apply]; ring)
    have hcon : (fun s ↦ ∫ ω, 2 * ΔX s ω * Δβ (s, ω) ∂wienerMeasure) =ᵐ[μT] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine integral_congr_ae ((hΔX_eq hs.2).symm.mono fun ω h ↦ ?_)
      dsimp only [Δβ]; simp [h]
    exact h2.integral_prod_left.congr hcon
  have h_exp_sm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))) μT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe) :
      Continuous fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))).aestronglyMeasurable
  have h_exp_mul (h : ℝ≥0 → ℝ) (hh : Integrable h μT) :
      Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * h s) μT :=
    hh.bdd_mul h_exp_sm (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ.le))
  have hφ_e := h_exp_mul φ hφ_int
  have hψ_e := h_exp_mul ψ hψ_int
  have hg_e := h_exp_mul g hg_int
  have hr_e := h_exp_mul r hr_int
  have h_ab_int : Integrable (fun s : ℝ≥0 ↦
      α * (Real.exp (γ * (s : ℝ)) * φ s) + θ * (Real.exp (γ * (s : ℝ)) * ψ s)) μT :=
    ((hφ_e.const_mul α).add (hψ_e.const_mul θ)).congr (ae_of_all _ fun _ ↦ rfl)
  have h_rhs_int : Integrable (fun s : ℝ≥0 ↦
      (α * (Real.exp (γ * (s : ℝ)) * φ s) + θ * (Real.exp (γ * (s : ℝ)) * ψ s)) +
        Real.exp (γ * (s : ℝ)) * r s) μT :=
    (h_ab_int.add hr_e).congr (ae_of_all _ fun _ ↦ rfl)
  have h_le_int : (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * g s ∂brownianTimeMeasure) ≤
      α * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure) +
        θ * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) +
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure := by
    have h_mono : (∫ s, Real.exp (γ * (s : ℝ)) * g s ∂μT) ≤
        ∫ s, (α * (Real.exp (γ * (s : ℝ)) * φ s) + θ * (Real.exp (γ * (s : ℝ)) * ψ s)) +
          Real.exp (γ * (s : ℝ)) * r s ∂μT := by
      refine integral_mono_ae hg_e h_rhs_int ?_
      filter_upwards [hr_bound] with s hs
      have hexp : 0 ≤ Real.exp (γ * (s : ℝ)) := (Real.exp_pos _).le
      nlinarith [hs]
    have h_split : (∫ s, (α * (Real.exp (γ * (s : ℝ)) * φ s) +
            θ * (Real.exp (γ * (s : ℝ)) * ψ s)) + Real.exp (γ * (s : ℝ)) * r s ∂μT) =
        α * (∫ s, Real.exp (γ * (s : ℝ)) * φ s ∂μT) +
          θ * (∫ s, Real.exp (γ * (s : ℝ)) * ψ s ∂μT) +
          ∫ s, Real.exp (γ * (s : ℝ)) * r s ∂μT := by
      rw [integral_add h_ab_int hr_e,
        integral_add (hφ_e.const_mul α) (hψ_e.const_mul θ),
        integral_const_mul, integral_const_mul]
    exact h_mono.trans_eq h_split
  have h_time : (∫ t in Set.Ioc 0 T, γ * Real.exp (γ * (t : ℝ)) * φ t ∂brownianTimeMeasure) =
      γ * ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure := by
    have h_eq : (∫ t in Set.Ioc 0 T, γ * Real.exp (γ * (t : ℝ)) * φ t ∂brownianTimeMeasure) =
        ∫ t, γ * (Real.exp (γ * (t : ℝ)) * φ t) ∂μT :=
      integral_congr_ae (ae_of_all _ fun t ↦ mul_assoc _ _ _)
    rw [h_eq, integral_const_mul]
    rfl
  linarith [hid, h_le_int, h_time]

/-- Exponentially weighted `L²` stability estimate for Lipschitz BSDEs on `[0, T]`. -/
theorem bsde_weighted_stability_le {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f₁ f₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ₁ ξ₂ : C(ℝ≥0, ℝ) → ℝ}
    {Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ Z₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (h1 : IsWienerBSDESolution T f₁ ξ₁ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsWienerBSDESolution T f₂ ξ₂ Y₂ Z₂ β₂ Y₂₀)
    (hf₁_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f₁ t ω y₁ z₁ - f₁ t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hδ_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        f₁ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p) - f₂ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    let γ : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 2
    (∫ ω, (Y₁₀ ω - Y₂₀ ω) ^ 2 ∂wienerMeasure) +
        (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
          (∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) +
        (1 / 2 : ℝ) * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
          (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
      Real.exp (γ * (T : ℝ)) * (∫ ω, (ξ₁ ω - ξ₂ ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
          (∫ ω, (f₁ s ω (Y₂ s ω) (Z₂ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω))) ^ 2
            ∂wienerMeasure) ∂brownianTimeMeasure := by
  intro γ
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let δ : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun p ↦
    f₁ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p) - f₂ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p)
  have hδ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hδ_mem
  let r : ℝ≥0 → ℝ := fun s ↦ ∫ ω, δ (s, ω) ^ 2 ∂wienerMeasure
  have hr_int : Integrable r μT := hδ_prod.integrable_sq.integral_prod_left
  let Y₁' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
  let Y₂' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
  have hβ₁_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod h1.driver_ae)
  have hβ₂_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod h2.driver_ae)
  have hβ_sub_ae := Measure.ae_ae_of_ae_prod (ae_of_ae_trim wienerFiltration.predictable_le_prod
    (Lp.coeFn_sub β₁ β₂))
  have hZ_sub_ae := Measure.ae_ae_of_ae_prod (ae_of_ae_trim wienerFiltration.predictable_le_prod
    (Lp.coeFn_sub Z₁ Z₂))
  have hr_bound : ∀ᵐ s ∂μT,
      ∫ ω, 2 * (Y₁' s ω - Y₂' s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) *
          (∫ ω, (Y₁' s ω - Y₂' s ω) ^ 2 ∂wienerMeasure) +
          (1 / 2 : ℝ) * (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) + r s := by
    have hΔX_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T (h1.init_meas.sub h2.init_meas)
        (h1.init_memLp.sub h2.init_memLp) (-(β₁ - β₂)) (Z₁ - Z₂))
    have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (β₁ - β₂))
    have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (Z₁ - Z₂))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hβ₁_ae, hβ₂_ae, hβ_sub_ae, hZ_sub_ae,
      hΔX_mem.integrable_sq.prod_right_ae,
      (hΔX_mem.integrable_mul hΔβ_mem).prod_right_ae,
      hΔZ_mem.integrable_sq.prod_right_ae,
      hδ_prod.integrable_sq.prod_right_ae]
      with s hs hβ1s hβ2s hβsubs hZsubs hX2s hXβs hZ2s hδ2s
    have hY1_s : (fun ω ↦ Y₁ s ω) =ᵐ[wienerMeasure] Y₁' s :=
      h1.process_eq.mono fun ω h ↦ h s hs.2
    have hY2_s : (fun ω ↦ Y₂ s ω) =ᵐ[wienerMeasure] Y₂' s :=
      h2.process_eq.mono fun ω h ↦ h s hs.2
    have h_ae_ineq : ∀ᵐ ω ∂wienerMeasure,
        2 * (Y₁' s ω - Y₂' s ω) * (β₁ - β₂) (s, ω) ≤
          (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (Y₁' s ω - Y₂' s ω) ^ 2 +
            (1 / 2 : ℝ) * (Z₁ - Z₂) (s, ω) ^ 2 + δ (s, ω) ^ 2 := by
      filter_upwards [hβ1s, hβ2s, hβsubs, hZsubs, hY1_s, hY2_s]
        with ω h1ω h2ω hbsub hzsub hy1 hy2
      have h_b1 : β₁ (s, ω) = f₁ s ω (Y₁ s ω) (Z₁ (s, ω)) := h1ω
      have h_b2 : β₂ (s, ω) = f₂ s ω (Y₂ s ω) (Z₂ (s, ω)) := h2ω
      have h_bs : (β₁ - β₂) (s, ω) = β₁ (s, ω) - β₂ (s, ω) := hbsub
      have h_zs : (Z₁ - Z₂) (s, ω) = Z₁ (s, ω) - Z₂ (s, ω) := hzsub
      have hlip := hf₁_lip s ω (Y₁ s ω) (Y₂ s ω) (Z₁ (s, ω)) (Z₂ (s, ω))
      have h_abs : |(β₁ - β₂) (s, ω)| ≤
          (Ly : ℝ) * |Y₁' s ω - Y₂' s ω| + (Lz : ℝ) * |(Z₁ - Z₂) (s, ω)| + |δ (s, ω)| := by
        rw [h_bs, h_b1, h_b2, ← hy1, ← hy2, h_zs]
        have htri : |f₁ s ω (Y₁ s ω) (Z₁ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω))| ≤
            |f₁ s ω (Y₁ s ω) (Z₁ (s, ω)) - f₁ s ω (Y₂ s ω) (Z₂ (s, ω))| +
              |f₁ s ω (Y₂ s ω) (Z₂ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω))| := by
          simpa using abs_add_le
            (f₁ s ω (Y₁ s ω) (Z₁ (s, ω)) - f₁ s ω (Y₂ s ω) (Z₂ (s, ω)))
            (f₁ s ω (Y₂ s ω) (Z₂ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω)))
        dsimp only [δ]
        linarith [htri, hlip]
      exact bsde_pointwise_cross_le Ly Lz _ _ _ _ h_abs
    have hΔX_eq_s : (fun ω ↦ Y₁' s ω - Y₂' s ω) =ᵐ[wienerMeasure]
        fun ω ↦ (Y₁₀ ω - Y₂₀ ω) + wienerDriftProcess T (-(β₁ - β₂)) s ω +
          wienerItoIntegralProcess T (Z₁ - Z₂) s ω := by
      filter_upwards [wienerDriftProcess_sub_ae hs.2 β₁ β₂,
        wienerDriftProcess_neg_ae hs.2 (β₁ - β₂),
        wienerItoIntegralProcess_sub_ae hs.2 Z₁ Z₂] with ω hd1 hd2 hm
      dsimp only [Y₁', Y₂']
      have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
          wienerDriftProcess T (β₁ - β₂) s ω := hd1
      have hd2' : wienerDriftProcess T (-(β₁ - β₂)) s ω =
          -wienerDriftProcess T (β₁ - β₂) s ω := hd2
      have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
          wienerItoIntegralProcess T (Z₁ - Z₂) s ω := hm
      rw [hm'.symm, hd2', ← hd1']
      ring
    have h_int_left : Integrable (fun ω ↦ 2 * (Y₁' s ω - Y₂' s ω) * (β₁ - β₂) (s, ω))
        wienerMeasure := by
      refine hXβs.const_mul 2 |>.congr (hΔX_eq_s.symm.mono fun ω h ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.sub_apply]; simp only at h ⊢; rw [h]; ring
    have h_int_x2 : Integrable (fun ω ↦ (Y₁' s ω - Y₂' s ω) ^ 2) wienerMeasure :=
      hX2s.congr (hΔX_eq_s.symm.mono fun ω h ↦ by
        dsimp only [Pi.sub_apply]; simp only at h ⊢; rw [h])
    have h_int_xz : Integrable (fun ω ↦
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (Y₁' s ω - Y₂' s ω) ^ 2 +
          (1 / 2 : ℝ) * (Z₁ - Z₂) (s, ω) ^ 2) wienerMeasure :=
      ((h_int_x2.const_mul _).add (hZ2s.const_mul _)).congr (ae_of_all _ fun _ ↦ rfl)
    have h_int_rhs : Integrable (fun ω ↦
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (Y₁' s ω - Y₂' s ω) ^ 2 +
          (1 / 2 : ℝ) * (Z₁ - Z₂) (s, ω) ^ 2 + δ (s, ω) ^ 2) wienerMeasure :=
      (h_int_xz.add hδ2s).congr (ae_of_all _ fun _ ↦ rfl)
    calc ∫ ω, 2 * (Y₁' s ω - Y₂' s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure
        ≤ ∫ ω, (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (Y₁' s ω - Y₂' s ω) ^ 2 +
            (1 / 2 : ℝ) * (Z₁ - Z₂) (s, ω) ^ 2 + δ (s, ω) ^ 2 ∂wienerMeasure :=
          integral_mono_ae h_int_left h_int_rhs h_ae_ineq
      _ = (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) *
            (∫ ω, (Y₁' s ω - Y₂' s ω) ^ 2 ∂wienerMeasure) +
            (1 / 2 : ℝ) * (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) + r s := by
          rw [integral_add h_int_xz hδ2s,
            integral_add (h_int_x2.const_mul _) (hZ2s.const_mul _),
            integral_const_mul, integral_const_mul]
  have hγ_pos : 0 < γ := by positivity
  have h_bd := bsde_exponential_bound hγ_pos h1.init_meas h2.init_meas
    h1.init_memLp h2.init_memLp β₁ β₂ Z₁ Z₂ r hr_int hr_bound
  dsimp only at h_bd
  have h_c1 : γ - (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) = 1 := by dsimp only [γ]; ring
  have h_c2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h_c1, h_c2, one_mul] at h_bd
  have h0_eq : ∫ ω, (Y₁' 0 ω - Y₂' 0 ω) ^ 2 ∂wienerMeasure =
      ∫ ω, (Y₁₀ ω - Y₂₀ ω) ^ 2 ∂wienerMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [wienerDriftProcess_at_zero_ae β₁, wienerDriftProcess_at_zero_ae β₂,
      wienerItoIntegralProcess_zero_time T Z₁,
      wienerItoIntegralProcess_zero_time T Z₂] with ω hd1 hd2 hm1 hm2
    have hd1' : wienerDriftProcess T β₁ 0 ω = 0 := hd1
    have hd2' : wienerDriftProcess T β₂ 0 ω = 0 := hd2
    have hm1' : wienerItoIntegralProcess T Z₁ 0 ω = 0 := hm1
    have hm2' : wienerItoIntegralProcess T Z₂ 0 ω = 0 := hm2
    dsimp only [Y₁', Y₂']
    rw [hd1', hd2', hm1', hm2']; ring_nf
  have hT_eq : ∫ ω, (Y₁' T ω - Y₂' T ω) ^ 2 ∂wienerMeasure =
      ∫ ω, (ξ₁ ω - ξ₂ ω) ^ 2 ∂wienerMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [h1.process_eq, h2.process_eq, h1.terminal_ae, h2.terminal_ae]
      with ω hp1 hp2 ht1 ht2
    dsimp only [Y₁', Y₂']
    rw [← hp1 T le_rfl, ← hp2 T le_rfl, ht1, ht2]
  have hY_int_eq :
      (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (Y₁' s ω - Y₂' s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ ?_
    refine integral_congr_ae ?_
    filter_upwards [h1.process_eq, h2.process_eq] with ω hp1 hp2
    rw [hp1 s hs.2, hp2 s hs.2]
  rw [h0_eq, hT_eq, ← hY_int_eq] at h_bd
  exact h_bd

/-- Unweighted `L²` stability estimate for Lipschitz BSDEs on `[0, T]`. This differs from
[pardouxpeng1990] by formulating stability on predictable `L²` Wiener space (`trimMeasureT`). -/
@[main_result, cite pardouxpeng1990 "Section 2, L2 stability of Lipschitz BSDEs"
  (relation := adapted)]
theorem bsde_stability_le {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f₁ f₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ₁ ξ₂ : C(ℝ≥0, ℝ) → ℝ}
    {Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ Z₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (h1 : IsWienerBSDESolution T f₁ ξ₁ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsWienerBSDESolution T f₂ ξ₂ Y₂ Z₂ β₂ Y₂₀)
    (hf₁_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f₁ t ω y₁ z₁ - f₁ t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hδ_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        f₁ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p) - f₂ p.1 p.2 (Y₂ p.1 p.2) (Z₂ p)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    let γ : ℝ := 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 2
    (∫ ω, (Y₁₀ ω - Y₂₀ ω) ^ 2 ∂wienerMeasure) +
        (∫ s in Set.Ioc 0 T, (∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) +
        (1 / 2 : ℝ) * (∫ s in Set.Ioc 0 T,
          (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
      Real.exp (γ * (T : ℝ)) * ((∫ ω, (ξ₁ ω - ξ₂ ω) ^ 2 ∂wienerMeasure) +
        ∫ s in Set.Ioc 0 T,
          (∫ ω, (f₁ s ω (Y₂ s ω) (Z₂ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω))) ^ 2
            ∂wienerMeasure) ∂brownianTimeMeasure) := by
  intro γ
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hγ_pos : 0 < γ := by positivity
  have h_w := bsde_weighted_stability_le h1 h2 hf₁_lip hδ_mem
  dsimp only at h_w
  let ΔY₀ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Y₁₀ ω - Y₂₀ ω
  let Δβ := β₁ - β₂
  let ΔZ := Z₁ - Z₂
  let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    ΔY₀ ω + wienerDriftProcess T (-Δβ) s ω + wienerItoIntegralProcess T ΔZ s ω
  have hΔX_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T (h1.init_meas.sub h2.init_meas)
      (h1.init_memLp.sub h2.init_memLp) (-Δβ) ΔZ)
  have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp ΔZ)
  have hδ_mem' := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hδ_mem
  let φ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure
  let ψ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ΔZ (s, ω) ^ 2 ∂wienerMeasure
  let r : ℝ≥0 → ℝ := fun s ↦
    ∫ ω, (f₁ s ω (Y₂ s ω) (Z₂ (s, ω)) - f₂ s ω (Y₂ s ω) (Z₂ (s, ω))) ^ 2 ∂wienerMeasure
  have hφ_int : Integrable φ μT := by
    have hcon : (fun s ↦ ∫ ω, ΔX s ω ^ 2 ∂wienerMeasure) =ᵐ[μT] φ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine integral_congr_ae ?_
      filter_upwards [h1.process_eq, h2.process_eq, wienerDriftProcess_sub_ae hs.2 β₁ β₂,
        wienerDriftProcess_neg_ae hs.2 Δβ, wienerItoIntegralProcess_sub_ae hs.2 Z₁ Z₂]
        with ω hp1 hp2 hd1 hd2 hm
      have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
          wienerDriftProcess T Δβ s ω := hd1
      have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
      have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
          wienerItoIntegralProcess T ΔZ s ω := hm
      dsimp only [ΔX, ΔY₀]
      rw [hp1 s hs.2, hp2 s hs.2]
      have heq : Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω -
          (Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω) =
          Y₁₀ ω - Y₂₀ ω + wienerDriftProcess T (-Δβ) s ω +
            wienerItoIntegralProcess T ΔZ s ω := by linarith
      rw [heq]
    exact hΔX_mem.integrable_sq.integral_prod_left.congr hcon
  have hψ_int : Integrable ψ μT := hΔZ_mem.integrable_sq.integral_prod_left
  have hr_int : Integrable r μT := hδ_mem'.integrable_sq.integral_prod_left
  have h_exp_sm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))) μT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe) :
      Continuous fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))).aestronglyMeasurable
  have h_exp_mul (h : ℝ≥0 → ℝ) (hh : Integrable h μT) :
      Integrable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ)) * h s) μT :=
    hh.bdd_mul h_exp_sm (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ_pos.le))
  have hφ_le : (∫ s in Set.Ioc 0 T, φ s ∂brownianTimeMeasure) ≤
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure := by
    refine integral_mono_ae hφ_int (h_exp_mul φ hφ_int)
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s _ ↦ ?_)
    have h1e : 1 ≤ Real.exp (γ * (s : ℝ)) :=
      Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
    exact le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) h1e
  have hψ_le : (∫ s in Set.Ioc 0 T, ψ s ∂brownianTimeMeasure) ≤
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure := by
    refine integral_mono_ae hψ_int (h_exp_mul ψ hψ_int)
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s _ ↦ ?_)
    have h1e : 1 ≤ Real.exp (γ * (s : ℝ)) :=
      Real.one_le_exp (mul_nonneg hγ_pos.le s.coe_nonneg)
    exact le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) h1e
  have hr_le : (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure) ≤
      Real.exp (γ * (T : ℝ)) * ∫ s in Set.Ioc 0 T, r s ∂brownianTimeMeasure := by
    calc (∫ s, Real.exp (γ * (s : ℝ)) * r s ∂μT)
        ≤ ∫ s, Real.exp (γ * (T : ℝ)) * r s ∂μT := by
          refine integral_mono_ae (h_exp_mul r hr_int) (hr_int.const_mul _)
            (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ ?_)
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ_pos.le))
            (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = Real.exp (γ * (T : ℝ)) * ∫ s, r s ∂μT := integral_const_mul _ _
  linarith [h_w, hφ_le, hψ_le, hr_le]

/-- Pathwise uniqueness of solutions to Lipschitz BSDEs on `[0, T]` ([pardouxpeng1990]). -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1, Uniqueness of adapted Lipschitz BSDE solutions"
  (relation := specializes)]
theorem bsde_uniqueness_of_lipschitz {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y₁ Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ Z₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (h1 : IsWienerBSDESolution T f ξ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsWienerBSDESolution T f ξ Y₂ Z₂ β₂ Y₂₀)
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|) :
    (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧
      Z₁ = Z₂ ∧ β₁ = β₂ ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  have hδ0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      f p.1 p.2 (Y₂ p.1 p.2) (Z₂ p) - f p.1 p.2 (Y₂ p.1 p.2) (Z₂ p)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
    have h_zero : MemLp (fun _ : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (0 : ℝ)) 2
        (MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration) := MemLp.zero
    exact h_zero.ae_eq (ae_of_all _ fun _ ↦ (sub_self _).symm)
  have h_stab := bsde_stability_le h1 h2 hf_lip hδ0
  dsimp only at h_stab
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    add_zero, mul_zero] at h_stab
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have h_init_nn : 0 ≤ ∫ ω, (Y₁₀ ω - Y₂₀ ω) ^ 2 ∂wienerMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_y_nn : 0 ≤ ∫ s in Set.Ioc 0 T,
      (∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h_z_nn : 0 ≤ ∫ s in Set.Ioc 0 T,
      (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h_init_zero : ∫ ω, (Y₁₀ ω - Y₂₀ ω) ^ 2 ∂wienerMeasure = 0 := by linarith
  have h_y_zero : ∫ s in Set.Ioc 0 T,
      (∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure = 0 := by linarith
  have h_z_zero : ∫ s in Set.Ioc 0 T,
      (∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure = 0 := by linarith
  have hY₀_eq : ∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω := by
    have hint : Integrable (fun ω ↦ (Y₁₀ ω - Y₂₀ ω) ^ 2) wienerMeasure :=
      (h1.init_memLp.sub h2.init_memLp).integrable_sq.congr (ae_of_all _ fun _ ↦ rfl)
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp
      h_init_zero
    filter_upwards [h0] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hZ_eq : Z₁ = Z₂ := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ‖Z₁ - Z₂‖ ^ 2 = 0 := by
      rw [MathFin.lp_two_norm_sq (g := Z₁ - Z₂)]
      have h_trim : (∫ p, (Z₁ - Z₂) p ^ 2 ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)) =
          ∫ p, (Z₁ - Z₂) p ^ 2 ∂(μT.prod wienerMeasure) :=
        (integral_trim wienerFiltration.predictable_le_prod
          (((Lp.stronglyMeasurable (Z₁ - Z₂)).pow 2))).symm
      have hΔZ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (Z₁ - Z₂))
      rw [h_trim, integral_prod _ hΔZ_mem.integrable_sq]
      exact h_z_zero
    exact sq_eq_zero_iff.mp hsq
  have hβ_eq : β₁ = β₂ := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    let Δβ := β₁ - β₂
    let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      (Y₁₀ - Y₂₀) ω + wienerDriftProcess T (-Δβ) s ω + wienerItoIntegralProcess T (Z₁ - Z₂) s ω
    have hΔX_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T (h1.init_meas.sub h2.init_meas)
        (h1.init_memLp.sub h2.init_memLp) (-Δβ) (Z₁ - Z₂))
    have hΔX_int_zero : ∫ p, ΔX p.1 p.2 ^ 2 ∂(μT.prod wienerMeasure) = 0 := by
      rw [integral_prod _ hΔX_mem.integrable_sq]
      have hcon : (fun s ↦ ∫ ω, ΔX s ω ^ 2 ∂wienerMeasure) =ᵐ[μT]
          fun s ↦ ∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        refine integral_congr_ae ?_
        filter_upwards [h1.process_eq, h2.process_eq, wienerDriftProcess_sub_ae hs.2 β₁ β₂,
          wienerDriftProcess_neg_ae hs.2 Δβ,
          wienerItoIntegralProcess_sub_ae hs.2 Z₁ Z₂] with ω hp1 hp2 hd1 hd2 hm
        have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
            wienerDriftProcess T Δβ s ω := hd1
        have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
        have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
            wienerItoIntegralProcess T (Z₁ - Z₂) s ω := hm
        dsimp only [ΔX, Pi.sub_apply]
        rw [hp1 s hs.2, hp2 s hs.2]
        have heq : (Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω -
            (Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω)) =
            (Y₁₀ ω - Y₂₀ ω + wienerDriftProcess T (-Δβ) s ω +
              wienerItoIntegralProcess T (Z₁ - Z₂) s ω) := by linarith
        rw [heq]
      exact (integral_congr_ae hcon).trans h_y_zero
    have hΔX_ae0 : ∀ᵐ p ∂(μT.prod wienerMeasure), ΔX p.1 p.2 = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hΔX_mem.integrable_sq).mp hΔX_int_zero
      exact h0.mono fun _ h ↦ sq_eq_zero_iff.mp h
    have hΔX_s_ae := Measure.ae_ae_of_ae_prod hΔX_ae0
    have hβ₁_ae := Measure.ae_ae_of_ae_prod
      (ae_of_ae_trim wienerFiltration.predictable_le_prod h1.driver_ae)
    have hβ₂_ae := Measure.ae_ae_of_ae_prod
      (ae_of_ae_trim wienerFiltration.predictable_le_prod h2.driver_ae)
    have hβsub_ae := Measure.ae_ae_of_ae_prod
      (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β₁ β₂))
    have hsq : ‖Δβ‖ ^ 2 = 0 := by
      rw [MathFin.lp_two_norm_sq (g := Δβ)]
      have h_trim : (∫ p, Δβ p ^ 2 ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration)) =
          ∫ p, Δβ p ^ 2 ∂(μT.prod wienerMeasure) :=
        (integral_trim wienerFiltration.predictable_le_prod
          (((Lp.stronglyMeasurable Δβ).pow 2))).symm
      have hΔβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
      rw [h_trim, integral_prod _ hΔβ_mem.integrable_sq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hΔX_s_ae, hβ₁_ae, hβ₂_ae, hβsub_ae]
        with s hs hXs h1s h2s hsubs
      have hY12_s : (fun ω ↦ Y₁ s ω - Y₂ s ω) =ᵐ[wienerMeasure] fun _ ↦ 0 := by
        filter_upwards [h1.process_eq, h2.process_eq, wienerDriftProcess_sub_ae hs.2 β₁ β₂,
          wienerDriftProcess_neg_ae hs.2 Δβ, wienerItoIntegralProcess_sub_ae hs.2 Z₁ Z₂,
          hXs] with ω hp1 hp2 hd1 hd2 hm hx
        have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
            wienerDriftProcess T Δβ s ω := hd1
        have hd2' : wienerDriftProcess T (-Δβ) s ω = -wienerDriftProcess T Δβ s ω := hd2
        have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
            wienerItoIntegralProcess T (Z₁ - Z₂) s ω := hm
        have hx' : ΔX s ω = 0 := hx
        dsimp only [ΔX, Pi.sub_apply] at hx'
        rw [hp1 s hs.2, hp2 s hs.2]
        linarith
      have hω0 : (fun ω ↦ Δβ (s, ω) ^ 2) =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
        filter_upwards [h1s, h2s, hsubs, hY12_s] with ω h1ω h2ω hsubω hyω
        have h_b1 : β₁ (s, ω) = f s ω (Y₁ s ω) (Z₁ (s, ω)) := h1ω
        have h_b2 : β₂ (s, ω) = f s ω (Y₂ s ω) (Z₂ (s, ω)) := h2ω
        have h_sub : Δβ (s, ω) = β₁ (s, ω) - β₂ (s, ω) := hsubω
        have h_y : Y₁ s ω = Y₂ s ω := sub_eq_zero.mp hyω
        have h_eq0 : Δβ (s, ω) = 0 := by rw [h_sub, h_b1, h_b2, h_y, hZ_eq, sub_self]
        simp [h_eq0]
      exact (integral_congr_ae hω0).trans (integral_zero _ _)
    exact sq_eq_zero_iff.mp hsq
  refine ⟨hY₀_eq, hZ_eq, hβ_eq, ?_⟩
  filter_upwards [hY₀_eq, h1.process_eq, h2.process_eq] with ω h0 hp1 hp2 t ht
  rw [hp1 t ht, hp2 t ht, h0, hβ_eq, hZ_eq]

end OptimizationDynamics.OptimalControl.Stochastic
