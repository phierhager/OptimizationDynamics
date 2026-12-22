/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.FBSDE
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.BSDEStability

/-!
# Small-Horizon Coupled FBSDE Contraction and Uniqueness (`16.16`)

This module proves local-in-time existence and uniqueness for fully coupled Lipschitz
forward–backward SDEs via Banach contraction on `PredictableL2 × PredictableL2`:

* `coupled_wiener_fbsde_uniqueness_small_horizon`: uniqueness whenever `T = 0` or the explicit
  contraction factor `fbsdeContractFactor T ... < 1 / 2`.
* `existsUnique_coupled_wiener_fbsde_small_horizon`: existence and uniqueness on `[0, T]` for all
  `T ≤ T₀` under `HasMartingaleRepresentation T` and the diffusion-coupling condition
  `4 e Lg² max(Lσy², Lσz²) < 1 / 16`.
* `existsUnique_coupled_wiener_fbsde_small_horizon_drift`: unconditional small-horizon existence
  and uniqueness when the forward diffusion `σ(t, ω, x)` is independent of `(y, z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Predictable `L²` norm and Carathéodory coefficient helpers -/

private theorem trimMeasureT_integral_sq {T : ℝ≥0}
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ z, u z ^ 2 ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration) = ‖u‖ ^ 2 := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have h1 : ‖u‖ ^ 2 = ∫ z, u z ^ 2 ∂μ_trim := MathFin.lp_two_norm_sq (g := u)
  exact h1.symm

private theorem trimMeasureT_prod_integral_sq {T : ℝ≥0}
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    ∫ s in Set.Ioc 0 T, ∫ ω, u (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure = ‖u‖ ^ 2 := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have h_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp u)
  have htr : ∫ z, u z ^ 2 ∂μ_trim = ∫ z, u z ^ 2 ∂(μT.prod wienerMeasure) :=
    (integral_trim (μ := μT.prod wienerMeasure) wienerFiltration.predictable_le_prod
      ((Lp.stronglyMeasurable u).pow 2)).symm
  rw [← trimMeasureT_integral_sq u, htr]
  exact (integral_prod _ h_prod.integrable_sq).symm

private theorem caratheodory_coeff_meas {T Lx Ly Lz : ℝ≥0}
    (b : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lx : ℝ) * |x₁ - x₂| + (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (y z : PredictableL2 wienerMeasure wienerFiltration T) (x : ℝ) :
    StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x (y p) (z p)) := by
  have hyz : StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ (y p, z p)) :=
    (Lp.stronglyMeasurable y).prodMk (Lp.stronglyMeasurable z)
  refine stronglyMeasurable_caratheodory
    (fun p (w : ℝ × ℝ) ↦ b p.1 p.2 x w.1 w.2) (fun w ↦ hb_meas x w.1 w.2) (fun p ↦ ?_) hyz
  rw [Metric.continuous_iff]
  intro ⟨y₀, z₀⟩ ε hε
  let K : ℝ := (Ly : ℝ) + (Lz : ℝ) + 1
  refine ⟨ε / K, by positivity, fun ⟨y', z'⟩ hdist ↦ ?_⟩
  have hdy : |y' - y₀| ≤ dist (y', z') (y₀, z₀) := by simp [Real.dist_eq, Prod.dist_eq]
  have hdz : |z' - z₀| ≤ dist (y', z') (y₀, z₀) := by simp [Real.dist_eq, Prod.dist_eq]
  have hbd := hb_lip p.1 p.2 x x y' y₀ z' z₀
  simp only [sub_self, abs_zero, mul_zero, zero_add] at hbd
  rw [Real.dist_eq]
  calc |b p.1 p.2 x y' z' - b p.1 p.2 x y₀ z₀|
      ≤ (Ly : ℝ) * |y' - y₀| + (Lz : ℝ) * |z' - z₀| := hbd
    _ ≤ ((Ly : ℝ) + (Lz : ℝ)) * dist (y', z') (y₀, z₀) := by
        nlinarith [Ly.coe_nonneg, Lz.coe_nonneg]
    _ < K * (ε / K) := by
        nlinarith [dist_nonneg (x := (y', z')) (y := (y₀, z₀)), Ly.coe_nonneg, Lz.coe_nonneg]
    _ = ε := mul_div_cancel₀ _ (by positivity)

private theorem caratheodory_triple_meas {Lx Ly Lz : ℝ≥0}
    (b : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lx : ℝ) * |x₁ - x₂| + (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    {u v w : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ}
    (hu : StronglyMeasurable[wienerFiltration.predictable] u)
    (hv : StronglyMeasurable[wienerFiltration.predictable] v)
    (hw : StronglyMeasurable[wienerFiltration.predictable] w) :
    StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 (u p) (v p) (w p)) := by
  have huvw : StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ (u p, (v p, w p))) :=
    hu.prodMk (hv.prodMk hw)
  refine stronglyMeasurable_caratheodory
    (fun p (q : ℝ × ℝ × ℝ) ↦ b p.1 p.2 q.1 q.2.1 q.2.2)
    (fun q ↦ hb_meas q.1 q.2.1 q.2.2) (fun p ↦ ?_) huvw
  rw [Metric.continuous_iff]
  intro ⟨x₀, y₀, z₀⟩ ε hε
  let K : ℝ := (Lx : ℝ) + (Ly : ℝ) + (Lz : ℝ) + 1
  refine ⟨ε / K, by positivity, fun ⟨x', y', z'⟩ hdist ↦ ?_⟩
  have hdx : |x' - x₀| ≤ dist (x', (y', z')) (x₀, (y₀, z₀)) := by
    simp [Real.dist_eq, Prod.dist_eq]
  have hdy : |y' - y₀| ≤ dist (x', (y', z')) (x₀, (y₀, z₀)) := by
    simp [Real.dist_eq, Prod.dist_eq]
  have hdz : |z' - z₀| ≤ dist (x', (y', z')) (x₀, (y₀, z₀)) := by
    simp [Real.dist_eq, Prod.dist_eq]
  have hbd := hb_lip p.1 p.2 x' x₀ y' y₀ z' z₀
  rw [Real.dist_eq]
  calc |b p.1 p.2 x' y' z' - b p.1 p.2 x₀ y₀ z₀|
      ≤ (Lx : ℝ) * |x' - x₀| + (Ly : ℝ) * |y' - y₀| + (Lz : ℝ) * |z' - z₀| := hbd
    _ ≤ ((Lx : ℝ) + (Ly : ℝ) + (Lz : ℝ)) * dist (x', (y', z')) (x₀, (y₀, z₀)) := by
        nlinarith [Lx.coe_nonneg, Ly.coe_nonneg, Lz.coe_nonneg]
    _ < K * (ε / K) := by
        nlinarith [dist_nonneg (x := (x', (y', z'))) (y := (x₀, (y₀, z₀))),
          Lx.coe_nonneg, Ly.coe_nonneg, Lz.coe_nonneg]
    _ = ε := mul_div_cancel₀ _ (by positivity)

private theorem caratheodory_coeff_memLp0 {T Lx Ly Lz : ℝ≥0}
    (b : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lx : ℝ) * |x₁ - x₂| + (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hb0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (y z : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 (y p) (z p)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  refine ((hb0.abs.add ((Lp.memLp y).abs.const_mul (Ly : ℝ))).add
    ((Lp.memLp z).abs.const_mul (Lz : ℝ))).mono'
    (caratheodory_coeff_meas b hb_meas hb_lip y z 0).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have h1 := hb_lip p.1 p.2 0 0 (y p) 0 (z p) 0
  simp only [sub_self, abs_zero, mul_zero, zero_add, sub_zero] at h1
  have htri := abs_sub_abs_le_abs_sub (b p.1 p.2 0 (y p) (z p)) (b p.1 p.2 0 0 0)
  have h_bound : |b p.1 p.2 0 (y p) (z p)| ≤
      |b p.1 p.2 0 0 0| + (Ly : ℝ) * |y p| + (Lz : ℝ) * |z p| := by linarith
  rw [Real.norm_eq_abs]
  change |b p.1 p.2 0 (y p) (z p)| ≤ |b p.1 p.2 0 0 0| + (Ly : ℝ) * |y p| + (Lz : ℝ) * |z p|
  exact h_bound

/-! ### 2. Coupled iteration data and contraction bound -/

private structure CoupledFBSDEData (T : ℝ≥0)
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ) (g : C(ℝ≥0, ℝ) → ℝ → ℝ) (x₀ : ℝ)
    (y z : PredictableL2 wienerMeasure wienerFiltration T) where
  X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ
  H : PredictableL2 wienerMeasure wienerFiltration T
  Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ
  Z : PredictableL2 wienerMeasure wienerFiltration T
  β : PredictableL2 wienerMeasure wienerFiltration T
  Y₀ : C(ℝ≥0, ℝ) → ℝ
  YPred : PredictableL2 wienerMeasure wienerFiltration T
  fwd : IsRandomSDESolution T ContinuousMap.measurable_eval
    (fun t ω x ↦ b t ω x (y (t, ω)) (z (t, ω)))
    (fun t ω x ↦ σ t ω x (y (t, ω)) (z (t, ω))) x₀ X H
  bwd : IsWienerBSDESolution T (fun t ω u v ↦ f t ω (X t ω) u v)
    (fun ω ↦ g ω (X T ω)) Y Z β Y₀
  y_pred : IsStronglyPredictable wienerFiltration Y
  y_ae : ⇑YPred =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration] fun p ↦ Y p.1 p.2

private theorem bsde_y_memLp {T : ℝ≥0} {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ}
    {ξ : C(ℝ≥0, ℝ) → ℝ} {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {Z β : PredictableL2 wienerMeasure wienerFiltration T} {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hbwd : IsWienerBSDESolution T f ξ Y Z β Y₀)
    (hYpred : IsStronglyPredictable wienerFiltration Y) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y p.1 p.2) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let Y' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    Y₀ ω - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω
  have hY'_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y' p.1 p.2) 2 μ_trim := by
    have h0 := memLp_trim_of_ito_process T hbwd.init_meas hbwd.init_memLp (-β) Z
    refine h0.ae_eq ?_
    have h_eq_pred : MeasurableSet[wienerFiltration.predictable] {p : ℝ≥0 × C(ℝ≥0, ℝ) |
        wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2} :=
      measurableSet_eq_fun
        (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval (-β)).measurable
        (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
          T ContinuousMap.measurable_eval β).measurable.neg
    have h_eq_set : MeasurableSet {p : ℝ≥0 × C(ℝ≥0, ℝ) |
        wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2} :=
      wienerFiltration.predictable_le_prod _ h_eq_pred
    have h_neg_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) p.1 p.2) =ᵐ[μ_trim]
        fun p ↦ -wienerDriftProcess T β p.1 p.2 := by
      refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
        h_eq_pred ((Measure.ae_prod_iff_ae_ae h_eq_set).mpr ?_)
      filter_upwards [ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))] with t ht
      exact wienerDriftProcess_neg_ae ht.2 β
    filter_upwards [h_neg_ae] with p hp
    have hp' : wienerDriftProcess T (-β) p.1 p.2 = -wienerDriftProcess T β p.1 p.2 := hp
    dsimp only [Y']; rw [hp', ← sub_eq_add_neg]
  have hY'_pred : IsStronglyPredictable wienerFiltration Y' :=
    ((isStronglyPredictable_init hbwd.init_meas).sub
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β)).add
      (wienerItoIntegralProcess_predictable T Z)
  have hY_eq_Y' : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y' p.1 p.2) =ᵐ[μ_trim] fun p ↦ Y p.1 p.2 := by
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun (hY'_pred.measurable.mono le_rfl le_rfl)
        (hYpred.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hbwd.process_eq] with p hp hω
    exact (hω p.1 hp.2).symm
  exact hY'_mem.ae_eq hY_eq_Y'

private theorem exists_coupledFBSDEData {T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0}
    (hMRT : HasMartingaleRepresentation T)
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hσ_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ σ p.1 p.2 x y z))
    (hf_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|)
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
        (Lσx : ℝ) * |x₁ - x₂| + (Lσy : ℝ) * |y₁ - y₂| + (Lσz : ℝ) * |z₁ - z₂|)
    (hf_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
        (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|)
    (hb0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hσ0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hf0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hg_meas : ∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω, LipschitzWith Lg (g ω))
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 wienerMeasure)
    (x₀ : ℝ) (y z : PredictableL2 wienerMeasure wienerFiltration T) :
    Nonempty (CoupledFBSDEData T b σ f g x₀ y z) := by
  let b_yz : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ b t ω x (y (t, ω)) (z (t, ω))
  let σ_yz : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ σ t ω x (y (t, ω)) (z (t, ω))
  have hbyz_lip : ∀ t ω, LipschitzWith Lbx (b_yz t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hb_lip t ω x₁ x₂ (y (t, ω)) (y (t, ω)) (z (t, ω)) (z (t, ω))
  have hσyz_lip : ∀ t ω, LipschitzWith Lσx (σ_yz t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hσ_lip t ω x₁ x₂ (y (t, ω)) (y (t, ω)) (z (t, ω)) (z (t, ω))
  have hbyz_meas := caratheodory_coeff_meas b hb_meas hb_lip y z
  have hσyz_meas := caratheodory_coeff_meas σ hσ_meas hσ_lip y z
  have hbyz0 := caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 y z
  have hσyz0 := caratheodory_coeff_memLp0 σ hσ_meas hσ_lip hσ0 y z
  obtain ⟨⟨X, H, Y, Z, β, Y₀, ⟨hfwd, hbwd, hYpred⟩⟩, _⟩ := existsUnique_decoupled_wiener_fbsde
    hMRT b_yz σ_yz hbyz_meas hσyz_meas hbyz_lip hσyz_lip hbyz0 hσyz0
    f hf_meas hf_lip hf0 g hg_meas hg_lip hg0 x₀
  have hY_mem := bsde_y_memLp hbwd hYpred
  exact ⟨⟨X, H, Y, Z, β, Y₀, hY_mem.toLp _, hfwd, hbwd, hYpred, hY_mem.coeFn_toLp⟩⟩

private theorem sq_lip2_bound (L₁ L₂ a₁ a₂ : ℝ) {d : ℝ}
    (hd : |d| ≤ L₁ * |a₁| + L₂ * |a₂|) :
    d ^ 2 ≤ 2 * L₁ ^ 2 * a₁ ^ 2 + 2 * L₂ ^ 2 * a₂ ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at h1
  nlinarith [sq_nonneg (L₁ * |a₁| - L₂ * |a₂|), sq_abs a₁, sq_abs a₂]

/-- Explicit small-horizon contraction factor for coupled Lipschitz FBSDEs (`16.16`). -/
noncomputable def fbsdeContractFactor
    (T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0) : ℝ :=
  let E_F := Real.exp (1 + 2 * (T : ℝ) ^ 2 * (Lbx : ℝ) ^ 2 + 2 * (T : ℝ) * (Lσx : ℝ) ^ 2)
  let γ := 2 * (Lfy : ℝ) + 2 * (Lfz : ℝ) ^ 2 + 2
  let C_y := 4 * ((T : ℝ) * (Lby : ℝ) ^ 2 + (Lσy : ℝ) ^ 2) * E_F
  let C_z := 4 * ((T : ℝ) * (Lbz : ℝ) ^ 2 + (Lσz : ℝ) ^ 2) * E_F
  Real.exp (γ * (T : ℝ)) * ((Lg : ℝ) ^ 2 + (T : ℝ) * (Lfx : ℝ) ^ 2) * max C_y C_z

private theorem coupled_diff_memLp_and_sq_le {T Lx Ly Lz : ℝ≥0}
    (b : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lx : ℝ) * |x₁ - x₂| + (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hX_pred : IsStronglyPredictable wienerFiltration X)
    (y₁ z₁ y₂ z₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration
    let d := fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      b p.1 p.2 (X p.1 p.2) (y₁ p) (z₁ p) - b p.1 p.2 (X p.1 p.2) (y₂ p) (z₂ p)
    MemLp d 2 μ_trim ∧
      ∫ p, d p ^ 2 ∂μ_trim ≤
        2 * (Ly : ℝ) ^ 2 * ‖y₁ - y₂‖ ^ 2 + 2 * (Lz : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  intro μ_trim d
  have hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X) :=
    hX_pred.measurable.stronglyMeasurable
  have hd_sm : StronglyMeasurable[wienerFiltration.predictable] d :=
    (caratheodory_triple_meas b hb_meas hb_lip hX_sm
      (Lp.stronglyMeasurable y₁) (Lp.stronglyMeasurable z₁)).sub
    (caratheodory_triple_meas b hb_meas hb_lip hX_sm
      (Lp.stronglyMeasurable y₂) (Lp.stronglyMeasurable z₂))
  have hd_mem : MemLp d 2 μ_trim := by
    refine (((Lp.memLp (y₁ - y₂)).abs.const_mul (Ly : ℝ)).add
      ((Lp.memLp (z₁ - z₂)).abs.const_mul (Lz : ℝ))).mono' hd_sm.aestronglyMeasurable ?_
    filter_upwards [Lp.coeFn_sub y₁ y₂, Lp.coeFn_sub z₁ z₂] with p hy hz
    have hbd := hb_lip p.1 p.2 (X p.1 p.2) (X p.1 p.2) (y₁ p) (y₂ p) (z₁ p) (z₂ p)
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hbd
    have hy' : (y₁ - y₂) p = y₁ p - y₂ p := hy
    have hz' : (z₁ - z₂) p = z₁ p - z₂ p := hz
    rw [Real.norm_eq_abs]
    change |d p| ≤ (Ly : ℝ) * |(y₁ - y₂) p| + (Lz : ℝ) * |(z₁ - z₂) p|
    rw [hy', hz']
    exact hbd
  refine ⟨hd_mem, ?_⟩
  have h1 : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ d p ^ 2) ≤ᵐ[μ_trim]
      fun p ↦ 2 * (Ly : ℝ) ^ 2 * (y₁ - y₂) p ^ 2 + 2 * (Lz : ℝ) ^ 2 * (z₁ - z₂) p ^ 2 := by
    filter_upwards [Lp.coeFn_sub y₁ y₂, Lp.coeFn_sub z₁ z₂] with p hy hz
    have hbd := hb_lip p.1 p.2 (X p.1 p.2) (X p.1 p.2) (y₁ p) (y₂ p) (z₁ p) (z₂ p)
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hbd
    have hy' : (y₁ - y₂) p = y₁ p - y₂ p := hy
    have hz' : (z₁ - z₂) p = z₁ p - z₂ p := hz
    rw [hy', hz']
    exact sq_lip2_bound _ _ _ _ hbd
  have h_int_r : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      2 * (Ly : ℝ) ^ 2 * (y₁ - y₂) p ^ 2 + 2 * (Lz : ℝ) ^ 2 * (z₁ - z₂) p ^ 2) μ_trim :=
    ((Lp.memLp (y₁ - y₂)).integrable_sq.const_mul _).add
      ((Lp.memLp (z₁ - z₂)).integrable_sq.const_mul _)
  have h_le := integral_mono_ae hd_mem.integrable_sq h_int_r h1
  have h_r : ∫ p : ℝ≥0 × C(ℝ≥0, ℝ),
      (2 * (Ly : ℝ) ^ 2 * (y₁ - y₂) p ^ 2 + 2 * (Lz : ℝ) ^ 2 * (z₁ - z₂) p ^ 2) ∂μ_trim =
      2 * (Ly : ℝ) ^ 2 * ‖y₁ - y₂‖ ^ 2 + 2 * (Lz : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    have h_add := integral_add ((Lp.memLp (y₁ - y₂)).integrable_sq.const_mul (2 * (Ly : ℝ) ^ 2))
      ((Lp.memLp (z₁ - z₂)).integrable_sq.const_mul (2 * (Lz : ℝ) ^ 2))
    rw [h_add, integral_const_mul, integral_const_mul,
      trimMeasureT_integral_sq (y₁ - y₂), trimMeasureT_integral_sq (z₁ - z₂)]
  exact h_le.trans_eq h_r

private theorem coupled_fbsde_pair_stability
    {T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0} (hT : 0 < (T : ℝ))
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hσ_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ σ p.1 p.2 x y z))
    (hf_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|)
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
        (Lσx : ℝ) * |x₁ - x₂| + (Lσy : ℝ) * |y₁ - y₂| + (Lσz : ℝ) * |z₁ - z₂|)
    (hf_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
        (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|)
    (hb0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ) (hg_lip : ∀ ω, LipschitzWith Lg (g ω))
    {x₀ : ℝ} {y₁ z₁ y₂ z₂ : PredictableL2 wienerMeasure wienerFiltration T}
    (d₁ : CoupledFBSDEData T b σ f g x₀ y₁ z₁)
    (d₂ : CoupledFBSDEData T b σ f g x₀ y₂ z₂) :
    ‖d₁.YPred - d₂.YPred‖ ^ 2 + 1 / 2 * ‖d₁.Z - d₂.Z‖ ^ 2 ≤
      fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
        (‖y₁ - y₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let b₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ b t ω x (y₁ (t, ω)) (z₁ (t, ω))
  let σ₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ σ t ω x (y₁ (t, ω)) (z₁ (t, ω))
  let b₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ b t ω x (y₂ (t, ω)) (z₂ (t, ω))
  let σ₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ σ t ω x (y₂ (t, ω)) (z₂ (t, ω))
  have hb₁_lip : ∀ t ω, LipschitzWith Lbx (b₁ t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hb_lip t ω x₁ x₂ (y₁ (t, ω)) (y₁ (t, ω)) (z₁ (t, ω)) (z₁ (t, ω))
  have hσ₁_lip : ∀ t ω, LipschitzWith Lσx (σ₁ t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hσ_lip t ω x₁ x₂ (y₁ (t, ω)) (y₁ (t, ω)) (z₁ (t, ω)) (z₁ (t, ω))
  have hb₂_lip : ∀ t ω, LipschitzWith Lbx (b₂ t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hb_lip t ω x₁ x₂ (y₂ (t, ω)) (y₂ (t, ω)) (z₂ (t, ω)) (z₂ (t, ω))
  let db : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ :=
    fun p ↦ b₁ p.1 p.2 (d₂.X p.1 p.2) - b₂ p.1 p.2 (d₂.X p.1 p.2)
  let dσ : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ :=
    fun p ↦ σ₁ p.1 p.2 (d₂.X p.1 p.2) - σ₂ p.1 p.2 (d₂.X p.1 p.2)
  obtain ⟨hdb_mem, hdb_sq_le⟩ :=
    coupled_diff_memLp_and_sq_le b hb_meas hb_lip d₂.fwd.predictable y₁ z₁ y₂ z₂
  obtain ⟨hdσ_mem, hdσ_sq_le⟩ :=
    coupled_diff_memLp_and_sq_le σ hσ_meas hσ_lip d₂.fwd.predictable y₁ z₁ y₂ z₂
  have hX_l2 := forward_sde_sub_l2_le hT b₁ σ₁ b₂ σ₂ x₀ d₁.X d₂.X d₁.H d₂.H
    d₁.fwd d₂.fwd (caratheodory_coeff_meas b hb_meas hb_lip y₁ z₁) hb₁_lip hσ₁_lip
    (caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 y₁ z₁)
    (caratheodory_coeff_meas b hb_meas hb_lip y₂ z₂) hb₂_lip
    (caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 y₂ z₂) hdb_mem hdσ_mem
  let E_F := Real.exp (1 + 2 * (T : ℝ) ^ 2 * (Lbx : ℝ) ^ 2 + 2 * (T : ℝ) * (Lσx : ℝ) ^ 2)
  let C_y := 4 * ((T : ℝ) * (Lby : ℝ) ^ 2 + (Lσy : ℝ) ^ 2) * E_F
  let C_z := 4 * ((T : ℝ) * (Lbz : ℝ) ^ 2 + (Lσz : ℝ) ^ 2) * E_F
  let M_X := max C_y C_z * (‖y₁ - y₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2)
  have hM_X_bound : ∀ t ≤ T, ∫ ω, (d₁.X t ω - d₂.X t ω) ^ 2 ∂wienerMeasure ≤ M_X := by
    intro t htT
    have ht1 := hX_l2 t htT
    have h_mul1 := mul_le_mul_of_nonneg_left hdb_sq_le (by positivity : 0 ≤ 2 * (T : ℝ))
    have h_mul2 := mul_le_mul_of_nonneg_left hdσ_sq_le (by positivity : 0 ≤ (2 : ℝ))
    have h_comb : 2 * (T : ℝ) * ∫ z, db z ^ 2 ∂μ_trim + 2 * ∫ z, dσ z ^ 2 ∂μ_trim ≤
        (4 * ((T : ℝ) * (Lby : ℝ) ^ 2 + (Lσy : ℝ) ^ 2)) * ‖y₁ - y₂‖ ^ 2 +
          (4 * ((T : ℝ) * (Lbz : ℝ) ^ 2 + (Lσz : ℝ) ^ 2)) * ‖z₁ - z₂‖ ^ 2 := by linarith
    have h_comb_e := mul_le_mul_of_nonneg_right h_comb (by positivity : 0 ≤ E_F)
    have h_cy_max : C_y * ‖y₁ - y₂‖ ^ 2 ≤ max C_y C_z * ‖y₁ - y₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h_cz_max : C_z * ‖z₁ - z₂‖ ^ 2 ≤ max C_y C_z * ‖z₁ - z₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have h_distrib : (4 * ((T : ℝ) * (Lby : ℝ) ^ 2 + (Lσy : ℝ) ^ 2) * ‖y₁ - y₂‖ ^ 2 +
          4 * ((T : ℝ) * (Lbz : ℝ) ^ 2 + (Lσz : ℝ) ^ 2) * ‖z₁ - z₂‖ ^ 2) * E_F =
        C_y * ‖y₁ - y₂‖ ^ 2 + C_z * ‖z₁ - z₂‖ ^ 2 := by
      dsimp only [C_y, C_z]; ring
    dsimp only [M_X]
    nlinarith [ht1, h_comb_e, h_cy_max, h_cz_max, h_distrib]
  let df : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun p ↦
    f p.1 p.2 (d₁.X p.1 p.2) (d₂.Y p.1 p.2) (d₂.Z p) -
      f p.1 p.2 (d₂.X p.1 p.2) (d₂.Y p.1 p.2) (d₂.Z p)
  have hdf_sm : StronglyMeasurable[wienerFiltration.predictable] df :=
    (caratheodory_triple_meas f hf_meas hf_lip
      (d₁.fwd.predictable.measurable.stronglyMeasurable)
      (d₂.y_pred.measurable.stronglyMeasurable) (Lp.stronglyMeasurable d₂.Z)).sub
    (caratheodory_triple_meas f hf_meas hf_lip
      (d₂.fwd.predictable.measurable.stronglyMeasurable)
      (d₂.y_pred.measurable.stronglyMeasurable) (Lp.stronglyMeasurable d₂.Z))
  have hdf_mem : MemLp df 2 μ_trim := by
    refine ((d₁.fwd.memLp.sub d₂.fwd.memLp).abs.const_mul (Lfx : ℝ)).mono'
      hdf_sm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hbd := hf_lip p.1 p.2 (d₁.X p.1 p.2) (d₂.X p.1 p.2)
      (d₂.Y p.1 p.2) (d₂.Y p.1 p.2) (d₂.Z p) (d₂.Z p)
    simp only [sub_self, abs_zero, mul_zero, add_zero] at hbd
    rw [Real.norm_eq_abs]
    change |df p| ≤ (Lfx : ℝ) * |d₁.X p.1 p.2 - d₂.X p.1 p.2|
    exact hbd
  have h_bsde := bsde_stability_le (Ly := Lfy) (Lz := Lfz) d₁.bwd d₂.bwd
    (fun t ω y₁' y₂' z₁' z₂' ↦ by
      simpa [sub_self] using hf_lip t ω (d₁.X t ω) (d₁.X t ω) y₁' y₂' z₁' z₂')
    hdf_mem
  have hY0_nn : 0 ≤ ∫ ω, (d₁.Y₀ ω - d₂.Y₀ ω) ^ 2 ∂wienerMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hY_eq_pred_int : ∫ s in Set.Ioc 0 T,
      ∫ ω, (d₁.Y s ω - d₂.Y s ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure =
      ‖d₁.YPred - d₂.YPred‖ ^ 2 := by
    have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (d₁.Y p.1 p.2 - d₂.Y p.1 p.2) ^ 2) =ᵐ[μ_trim]
        fun p ↦ (d₁.YPred - d₂.YPred) p ^ 2 := by
      filter_upwards [d₁.y_ae, d₂.y_ae, Lp.coeFn_sub d₁.YPred d₂.YPred] with p h1 h2 hsub
      have hsub' : (d₁.YPred - d₂.YPred) p = d₁.YPred p - d₂.YPred p := hsub
      rw [hsub', h1, h2]
    have h_prod_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod h_ae
    have h_swap := Measure.ae_ae_of_ae_prod h_prod_ae
    rw [← trimMeasureT_prod_integral_sq (d₁.YPred - d₂.YPred)]
    change ∫ s, ∫ ω, (d₁.Y s ω - d₂.Y s ω) ^ 2 ∂wienerMeasure
          ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T =
        ∫ s, ∫ ω, (d₁.YPred - d₂.YPred) (s, ω) ^ 2 ∂wienerMeasure
          ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T
    refine integral_congr_ae ?_
    filter_upwards [h_swap] with s hs
    exact integral_congr_ae hs
  have hZ_eq_pred_int : ∫ s in Set.Ioc 0 T,
      ∫ ω, (d₁.Z - d₂.Z) (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure = ‖d₁.Z - d₂.Z‖ ^ 2 :=
    trimMeasureT_prod_integral_sq (d₁.Z - d₂.Z)
  have h_xi_le : ∫ ω, (g ω (d₁.X T ω) - g ω (d₂.X T ω)) ^ 2 ∂wienerMeasure ≤
      (Lg : ℝ) ^ 2 * M_X := by
    have h1 : ∀ ω, (g ω (d₁.X T ω) - g ω (d₂.X T ω)) ^ 2 ≤
        (Lg : ℝ) ^ 2 * (d₁.X T ω - d₂.X T ω) ^ 2 := fun ω ↦ by
      have hl := (hg_lip ω).dist_le_mul (d₁.X T ω) (d₂.X T ω)
      simp only [Real.dist_eq] at hl
      have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2
      rw [sq_abs, mul_pow, sq_abs] at hp
      exact hp
    have hX₁T : MemLp (d₁.X T) 2 wienerMeasure := by
      obtain ⟨G₁, _, hX₁_ito⟩ := sde_eq_wienerItoProcess_ae d₁.fwd
        (caratheodory_coeff_meas b hb_meas hb_lip y₁ z₁) hb₁_lip
        (caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 y₁ z₁)
      exact (((memLp_const x₀).add (wienerDriftProcess_memLp T G₁ le_rfl)).add
        (wienerItoIntegralProcess_memLp T d₁.H le_rfl)).ae_eq
        (hX₁_ito.mono fun ω h ↦ (h T le_rfl).symm)
    have hX₂T : MemLp (d₂.X T) 2 wienerMeasure := by
      obtain ⟨G₂, _, hX₂_ito⟩ := sde_eq_wienerItoProcess_ae d₂.fwd
        (caratheodory_coeff_meas b hb_meas hb_lip y₂ z₂) hb₂_lip
        (caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 y₂ z₂)
      exact (((memLp_const x₀).add (wienerDriftProcess_memLp T G₂ le_rfl)).add
        (wienerItoIntegralProcess_memLp T d₂.H le_rfl)).ae_eq
        (hX₂_ito.mono fun ω h ↦ (h T le_rfl).symm)
    have hg₁_mem : MemLp (fun ω ↦ g ω (d₁.X T ω)) 2 wienerMeasure := by
      have h_eq1 : (fun ω ↦ d₁.Y₀ ω - wienerDriftProcess T d₁.β T ω +
          wienerItoIntegralProcess T d₁.Z T ω) =ᵐ[wienerMeasure] d₁.Y T :=
        d₁.bwd.process_eq.mono fun ω h ↦ (h T le_rfl).symm
      exact ((d₁.bwd.init_memLp.sub (wienerDriftProcess_memLp T d₁.β le_rfl)).add
        (wienerItoIntegralProcess_memLp T d₁.Z le_rfl)).ae_eq (h_eq1.trans d₁.bwd.terminal_ae)
    have hg₂_mem : MemLp (fun ω ↦ g ω (d₂.X T ω)) 2 wienerMeasure := by
      have h_eq2 : (fun ω ↦ d₂.Y₀ ω - wienerDriftProcess T d₂.β T ω +
          wienerItoIntegralProcess T d₂.Z T ω) =ᵐ[wienerMeasure] d₂.Y T :=
        d₂.bwd.process_eq.mono fun ω h ↦ (h T le_rfl).symm
      exact ((d₂.bwd.init_memLp.sub (wienerDriftProcess_memLp T d₂.β le_rfl)).add
        (wienerItoIntegralProcess_memLp T d₂.Z le_rfl)).ae_eq (h_eq2.trans d₂.bwd.terminal_ae)
    have h_int := integral_mono (hg₁_mem.sub hg₂_mem).integrable_sq
      ((hX₁T.sub hX₂T).integrable_sq.const_mul ((Lg : ℝ) ^ 2)) h1
    rw [integral_const_mul] at h_int
    exact h_int.trans (mul_le_mul_of_nonneg_left (hM_X_bound T le_rfl) (sq_nonneg _))
  have h_df_le : ∫ s in Set.Ioc 0 T, ∫ ω, df (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure ≤
      (T : ℝ) * (Lfx : ℝ) ^ 2 * M_X := by
    have hdf_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod hdf_mem
    have hX12_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (d₁.fwd.memLp.sub d₂.fwd.memLp)
    have h_int_le : ∫ s in Set.Ioc 0 T, ∫ ω, df (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure ≤
        ∫ _ in Set.Ioc 0 T, (Lfx : ℝ) ^ 2 * M_X ∂brownianTimeMeasure := by
      have h_fin : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) T) ≠ ⊤ := by
        rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_ne_top
      change ∫ s, ∫ ω, df (s, ω) ^ 2 ∂wienerMeasure
            ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T ≤
          ∫ _, (Lfx : ℝ) ^ 2 * M_X ∂MathFin.FilteredIto.CommonPredictable.timeMeasureT T
      have h_fin_t : IsFiniteMeasure (MathFin.FilteredIto.CommonPredictable.timeMeasureT T) :=
        ⟨by simpa [MathFin.FilteredIto.CommonPredictable.timeMeasureT] using h_fin.lt_top⟩
      refine integral_mono_ae hdf_prod.integrable_sq.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (μ := brownianTimeMeasure)
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T)),
        hdf_prod.integrable_sq.prod_right_ae,
        hX12_prod.integrable_sq.prod_right_ae] with s hs h1 h2
      have h_mono := integral_mono h1 (h2.const_mul ((Lfx : ℝ) ^ 2)) fun ω ↦ by
        have hl := hf_lip s ω (d₁.X s ω) (d₂.X s ω) (d₂.Y s ω) (d₂.Y s ω)
          (d₂.Z (s, ω)) (d₂.Z (s, ω))
        simp only [sub_self, abs_zero, mul_zero, add_zero] at hl
        have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2
        rw [sq_abs, mul_pow, sq_abs] at hp
        exact hp
      rw [integral_const_mul] at h_mono
      exact h_mono.trans (mul_le_mul_of_nonneg_left (hM_X_bound s hs.2) (sq_nonneg _))
    have h_const : ∫ _ in Set.Ioc 0 T, (Lfx : ℝ) ^ 2 * M_X ∂brownianTimeMeasure =
        (T : ℝ) * ((Lfx : ℝ) ^ 2 * M_X) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
        MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    linarith [h_int_le, h_const]
  have h_sum_le : ∫ ω, (g ω (d₁.X T ω) - g ω (d₂.X T ω)) ^ 2 ∂wienerMeasure +
      ∫ s in Set.Ioc 0 T, ∫ ω, df (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure ≤
      ((Lg : ℝ) ^ 2 + (T : ℝ) * (Lfx : ℝ) ^ 2) * M_X := by linarith [h_xi_le, h_df_le]
  have h_exp_le := mul_le_mul_of_nonneg_left h_sum_le
    (Real.exp_pos ((2 * (Lfy : ℝ) + 2 * (Lfz : ℝ) ^ 2 + 2) * (T : ℝ))).le
  have h_lhs_le : ‖d₁.YPred - d₂.YPred‖ ^ 2 + 1 / 2 * ‖d₁.Z - d₂.Z‖ ^ 2 ≤
      ∫ ω, (d₁.Y₀ ω - d₂.Y₀ ω) ^ 2 ∂wienerMeasure +
        ∫ s in Set.Ioc 0 T, ∫ ω, (d₁.Y s ω - d₂.Y s ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure +
        1 / 2 * ∫ s in Set.Ioc 0 T,
          ∫ ω, (d₁.Z - d₂.Z) (s, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
    rw [hY_eq_pred_int, hZ_eq_pred_int]
    linarith [hY0_nn]
  have h_rhs_eq : Real.exp ((2 * (Lfy : ℝ) + 2 * (Lfz : ℝ) ^ 2 + 2) * (T : ℝ)) *
        (((Lg : ℝ) ^ 2 + (T : ℝ) * (Lfx : ℝ) ^ 2) * M_X) =
      fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
        (‖y₁ - y₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2) := by
    dsimp only [fbsdeContractFactor, M_X, C_y, C_z, E_F]; ring
  exact h_lhs_le.trans (h_bsde.trans (h_exp_le.trans_eq h_rhs_eq))

/-! ### 3. Uniqueness and Banach contraction on small horizons (`16.16`) -/

private theorem predictableL2_zero_eq (u v : PredictableL2 wienerMeasure wienerFiltration 0) :
    u = v := by
  refine Lp.ext (ae_iff.mpr (measure_mono_null (Set.subset_univ _) ?_))
  rw [MathFin.FilteredIto.CommonPredictable.trimMeasureT,
    trim_measurableSet_eq wienerFiltration.predictable_le_prod MeasurableSet.univ,
    MathFin.FilteredIto.CommonPredictable.timeMeasureT, Set.Ioc_self,
    Measure.restrict_empty, Measure.zero_prod]
  rfl

/-- **Small-horizon uniqueness for coupled Lipschitz FBSDEs (`16.16`, [yongzhou1999]).** When
either `T = 0` or `fbsdeContractFactor T ... < 1 / 2`, any two `IsCoupledWienerFBSDESolution`s
coincide across all components `(X, H, Y₀, Z, β, Y)`. This differs from [yongzhou1999] by
giving an explicit polynomial-exponential contraction factor `fbsdeContractFactor`. -/
@[main_result,
  cite yongzhou1999 "Chapter 8, Theorem 2.1, Small-horizon uniqueness of coupled FBSDEs"
  (relation := adapted)]
theorem coupled_wiener_fbsde_uniqueness_small_horizon
    {T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0}
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hb_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ b p.1 p.2 x y z))
    (hσ_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ σ p.1 p.2 x y z))
    (hf_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 x y z))
    (hb_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
        (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|)
    (hσ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
        (Lσx : ℝ) * |x₁ - x₂| + (Lσy : ℝ) * |y₁ - y₂| + (Lσz : ℝ) * |z₁ - z₂|)
    (hf_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
        (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|)
    (hb0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ) (hg_lip : ∀ ω, LipschitzWith Lg (g ω))
    (h_small : T = 0 ∨ fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg < 1 / 2)
    (x₀ : ℝ)
    {X₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H₁ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₁ β₁ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₁₀ : C(ℝ≥0, ℝ) → ℝ}
    {X₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z₂ β₂ : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₂₀ : C(ℝ≥0, ℝ) → ℝ}
    (h1 : IsCoupledWienerFBSDESolution T b σ f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀)
    (h2 : IsCoupledWienerFBSDESolution T b σ f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀) :
    (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
      (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have hY₁_mem := bsde_y_memLp h1.backward h1.y_predictable
  have hY₂_mem := bsde_y_memLp h2.backward h2.y_predictable
  let Y₁p : PredictableL2 wienerMeasure wienerFiltration T := hY₁_mem.toLp _
  let Y₂p : PredictableL2 wienerMeasure wienerFiltration T := hY₂_mem.toLp _
  have hY_eq : Y₁p = Y₂p ∧ Z₁ = Z₂ := by
    rcases eq_or_ne T 0 with rfl | hT0
    · exact ⟨predictableL2_zero_eq _ _, predictableL2_zero_eq _ _⟩
    · have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      have h_lt : fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg < 1 / 2 := by
        rcases h_small with rfl | h
        · exact absurd rfl hT0
        · exact h
      let mk_data {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
          {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
          {Y₀ : C(ℝ≥0, ℝ) → ℝ} (Yp : PredictableL2 wienerMeasure wienerFiltration T)
          (hYp : ⇑Yp =ᵐ[μ_trim] fun p ↦ Y p.1 p.2)
          (hs : IsCoupledWienerFBSDESolution T b σ f g x₀ X H Y Z β Y₀) :
          CoupledFBSDEData T b σ f g x₀ Yp Z :=
        ⟨X, H, Y, Z, β, Y₀, Yp, ⟨hs.forward.predictable, hs.forward.memLp, by
          filter_upwards [hs.forward.diffusion, hYp] with p hp hy
          have hp' : (H : PredictableL2 wienerMeasure wienerFiltration T) p =
              σ p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (Z p) := hp
          have hy' : Yp p = Y p.1 p.2 := hy
          exact hp'.trans (by rw [hy']), by
          have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (Z p)) =ᵐ[μ_trim]
              fun p ↦ b p.1 p.2 (X p.1 p.2) (Yp p) (Z p) := by
            filter_upwards [hYp] with p hy
            have hy' : Yp p = Y p.1 p.2 := hy
            rw [hy']
          have h_swap := Measure.ae_ae_of_ae_prod
            ((Measure.measurePreserving_swap (μ := wienerMeasure)
              (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
              (ae_of_ae_trim wienerFiltration.predictable_le_prod h_ae))
          filter_upwards [hs.forward.equation, h_swap] with ω heq hω t htT
          have h_eq := heq t htT
          have h_ioc : ∫ s in Set.Ioc 0 t, b s ω (X s ω) (Y s ω) (Z (s, ω)) ∂brownianTimeMeasure =
              ∫ s in Set.Ioc 0 t, b s ω (X s ω) (Yp (s, ω)) (Z (s, ω)) ∂brownianTimeMeasure := by
            refine integral_congr_ae ?_
            have hω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
                b s ω (X s ω) (Y s ω) (Z (s, ω)) =
                  b s ω (X s ω) (Yp (s, ω)) (Z (s, ω)) := hω
            rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
            exact ae_restrict_of_ae hω'
          rw [← h_ioc]
          exact h_eq⟩, hs.backward, hs.y_predictable, hYp⟩
      have h_st := coupled_fbsde_pair_stability hT b σ f hb_meas hσ_meas hf_meas hb_lip hσ_lip
        hf_lip hb0 g hg_lip
        (mk_data Y₁p hY₁_mem.coeFn_toLp h1) (mk_data Y₂p hY₂_mem.coeFn_toLp h2)
      have h_st' : ‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2 ≤
          fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
            (‖Y₁p - Y₂p‖ ^ 2 + ‖Z₁ - Z₂‖ ^ 2) := h_st
      have h_norm_nn : 0 ≤ ‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2 := by positivity
      have h_cf_nn : 0 ≤ fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg := by
        dsimp only [fbsdeContractFactor]; positivity
      have h_sum_le : ‖Y₁p - Y₂p‖ ^ 2 + ‖Z₁ - Z₂‖ ^ 2 ≤
          2 * (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2) := by
        linarith [sq_nonneg ‖Y₁p - Y₂p‖]
      have h_mul := mul_le_mul_of_nonneg_left h_sum_le h_cf_nn
      have h_contra : (1 - 2 * fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg) *
          (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2) ≤ 0 := by
        have h_exp : (1 - 2 * fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg) *
              (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2) =
            (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2) -
              2 * (fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
                (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2)) := by ring
        have h_mul' : fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
              (‖Y₁p - Y₂p‖ ^ 2 + ‖Z₁ - Z₂‖ ^ 2) ≤
            2 * (fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg *
              (‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2)) := by linarith [h_mul]
        linarith [h_st', h_mul', h_exp]
      have h_pos : 0 < 1 - 2 * fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg := by
        linarith
      have h_zero : ‖Y₁p - Y₂p‖ ^ 2 + 1 / 2 * ‖Z₁ - Z₂‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h_contra h_pos) h_norm_nn
      have hy0 : ‖Y₁p - Y₂p‖ ^ 2 = 0 := by linarith [sq_nonneg ‖Z₁ - Z₂‖]
      have hz0 : ‖Z₁ - Z₂‖ ^ 2 = 0 := by linarith [sq_nonneg ‖Y₁p - Y₂p‖]
      exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)),
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz0))⟩
  obtain ⟨hYp_eq, hZ_eq⟩ := hY_eq
  let b₂_yz : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ b t ω x (Y₂p (t, ω)) (Z₂ (t, ω))
  let σ₂_yz : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ σ t ω x (Y₂p (t, ω)) (Z₂ (t, ω))
  have hb₂_lip : ∀ t ω, LipschitzWith Lbx (b₂_yz t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hb_lip t ω x₁ x₂ (Y₂p (t, ω)) (Y₂p (t, ω)) (Z₂ (t, ω)) (Z₂ (t, ω))
  have hσ₂_lip : ∀ t ω, LipschitzWith Lσx (σ₂_yz t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hσ_lip t ω x₁ x₂ (Y₂p (t, ω)) (Y₂p (t, ω)) (Z₂ (t, ω)) (Z₂ (t, ω))
  have hσ0_yz : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ₂_yz p.1 p.2 0) 2 μ_trim := by
    refine ((Lp.memLp H₂).abs.add (h2.forward.memLp.abs.const_mul (Lσx : ℝ))).mono'
      (caratheodory_coeff_meas σ hσ_meas hσ_lip Y₂p Z₂ 0).aestronglyMeasurable ?_
    filter_upwards [h2.forward.diffusion, hY₂_mem.coeFn_toLp] with p hH hy
    have hy' : Y₂p p = Y₂ p.1 p.2 := hy
    have hH' : H₂ p = σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p) := hH
    have hbd := hσ_lip p.1 p.2 0 (X₂ p.1 p.2) (Y₂p p) (Y₂p p) (Z₂ p) (Z₂ p)
    simp only [sub_self, abs_zero, mul_zero, add_zero, zero_sub, abs_neg] at hbd
    have htri := abs_sub_abs_le_abs_sub (σ₂_yz p.1 p.2 0) (H₂ p)
    have h_le : |σ₂_yz p.1 p.2 0| ≤ |H₂ p| + (Lσx : ℝ) * |X₂ p.1 p.2| := by
      dsimp only [σ₂_yz] at htri ⊢
      have h_eq : σ p.1 p.2 (X₂ p.1 p.2) (Y₂p (p.1, p.2)) (Z₂ (p.1, p.2)) = H₂ p := by
        have hH'' : H₂ p = σ p.1 p.2 (X₂ p.1 p.2) (Y₂p p) (Z₂ p) := by rw [← hy'] at hH'; exact hH'
        exact hH''.symm
      change |σ p.1 p.2 0 (Y₂p (p.1, p.2)) (Z₂ (p.1, p.2))| - |H₂ p| ≤
        |σ p.1 p.2 0 (Y₂p (p.1, p.2)) (Z₂ (p.1, p.2)) - H₂ p| at htri
      rw [← h_eq] at htri ⊢
      linarith [htri, hbd]
    rw [Real.norm_eq_abs]
    change |σ₂_yz p.1 p.2 0| ≤ |H₂ p| + (Lσx : ℝ) * |X₂ p.1 p.2|
    exact h_le
  have h1_as_2_fwd : IsRandomSDESolution T ContinuousMap.measurable_eval b₂_yz σ₂_yz x₀ X₁ H₁ := by
    refine ⟨h1.forward.predictable, h1.forward.memLp, ?_, ?_⟩
    · filter_upwards [h1.forward.diffusion, hY₁_mem.coeFn_toLp] with p hp hy
      have hy' : Y₁p p = Y₁ p.1 p.2 := hy
      have hp' : (H₁ : PredictableL2 wienerMeasure wienerFiltration T) p =
          σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p) := hp
      exact hp'.trans (by dsimp only [σ₂_yz]; rw [← hy', hYp_eq, hZ_eq])
    · have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p)) =ᵐ[μ_trim]
          fun p ↦ b₂_yz p.1 p.2 (X₁ p.1 p.2) := by
        filter_upwards [hY₁_mem.coeFn_toLp] with p hy
        have hy' : Y₁p p = Y₁ p.1 p.2 := hy
        dsimp only [b₂_yz]; rw [← hy', hYp_eq, hZ_eq]
      have h_swap := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := wienerMeasure)
          (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
          (ae_of_ae_trim wienerFiltration.predictable_le_prod h_ae))
      filter_upwards [h1.forward.equation, h_swap] with ω heq hω t htT
      have h_ioc : ∫ s in Set.Ioc 0 t, b s ω (X₁ s ω) (Y₁ s ω) (Z₁ (s, ω)) ∂brownianTimeMeasure =
          ∫ s in Set.Ioc 0 t, b₂_yz s ω (X₁ s ω) ∂brownianTimeMeasure := by
        refine integral_congr_ae ?_
        have hω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
            b s ω (X₁ s ω) (Y₁ s ω) (Z₁ (s, ω)) = b₂_yz s ω (X₁ s ω) := hω
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        exact ae_restrict_of_ae hω'
      rw [← h_ioc]
      exact heq t htT
  have h2_as_2_fwd : IsRandomSDESolution T ContinuousMap.measurable_eval b₂_yz σ₂_yz x₀ X₂ H₂ := by
    refine ⟨h2.forward.predictable, h2.forward.memLp, ?_, ?_⟩
    · filter_upwards [h2.forward.diffusion, hY₂_mem.coeFn_toLp] with p hp hy
      have hy' : Y₂p p = Y₂ p.1 p.2 := hy
      have hp' : (H₂ : PredictableL2 wienerMeasure wienerFiltration T) p =
          σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p) := hp
      exact hp'.trans (by dsimp only [σ₂_yz]; rw [hy'])
    · have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p)) =ᵐ[μ_trim]
          fun p ↦ b₂_yz p.1 p.2 (X₂ p.1 p.2) := by
        filter_upwards [hY₂_mem.coeFn_toLp] with p hy
        have hy' : Y₂p p = Y₂ p.1 p.2 := hy
        dsimp only [b₂_yz]; rw [hy']
      have h_swap := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := wienerMeasure)
          (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
          (ae_of_ae_trim wienerFiltration.predictable_le_prod h_ae))
      filter_upwards [h2.forward.equation, h_swap] with ω heq hω t htT
      have h_ioc : ∫ s in Set.Ioc 0 t, b s ω (X₂ s ω) (Y₂ s ω) (Z₂ (s, ω)) ∂brownianTimeMeasure =
          ∫ s in Set.Ioc 0 t, b₂_yz s ω (X₂ s ω) ∂brownianTimeMeasure := by
        refine integral_congr_ae ?_
        have hω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
            b s ω (X₂ s ω) (Y₂ s ω) (Z₂ (s, ω)) = b₂_yz s ω (X₂ s ω) := hω
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        exact ae_restrict_of_ae hω'
      rw [← h_ioc]
      exact heq t htT
  obtain ⟨X_u, H_u, _, _, hXuniq⟩ := exists_unique_random_lipschitz_sde
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) b₂_yz σ₂_yz (caratheodory_coeff_meas b hb_meas hb_lip Y₂p Z₂)
    (caratheodory_coeff_meas σ hσ_meas hσ_lip Y₂p Z₂) hb₂_lip hσ₂_lip
    (caratheodory_coeff_memLp0 b hb_meas hb_lip hb0 Y₂p Z₂) hσ0_yz x₀
  have hX12 : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
    filter_upwards [hXuniq X₁ H₁ h1_as_2_fwd, hXuniq X₂ H₂ h2_as_2_fwd] with ω hw1 hw2 t ht
    rw [hw1 t ht, hw2 t ht]
  have hX12_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X₁ z.1 z.2) =ᵐ[μ_trim] fun z ↦ X₂ z.1 z.2 := by
    refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod
      T wienerFiltration (measurableSet_eq_fun
        (h1.forward.predictable.measurable.mono le_rfl le_rfl)
        (h2.forward.predictable.measurable.mono le_rfl le_rfl)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae hX12] with z hz hω
    exact hω z.1 hz.2
  have hH12 : H₁ = H₂ := by
    refine Lp.ext ?_
    filter_upwards [h1_as_2_fwd.diffusion, h2_as_2_fwd.diffusion, hX12_trim] with z hz1 hz2 hx
    exact hz1.trans ((congrArg (σ₂_yz z.1 z.2) hx).trans hz2.symm)
  have h1_as_2_bwd : IsWienerBSDESolution T (fun t ω y z ↦ f t ω (X₂ t ω) y z)
      (fun ω ↦ g ω (X₂ T ω)) Y₁ Z₁ β₁ Y₁₀ := by
    refine ⟨h1.backward.init_meas, h1.backward.init_memLp, h1.backward.process_eq, ?_, ?_⟩
    · filter_upwards [h1.backward.driver_ae, hX12_trim] with p hp hx
      have hp' : β₁ p = f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p) := hp
      have hx' : X₁ p.1 p.2 = X₂ p.1 p.2 := hx
      change β₁ p = f p.1 p.2 (X₂ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p)
      rw [hp', hx']
    · filter_upwards [h1.backward.terminal_ae, hX12] with ω hω hx
      exact hω.trans (congrArg (g ω) (hx T le_rfl))
  obtain ⟨hY012, hZ12, hβ12, hY12⟩ := bsde_uniqueness_of_lipschitz (Ly := Lfy) (Lz := Lfz)
    h1_as_2_bwd h2.backward
    (fun t ω y₁' y₂' z₁' z₂' ↦ by
      simpa [sub_self] using hf_lip t ω (X₂ t ω) (X₂ t ω) y₁' y₂' z₁' z₂')
  exact ⟨hX12, hH12, hY012, hZ12, hβ12, hY12⟩

/-- **Small-horizon existence and uniqueness for coupled Lipschitz FBSDEs (`16.16`,
[yongzhou1999]).** Under the diffusion-coupling condition `4 e Lg² max(Lσy², Lσz²) < 1 / 16`
(automatic whenever `σ` is independent of `(y, z)`), there exists `T₀ > 0` such that on every
horizon `T ≤ T₀` with `HasMartingaleRepresentation T`, the coupled FBSDE admits a unique solution
via Banach contraction on `PredictableL2 × PredictableL2`. This differs from [yongzhou1999] by
isolating the explicit diffusion-coupling threshold `4 e Lg² max(Lσy², Lσz²) < 1 / 16`. -/
@[main_result, cite yongzhou1999
  "Chapter 8, Theorem 2.1, Small-horizon existence and uniqueness of coupled FBSDEs"
  (relation := adapted)]
theorem existsUnique_coupled_wiener_fbsde_small_horizon
    (Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0)
    (h_coupling : 4 * Real.exp 1 * (Lg : ℝ) ^ 2 * max ((Lσy : ℝ) ^ 2) ((Lσz : ℝ) ^ 2) < 1 / 16) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ (T : ℝ≥0), T ≤ T₀ → HasMartingaleRepresentation T →
      ∀ (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ),
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ σ p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 x y z)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
          (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
          (Lσx : ℝ) * |x₁ - x₂| + (Lσy : ℝ) * |y₁ - y₂| + (Lσz : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
          (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        ∀ (g : C(ℝ≥0, ℝ) → ℝ → ℝ),
          (∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x)) →
          (∀ ω, LipschitzWith Lg (g ω)) →
          MemLp (fun ω ↦ g ω 0) 2 wienerMeasure →
          ∀ (x₀ : ℝ),
            (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ f g x₀ X H Y Z β Y₀) ∧
            ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
              (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
                (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
                (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let θ : ℝ → ℝ := fun r ↦
    Real.exp ((2 * (Lfy : ℝ) + 2 * (Lfz : ℝ) ^ 2 + 2) * r) *
      ((Lg : ℝ) ^ 2 + r * (Lfx : ℝ) ^ 2) *
      max (4 * (r * (Lby : ℝ) ^ 2 + (Lσy : ℝ) ^ 2) *
          Real.exp (1 + 2 * r ^ 2 * (Lbx : ℝ) ^ 2 + 2 * r * (Lσx : ℝ) ^ 2))
        (4 * (r * (Lbz : ℝ) ^ 2 + (Lσz : ℝ) ^ 2) *
          Real.exp (1 + 2 * r ^ 2 * (Lbx : ℝ) ^ 2 + 2 * r * (Lσx : ℝ) ^ 2))
  have hθ_cont : Continuous θ := by
    dsimp only [θ]; continuity
  have hθ0 : θ 0 = 4 * Real.exp 1 * (Lg : ℝ) ^ 2 * max ((Lσy : ℝ) ^ 2) ((Lσz : ℝ) ^ 2) := by
    dsimp only [θ]
    simp only [mul_zero, zero_mul, add_zero, zero_add, Real.exp_zero, one_mul, zero_pow two_ne_zero]
    rw [← max_mul_of_nonneg _ _ (Real.exp_pos _).le,
      ← mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 4)]
    ring
  have h_nhds := (hθ_cont.tendsto 0).eventually (gt_mem_nhds (hθ0 ▸ h_coupling))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_nhds
  refine ⟨⟨δ / 2, (half_pos hδ_pos).le⟩, NNReal.coe_pos.mp (half_pos hδ_pos), ?_⟩
  intro T hT_le hMRT b σ f hb_meas hσ_meas hf_meas hb_lip hσ_lip hf_lip hb0 hσ0 hf0
    g hg_meas hg_lip hg0 x₀
  have hT_factor : fbsdeContractFactor T Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg < 1 / 16 := by
    have h_dist : dist (T : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg T.coe_nonneg]
      exact (NNReal.coe_le_coe.mpr hT_le).trans_lt (half_lt_self hδ_pos)
    exact hδ h_dist
  let P2 := PredictableL2 wienerMeasure wienerFiltration T
  let data : (p : P2 × P2) → CoupledFBSDEData T b σ f g x₀ p.1 p.2 := fun p ↦
    Classical.choice (exists_coupledFBSDEData hMRT b σ f hb_meas hσ_meas hf_meas
      hb_lip hσ_lip hf_lip hb0 hσ0 hf0 g hg_meas hg_lip hg0 x₀ p.1 p.2)
  let Φ : P2 × P2 → P2 × P2 := fun p ↦ ((data p).YPred, (data p).Z)
  have h_contract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩
    rcases eq_or_ne T 0 with rfl | hT0
    · have hp : Φ p₁ = Φ p₂ :=
        Prod.ext (predictableL2_zero_eq _ _) (predictableL2_zero_eq _ _)
      rw [hp, edist_self]
      exact bot_le
    · have hTpos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      have h_st := coupled_fbsde_pair_stability hTpos b σ f hb_meas hσ_meas hf_meas hb_lip hσ_lip
        hf_lip hb0 g hg_lip (data p₁) (data p₂)
      have h_max_lhs : dist (Φ p₁) (Φ p₂) ^ 2 ≤
          2 * (‖(data p₁).YPred - (data p₂).YPred‖ ^ 2 +
            1 / 2 * ‖(data p₁).Z - (data p₂).Z‖ ^ 2) := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        rcases le_total ‖(data p₁).YPred - (data p₂).YPred‖ ‖(data p₁).Z - (data p₂).Z‖ with h | h
        · rw [max_eq_right h]
          linarith [sq_nonneg ‖(data p₁).YPred - (data p₂).YPred‖,
            sq_nonneg ‖(data p₁).Z - (data p₂).Z‖]
        · rw [max_eq_left h]
          linarith [sq_nonneg ‖(data p₁).YPred - (data p₂).YPred‖,
            sq_nonneg ‖(data p₁).Z - (data p₂).Z‖]
      have h_max_rhs : ‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2 ≤ 2 * dist p₁ p₂ ^ 2 := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖) 2
        linarith
      have h_dist_sq : dist (Φ p₁) (Φ p₂) ^ 2 ≤ ((1 / 2 : ℝ) * dist p₁ p₂) ^ 2 := by
        have h_nn : 0 ≤ ‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2 := by positivity
        nlinarith [h_max_lhs, h_st, h_max_rhs, hT_factor]
      have h_sqrt := Real.sqrt_le_sqrt h_dist_sq
      rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h_sqrt
      rw [edist_dist, edist_dist]
      have h_half : ((1 / 2 : ℝ≥0) : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by simp
      rw [h_half, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.ofReal_le_ofReal h_sqrt
  obtain ⟨p_star, hp_fix, _⟩ := h_contract.exists_fixedPoint (0, 0) (edist_lt_top _ _).ne
  let d := data p_star
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have hp1 : d.YPred = p_star.1 := congrArg Prod.fst hp_fix
  have hp2 : d.Z = p_star.2 := congrArg Prod.snd hp_fix
  have hY_eq_p1 : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ d.Y p.1 p.2) =ᵐ[μ_trim] ⇑p_star.1 :=
    d.y_ae.symm.trans (by rw [hp1])
  have h_fwd_sol : IsRandomSDESolution T ContinuousMap.measurable_eval
      (fun t ω x ↦ b t ω x (d.Y t ω) (d.Z (t, ω)))
      (fun t ω x ↦ σ t ω x (d.Y t ω) (d.Z (t, ω))) x₀ d.X d.H := by
    refine ⟨d.fwd.predictable, d.fwd.memLp, ?_, ?_⟩
    · filter_upwards [d.fwd.diffusion, hY_eq_p1] with p hp hy
      have hp' : (d.H : PredictableL2 wienerMeasure wienerFiltration T) p =
          σ p.1 p.2 (d.X p.1 p.2) (p_star.1 p) (p_star.2 p) := hp
      have hy' : d.Y p.1 p.2 = p_star.1 p := hy
      exact hp'.trans (by rw [hy', hp2])
    · have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            b p.1 p.2 (d.X p.1 p.2) (p_star.1 p) (p_star.2 p)) =ᵐ[μ_trim]
          fun p ↦ b p.1 p.2 (d.X p.1 p.2) (d.Y p.1 p.2) (d.Z p) := by
        filter_upwards [hY_eq_p1] with p hy
        have hy' : d.Y p.1 p.2 = p_star.1 p := hy
        rw [hy', hp2]
      have h_swap := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := wienerMeasure)
          (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
          (ae_of_ae_trim wienerFiltration.predictable_le_prod h_ae))
      filter_upwards [d.fwd.equation, h_swap] with ω heq hω t htT
      have h_ioc : ∫ s in Set.Ioc 0 t,
            b s ω (d.X s ω) (p_star.1 (s, ω)) (p_star.2 (s, ω)) ∂brownianTimeMeasure =
          ∫ s in Set.Ioc 0 t,
            b s ω (d.X s ω) (d.Y s ω) (d.Z (s, ω)) ∂brownianTimeMeasure := by
        refine integral_congr_ae ?_
        have hω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
            b s ω (d.X s ω) (p_star.1 (s, ω)) (p_star.2 (s, ω)) =
              b s ω (d.X s ω) (d.Y s ω) (d.Z (s, ω)) := hω
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        exact ae_restrict_of_ae hω'
      rw [← h_ioc]
      exact heq t htT
  refine ⟨⟨d.X, d.H, d.Y, d.Z, d.β, d.Y₀, ⟨h_fwd_sol, d.bwd, d.y_pred⟩⟩, ?_⟩
  intro X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ h1 h2
  exact coupled_wiener_fbsde_uniqueness_small_horizon b σ f hb_meas hσ_meas hf_meas
    hb_lip hσ_lip hf_lip hb0 g hg_lip (Or.inr (hT_factor.trans (by norm_num))) x₀ h1 h2

/-- **Small-horizon existence and uniqueness for drift-coupled FBSDEs (`16.16`).**
When the forward diffusion `σ(t, ω, x)` does not depend on `(y, z)`, the coupling condition holds
unconditionally, yielding small-horizon well-posedness for arbitrary Lipschitz constants. -/
theorem existsUnique_coupled_wiener_fbsde_small_horizon_drift
    (Lbx Lby Lbz Lσx Lfx Lfy Lfz Lg : ℝ≥0) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ (T : ℝ≥0), T ≤ T₀ → HasMartingaleRepresentation T →
      ∀ (b f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ) (σ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ),
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x y z)) →
        (∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ σ p.1 p.2 x)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 x y z)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
          (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|) →
        (∀ t ω, LipschitzWith Lσx (σ t ω)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
          (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ p.1 p.2 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
          (MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) T wienerFiltration) →
        ∀ (g : C(ℝ≥0, ℝ) → ℝ → ℝ),
          (∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x)) →
          (∀ ω, LipschitzWith Lg (g ω)) →
          MemLp (fun ω ↦ g ω 0) 2 wienerMeasure →
          ∀ (x₀ : ℝ),
            let σ' := fun t ω x (_ _ : ℝ) ↦ σ t ω x
            (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ' f g x₀ X H Y Z β Y₀) ∧
            ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
              IsCoupledWienerFBSDESolution T b σ' f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
              IsCoupledWienerFBSDESolution T b σ' f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
              (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
                (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
                (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  obtain ⟨T₀, hT₀, h_main⟩ := existsUnique_coupled_wiener_fbsde_small_horizon
    Lbx Lby Lbz Lσx 0 0 Lfx Lfy Lfz Lg (by simp)
  refine ⟨T₀, hT₀, fun T hT hMRT b f σ hb_meas hσ_meas hf_meas hb_lip hσ_lip hf_lip
    hb0 hσ0 hf0 g hg_meas hg_lip hg0 x₀ ↦ ?_⟩
  exact h_main T hT hMRT b (fun t ω x _ _ ↦ σ t ω x) f hb_meas (fun x _ _ ↦ hσ_meas x) hf_meas
    hb_lip
    (fun t ω x₁ x₂ _ _ _ _ ↦ by
      have hl := (hσ_lip t ω).dist_le_mul x₁ x₂
      simpa [Real.dist_eq] using hl)
    hf_lip hb0 hσ0 hf0 g hg_meas hg_lip hg0 x₀

end OptimizationDynamics.OptimalControl.Stochastic
