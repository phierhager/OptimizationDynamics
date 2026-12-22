/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.BSDEStability
import OptimizationDynamics.OptimalControl.Stochastic.ItoFormulaPathwiseTD
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct

/-!
# BSDE Existence, Feynman–Kac Representation, and Positivity Comparison (`16.15`)

This module proves the main existence, PDE representation, and comparison theorems for backward
stochastic differential equations on `[0, T]`:

* `existsUnique_wiener_bsde_of_mrt`: Pardoux–Peng global existence and uniqueness of Lipschitz
  BSDEs under the Brownian martingale representation property `HasMartingaleRepresentation T`,
  via a `1/2`-contraction on exponentially weighted `PredictableL2 × PredictableL2`.
* `exists_markovian_bsde_from_pde`: Markovian BSDE solution produced from a `C^{1,2}` semilinear
  PDE solution via `wiener_ito_formula_td`.
* `linear_bsde_zero_z_nonneg`: positivity comparison for `Z`-independent linear BSDEs via
  deterministic Fubini integration and the Brownian Itô martingale property.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Exponential time rescaling of predictable `L²` processes -/

theorem measurable_fst_predictable :
    Measurable[wienerFiltration.predictable, inferInstance]
      (Prod.fst : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0) := by
  let _ : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi ℝ≥0]
  refine measurable_generateFrom fun s hs ↦ ?_
  rcases hs with ⟨a, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    (Or.inr ⟨a, Set.univ, MeasurableSet.univ, by ext p; simp⟩)

private theorem scalePredictable_memLp (T : ℝ≥0) (a : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Real.exp (a * (p.1 : ℝ)) * u p) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have h_fst_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Real.exp (a * (p.1 : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      measurable_fst_predictable).stronglyMeasurable
  have h_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Real.exp (a * (p.1 : ℝ)) * u p) :=
    h_fst_sm.mul (Lp.stronglyMeasurable u)
  have h_bound_mem : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Real.exp (|a| * (T : ℝ)) * ‖u p‖) 2
      μ_trim :=
    ((Lp.memLp u).norm.const_mul (Real.exp (|a| * (T : ℝ)))).ae_eq
      (ae_of_all _ fun _ ↦ rfl)
  refine h_bound_mem.mono' h_sm.aestronglyMeasurable ?_
  filter_upwards [MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT
    (μ := wienerMeasure) T wienerFiltration] with p hp
  have h_exp : Real.exp (a * (p.1 : ℝ)) ≤ Real.exp (|a| * (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    calc a * (p.1 : ℝ) ≤ |a| * (p.1 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) p.1.coe_nonneg
      _ ≤ |a| * (T : ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp.2) (abs_nonneg a)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h_exp (abs_nonneg _)

private noncomputable def scalePredictable (T : ℝ≥0) (a : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  (scalePredictable_memLp T a u).toLp _

private theorem scalePredictable_ae (T : ℝ≥0) (a : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    ⇑(scalePredictable T a u) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun p ↦ Real.exp (a * (p.1 : ℝ)) * u p :=
  (scalePredictable_memLp T a u).coeFn_toLp

private theorem scalePredictable_neg_cancel (T : ℝ≥0) (a : ℝ)
    (u : PredictableL2 wienerMeasure wienerFiltration T) :
    scalePredictable T (-a) (scalePredictable T a u) = u := by
  refine Lp.ext ?_
  filter_upwards [scalePredictable_ae T (-a) (scalePredictable T a u),
    scalePredictable_ae T a u] with p h1 h2
  have h1' : scalePredictable T (-a) (scalePredictable T a u) p =
      Real.exp (-a * (p.1 : ℝ)) * scalePredictable T a u p := h1
  have h2' : scalePredictable T a u p = Real.exp (a * (p.1 : ℝ)) * u p := h2
  rw [h1', h2', ← mul_assoc, ← Real.exp_add, show -a * (p.1 : ℝ) + a * (p.1 : ℝ) = 0 by ring,
    Real.exp_zero, one_mul]

private theorem scalePredictable_sub_norm_sq (T : ℝ≥0) (a : ℝ)
    (u v : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖scalePredictable T a u - scalePredictable T a v‖ ^ 2 =
      ∫ s in Set.Ioc 0 T, Real.exp (2 * a * (s : ℝ)) *
        (∫ ω, (u - v) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  rw [MathFin.lp_two_norm_sq (g := scalePredictable T a u - scalePredictable T a v)]
  have h_trim : (∫ p, (scalePredictable T a u - scalePredictable T a v) p ^ 2 ∂μ_trim) =
      ∫ p, (scalePredictable T a u - scalePredictable T a v) p ^ 2 ∂(μT.prod wienerMeasure) :=
    (integral_trim wienerFiltration.predictable_le_prod
      (((Lp.stronglyMeasurable (scalePredictable T a u - scalePredictable T a v)).pow 2))).symm
  have h_diff_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp (scalePredictable T a u - scalePredictable T a v))
  rw [h_trim, integral_prod _ h_diff_mem.integrable_sq]
  have h_ae : (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        (scalePredictable T a u - scalePredictable T a v) p ^ 2) =ᵐ[μT.prod wienerMeasure]
      fun p ↦ Real.exp (2 * a * (p.1 : ℝ)) * (u - v) p ^ 2 := by
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
        (Lp.coeFn_sub (scalePredictable T a u) (scalePredictable T a v)),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (scalePredictable_ae T a u),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (scalePredictable_ae T a v),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub u v)]
      with p hsub hu hv huv
    have h1 : (scalePredictable T a u - scalePredictable T a v) p =
        scalePredictable T a u p - scalePredictable T a v p := hsub
    have h2 : scalePredictable T a u p = Real.exp (a * (p.1 : ℝ)) * u p := hu
    have h3 : scalePredictable T a v p = Real.exp (a * (p.1 : ℝ)) * v p := hv
    have h4 : (u - v) p = u p - v p := huv
    rw [h1, h2, h3, h4]
    have h_exp : Real.exp (2 * a * (p.1 : ℝ)) = Real.exp (a * (p.1 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h_exp]; ring
  have h_s_ae := Measure.ae_ae_of_ae_prod h_ae
  refine integral_congr_ae ?_
  filter_upwards [h_s_ae] with s hs
  calc (∫ ω, (scalePredictable T a u - scalePredictable T a v) (s, ω) ^ 2 ∂wienerMeasure)
      = ∫ ω, Real.exp (2 * a * (s : ℝ)) * (u - v) (s, ω) ^ 2 ∂wienerMeasure :=
        integral_congr_ae hs
    _ = Real.exp (2 * a * (s : ℝ)) * ∫ ω, (u - v) (s, ω) ^ 2 ∂wienerMeasure :=
        integral_const_mul _ _

private theorem backwardDrift_neg_ae (T : ℝ≥0)
    (β : PredictableL2 wienerMeasure wienerFiltration T) :
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) p.1 p.2)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
      fun p ↦ -wienerDriftProcess T β p.1 p.2 := by
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have h_sm1 : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) p.1 p.2) :=
    MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval (-β)
  have h_sm2 : StronglyMeasurable[wienerFiltration.predictable]
      (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ -wienerDriftProcess T β p.1 p.2) :=
    (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval β).neg
  have hC : MeasurableSet[wienerFiltration.predictable]
      {p : ℝ≥0 × C(ℝ≥0, ℝ) | wienerDriftProcess T (-β) p.1 p.2 =
        -wienerDriftProcess T β p.1 p.2} := by
    let _ : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    exact measurableSet_eq_fun h_sm1.measurable h_sm2.measurable
  refine MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration hC ?_
  have h_mem1 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T (stronglyMeasurable_const) (memLp_const 0) (-β) 0)
  have h_mem2 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T (stronglyMeasurable_const) (memLp_const 0) β 0)
  have h_int_sq : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (wienerDriftProcess T (-β) p.1 p.2 + wienerDriftProcess T β p.1 p.2) ^ 2)
      (μT.prod wienerMeasure) := by
    have h1 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T (-β) p.1 p.2) 2
        (μT.prod wienerMeasure) := by
      refine h_mem1.ae_eq ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (wienerItoIntegralProcess_zero T)] with p hp h0
      have h0' : wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T)
          p.1 p.2 = 0 := h0 p.1 hp.2
      simp only [zero_add, h0', add_zero]
    have h2 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ wienerDriftProcess T β p.1 p.2) 2
        (μT.prod wienerMeasure) := by
      refine h_mem2.ae_eq ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (wienerItoIntegralProcess_zero T)] with p hp h0
      have h0' : wienerItoIntegralProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T)
          p.1 p.2 = 0 := h0 p.1 hp.2
      simp only [zero_add, h0', add_zero]
    exact (h1.add h2).integrable_sq
  have h_int_zero : ∫ p : ℝ≥0 × C(ℝ≥0, ℝ),
      (wienerDriftProcess T (-β) p.1 p.2 + wienerDriftProcess T β p.1 p.2) ^ 2
      ∂(μT.prod wienerMeasure) = 0 := by
    rw [integral_prod _ h_int_sq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hneg := wienerDriftProcess_neg_ae hs.2 β
    have hω0 : (fun ω ↦ (wienerDriftProcess T (-β) s ω + wienerDriftProcess T β s ω) ^ 2)
        =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hneg] with ω hω
      have hω' : wienerDriftProcess T (-β) s ω = -wienerDriftProcess T β s ω := hω
      rw [hω', neg_add_cancel, zero_pow two_ne_zero]
    exact (integral_congr_ae hω0).trans (integral_zero _ _)
  have h_ae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    h_int_sq).mp h_int_zero
  filter_upwards [h_ae0] with p hp
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hp)

private theorem pointwise_cross_gamma_le {γ : ℝ} (hγ : 0 < γ) (x w : ℝ) :
    2 * x * w ≤ (γ / 2) * x ^ 2 + (2 / γ) * w ^ 2 := by
  have h_mul : γ * ((γ / 2) * x ^ 2 + (2 / γ) * w ^ 2 - 2 * x * w) =
      2 * ((γ / 2) * x - w) ^ 2 := by
    field_simp [hγ.ne']
    ring
  have h_pos : 0 ≤ γ * ((γ / 2) * x ^ 2 + (2 / γ) * w ^ 2 - 2 * x * w) := by
    rw [h_mul]; positivity
  have h_ge : 0 ≤ (γ / 2) * x ^ 2 + (2 / γ) * w ^ 2 - 2 * x * w :=
    nonneg_of_mul_nonneg_right h_pos hγ
  linarith

private theorem cs_pair_sq_le (A B x y : ℝ) :
    (A * |x| + B * |y|) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * (x ^ 2 + y ^ 2) := by
  have h1 : 0 ≤ (A * |y| - B * |x|) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ A ^ 2 * x ^ 2 := by positivity
  have h3 : 0 ≤ B ^ 2 * y ^ 2 := by positivity
  have h4 : 0 ≤ A ^ 2 * y ^ 2 := by positivity
  have h5 : 0 ≤ B ^ 2 * x ^ 2 := by positivity
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  nlinarith

private theorem scaled_pair_norm_sq (T : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)
    (u₁ u₂ v₁ v₂ : PredictableL2 wienerMeasure wienerFiltration T) :
    ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (scalePredictable T (-(γ / 2)) u₁ - scalePredictable T (-(γ / 2)) u₂) (s, ω) ^ 2 +
          (scalePredictable T (-(γ / 2)) v₁ - scalePredictable T (-(γ / 2)) v₂) (s, ω) ^ 2
          ∂wienerMeasure) ∂brownianTimeMeasure := by
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let su₁ := scalePredictable T (-(γ / 2)) u₁
  let su₂ := scalePredictable T (-(γ / 2)) u₂
  let sv₁ := scalePredictable T (-(γ / 2)) v₁
  let sv₂ := scalePredictable T (-(γ / 2)) v₂
  have hu_norm : ‖u₁ - u₂‖ ^ 2 =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (su₁ - su₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have h1 := scalePredictable_neg_cancel T (-(γ / 2)) u₁
    have h2 := scalePredictable_neg_cancel T (-(γ / 2)) u₂
    rw [neg_neg] at h1 h2
    have h_inv : u₁ - u₂ = scalePredictable T (γ / 2) su₁ - scalePredictable T (γ / 2) su₂ := by
      dsimp only [su₁, su₂]; rw [h1, h2]
    conv_lhs => rw [h_inv]
    rw [scalePredictable_sub_norm_sq, show 2 * (γ / 2) = γ by ring]
  have hv_norm : ‖v₁ - v₂‖ ^ 2 =
      ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
    have h1 := scalePredictable_neg_cancel T (-(γ / 2)) v₁
    have h2 := scalePredictable_neg_cancel T (-(γ / 2)) v₂
    rw [neg_neg] at h1 h2
    have h_inv : v₁ - v₂ = scalePredictable T (γ / 2) sv₁ - scalePredictable T (γ / 2) sv₂ := by
      dsimp only [sv₁, sv₂]; rw [h1, h2]
    conv_lhs => rw [h_inv]
    rw [scalePredictable_sub_norm_sq, show 2 * (γ / 2) = γ by ring]
  rw [hu_norm, hv_norm]
  have h_exp_sm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))) μT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe) :
      Continuous fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))).aestronglyMeasurable
  have h_exp_bdd : ∀ᵐ s : ℝ≥0 ∂μT, ‖Real.exp (γ * (s : ℝ))‖ ≤ Real.exp (γ * (T : ℝ)) :=
    Eventually.mono
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T)))
      fun (s : ℝ≥0) (hs : s ∈ Set.Ioc (0 : ℝ≥0) T) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ.le)
  have hsu_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (su₁ - su₂))
  have hsv_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (sv₁ - sv₂))
  have h_int1 := hsu_prod.integrable_sq.integral_prod_left.bdd_mul h_exp_sm h_exp_bdd
  have h_int2 := hsv_prod.integrable_sq.integral_prod_left.bdd_mul h_exp_sm h_exp_bdd
  change (∫ s, Real.exp (γ * (s : ℝ)) * (∫ ω, (su₁ - su₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT) +
      (∫ s, Real.exp (γ * (s : ℝ)) * (∫ ω, (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT) =
    ∫ s, Real.exp (γ * (s : ℝ)) *
      (∫ ω, (su₁ - su₂) (s, ω) ^ 2 + (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT
  rw [← integral_add h_int1 h_int2]
  refine integral_congr_ae ?_
  filter_upwards [hsu_prod.integrable_sq.prod_right_ae, hsv_prod.integrable_sq.prod_right_ae]
    with s hsu hsv
  rw [integral_add hsu hsv, mul_add]

private theorem step_beta_weighted_le {T : ℝ≥0} {Ly Lz : ℝ≥0} {γ : ℝ} (hγ : 0 < γ)
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (u₁ u₂ v₁ v₂ β₁ β₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hβ₁ : ⇑β₁ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦
        f z.1 z.2 (scalePredictable T (-(γ / 2)) u₁ z) (scalePredictable T (-(γ / 2)) v₁ z))
    (hβ₂ : ⇑β₂ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun z ↦
        f z.1 z.2 (scalePredictable T (-(γ / 2)) u₂ z) (scalePredictable T (-(γ / 2)) v₂ z)) :
    (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
        (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) ≤
      2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) * (‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2) := by
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let su₁ := scalePredictable T (-(γ / 2)) u₁
  let su₂ := scalePredictable T (-(γ / 2)) u₂
  let sv₁ := scalePredictable T (-(γ / 2)) v₁
  let sv₂ := scalePredictable T (-(γ / 2)) v₂
  let C_lip : ℝ := 2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2)
  rw [scaled_pair_norm_sq T hγ u₁ u₂ v₁ v₂]
  have hΔβ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β₁ - β₂))
  have hsu_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (su₁ - su₂))
  have hsv_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (sv₁ - sv₂))
  have h_exp_sm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))) μT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe) :
      Continuous fun s : ℝ≥0 ↦ Real.exp (γ * (s : ℝ))).aestronglyMeasurable
  have h_exp_bdd : ∀ᵐ s : ℝ≥0 ∂μT, ‖Real.exp (γ * (s : ℝ))‖ ≤ Real.exp (γ * (T : ℝ)) :=
    Eventually.mono
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T)))
      fun (s : ℝ≥0) (hs : s ∈ Set.Ioc (0 : ℝ≥0) T) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hγ.le)
  have hf_int := hΔβ_prod.integrable_sq.integral_prod_left.bdd_mul h_exp_sm h_exp_bdd
  have hg_int := (hsu_prod.integrable_sq.add hsv_prod.integrable_sq).integral_prod_left.bdd_mul
    h_exp_sm h_exp_bdd
  change (∫ s, Real.exp (γ * (s : ℝ)) * (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT) ≤
    C_lip * ∫ s, Real.exp (γ * (s : ℝ)) *
      (∫ ω, (su₁ - su₂) (s, ω) ^ 2 + (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT
  rw [← integral_const_mul C_lip]
  refine integral_mono_ae hf_int (hg_int.const_mul C_lip) ?_
  have hβ₁_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod hβ₁)
  have hβ₂_ae := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod hβ₂)
  have hβsub := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub β₁ β₂))
  have husub := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub su₁ su₂))
  have hvsub := Measure.ae_ae_of_ae_prod
    (ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub sv₁ sv₂))
  filter_upwards [hΔβ_prod.integrable_sq.prod_right_ae,
    hsu_prod.integrable_sq.prod_right_ae, hsv_prod.integrable_sq.prod_right_ae,
    hβ₁_ae, hβ₂_ae, hβsub, husub, hvsub]
    with s hβs hus hvs hb1 hb2 hbsub hu hw
  have hω_le : ∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure ≤
      C_lip * ∫ ω, (su₁ - su₂) (s, ω) ^ 2 + (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure := by
    calc (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure)
        ≤ ∫ ω, C_lip * ((su₁ - su₂) (s, ω) ^ 2 + (sv₁ - sv₂) (s, ω) ^ 2) ∂wienerMeasure := by
          refine integral_mono_ae hβs ((hus.add hvs).const_mul C_lip) ?_
          filter_upwards [hb1, hb2, hbsub, hu, hw] with ω h1ω h2ω hsω huω hvω
          have h_lip := hf_lip s ω (su₁ (s, ω)) (su₂ (s, ω)) (sv₁ (s, ω)) (sv₂ (s, ω))
          have hsub_b : (β₁ - β₂) (s, ω) = β₁ (s, ω) - β₂ (s, ω) := hsω
          have hb1' : β₁ (s, ω) = f s ω (su₁ (s, ω)) (sv₁ (s, ω)) := h1ω
          have hb2' : β₂ (s, ω) = f s ω (su₂ (s, ω)) (sv₂ (s, ω)) := h2ω
          have hu' : (su₁ - su₂) (s, ω) = su₁ (s, ω) - su₂ (s, ω) := huω
          have hv' : (sv₁ - sv₂) (s, ω) = sv₁ (s, ω) - sv₂ (s, ω) := hvω
          have h_eq : |(β₁ - β₂) (s, ω)| ≤
              (Ly : ℝ) * |(su₁ - su₂) (s, ω)| + (Lz : ℝ) * |(sv₁ - sv₂) (s, ω)| := by
            rw [hsub_b, hb1', hb2', hu', hv']
            exact h_lip
          have h_sq1 : (β₁ - β₂) (s, ω) ^ 2 ≤
              ((Ly : ℝ) * |(su₁ - su₂) (s, ω)| + (Lz : ℝ) * |(sv₁ - sv₂) (s, ω)|) ^ 2 := by
            rw [← sq_abs ((β₁ - β₂) (s, ω))]
            exact pow_le_pow_left₀ (abs_nonneg _) h_eq 2
          exact h_sq1.trans (cs_pair_sq_le Ly Lz _ _)
      _ = C_lip * ∫ ω, (su₁ - su₂) (s, ω) ^ 2 + (sv₁ - sv₂) (s, ω) ^ 2 ∂wienerMeasure :=
          integral_const_mul _ _
  have hexp : 0 ≤ Real.exp (γ * (s : ℝ)) := (Real.exp_pos _).le
  have h_mul := mul_le_mul_of_nonneg_left hω_le hexp
  linarith

/-! ### 2. Pardoux–Peng existence and uniqueness (`16.15`) -/

private theorem wienerItoIntegralProcess_at_T_ae (T : ℝ≥0)
    (Z : PredictableL2 wienerMeasure wienerFiltration T) :
    wienerItoIntegralProcess T Z T =ᵐ[wienerMeasure] wienerItoIntegral T Z := by
  have h1 := wienerItoIntegralProcess_modification T Z le_rfl
  rw [wienerItoIntegralAt_eq_band le_rfl Z] at h1
  have hband : wienerBandIntegrand T 0 T Z = Z := by
    refine Lp.ext ?_
    filter_upwards [wienerBandIntegrand_ae T 0 T zero_le Z,
      MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] with p hp hmem
    rw [hp, Set.indicator_of_mem (Set.mk_mem_prod hmem (Set.mem_univ p.2))]
  rwa [hband] at h1

/-- **Pardoux–Peng theorem for Wiener BSDEs (`16.15`, [pardouxpeng1990]).** This differs from
[pardouxpeng1990] by building the contraction directly on weighted `PredictableL2` spaces under
`HasMartingaleRepresentation T`, yielding a unique strong predictable `L²` BSDE solution. -/
@[main_result,
  cite pardouxpeng1990 "Theorem 3.1, Existence and uniqueness of Lipschitz BSDEs"
  (relation := adapted)]
theorem existsUnique_wiener_bsde_of_mrt {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ} {ξ : C(ℝ≥0, ℝ) → ℝ}
    (hmrt : HasMartingaleRepresentation T)
    (hf_meas : ∀ y z,
      StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω y₁ z₁ - f t ω y₂ z₂| ≤ (Ly : ℝ) * |y₁ - y₂| + (Lz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p ↦ f p.1 p.2 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hξ_meas : StronglyMeasurable[wienerFiltration T] ξ)
    (hξ_mem : MemLp ξ 2 wienerMeasure) :
    (∃ Y Z β Y₀, IsWienerBSDESolution T f ξ Y Z β Y₀ ∧
      IsStronglyPredictable wienerFiltration Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsWienerBSDESolution T f ξ Y₁ Z₁ β₁ Y₁₀ →
        IsWienerBSDESolution T f ξ Y₂ Z₂ β₂ Y₂₀ →
        (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧
          Z₁ = Z₂ ∧ β₁ = β₂ ∧ (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let γ : ℝ := 32 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) + 2
  have hγ_pos : 0 < γ := by positivity
  let P2 := PredictableL2 wienerMeasure wienerFiltration T
  have step_spec : ∀ p : P2 × P2,
      ∃ (β Zout : P2) (Y₀ : C(ℝ≥0, ℝ) → ℝ),
        StronglyMeasurable[wienerFiltration 0] Y₀ ∧
        MemLp Y₀ 2 wienerMeasure ∧
        (⇑β =ᵐ[μ_trim] fun z ↦
          f z.1 z.2 (scalePredictable T (-(γ / 2)) p.1 z)
            (scalePredictable T (-(γ / 2)) p.2 z)) ∧
        ((fun ω ↦ ξ ω + wienerDriftProcess T β T ω) =ᵐ[wienerMeasure]
          fun ω ↦ Y₀ ω + wienerItoIntegralProcess T Zout T ω) := by
    intro ⟨u, v⟩
    let Yin := scalePredictable T (-(γ / 2)) u
    let Zin := scalePredictable T (-(γ / 2)) v
    have hβ_mem := randLipComp2_memLp T f hf_meas hf_lip hf0 Yin Zin
    let β : P2 := hβ_mem.toLp _
    have hβ_ae : ⇑β =ᵐ[μ_trim] fun z ↦ f z.1 z.2 (Yin z) (Zin z) := hβ_mem.coeFn_toLp
    have h_drift_meas : StronglyMeasurable[wienerFiltration T] (wienerDriftProcess T β T) :=
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β).stronglyAdapted T
    have h_drift_mem : MemLp (wienerDriftProcess T β T) 2 wienerMeasure :=
      wienerDriftProcess_memLp T β le_rfl
    obtain ⟨Y₀, Zout, hY₀_meas, hY₀_mem, h_rep⟩ :=
      hmrt (fun ω ↦ ξ ω + wienerDriftProcess T β T ω) (hξ_meas.add h_drift_meas)
        (hξ_mem.add h_drift_mem)
    have h_rep' : (fun ω ↦ ξ ω + wienerDriftProcess T β T ω) =ᵐ[wienerMeasure]
        fun ω ↦ Y₀ ω + wienerItoIntegralProcess T Zout T ω := by
      filter_upwards [h_rep, wienerItoIntegralProcess_at_T_ae T Zout] with ω h1 h2
      have h2' : wienerItoIntegralProcess T Zout T ω = wienerItoIntegral T Zout ω := h2
      rw [h2']; exact h1
    exact ⟨β, Zout, Y₀, hY₀_meas, hY₀_mem, hβ_ae, h_rep'⟩
  choose βStep ZStep Y₀Step hY₀_meas hY₀_mem hβ_step h_rep_step using step_spec
  have hYout_mem (p : P2 × P2) :
      MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Y₀Step p z.2 - wienerDriftProcess T (βStep p) z.1 z.2 +
          wienerItoIntegralProcess T (ZStep p) z.1 z.2) 2 μ_trim := by
    have h0 := memLp_trim_of_ito_process T (hY₀_meas p) (hY₀_mem p) (-(βStep p)) (ZStep p)
    refine h0.ae_eq ?_
    filter_upwards [backwardDrift_neg_ae T (βStep p)] with z hz
    have hz' : wienerDriftProcess T (-(βStep p)) z.1 z.2 =
        -wienerDriftProcess T (βStep p) z.1 z.2 := hz
    rw [hz', ← sub_eq_add_neg]
  let YPred (p : P2 × P2) : P2 := (hYout_mem p).toLp _
  let Φ : P2 × P2 → P2 × P2 := fun p ↦
    (scalePredictable T (γ / 2) (YPred p), scalePredictable T (γ / 2) (ZStep p))
  have h_contract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩
    let β₁ := βStep p₁; let β₂ := βStep p₂
    let Z₁ := ZStep p₁; let Z₂ := ZStep p₂
    let Y₁₀ := Y₀Step p₁; let Y₂₀ := Y₀Step p₂
    let Y₁ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₁₀ ω - wienerDriftProcess T β₁ s ω + wienerItoIntegralProcess T Z₁ s ω
    let Y₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
      Y₂₀ ω - wienerDriftProcess T β₂ s ω + wienerItoIntegralProcess T Z₂ s ω
    let φ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Y₁ s ω - Y₂ s ω) ^ 2 ∂wienerMeasure
    let ψ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, (Z₁ - Z₂) (s, ω) ^ 2 ∂wienerMeasure
    let r : ℝ≥0 → ℝ := fun s ↦ (2 / γ) * ∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure
    have hΔβ_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (β₁ - β₂))
    have hr_int : Integrable r μT := hΔβ_prod.integrable_sq.integral_prod_left.const_mul (2 / γ)
    have hr_bound : ∀ᵐ s ∂μT,
        ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure ≤
          (γ / 2) * φ s + (0 : ℝ) * ψ s + r s := by
      let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
        (Y₁₀ - Y₂₀) ω + wienerDriftProcess T (-(β₁ - β₂)) s ω +
          wienerItoIntegralProcess T (Z₁ - Z₂) s ω
      have hΔX_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        (memLp_trim_of_ito_process T ((hY₀_meas p₁).sub (hY₀_meas p₂))
          ((hY₀_mem p₁).sub (hY₀_mem p₂)) (-(β₁ - β₂)) (Z₁ - Z₂))
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        hΔX_mem.integrable_sq.prod_right_ae,
        (hΔX_mem.integrable_mul hΔβ_prod).prod_right_ae,
        hΔβ_prod.integrable_sq.prod_right_ae] with s hs hX2s hXβs hβ2s
      have hΔX_eq_s : (fun ω ↦ Y₁ s ω - Y₂ s ω) =ᵐ[wienerMeasure] ΔX s := by
        filter_upwards [wienerDriftProcess_sub_ae hs.2 β₁ β₂,
          wienerDriftProcess_neg_ae hs.2 (β₁ - β₂),
          wienerItoIntegralProcess_sub_ae hs.2 Z₁ Z₂] with ω hd1 hd2 hm
        have hd1' : wienerDriftProcess T β₁ s ω - wienerDriftProcess T β₂ s ω =
            wienerDriftProcess T (β₁ - β₂) s ω := hd1
        have hd2' : wienerDriftProcess T (-(β₁ - β₂)) s ω =
            -wienerDriftProcess T (β₁ - β₂) s ω := hd2
        have hm' : wienerItoIntegralProcess T Z₁ s ω - wienerItoIntegralProcess T Z₂ s ω =
            wienerItoIntegralProcess T (Z₁ - Z₂) s ω := hm
        dsimp only [Y₁, Y₂, ΔX, Pi.sub_apply]
        rw [← hm', hd2', ← hd1']; ring
      have h_int_left : Integrable (fun ω ↦ 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω))
          wienerMeasure := by
        refine (hXβs.const_mul 2).congr (hΔX_eq_s.symm.mono fun ω h ↦ ?_)
        dsimp only [Pi.mul_apply]; simp only [ΔX] at h ⊢; rw [h]; ring
      have h_int_x2 : Integrable (fun ω ↦ (Y₁ s ω - Y₂ s ω) ^ 2) wienerMeasure :=
        hX2s.congr (hΔX_eq_s.symm.mono fun ω h ↦ by simp only [ΔX] at h ⊢; rw [h])
      have h_int_rhs : Integrable (fun ω ↦
          (γ / 2) * (Y₁ s ω - Y₂ s ω) ^ 2 + (2 / γ) * (β₁ - β₂) (s, ω) ^ 2) wienerMeasure :=
        (h_int_x2.const_mul _).add (hβ2s.const_mul _)
      calc ∫ ω, 2 * (Y₁ s ω - Y₂ s ω) * (β₁ - β₂) (s, ω) ∂wienerMeasure
          ≤ ∫ ω, (γ / 2) * (Y₁ s ω - Y₂ s ω) ^ 2 + (2 / γ) * (β₁ - β₂) (s, ω) ^ 2
              ∂wienerMeasure :=
            integral_mono_ae h_int_left h_int_rhs
              (ae_of_all _ fun ω ↦ pointwise_cross_gamma_le hγ_pos _ _)
        _ = (γ / 2) * φ s + (0 : ℝ) * ψ s + r s := by
            rw [integral_add (h_int_x2.const_mul _) (hβ2s.const_mul _),
              integral_const_mul, integral_const_mul, zero_mul, add_zero]
    have h_bd := bsde_exponential_bound hγ_pos (hY₀_meas p₁) (hY₀_meas p₂)
      (hY₀_mem p₁) (hY₀_mem p₂) β₁ β₂ Z₁ Z₂ r hr_int hr_bound
    change φ 0 + (γ - γ / 2) *
          (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure) +
        (1 - 0) * (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) ≤
      Real.exp (γ * (T : ℝ)) * φ T +
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure at h_bd
    have hφT0 : φ T = 0 := by
      have hT_ae : (fun ω ↦ (Y₁ T ω - Y₂ T ω) ^ 2) =ᵐ[wienerMeasure] fun _ ↦ (0 : ℝ) := by
        filter_upwards [h_rep_step p₁, h_rep_step p₂] with ω h1 h2
        have h1' : ξ ω + wienerDriftProcess T β₁ T ω =
            Y₁₀ ω + wienerItoIntegralProcess T Z₁ T ω := h1
        have h2' : ξ ω + wienerDriftProcess T β₂ T ω =
            Y₂₀ ω + wienerItoIntegralProcess T Z₂ T ω := h2
        have heq1 : Y₁ T ω = ξ ω := by dsimp only [Y₁]; linarith
        have heq2 : Y₂ T ω = ξ ω := by dsimp only [Y₂]; linarith
        rw [heq1, heq2, sub_self, zero_pow two_ne_zero]
      exact (integral_congr_ae hT_ae).trans (integral_zero _ _)
    have hφ0_nn : 0 ≤ φ 0 := integral_nonneg fun _ ↦ sq_nonneg _
    have h_y_nn : 0 ≤ ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have h_y_le : ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure ≤
        (γ - γ / 2) * ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure :=
      le_mul_of_one_le_left h_y_nn
        (by dsimp only [γ]; linarith [sq_nonneg (Ly : ℝ), sq_nonneg (Lz : ℝ)])
    have h_lhs_le :
        (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure) +
          (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) ≤
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure := by
      rw [hφT0, mul_zero, zero_add] at h_bd
      linarith [h_bd, hφ0_nn, h_y_le]
    have h_norm_y : ‖(Φ p₁).1 - (Φ p₂).1‖ ^ 2 =
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure := by
      change ‖scalePredictable T (γ / 2) (YPred p₁) - scalePredictable T (γ / 2) (YPred p₂)‖ ^ 2 = _
      rw [scalePredictable_sub_norm_sq, show 2 * (γ / 2) = γ by ring]
      have h_eq_prod : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ (YPred p₁ - YPred p₂) z ^ 2)
          =ᵐ[μT.prod wienerMeasure] fun z ↦ (Y₁ z.1 z.2 - Y₂ z.1 z.2) ^ 2 := by
        filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
            (Lp.coeFn_sub (YPred p₁) (YPred p₂)),
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hYout_mem p₁).coeFn_toLp,
          ae_of_ae_trim wienerFiltration.predictable_le_prod (hYout_mem p₂).coeFn_toLp]
          with z hsub h1 h2
        have hsub' : (YPred p₁ - YPred p₂) z = YPred p₁ z - YPred p₂ z := hsub
        have h1' : YPred p₁ z = Y₁ z.1 z.2 := h1
        have h2' : YPred p₂ z = Y₂ z.1 z.2 := h2
        rw [hsub', h1', h2']
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod h_eq_prod] with s hs
      exact congrArg _ (integral_congr_ae hs)
    have h_norm_z : ‖(Φ p₁).2 - (Φ p₂).2‖ ^ 2 =
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure := by
      change ‖scalePredictable T (γ / 2) Z₁ - scalePredictable T (γ / 2) Z₂‖ ^ 2 = _
      rw [scalePredictable_sub_norm_sq, show 2 * (γ / 2) = γ by ring]
    have h_beta_bound := step_beta_weighted_le hγ_pos f hf_lip p₁.1 p₂.1 p₁.2 p₂.2 β₁ β₂
      (hβ_step p₁) (hβ_step p₂)
    have hr_rew : (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure) =
        (2 / γ) * ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
          (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := by
      change (∫ s, Real.exp (γ * (s : ℝ)) *
          ((2 / γ) * ∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT) =
        (2 / γ) * ∫ s, Real.exp (γ * (s : ℝ)) *
          (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂μT
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
    have h_coeff : (2 / γ) * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2)) ≤ 1 / 8 := by
      have h_pos_num : 0 ≤ (Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ_pos]
      dsimp only [γ]; linarith
    have h_nn_uv : 0 ≤ ‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2 := by positivity
    have h_rhs_le :
        ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure ≤
          (1 / 8 : ℝ) * (‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2) := by
      calc (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure)
          = (2 / γ) * ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) *
              (∫ ω, (β₁ - β₂) (s, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure := hr_rew
        _ ≤ (2 / γ) * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2) *
              (‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_beta_bound (by positivity)
        _ = ((2 / γ) * (2 * ((Ly : ℝ) ^ 2 + (Lz : ℝ) ^ 2))) *
              (‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2) := by ring
        _ ≤ (1 / 8 : ℝ) * (‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h_coeff h_nn_uv
    have h_max_lhs : dist (Φ p₁) (Φ p₂) ^ 2 ≤ ‖(Φ p₁).1 - (Φ p₂).1‖ ^ 2 +
        ‖(Φ p₁).2 - (Φ p₂).2‖ ^ 2 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      rcases le_total ‖(Φ p₁).1 - (Φ p₂).1‖ ‖(Φ p₁).2 - (Φ p₂).2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖(Φ p₁).1 - (Φ p₂).1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖(Φ p₁).2 - (Φ p₂).2‖]
    have h_max_rhs : ‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2 ≤ 2 * dist p₁ p₂ ^ 2 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 : ‖p₁.1 - p₂.1‖ ≤ max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := le_max_left _ _
      have h2 : ‖p₁.2 - p₂.2‖ ≤ max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ := le_max_right _ _
      have h1s := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2s := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    have h_dist_sq : dist (Φ p₁) (Φ p₂) ^ 2 ≤ ((1 / 2 : ℝ) * dist p₁ p₂) ^ 2 := by
      calc dist (Φ p₁) (Φ p₂) ^ 2
          ≤ ‖(Φ p₁).1 - (Φ p₂).1‖ ^ 2 + ‖(Φ p₁).2 - (Φ p₂).2‖ ^ 2 := h_max_lhs
        _ = (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * φ s ∂brownianTimeMeasure) +
              (∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * ψ s ∂brownianTimeMeasure) := by
            rw [h_norm_y, h_norm_z]
        _ ≤ ∫ s in Set.Ioc 0 T, Real.exp (γ * (s : ℝ)) * r s ∂brownianTimeMeasure := h_lhs_le
        _ ≤ (1 / 8 : ℝ) * (‖p₁.1 - p₂.1‖ ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2) := h_rhs_le
        _ ≤ (1 / 8 : ℝ) * (2 * dist p₁ p₂ ^ 2) :=
            mul_le_mul_of_nonneg_left h_max_rhs (by positivity)
        _ = ((1 / 2 : ℝ) * dist p₁ p₂) ^ 2 := by ring
    have h_sqrt := Real.sqrt_le_sqrt h_dist_sq
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h_sqrt
    rw [edist_dist, edist_dist]
    have h_half : ((1 / 2 : ℝ≥0) : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by simp
    rw [h_half, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal h_sqrt
  obtain ⟨p_star, hp_fix, _⟩ := h_contract.exists_fixedPoint (0, 0) (edist_lt_top _ _).ne
  let β_s := βStep p_star
  let Z_s := ZStep p_star
  let Y₀_s := Y₀Step p_star
  let Y_s : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀_s ω - wienerDriftProcess T β_s s ω + wienerItoIntegralProcess T Z_s s ω
  have hY_eq_pred : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y_s z.1 z.2)
      =ᵐ[μ_trim] ⇑(scalePredictable T (-(γ / 2)) p_star.1) := by
    have h1 : p_star.1 = (Φ p_star).1 := hp_fix.symm ▸ rfl
    have h2 : scalePredictable T (-(γ / 2)) p_star.1 = YPred p_star := by
      conv_lhs => rw [h1]
      exact scalePredictable_neg_cancel T (γ / 2) (YPred p_star)
    rw [h2]
    exact (hYout_mem p_star).coeFn_toLp.symm
  have hZ_eq_pred : ⇑Z_s = ⇑(scalePredictable T (-(γ / 2)) p_star.2) := by
    have h1 : p_star.2 = (Φ p_star).2 := hp_fix.symm ▸ rfl
    have h2 : scalePredictable T (-(γ / 2)) p_star.2 = Z_s := by
      conv_lhs => rw [h1]
      exact scalePredictable_neg_cancel T (γ / 2) Z_s
    rw [h2]
  have h_sol : IsWienerBSDESolution T f ξ Y_s Z_s β_s Y₀_s := by
    refine ⟨hY₀_meas p_star, hY₀_mem p_star, ae_of_all _ fun _ _ _ ↦ rfl, ?_, ?_⟩
    · filter_upwards [hβ_step p_star, hY_eq_pred] with z hz hy
      change β_s z = f z.1 z.2 (scalePredictable T (-(γ / 2)) p_star.1 z)
        (scalePredictable T (-(γ / 2)) p_star.2 z) at hz
      rw [hz, ← hy, ← hZ_eq_pred]
    · filter_upwards [h_rep_step p_star] with ω hω
      have hω' : ξ ω + wienerDriftProcess T β_s T ω =
          Y₀_s ω + wienerItoIntegralProcess T Z_s T ω := hω
      dsimp only [Y_s]; linarith
  have hY_pred_s : IsStronglyPredictable wienerFiltration Y_s :=
    ((isStronglyPredictable_init (hY₀_meas p_star)).sub
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β_s)).add
      (wienerItoIntegralProcess_predictable T Z_s)
  refine ⟨⟨Y_s, Z_s, β_s, Y₀_s, h_sol, hY_pred_s⟩, fun Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀ h1 h2 ↦
    bsde_uniqueness_of_lipschitz h1 h2 hf_lip⟩

/-! ### 3. Markovian BSDEs from semilinear PDEs (`16.15`) -/

private theorem memLp2_sq_of_memLp4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ := by
  have h_eq : (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have : ENNReal.HolderTriple 4 4 2 := ⟨h_eq⟩
  exact (hf.mul hf).ae_eq (ae_of_all _ fun x ↦ (sq (f x)).symm)

theorem continuous_uncurry_of_bounded_derivs {V V_t V_x : ℝ → ℝ → ℝ}
    (hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    {C₀ C₁ : ℝ} (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) :
    Continuous (Function.uncurry V) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, x₀⟩ ε hε
  let K : ℝ := max C₀ 0 + max C₁ 0 + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun ⟨t, x⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| ≤ dist (t, x) (t₀, x₀) := by
    simp [Real.dist_eq, Prod.dist_eq]
  have hdx : |x - x₀| ≤ dist (t, x) (t₀, x₀) := by
    simp [Real.dist_eq, Prod.dist_eq]
  have h1 : |V t x - V t₀ x| ≤ C₀ * |t - t₀| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hVt s x).hasDerivWithinAt) (fun s _ ↦ by simpa [Real.norm_eq_abs] using hC₀ s x)
      convex_univ (Set.mem_univ t₀) (Set.mem_univ t)
  have h2 : |V t₀ x - V t₀ x₀| ≤ C₁ * |x - x₀| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hVx t₀ y).hasDerivWithinAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hC₁ t₀ y)
      convex_univ (Set.mem_univ x₀) (Set.mem_univ x)
  have htri : |V t x - V t₀ x₀| ≤ |V t x - V t₀ x| + |V t₀ x - V t₀ x₀| := by
    simpa using abs_add_le (V t x - V t₀ x) (V t₀ x - V t₀ x₀)
  have hc₀ : C₀ * |t - t₀| ≤ max C₀ 0 * dist (t, x) (t₀, x₀) := by
    calc C₀ * |t - t₀| ≤ max C₀ 0 * |t - t₀| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max C₀ 0 * dist (t, x) (t₀, x₀) :=
          mul_le_mul_of_nonneg_left hdt (le_max_right _ _)
  have hc₁ : C₁ * |x - x₀| ≤ max C₁ 0 * dist (t, x) (t₀, x₀) := by
    calc C₁ * |x - x₀| ≤ max C₁ 0 * |x - x₀| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max C₁ 0 * dist (t, x) (t₀, x₀) :=
          mul_le_mul_of_nonneg_left hdx (le_max_right _ _)
  have h_sum : |V t x - V t₀ x₀| < K * (ε / K) := by
    have h_dist_lt : dist (t, x) (t₀, x₀) < ε / K := hdist
    nlinarith [dist_nonneg (x := (t, x)) (y := (t₀, x₀)), le_max_right C₀ 0, le_max_right C₁ 0]
  rw [Real.dist_eq]
  simpa [mul_div_cancel₀ _ hK.ne'] using h_sum

/-- **Markovian BSDE representation from a `C^{1,2}` semilinear PDE (`16.15`, [yongzhou1999]).**
This differs from [yongzhou1999] by assuming a general `L⁴` diffusion `γ_proc` on Wiener paths
so `Y_t = V(t, X_t)`, `Z_t = γ_t ∂_x V(t, X_t)` solves the `L²` BSDE with terminal `V(T, X_T)`. -/
@[main_result, cite yongzhou1999 "Chapter 7, Proposition 2.2" (relation := adapted)]
theorem exists_markovian_bsde_from_pde {T : ℝ≥0} (x₀ : ℝ)
    (b_proc γ_proc : PredictableL2 wienerMeasure wienerFiltration T)
    (hγ4 : MemLp (⇑γ_proc) 4 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration))
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ)
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (hpde : ∀ᵐ (z : ℝ≥0 × C(ℝ≥0, ℝ)) ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration),
      V_t (z.1 : ℝ) (wienerItoProcess T x₀ b_proc γ_proc z.1 z.2) +
        V_x (z.1 : ℝ) (wienerItoProcess T x₀ b_proc γ_proc z.1 z.2) * b_proc z +
        1 / 2 * (V_xx (z.1 : ℝ) (wienerItoProcess T x₀ b_proc γ_proc z.1 z.2) *
          γ_proc z ^ 2) +
        f z.1 z.2 (V (z.1 : ℝ) (wienerItoProcess T x₀ b_proc γ_proc z.1 z.2))
          (V_x (z.1 : ℝ) (wienerItoProcess T x₀ b_proc γ_proc z.1 z.2) * γ_proc z) = 0) :
    let X := wienerItoProcess T x₀ b_proc γ_proc
    let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ V (t : ℝ) (X t ω)
    ∃ Z β : PredictableL2 wienerMeasure wienerFiltration T,
      IsWienerBSDESolution T f (fun ω ↦ V (T : ℝ) (X T ω)) Y Z β (fun _ ↦ V 0 x₀) ∧
      ⇑Z =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ V_x (z.1 : ℝ) (X z.1 z.2) * γ_proc z := by
  intro X Y
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have hX_pred : IsStronglyPredictable wienerFiltration X :=
    wienerItoProcess_predictable T x₀ b_proc γ_proc
  have h_pair : Measurable[wienerFiltration.predictable, inferInstance]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ((z.1 : ℝ), X z.1 z.2)) :=
    (NNReal.continuous_coe.measurable.comp measurable_fst_predictable).prodMk
      (hX_pred.measurable.mono le_rfl le_rfl)
  have hZ_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x (z.1 : ℝ) (X z.1 z.2) * γ_proc z) :=
    ((hVxc.measurable.comp h_pair).stronglyMeasurable).mul (Lp.stronglyMeasurable γ_proc)
  have hZ_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x (z.1 : ℝ) (X z.1 z.2) * γ_proc z) 2
      μ_trim := by
    refine ((Lp.memLp γ_proc).abs.const_mul |C₁|).mono' hZ_sm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |V_x (z.1 : ℝ) (X z.1 z.2)| * |γ_proc z| ≤ |C₁| * |γ_proc z|
    exact mul_le_mul_of_nonneg_right ((hC₁ _ _).trans (le_abs_self C₁)) (abs_nonneg _)
  let Z : PredictableL2 wienerMeasure wienerFiltration T := hZ_mem.toLp _
  have hZ_ae : ⇑Z =ᵐ[μ_trim] fun z ↦ V_x (z.1 : ℝ) (X z.1 z.2) * γ_proc z := hZ_mem.coeFn_toLp
  let β_fn : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
    -(V_t (z.1 : ℝ) (X z.1 z.2) + V_x (z.1 : ℝ) (X z.1 z.2) * b_proc z +
      1 / 2 * (V_xx (z.1 : ℝ) (X z.1 z.2) * γ_proc z ^ 2))
  have hβ_sm : StronglyMeasurable[wienerFiltration.predictable] β_fn := by
    have h0 := (hVtc.measurable.comp h_pair).stronglyMeasurable
    have h1 := ((hVxc.measurable.comp h_pair).stronglyMeasurable).mul
      (Lp.stronglyMeasurable b_proc)
    have h2 := ((hVxxc.measurable.comp h_pair).stronglyMeasurable).mul
      ((Lp.stronglyMeasurable γ_proc).pow 2)
    exact (h0.add h1 |>.add (h2.const_mul (1 / 2 : ℝ))).neg
  have hβ_mem : MemLp β_fn 2 μ_trim := by
    have hm0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_t (z.1 : ℝ) (X z.1 z.2)) 2 μ_trim :=
      (memLp_const |C₀|).mono' (hVtc.measurable.comp h_pair).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (hC₀ _ _).trans (le_abs_self C₀))
    have hm1 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x (z.1 : ℝ) (X z.1 z.2) * b_proc z) 2 μ_trim :=
      ((Lp.memLp b_proc).abs.const_mul |C₁|).mono'
        (((hVxc.measurable.comp h_pair).stronglyMeasurable).mul
          (Lp.stronglyMeasurable b_proc)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          change |V_x (z.1 : ℝ) (X z.1 z.2)| * |b_proc z| ≤ |C₁| * |b_proc z|
          exact mul_le_mul_of_nonneg_right ((hC₁ _ _).trans (le_abs_self C₁)) (abs_nonneg _))
    have hm2_raw : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ γ_proc z ^ 2) 2 μ_trim :=
      @memLp2_sq_of_memLp4 _ wienerFiltration.predictable _ _ hγ4
    have h2_sm : StronglyMeasurable[wienerFiltration.predictable]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 1 / 2 * (V_xx (z.1 : ℝ) (X z.1 z.2) * γ_proc z ^ 2)) :=
      (((hVxxc.measurable.comp h_pair).stronglyMeasurable).mul
        ((Lp.stronglyMeasurable γ_proc).pow 2)).const_mul (1 / 2 : ℝ)
    have hm2 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        1 / 2 * (V_xx (z.1 : ℝ) (X z.1 z.2) * γ_proc z ^ 2)) 2 μ_trim := by
      refine ((hm2_raw.const_mul ((1 / 2 : ℝ) * |C₂|)).ae_eq (ae_of_all _ fun _ ↦ rfl)).mono'
        h2_sm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      change |1 / 2 * (V_xx (z.1 : ℝ) (X z.1 z.2) * γ_proc z ^ 2)| ≤
        1 / 2 * |C₂| * γ_proc z ^ 2
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_mul,
        abs_of_nonneg (sq_nonneg (γ_proc z))]
      have h_le : |V_xx (z.1 : ℝ) (X z.1 z.2)| * γ_proc z ^ 2 ≤ |C₂| * γ_proc z ^ 2 :=
        mul_le_mul_of_nonneg_right ((hC₂ _ _).trans (le_abs_self C₂)) (sq_nonneg _)
      linarith
    exact ((hm0.add hm1).add hm2).neg.ae_eq (ae_of_all _ fun _ ↦ rfl)
  let β : PredictableL2 wienerMeasure wienerFiltration T := hβ_mem.toLp _
  have hβ_ae : ⇑β =ᵐ[μ_trim] β_fn := hβ_mem.coeFn_toLp
  have hV_cont : Continuous (Function.uncurry V) :=
    continuous_uncurry_of_bounded_derivs hVt hVx hC₀ hC₁
  -- Countable dense rational grid `(ℚ ∩ [0, T]) ∪ {T}` lifts `wiener_ito_formula_td`
  let Qgrid : Set ℝ≥0 := {q : ℝ≥0 | q ≤ T ∧ ∃ r : ℚ, (r : ℝ) = (q : ℝ)} ∪ {T}
  have hQ_count : Qgrid.Countable := by
    refine Set.Countable.union ?_ (Set.countable_singleton T)
    have himg : {q : ℝ≥0 | q ≤ T ∧ ∃ r : ℚ, (r : ℝ) = (q : ℝ)} ⊆
        (fun r : ℚ ↦ Real.toNNReal (r : ℝ)) '' Set.univ := by
      rintro q ⟨_, r, hr⟩
      exact ⟨r, Set.mem_univ r, by ext; simp [hr]⟩
    exact (Set.countable_univ.image _).mono himg
  have h_ito_grid : ∀ q ∈ Qgrid,
      (fun ω ↦ V (q : ℝ) (X q ω)) =ᵐ[wienerMeasure]
        fun ω ↦ V 0 x₀ - wienerDriftProcess T β q ω + wienerItoIntegralProcess T Z q ω := by
    intro q hq
    have hqT : q ≤ T := by
      rcases hq with ⟨h, _⟩ | rfl
      · exact h
      · exact le_rfl
    have h_td := wiener_ito_formula_td hqT x₀ b_proc γ_proc hVt hVx hVxx hVtc hVxc hVxxc
      hC₀ hC₁ hC₂ Z hZ_ae
    have h_drift :=
      MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
        T ContinuousMap.measurable_eval β hqT
    have h_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp β)).integrable one_le_two |>.prod_left_ae
    have h_ae_diff : (fun ω ↦ ∫ s in Set.Ioc 0 q,
        |(β (s, ω) - β_fn (s, ω))| ∂brownianTimeMeasure) =ᵐ[wienerMeasure] 0 := by
      have h0_prod : ∫ p : ℝ≥0 × C(ℝ≥0, ℝ), |β p - β_fn p|
          ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod hβ_ae] with p hp
        simp [hp]
      have h_int_abs : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |β p - β_fn p|)
          ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure) :=
        ((memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)).sub
          (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hβ_mem)).integrable one_le_two
          |>.abs
      rw [integral_prod_symm _ h_int_abs] at h0_prod
      have h_nonneg_s : ∀ᵐ ω ∂wienerMeasure,
          ∫ s in Set.Ioc 0 T, |β (s, ω) - β_fn (s, ω)| ∂brownianTimeMeasure = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
          abs_nonneg _) h_int_abs.integral_prod_right).mp h0_prod
      have hβfn_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        hβ_mem).integrable one_le_two |>.prod_left_ae
      filter_upwards [h_nonneg_s, h_slice, hβfn_slice] with ω hωz hb1 hb2
      have hle : ∫ s in Set.Ioc 0 q, |β (s, ω) - β_fn (s, ω)| ∂brownianTimeMeasure ≤
          ∫ s in Set.Ioc 0 T, |β (s, ω) - β_fn (s, ω)| ∂brownianTimeMeasure := by
        apply setIntegral_mono_set
        · exact (hb1.sub hb2).abs
        · exact ae_of_all _ fun _ ↦ abs_nonneg _
        · exact (Set.Ioc_subset_Ioc_right hqT).eventuallyLE
      exact le_antisymm (hle.trans_eq hωz) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hβfn_slice := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      hβ_mem).integrable one_le_two |>.prod_left_ae
    filter_upwards [h_td, h_drift, h_slice, hβfn_slice, h_ae_diff]
      with ω hωtd hωdr hb1 hb2 hdiff
    have h_drift_eq :
        wienerDriftProcess T β q ω = ∫ s in Set.Ioc 0 q, β (s, ω) ∂brownianTimeMeasure := hωdr
    have hb1_q : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 q) brownianTimeMeasure := by
      dsimp only [IntegrableOn]
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hqT]; exact hb1.restrict
    have hb2_q : IntegrableOn (fun s ↦ β_fn (s, ω)) (Set.Ioc 0 q) brownianTimeMeasure := by
      dsimp only [IntegrableOn]
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hqT]; exact hb2.restrict
    have h_int_eq : ∫ s in Set.Ioc 0 q, β (s, ω) ∂brownianTimeMeasure =
        ∫ s in Set.Ioc 0 q, β_fn (s, ω) ∂brownianTimeMeasure := by
      have h_norm : |∫ s in Set.Ioc 0 q, (β (s, ω) - β_fn (s, ω)) ∂brownianTimeMeasure| ≤ 0 := by
        calc |∫ s in Set.Ioc 0 q, (β (s, ω) - β_fn (s, ω)) ∂brownianTimeMeasure|
            ≤ ∫ s in Set.Ioc 0 q, |β (s, ω) - β_fn (s, ω)| ∂brownianTimeMeasure := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (μ := brownianTimeMeasure.restrict (Set.Ioc 0 q))
                  (fun s ↦ β (s, ω) - β_fn (s, ω))
          _ = 0 := hdiff
      have hsub0 := abs_nonpos_iff.mp h_norm
      rw [integral_sub hb1_q hb2_q] at hsub0
      exact sub_eq_zero.mp hsub0
    have h_neg_int : ∫ s in Set.Ioc 0 q, (V_t (s : ℝ) (X s ω) +
        V_x (s : ℝ) (X s ω) * b_proc (s, ω) +
        1 / 2 * (V_xx (s : ℝ) (X s ω) * γ_proc (s, ω) ^ 2)) ∂brownianTimeMeasure =
        -∫ s in Set.Ioc 0 q, β_fn (s, ω) ∂brownianTimeMeasure := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [β_fn]; ring
    dsimp only [X] at hωtd h_drift_eq h_int_eq h_neg_int ⊢
    rw [h_drift_eq, h_int_eq]
    linarith [hωtd, h_neg_int]
  have h_all_grid : ∀ᵐ ω ∂wienerMeasure, ∀ q ∈ Qgrid,
      V (q : ℝ) (X q ω) = V 0 x₀ - wienerDriftProcess T β q ω + wienerItoIntegralProcess T Z q ω :=
    (ae_ball_iff hQ_count).mpr h_ito_grid
  have h_proc : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      Y t ω = V 0 x₀ - wienerDriftProcess T β t ω + wienerItoIntegralProcess T Z t ω := by
    filter_upwards [h_all_grid, wienerItoProcess_continuousOn T x₀ b_proc γ_proc,
      MathFin.FilteredIto.driftContinuousMod_continuousOn T ContinuousMap.measurable_eval β,
      wienerItoIntegralProcess_continuousOn T Z] with ω hgrid hXc hDc hMc t ht
    let f₁ : ℝ≥0 → ℝ := fun s ↦ V (s : ℝ) (X s ω)
    let f₂ : ℝ≥0 → ℝ := fun s ↦
      V 0 x₀ - wienerDriftProcess T β s ω + wienerItoIntegralProcess T Z s ω
    have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 T) :=
      hV_cont.comp_continuousOn (NNReal.continuous_coe.continuousOn.prodMk hXc)
    have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 T) :=
      (continuousOn_const.sub hDc).add hMc
    have ht_mem : t ∈ Set.Icc 0 T := ⟨bot_le, ht⟩
    by_cases hT0 : T = 0
    · rw [hT0] at ht
      have ht0 : t = 0 := le_antisymm ht bot_le
      rw [ht0]
      exact hgrid 0 (Or.inr hT0.symm)
    · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
      by_cases htT : t = T
      · rw [htT]; exact hgrid T (Or.inr rfl)
      · have h_lt : (t : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne ht htT)
        have h_seq : ∃ qn : ℕ → ℝ≥0, (∀ n, qn n ∈ Qgrid) ∧ (∀ n, qn n ∈ Set.Icc 0 T) ∧
            Tendsto qn atTop (𝓝 t) := by
          have h_rat (n : ℕ) : ∃ r : ℚ, (t : ℝ) < (r : ℝ) ∧
              (r : ℝ) < min (T : ℝ) ((t : ℝ) + 1 / ((n : ℝ) + 1)) :=
            exists_rat_btwn (lt_min h_lt (lt_add_of_pos_right _ (by positivity)))
          choose rn hrn using h_rat
          refine ⟨fun n ↦ ⟨(rn n : ℝ), le_trans t.coe_nonneg (hrn n).1.le⟩,
            fun n ↦ Or.inl ⟨?_, rn n, rfl⟩, fun n ↦ ⟨bot_le, ?_⟩, ?_⟩
          · exact NNReal.coe_le_coe.mp ((hrn n).2.le.trans (min_le_left _ _))
          · exact NNReal.coe_le_coe.mp ((hrn n).2.le.trans (min_le_left _ _))
          · refine NNReal.tendsto_coe.mp ?_
            have h_upper : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
              simpa using (tendsto_const_nhds (x := (t : ℝ))).add
                tendsto_one_div_add_atTop_nhds_zero_nat
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
              (fun n ↦ (hrn n).1.le) (fun n ↦ ((hrn n).2.le.trans (min_le_right _ _)))
        obtain ⟨qn, hq_grid, hq_icc, hq_tend⟩ := h_seq
        have h_lim1 : Tendsto (fun n ↦ f₁ (qn n)) atTop (𝓝 (f₁ t)) :=
          (hf₁_cont.continuousWithinAt ht_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
              (Eventually.of_forall hq_icc))
        have h_lim2 : Tendsto (fun n ↦ f₂ (qn n)) atTop (𝓝 (f₂ t)) :=
          (hf₂_cont.continuousWithinAt ht_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
              (Eventually.of_forall hq_icc))
        have h_eq_qn : ∀ n, f₁ (qn n) = f₂ (qn n) := fun n ↦ hgrid (qn n) (hq_grid n)
        exact tendsto_nhds_unique (h_lim1.congr fun n ↦ h_eq_qn n) h_lim2
  refine ⟨Z, β, ⟨stronglyMeasurable_const, memLp_const _, h_proc, ?_, ae_of_all _ fun _ ↦ rfl⟩,
    hZ_ae⟩
  filter_upwards [hβ_ae, hZ_ae, hpde] with z hzβ hzZ hp
  have h1 : β z = β_fn z := hzβ
  have h2 : Z z = V_x (z.1 : ℝ) (X z.1 z.2) * γ_proc z := hzZ
  dsimp only [Y, X, β_fn] at h1 hp ⊢
  rw [h1, h2]
  linarith [hp]

/-! ### 4. Positivity comparison for `Z`-independent linear BSDEs (`16.15`) -/

private theorem timeMeasure_Ioc_integral_exp_sub (a : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) ∂brownianTimeMeasure =
      Real.exp (a * (T : ℝ)) - Real.exp (a * (t : ℝ)) := by
  have h0t : (0 : ℝ≥0) ≤ t := bot_le
  have h_disj : Disjoint (Set.Ioc (0 : ℝ≥0) t) (Set.Ioc t T) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2.1
  have h_union : Set.Ioc (0 : ℝ≥0) t ∪ Set.Ioc t T = Set.Ioc 0 T :=
    Set.Ioc_union_Ioc_eq_Ioc h0t htT
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ a * Real.exp (a * (s : ℝ))) (Set.Icc 0 T) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).continuousOn
  have h_int : IntegrableOn (fun s : ℝ≥0 ↦ a * Real.exp (a * (s : ℝ))) (Set.Ioc 0 T)
      brownianTimeMeasure :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_add := setIntegral_union h_disj measurableSet_Ioc
    (h_int.mono_set (Set.Ioc_subset_Ioc_right htT))
    (h_int.mono_set (Set.Ioc_subset_Ioc_left h0t))
  rw [h_union, timeMeasure_Ioc_integral_exp a T, timeMeasure_Ioc_integral_exp a t] at h_add
  linarith

private theorem timeMeasure_singleton (r : ℝ≥0) : brownianTimeMeasure {r} = 0 := by
  rw [show brownianTimeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume from rfl,
    MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.comap_apply]
  simp [Set.image_singleton]

private theorem linear_bsde_path_identity (a : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    (u y c m β : ℝ≥0 → ℝ)
    (hβ_eq : β =ᵐ[brownianTimeMeasure.restrict (Set.Ioc t T)] fun r ↦ a * y r + c r)
    (hu_diff : ∀ s ∈ Set.Ioc t T,
      u s - u t = -∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure)
    (hu_eq : ∀ s ∈ Set.Icc t T, u s = y s - m s)
    (hy_int : IntegrableOn y (Set.Ioc t T) brownianTimeMeasure)
    (hc_int : IntegrableOn c (Set.Ioc t T) brownianTimeMeasure)
    (hm_int : IntegrableOn m (Set.Ioc t T) brownianTimeMeasure)
    (hβ_int : IntegrableOn β (Set.Ioc t T) brownianTimeMeasure) :
    Real.exp (a * (t : ℝ)) * y t =
      Real.exp (a * (T : ℝ)) * y T +
        (∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c r ∂brownianTimeMeasure) +
        (Real.exp (a * (t : ℝ)) * m t - Real.exp (a * (T : ℝ)) * m T +
          ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * m s ∂brownianTimeMeasure) := by
  by_cases ht_eq : t = T
  · subst ht_eq
    simp only [Set.Ioc_self, setIntegral_empty, add_zero, sub_self]
  have ht_lt : t < T := lt_of_le_of_ne htT ht_eq
  let μ_tT := brownianTimeMeasure.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μ_tT :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  let W : ℝ≥0 → ℝ := fun s ↦ a * Real.exp (a * (s : ℝ))
  have hW_cont : Continuous W :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hW_bdd : ∀ s ∈ Set.Ioc t T, |W s| ≤ |a| * Real.exp (|a| * (T : ℝ)) := fun s hs ↦ by
    dsimp only [W]
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self a) s.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (abs_nonneg _))))
      (abs_nonneg a)
  have hW_int : Integrable W μ_tT :=
    hW_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let K : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ if p.2 ≤ p.1 then W p.1 * β p.2 else 0
  have hK_int : Integrable K (μ_tT.prod μ_tT) := by
    have h1 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ W p.1 * β p.2) (μ_tT.prod μ_tT) :=
      hW_int.mul_prod hβ_int
    exact (h1.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (ae_of_all _ fun p ↦ by by_cases hp : p.2 ≤ p.1 <;> simp [K, hp, Set.indicator])
  have h_fub1 : (∫ s in Set.Ioc t T, W s * ∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure
        ∂brownianTimeMeasure) = ∫ p : ℝ≥0 × ℝ≥0, K p ∂(μ_tT.prod μ_tT) := by
    rw [integral_prod _ hK_int]
    refine integral_congr_ae (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ ?_)
    dsimp only
    have h_ind : (fun r ↦ K (s, r)) =ᵐ[μ_tT] (Set.Ioc t s).indicator (fun r ↦ W s * β r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hrs : r ≤ s
      · simp [K, hrs, Set.indicator_of_mem (show r ∈ Set.Ioc t s from ⟨hr.1, hrs⟩)]
      · simp [K, hrs]
    rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs.2), integral_const_mul]
  have h_fub2 : (∫ r in Set.Ioc t T, (Real.exp (a * (T : ℝ)) - Real.exp (a * (r : ℝ))) * β r
        ∂brownianTimeMeasure) = ∫ p : ℝ≥0 × ℝ≥0, K p ∂(μ_tT.prod μ_tT) := by
    rw [integral_prod_symm _ hK_int]
    refine integral_congr_ae (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun r hr ↦ ?_)
    dsimp only
    have h_single : ∀ᵐ s ∂μ_tT, s ≠ r := by
      rw [ae_iff]
      have hle : μ_tT {r} ≤ brownianTimeMeasure {r} := Measure.restrict_apply_le _ _
      rw [timeMeasure_singleton] at hle
      simpa using le_antisymm hle bot_le
    have h_ind : (fun s ↦ K (s, r)) =ᵐ[μ_tT] (Set.Ioc r T).indicator (fun s ↦ W s * β r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h_single] with s hs hne
      by_cases hrs : r ≤ s
      · have hlt : r < s := lt_of_le_of_ne hrs hne.symm
        simp [K, hrs, Set.indicator_of_mem (show s ∈ Set.Ioc r T from ⟨hlt, hs.2⟩)]
      · simp [K, hrs, Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc r T) ↦ hrs h.1.le)]
    rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hr.1.le),
      integral_mul_const, timeMeasure_Ioc_integral_exp_sub a hr.2]
  have he_sm : AEStronglyMeasurable (fun r : ℝ≥0 ↦ Real.exp (a * (r : ℝ))) μ_tT :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
  have he_bdd : ∀ᵐ r : ℝ≥0 ∂μ_tT, ‖Real.exp (a * (r : ℝ))‖ ≤ Real.exp (|a| * (T : ℝ)) := by
    have hmem : ∀ᵐ r : ℝ≥0 ∂μ_tT, r ∈ Set.Ioc t T :=
      ae_restrict_mem (μ := brownianTimeMeasure) (measurableSet_Ioc : MeasurableSet (Set.Ioc t T))
    filter_upwards [hmem] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self a) r.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr.2) (abs_nonneg _)))
  have h_split_sub : (∫ r in Set.Ioc t T, (Real.exp (a * (T : ℝ)) - Real.exp (a * (r : ℝ))) * β r
        ∂brownianTimeMeasure) =
      Real.exp (a * (T : ℝ)) * (∫ r in Set.Ioc t T, β r ∂brownianTimeMeasure) -
        ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * β r ∂brownianTimeMeasure := by
    have h_e_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (a * (r : ℝ)) * β r) μ_tT :=
      hβ_int.bdd_mul (c := Real.exp (|a| * (T : ℝ))) he_sm he_bdd
    have h_sub_int : (∫ r, (Real.exp (a * (T : ℝ)) - Real.exp (a * (r : ℝ))) * β r ∂μ_tT) =
        ∫ r, (Real.exp (a * (T : ℝ)) * β r - Real.exp (a * (r : ℝ)) * β r) ∂μ_tT :=
      integral_congr_ae (ae_of_all _ fun r ↦ by ring)
    change (∫ r, (Real.exp (a * (T : ℝ)) - Real.exp (a * (r : ℝ))) * β r ∂μ_tT) =
      Real.exp (a * (T : ℝ)) * (∫ r, β r ∂μ_tT) -
        ∫ r, Real.exp (a * (r : ℝ)) * β r ∂μ_tT
    calc (∫ r, (Real.exp (a * (T : ℝ)) - Real.exp (a * (r : ℝ))) * β r ∂μ_tT)
        = ∫ r, (Real.exp (a * (T : ℝ)) * β r - Real.exp (a * (r : ℝ)) * β r) ∂μ_tT := h_sub_int
      _ = (∫ r, Real.exp (a * (T : ℝ)) * β r ∂μ_tT) -
            ∫ r, Real.exp (a * (r : ℝ)) * β r ∂μ_tT :=
          integral_sub (hβ_int.const_mul _) h_e_int
      _ = Real.exp (a * (T : ℝ)) * (∫ r, β r ∂μ_tT) -
            ∫ r, Real.exp (a * (r : ℝ)) * β r ∂μ_tT := by rw [integral_const_mul]
  have h_eβ : (∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * β r ∂brownianTimeMeasure) =
      (∫ r in Set.Ioc t T, a * Real.exp (a * (r : ℝ)) * y r ∂brownianTimeMeasure) +
        ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c r ∂brownianTimeMeasure := by
    have h_exp_c : Integrable (fun r : ℝ≥0 ↦ Real.exp (a * (r : ℝ)) * c r) μ_tT :=
      hc_int.bdd_mul (c := Real.exp (|a| * (T : ℝ))) he_sm he_bdd
    have hW_bdd_ae : ∀ᵐ r : ℝ≥0 ∂μ_tT, ‖W r‖ ≤ |a| * Real.exp (|a| * (T : ℝ)) := by
      have hmem : ∀ᵐ r : ℝ≥0 ∂μ_tT, r ∈ Set.Ioc t T :=
        ae_restrict_mem (μ := brownianTimeMeasure) (measurableSet_Ioc : MeasurableSet (Set.Ioc t T))
      filter_upwards [hmem] with r hr
      rw [Real.norm_eq_abs]; exact hW_bdd r hr
    have h_wy : Integrable (fun r : ℝ≥0 ↦ a * Real.exp (a * (r : ℝ)) * y r) μ_tT :=
      hy_int.bdd_mul (c := |a| * Real.exp (|a| * (T : ℝ))) hW_cont.aestronglyMeasurable hW_bdd_ae
    have h_congr : (fun r : ℝ≥0 ↦ Real.exp (a * (r : ℝ)) * β r) =ᵐ[μ_tT]
        fun r : ℝ≥0 ↦ a * Real.exp (a * (r : ℝ)) * y r + Real.exp (a * (r : ℝ)) * c r := by
      filter_upwards [hβ_eq] with r hr
      rw [hr]; ring
    change (∫ r : ℝ≥0, Real.exp (a * (r : ℝ)) * β r ∂μ_tT) =
      (∫ r : ℝ≥0, a * Real.exp (a * (r : ℝ)) * y r ∂μ_tT) +
        ∫ r : ℝ≥0, Real.exp (a * (r : ℝ)) * c r ∂μ_tT
    rw [integral_congr_ae h_congr, integral_add h_wy h_exp_c]
  have h_wu_tail :
      Integrable (fun s ↦ W s * ∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure) μ_tT := by
    refine hK_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h_ind : (fun r ↦ K (s, r)) =ᵐ[μ_tT] (Set.Ioc t s).indicator (fun r ↦ W s * β r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hrs : r ≤ s
      · simp [K, hrs, Set.indicator_of_mem (show r ∈ Set.Ioc t s from ⟨hr.1, hrs⟩)]
      · simp [K, hrs]
    rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hs.2), integral_const_mul]
  have h_wu : Integrable (fun s ↦ W s * u s) μ_tT := by
    refine ((hW_int.mul_const (u t)).sub h_wu_tail).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [Pi.sub_apply]
    have hd := hu_diff s hs
    have h_eq : W s * u t - W s * ∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure = W s * u s := by
      have h_mul : W s * (u s - u t) = W s * (-∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure) :=
        congrArg (W s * ·) hd
      linarith
    exact h_eq
  have h_lhs_u : (∫ s in Set.Ioc t T, W s * u s ∂brownianTimeMeasure) =
      (Real.exp (a * (T : ℝ)) - Real.exp (a * (t : ℝ))) * u t -
        ∫ s in Set.Ioc t T, W s * ∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure
          ∂brownianTimeMeasure := by
    have h_sub_eq : (fun s ↦ W s * u s) =ᵐ[μ_tT]
        fun s ↦ W s * u t - W s * ∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hd := hu_diff s hs
      have h_mul : W s * (u s - u t) = W s * (-∫ r in Set.Ioc t s, β r ∂brownianTimeMeasure) :=
        congrArg (W s * ·) hd
      linarith
    change (∫ s, W s * u s ∂μ_tT) = _
    rw [integral_congr_ae h_sub_eq, integral_sub (hW_int.mul_const (u t)) h_wu_tail,
      integral_mul_const, timeMeasure_Ioc_integral_exp_sub a htT]
  have h_wu_ym : (∫ s in Set.Ioc t T, W s * u s ∂brownianTimeMeasure) =
      (∫ s in Set.Ioc t T, W s * y s ∂brownianTimeMeasure) -
        ∫ s in Set.Ioc t T, W s * m s ∂brownianTimeMeasure := by
    have h_wy : Integrable (fun s ↦ W s * y s) μ_tT :=
      hy_int.bdd_mul hW_cont.aestronglyMeasurable
        (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hW_bdd s hs)
    have h_wm : Integrable (fun s ↦ W s * m s) μ_tT :=
      hm_int.bdd_mul hW_cont.aestronglyMeasurable
        (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hW_bdd s hs)
    have h_eq : (fun s ↦ W s * u s) =ᵐ[μ_tT] fun s ↦ W s * y s - W s * m s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hu_eq s ⟨hs.1.le, hs.2⟩]; ring
    change (∫ s, W s * u s ∂μ_tT) = (∫ s, W s * y s ∂μ_tT) - ∫ s, W s * m s ∂μ_tT
    rw [integral_congr_ae h_eq, integral_sub h_wy h_wm]
  have h_uT_diff : u T - u t = -∫ r in Set.Ioc t T, β r ∂brownianTimeMeasure :=
    hu_diff T ⟨ht_lt, le_rfl⟩
  have hut : u t = y t - m t := hu_eq t ⟨le_rfl, htT⟩
  have huT : u T = y T - m T := hu_eq T ⟨htT, le_rfl⟩
  dsimp only [W] at h_fub1 h_lhs_u h_wu_ym
  have h_eT : Real.exp (a * (T : ℝ)) * (u T - u t) =
      -(Real.exp (a * (T : ℝ)) * ∫ r in Set.Ioc t T, β r ∂brownianTimeMeasure) := by
    rw [h_uT_diff]; ring
  have h_ex1 : Real.exp (a * (T : ℝ)) * u T - Real.exp (a * (t : ℝ)) * u t =
      Real.exp (a * (T : ℝ)) * (u T - u t) +
        (Real.exp (a * (T : ℝ)) - Real.exp (a * (t : ℝ))) * u t := by ring
  have h_ex2 : Real.exp (a * (T : ℝ)) * u T =
      Real.exp (a * (T : ℝ)) * y T - Real.exp (a * (T : ℝ)) * m T := by rw [huT]; ring
  have h_ex3 : Real.exp (a * (t : ℝ)) * u t =
      Real.exp (a * (t : ℝ)) * y t - Real.exp (a * (t : ℝ)) * m t := by rw [hut]; ring
  linarith [h_fub1, h_fub2, h_split_sub, h_eβ, h_lhs_u, h_wu_ym, h_eT, h_ex1, h_ex2, h_ex3]

private theorem linear_bsde_nonneg_on_set {T t : ℝ≥0} (htT : t ≤ T) (a : ℝ)
    (c Z : PredictableL2 wienerMeasure wienerFiltration T) {ξ : C(ℝ≥0, ℝ) → ℝ}
    {Y' M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hM_def : M = wienerItoIntegralProcess T Z)
    (hξ_mem : MemLp ξ 2 wienerMeasure)
    (hc_nn_swap : ∀ᵐ ω ∂wienerMeasure, ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
      0 ≤ c (s, ω))
    (hξ_nn : (0 : C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[wienerMeasure] ξ)
    (hM_mem_eq : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ M z.1 z.2) 2
      ((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure))
    (h_path_id : (fun ω ↦ Real.exp (a * (t : ℝ)) * Y' t ω) =ᵐ[wienerMeasure]
      fun ω ↦ Real.exp (a * (T : ℝ)) * ξ ω +
        (∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) +
        (Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω +
          ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure))
    (A : Set C(ℝ≥0, ℝ)) (hA : MeasurableSet[wienerFiltration t] A) :
    0 ≤ ∫ ω in A, Real.exp (a * (t : ℝ)) * Y' t ω ∂wienerMeasure := by
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let μ_tT := brownianTimeMeasure.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μ_tT :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  let μ_A := wienerMeasure.restrict A
  have hc_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp c)).integrable one_le_two
  have h_eξ_int : Integrable (fun ω ↦ Real.exp (a * (T : ℝ)) * ξ ω) μ_A :=
    ((hξ_mem.integrable one_le_two).const_mul _).restrict
  have h_sub_ioc : Set.Ioc t T ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ t)
  have h_ec_prod : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      Real.exp (a * (p.1 : ℝ)) * c p) (μ_tT.prod μ_A) := by
    have hc_sub : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ c p) (μ_tT.prod μ_A) :=
      hc_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono h_sub_ioc le_rfl) Measure.restrict_le_self)
    have h_sm : AEStronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        Real.exp (a * (p.1 : ℝ))) (μ_tT.prod μ_A) :=
      ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
        continuous_fst).aestronglyMeasurable
    refine hc_sub.bdd_mul (c := Real.exp (|a| * (T : ℝ))) h_sm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc t T)))] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self a) p.1.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp.2) (abs_nonneg _)))
  have h_ec_int : Integrable (fun ω ↦
      ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) μ_A :=
    h_ec_prod.integral_prod_right
  have hMt_int : Integrable (fun ω ↦ Real.exp (a * (t : ℝ)) * M t ω) μ_A := by
    rw [hM_def]
    exact (((wienerItoIntegralProcess_memLp T Z htT).integrable one_le_two).const_mul _).restrict
  have hMT_int : Integrable (fun ω ↦ Real.exp (a * (T : ℝ)) * M T ω) μ_A := by
    rw [hM_def]
    exact (((wienerItoIntegralProcess_memLp T Z le_rfl).integrable one_le_two).const_mul _).restrict
  have h_Ms_prod : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      a * Real.exp (a * (p.1 : ℝ)) * M p.1 p.2) (μ_tT.prod μ_A) := by
    have hM_sub : Integrable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ M p.1 p.2) (μ_tT.prod μ_A) :=
      (hM_mem_eq.integrable one_le_two).mono_measure (Measure.prod_mono
        (Measure.restrict_mono h_sub_ioc le_rfl) Measure.restrict_le_self)
    have h_sm : AEStronglyMeasurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        a * Real.exp (a * (p.1 : ℝ))) (μ_tT.prod μ_A) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).comp continuous_fst).aestronglyMeasurable
    refine hM_sub.bdd_mul (c := |a| * Real.exp (|a| * (T : ℝ))) h_sm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc t T)))] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self a) p.1.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp.2) (abs_nonneg _))))
      (abs_nonneg a)
  have hMs_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) μ_A :=
    h_Ms_prod.integral_prod_right
  have h_mart := wienerItoIntegralProcess_martingale T Z
  let t' : Set.Iic T := ⟨t, htT⟩
  let T' : Set.Iic T := ⟨T, le_rfl⟩
  have hAt' : MeasurableSet[(wienerHorizonFiltration T) t'] A := hA
  have h_mart_T : ∫ ω, M T ω ∂μ_A = ∫ ω, M t ω ∂μ_A := by
    rw [hM_def]
    exact (h_mart.setIntegral_eq (i := t') (j := T') htT hAt').symm
  have h_mart_int : (∫ ω, (∫ s in Set.Ioc t T,
        a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) ∂μ_A) =
      (Real.exp (a * (T : ℝ)) - Real.exp (a * (t : ℝ))) * ∫ ω, M t ω ∂μ_A := by
    calc (∫ ω, (∫ s, a * Real.exp (a * (s : ℝ)) * M s ω ∂μ_tT) ∂μ_A)
        = ∫ s, (∫ ω, a * Real.exp (a * (s : ℝ)) * M s ω ∂μ_A) ∂μ_tT :=
          (integral_prod_symm _ h_Ms_prod).symm.trans (integral_prod _ h_Ms_prod)
      _ = ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) *
            (∫ ω, M t ω ∂μ_A) ∂brownianTimeMeasure := by
          refine integral_congr_ae (Eventually.mono
            (ae_restrict_mem (μ := brownianTimeMeasure)
              (measurableSet_Ioc : MeasurableSet (Set.Ioc t T)))
            fun s hs ↦ ?_)
          let s' : Set.Iic T := ⟨s, hs.2⟩
          dsimp only
          rw [integral_const_mul, hM_def,
            (h_mart.setIntegral_eq (i := t') (j := s') hs.1.le hAt').symm]
      _ = (Real.exp (a * (T : ℝ)) - Real.exp (a * (t : ℝ))) * ∫ ω, M t ω ∂μ_A := by
          rw [integral_mul_const, timeMeasure_Ioc_integral_exp_sub a htT]
  have hMsub_int : Integrable (fun ω ↦
      Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω) μ_A :=
    hMt_int.sub hMT_int
  have h_mart_zero : (∫ ω, ((Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω) +
        ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) ∂μ_A) = 0 := by
    rw [integral_add hMsub_int hMs_int, integral_sub hMt_int hMT_int,
      integral_const_mul, integral_const_mul, h_mart_T, h_mart_int]
    ring
  have h_pos_ae : ∀ᵐ ω ∂μ_A, 0 ≤ Real.exp (a * (T : ℝ)) * ξ ω +
      ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hξ_nn, hc_nn_swap] with ω hξω hcω
    have h1 : 0 ≤ Real.exp (a * (T : ℝ)) * ξ ω := mul_nonneg (Real.exp_pos _).le hξω
    have h2 : 0 ≤ ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω)
        ∂brownianTimeMeasure := by
      refine integral_nonneg_of_ae ?_
      have hcω' : ∀ᵐ r ∂μT, 0 ≤ c (r, ω) := hcω
      filter_upwards [ae_restrict_of_ae_restrict_of_subset h_sub_ioc hcω'] with r hr
      exact mul_nonneg (Real.exp_pos _).le hr
    exact add_nonneg h1 h2
  have h_pos_int : 0 ≤ ∫ ω, (Real.exp (a * (T : ℝ)) * ξ ω +
      ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) ∂μ_A :=
    integral_nonneg_of_ae h_pos_ae
  have h_path_A : (fun ω ↦ Real.exp (a * (t : ℝ)) * Y' t ω) =ᵐ[μ_A]
      fun ω ↦ (Real.exp (a * (T : ℝ)) * ξ ω +
        ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) +
        ((Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω) +
          ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) :=
    ae_restrict_of_ae h_path_id
  have h_pos_fun : Integrable (fun ω ↦ Real.exp (a * (T : ℝ)) * ξ ω +
      ∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) μ_A :=
    h_eξ_int.add h_ec_int
  have h_mart_fun : Integrable (fun ω ↦
      (Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω) +
        ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) μ_A :=
    hMsub_int.add hMs_int
  change 0 ≤ ∫ ω, Real.exp (a * (t : ℝ)) * Y' t ω ∂μ_A
  rw [integral_congr_ae h_path_A, integral_add h_pos_fun h_mart_fun, h_mart_zero, add_zero]
  exact h_pos_int

/-- **Positivity comparison for `Z`-independent linear BSDEs (`16.15`).** If `(Y, Z, β, Y₀)` solves
the linear BSDE `-dY_t = (a Y_t + c_t) dt - Z_t dW_t` with `c ≥ 0` a.e. and terminal data
`ξ ≥ 0` a.e., then `Y_t ≥ 0` a.e. for every `t ≤ T`. -/
theorem linear_bsde_zero_z_nonneg {T : ℝ≥0} (a : ℝ)
    (c : PredictableL2 wienerMeasure wienerFiltration T)
    (hc_nn : (0 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] ⇑c)
    {ξ : C(ℝ≥0, ℝ) → ℝ} (hξ_nn : (0 : C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[wienerMeasure] ξ)
    {Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {Z β : PredictableL2 wienerMeasure wienerFiltration T}
    {Y₀ : C(ℝ≥0, ℝ) → ℝ}
    (hsol : IsWienerBSDESolution T (fun t ω y _ ↦ a * y + c (t, ω)) ξ Y Z β Y₀) :
    ∀ t ≤ T, (0 : C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[wienerMeasure] fun ω ↦ Y t ω := by
  intro t htT
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  let Y' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦
    Y₀ ω - wienerDriftProcess T β s ω + wienerItoIntegralProcess T Z s ω
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := wienerItoIntegralProcess T Z
  have hY'_eq : Y t =ᵐ[wienerMeasure] Y' t := hsol.process_eq.mono fun ω h ↦ h t htT
  have hY't_sm : StronglyMeasurable[wienerFiltration t] (Y' t) := by
    have h0 := hsol.init_meas.mono (wienerFiltration.mono (bot_le : (0 : ℝ≥0) ≤ t))
    have hd :=
      (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
        T ContinuousMap.measurable_eval β).stronglyAdapted t
    have hm := (wienerItoIntegralProcess_predictable T Z).stronglyAdapted t
    exact (h0.sub hd).add hm
  have hY't_mem : MemLp (Y' t) 2 wienerMeasure :=
    (hsol.init_memLp.sub (wienerDriftProcess_memLp T β htT)).add
      (wienerItoIntegralProcess_memLp T Z htT)
  let g : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp (a * (t : ℝ)) * Y' t ω
  have hg_sm : StronglyMeasurable[wienerFiltration t] g := hY't_sm.const_mul _
  have hg_int : Integrable g wienerMeasure := (hY't_mem.integrable one_le_two).const_mul _
  let μ_tT := brownianTimeMeasure.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μ_tT :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hβ_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp β)).integrable one_le_two
  have hc_prod := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (Lp.memLp c)).integrable one_le_two
  have hM_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T stronglyMeasurable_const (memLp_const 0) 0 Z)
  have hY'_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
    (memLp_trim_of_ito_process T hsol.init_meas hsol.init_memLp (-β) Z)
  have h_dr_all := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval β
  have h_drv_prod : ∀ᵐ z ∂(μT.prod wienerMeasure), β z = a * Y z.1 z.2 + c z :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod hsol.driver_ae
  have h_drv_swap : ∀ᵐ ω ∂wienerMeasure, ∀ᵐ s ∂μT, β (s, ω) = a * Y s ω + c (s, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)).quasiMeasurePreserving.ae
        h_drv_prod)
  have hc_nn_prod : (0 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[μT.prod wienerMeasure] ⇑c :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod hc_nn
  have hc_nn_swap : ∀ᵐ ω ∂wienerMeasure, ∀ᵐ s ∂μT, 0 ≤ c (s, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := wienerMeasure) (ν := μT)).quasiMeasurePreserving.ae
        hc_nn_prod)
  have hY'_mem_eq : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ Y' z.1 z.2) 2 (μT.prod wienerMeasure) := by
    refine hY'_mem.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      ae_of_ae_trim wienerFiltration.predictable_le_prod (backwardDrift_neg_ae T β)] with z _ hz
    have hz' : wienerDriftProcess T (-β) z.1 z.2 = -wienerDriftProcess T β z.1 z.2 := hz
    dsimp only [Y']; rw [hz']; ring
  have h_dr0_all : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T,
      wienerDriftProcess T (0 : PredictableL2 wienerMeasure wienerFiltration T) s ω = 0 := by
    have h_all := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
      T ContinuousMap.measurable_eval (0 : PredictableL2 wienerMeasure wienerFiltration T)
    have h0_mem := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (Lp.memLp (0 : PredictableL2 wienerMeasure wienerFiltration T))).integrable one_le_two
    have h0_prod : ∫ p : ℝ≥0 × C(ℝ≥0, ℝ),
        |(0 : PredictableL2 wienerMeasure wienerFiltration T) p| ∂(μT.prod wienerMeasure) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod
        (Lp.coeFn_zero ℝ 2 (MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration))] with p hp
      rw [hp, Pi.zero_apply, abs_zero]
    rw [integral_prod_symm _ h0_mem.abs] at h0_prod
    have h0_ω : ∀ᵐ ω ∂wienerMeasure, ∫ r in Set.Ioc 0 T,
        |(0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω)| ∂brownianTimeMeasure = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
        abs_nonneg _) h0_mem.abs.integral_prod_right).mp h0_prod
    filter_upwards [h_all, h0_ω, h0_mem.prod_left_ae] with ω hall hω0 h_int s hs
    have h_le : |wienerDriftProcess T 0 s ω| ≤ 0 := by
      have h1 : wienerDriftProcess T 0 s ω = ∫ r in Set.Ioc 0 s,
          (0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω) ∂brownianTimeMeasure :=
        hall s hs
      rw [h1]
      calc |∫ r in Set.Ioc 0 s, (0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω)
              ∂brownianTimeMeasure|
          ≤ ∫ r in Set.Ioc 0 s, |(0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω)|
              ∂brownianTimeMeasure := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := brownianTimeMeasure.restrict (Set.Ioc 0 s))
                (fun r ↦ (0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω))
        _ ≤ ∫ r in Set.Ioc 0 T, |(0 : PredictableL2 wienerMeasure wienerFiltration T) (r, ω)|
              ∂brownianTimeMeasure := by
            apply setIntegral_mono_set
            · exact h_int.abs
            · exact ae_of_all _ fun _ ↦ abs_nonneg _
            · exact (Set.Ioc_subset_Ioc_right hs).eventuallyLE
        _ = 0 := hω0
    exact abs_nonpos_iff.mp h_le
  have hM_mem_eq : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ M z.1 z.2) 2 (μT.prod wienerMeasure) := by
    refine hM_mem.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
      Measure.quasiMeasurePreserving_snd.ae h_dr0_all] with z hz h0
    have h0' : wienerDriftProcess T 0 z.1 z.2 = 0 := h0 z.1 hz.2
    dsimp only [M]; rw [h0']; ring
  have h_path_id : (fun ω ↦ g ω) =ᵐ[wienerMeasure]
      fun ω ↦ Real.exp (a * (T : ℝ)) * ξ ω +
        (∫ r in Set.Ioc t T, Real.exp (a * (r : ℝ)) * c (r, ω) ∂brownianTimeMeasure) +
        (Real.exp (a * (t : ℝ)) * M t ω - Real.exp (a * (T : ℝ)) * M T ω +
          ∫ s in Set.Ioc t T, a * Real.exp (a * (s : ℝ)) * M s ω ∂brownianTimeMeasure) := by
    filter_upwards [hsol.process_eq, hsol.terminal_ae, h_dr_all, h_drv_swap,
      hβ_prod.prod_left_ae, hc_prod.prod_left_ae,
      (hY'_mem_eq.integrable one_le_two).prod_left_ae,
      (hM_mem_eq.integrable one_le_two).prod_left_ae]
      with ω hproc hterm hdrall hdrvω hβω hcω hY'ω hMω
    have h_u_diff : ∀ s ∈ Set.Ioc t T, (Y' s ω - M s ω) - (Y' t ω - M t ω) =
        -∫ r in Set.Ioc t s, β (r, ω) ∂brownianTimeMeasure := by
      intro s hs
      have hsT : s ≤ T := hs.2
      have hts : t ≤ s := hs.1.le
      have h1 : wienerDriftProcess T β s ω = ∫ r in Set.Ioc 0 s, β (r, ω) ∂brownianTimeMeasure :=
        hdrall s hsT
      have h2 : wienerDriftProcess T β t ω = ∫ r in Set.Ioc 0 t, β (r, ω) ∂brownianTimeMeasure :=
        hdrall t htT
      have h_disj : Disjoint (Set.Ioc (0 : ℝ≥0) t) (Set.Ioc t s) := by
        rw [Set.disjoint_left]; intro r hr1 hr2; exact not_lt_of_ge hr1.2 hr2.1
      have hb_int_s : IntegrableOn (fun r ↦ β (r, ω)) (Set.Ioc 0 s) brownianTimeMeasure := by
        dsimp only [IntegrableOn]
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hsT]; exact hβω.restrict
      have h_add := setIntegral_union h_disj measurableSet_Ioc
        (hb_int_s.mono_set (Set.Ioc_subset_Ioc_right hts))
        (hb_int_s.mono_set (Set.Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ t)))
      have h0t : (0 : ℝ≥0) ≤ t := bot_le
      rw [Set.Ioc_union_Ioc_eq_Ioc h0t hts] at h_add
      dsimp only [Y', M]; rw [h1, h2] at *; linarith
    have h_sub_ioc : Set.Ioc t T ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ t)
    have h_ae_eq : (fun r ↦ β (r, ω)) =ᵐ[μ_tT] fun r ↦ a * Y' r ω + c (r, ω) := by
      have h2 := ae_restrict_of_ae_restrict_of_subset h_sub_ioc hdrvω
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with r hr hrm
      rw [hr, hproc r hrm.2]
    have hid := linear_bsde_path_identity a htT (fun s ↦ Y' s ω - M s ω) (fun s ↦ Y' s ω)
      (fun s ↦ c (s, ω)) (fun s ↦ M s ω) (fun s ↦ β (s, ω)) h_ae_eq h_u_diff (fun _ _ ↦ rfl)
      (hY'ω.mono_measure (Measure.restrict_mono h_sub_ioc le_rfl))
      (hcω.mono_measure (Measure.restrict_mono h_sub_ioc le_rfl))
      (hMω.mono_measure (Measure.restrict_mono h_sub_ioc le_rfl)) (hβω.mono_measure
        (Measure.restrict_mono h_sub_ioc le_rfl))
    have hYT : Y' T ω = ξ ω := by dsimp only [Y']; rw [← hproc T le_rfl, hterm]
    dsimp only [g]; rw [hid, hYT]
  have hg_nonneg_set : ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet[wienerFiltration t] A →
      0 ≤ ∫ ω in A, g ω ∂wienerMeasure :=
    linear_bsde_nonneg_on_set htT a c Z rfl
      (((hsol.init_memLp.sub (wienerDriftProcess_memLp T β le_rfl)).add
        (wienerItoIntegralProcess_memLp T Z le_rfl)).ae_eq
        (EventuallyEq.trans (hsol.process_eq.mono fun ω h ↦ (h T le_rfl).symm)
          hsol.terminal_ae))
      hc_nn_swap hξ_nn hM_mem_eq h_path_id
  have hg_trim_nn :
      (0 : C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[wienerMeasure.trim (wienerFiltration.le t)] g := by
    refine ae_nonneg_of_forall_setIntegral_nonneg
      (hg_int.trim (wienerFiltration.le t) hg_sm) fun A hA _ ↦ ?_
    rw [← setIntegral_trim (wienerFiltration.le t) hg_sm hA]; exact hg_nonneg_set A hA
  filter_upwards [ae_of_ae_trim (wienerFiltration.le t) hg_trim_nn, hY'_eq] with ω hω heq
  rw [heq]; exact nonneg_of_mul_nonneg_right hω (Real.exp_pos _)

end OptimizationDynamics.OptimalControl.Stochastic
