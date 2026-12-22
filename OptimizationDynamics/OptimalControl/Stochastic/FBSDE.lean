/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.DriftContinuous
public import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.BSDEExistence
import OptimizationDynamics.OptimalControl.Stochastic.BSDEStability
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin

/-!
# Forward–Backward Stochastic Differential Equations (`16.16`)

This module develops decoupled, Markovian PDE-decoupled (Ma–Protter–Yong four-step scheme),
and small-horizon coupled forward–backward stochastic differential equations (FBSDEs) on `[0, T]`
driven by canonical Wiener paths:

* `IsCoupledWienerFBSDESolution`: strong coupled FBSDE solution pair `(X, H)` forward and
  `(Y, Z, β, Y₀)` backward.
* `existsUnique_decoupled_wiener_fbsde`: global existence and uniqueness for decoupled Lipschitz
  FBSDEs under `HasMartingaleRepresentation T`.
* `exists_markovian_coupled_fbsde`: Ma–Protter–Yong PDE decoupling yielding a coupled FBSDE
  solution from a `C^{1,2}` value function and algebraic gradient consistency.
* `forward_sde_sub_l2_le`: Gronwall `L²` stability for forward SDE solutions with coupled
  predictable drivers via `wienerItoProduct_expected_eq` and `integral_gronwall_le`.
* `existsUnique_coupled_wiener_fbsde_small_horizon`: small-horizon contraction existence and
  uniqueness for coupled Lipschitz FBSDEs on `[0, T]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Coupled FBSDE solutions and Carathéodory measurability helpers -/

/-- A strong solution `(X, H, Y, Z, β, Y₀)` to the coupled forward–backward SDE (`16.16`) on
`[0, T]` with Wiener noise `ω ↦ ω t`:
* `X` solves the forward SDE `dX_t = b(t, ω, X_t, Y_t, Z_t) dt + σ(t, ω, X_t, Y_t, Z_t) dW_t`,
  `X_0 = x₀`;
* `(Y, Z)` solves the backward SDE `-dY_t = f(t, ω, X_t, Y_t, Z_t) dt - Z_t dW_t`,
  `Y_T = g(ω, X_T)`. -/
structure IsCoupledWienerFBSDESolution (T : ℝ≥0)
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ) (g : C(ℝ≥0, ℝ) → ℝ → ℝ) (x₀ : ℝ)
    (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T)
    (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (Z β : PredictableL2 wienerMeasure wienerFiltration T)
    (Y₀ : C(ℝ≥0, ℝ) → ℝ) : Prop where
  forward : IsRandomSDESolution T ContinuousMap.measurable_eval
    (fun t ω x ↦ b t ω x (Y t ω) (Z (t, ω)))
    (fun t ω x ↦ σ t ω x (Y t ω) (Z (t, ω))) x₀ X H
  backward : IsWienerBSDESolution T (fun t ω y z ↦ f t ω (X t ω) y z)
    (fun ω ↦ g ω (X T ω)) Y Z β Y₀
  y_predictable : IsStronglyPredictable wienerFiltration Y

theorem stronglyMeasurable_caratheodory {Ω' β : Type*} {mΩ : MeasurableSpace Ω'}
    [TopologicalSpace β] (φ : Ω' → β → ℝ)
    (hφ_meas : ∀ b, StronglyMeasurable (fun ω ↦ φ ω b))
    (hφ_cont : ∀ ω, Continuous (φ ω))
    {u : Ω' → β} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun ω ↦ φ ω (u ω)) := by
  classical
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n ω ↦ φ ω ((hu.approx n) ω)) ?_ ?_
  · intro n
    have hsum : (fun ω ↦ φ ω ((hu.approx n) ω)) =
        fun ω ↦ ∑ b ∈ (hu.approx n).range,
          ((hu.approx n) ⁻¹' {b}).indicator (fun ω ↦ φ ω b) ω := by
      ext ω
      rw [Finset.sum_eq_single ((hu.approx n) ω)]
      · simp
      · intro b _ hne
        exact Set.indicator_of_notMem (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using
          hne.symm) _
      · intro hnot
        exact False.elim (hnot ((SimpleFunc.mem_range).mpr ⟨ω, rfl⟩))
    rw [hsum]
    exact Finset.stronglyMeasurable_fun_sum _ fun b _ ↦
      (hφ_meas b).indicator ((hu.approx n).measurableSet_fiber b)
  · rw [tendsto_pi_nhds]
    intro ω
    exact (hφ_cont ω).continuousAt.tendsto.comp (hu.tendsto_approx ω)

theorem sde_eq_wienerItoProcess_ae {T Lb : ℝ≥0}
    {b σ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hsol : IsRandomSDESolution T ContinuousMap.measurable_eval b σ x₀ X H)
    (hb_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ b z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    ∃ G : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑G =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ b z.1 z.2 (X z.1 z.2)) ∧
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        X t ω = x₀ + wienerDriftProcess T G t ω + wienerItoIntegralProcess T H t ω) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  have hX_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X) :=
    hsol.predictable.measurable.stronglyMeasurable
  have hX_lp : MemLp (Function.uncurry X) 2 μ_trim := hsol.memLp
  let X_lp : PredictableL2 wienerMeasure wienerFiltration T := hX_lp.toLp _
  have hX_coe : ⇑X_lp =ᵐ[μ_trim] Function.uncurry X := hX_lp.coeFn_toLp
  have hbX_mem := randLipComp_memLp T ContinuousMap.measurable_eval b hb_meas hb_lip hb0 X_lp
  have hbX_sm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 (X z.1 z.2)) :=
    stronglyMeasurable_caratheodory (mΩ := wienerFiltration.predictable)
      (fun z x ↦ b z.1 z.2 x) hb_meas (fun z ↦ (hb_lip z.1 z.2).continuous) hX_sm
  have hbX_mem' : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 (X z.1 z.2)) 2 μ_trim := by
    refine hbX_mem.ae_eq ?_
    filter_upwards [hX_coe] with z hz
    exact congrArg (b z.1 z.2) hz
  let G : PredictableL2 wienerMeasure wienerFiltration T := hbX_mem'.toLp _
  have hG_ae : ⇑G =ᵐ[μ_trim] fun z ↦ b z.1 z.2 (X z.1 z.2) := hbX_mem'.coeFn_toLp
  have hG_prod : ∀ᵐ z ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure),
      G z = b z.1 z.2 (X z.1 z.2) :=
    ae_of_ae_trim wienerFiltration.predictable_le_prod hG_ae
  have hG_swap : ∀ᵐ ω ∂wienerMeasure,
      ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        G (s, ω) = b s ω (X s ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := wienerMeasure)
        (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
        hG_prod)
  have h_dr_all := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
    T ContinuousMap.measurable_eval G
  refine ⟨G, hG_ae, ?_⟩
  filter_upwards [hsol.equation, h_dr_all, hG_swap] with ω heq hdrall hGω
  intro t htT
  have heq' := heq t htT
  have hdr' : wienerDriftProcess T G t ω =
      ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure := hdrall t htT
  have h_ioc : ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure =
      ∫ s in Set.Ioc 0 t, b s ω (X s ω) ∂brownianTimeMeasure := by
    refine integral_congr_ae ?_
    have hGω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
        G (s, ω) = b s ω (X s ω) := hGω
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
    exact ae_restrict_of_ae hGω'
  change X t ω = x₀ + wienerDriftProcess T G t ω + wienerItoIntegralProcess T H t ω
  rw [hdr', h_ioc]
  exact heq'

/-! ### 2. Decoupled FBSDE existence and uniqueness (`16.16`) -/

/-- **Decoupled FBSDE global existence and uniqueness (`16.16`, [yongzhou1999]).**
This differs from [yongzhou1999] by feeding the random-SDE state on `wienerMeasure` into
predictable `L²` BSDE existence under `HasMartingaleRepresentation T`. -/
@[main_result, cite yongzhou1999 "Chapter 7, Section 3, Decoupled FBSDE well-posedness"
  (relation := adapted)]
theorem existsUnique_decoupled_wiener_fbsde {T Lb Lσ Lfx Lfy Lfz Lg : ℝ≥0}
    (hMRT : HasMartingaleRepresentation T)
    (b σ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hb_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hσ0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ z.1 z.2 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hf_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 x y z))
    (hf_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
        (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hg_meas : ∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω, LipschitzWith Lg (g ω))
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 wienerMeasure)
    (x₀ : ℝ) :
    let b' := fun t ω x (_ _ : ℝ) ↦ b t ω x
    let σ' := fun t ω x (_ _ : ℝ) ↦ σ t ω x
    (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b' σ' f g x₀ X H Y Z β Y₀) ∧
    ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
      IsCoupledWienerFBSDESolution T b' σ' f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
      IsCoupledWienerFBSDESolution T b' σ' f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
      (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
        (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  intro b' σ'
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  obtain ⟨X, H, hXsol, _, hXuniq⟩ := exists_unique_random_lipschitz_sde
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 x₀
  obtain ⟨G, _, hX_ito⟩ := sde_eq_wienerItoProcess_ae hXsol hb_meas hb_lip hb0
  have hX_pred_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X) :=
    hXsol.predictable.measurable.stronglyMeasurable
  have hfX_meas : ∀ y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 (X p.1 p.2) y z) := by
    intro y z
    refine stronglyMeasurable_caratheodory (mΩ := wienerFiltration.predictable)
      (fun p x ↦ f p.1 p.2 x y z) (fun x ↦ hf_meas x y z) (fun p ↦ ?_) hX_pred_sm
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / ((Lfx : ℝ) + 1), by positivity, fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq] at hx' ⊢
    have hbd := hf_lip p.1 p.2 x' x y y z z
    simp only [sub_self, abs_zero, mul_zero, add_zero] at hbd
    calc |f p.1 p.2 x' y z - f p.1 p.2 x y z|
        ≤ (Lfx : ℝ) * |x' - x| := hbd
      _ < ((Lfx : ℝ) + 1) * (ε / ((Lfx : ℝ) + 1)) := by
          nlinarith [Lfx.coe_nonneg, abs_nonneg (x' - x)]
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hfX_lip : ∀ t ω y₁ y₂ z₁ z₂,
      |f t ω (X t ω) y₁ z₁ - f t ω (X t ω) y₂ z₂| ≤
        (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂| := by
    intro t ω y₁ y₂ z₁ z₂
    simpa [sub_self] using hf_lip t ω (X t ω) (X t ω) y₁ y₂ z₁ z₂
  have hfX0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 (X p.1 p.2) 0 0) 2 μ_trim := by
    refine (hf0.abs.add (hXsol.memLp.abs.const_mul (Lfx : ℝ))).mono'
      (hfX_meas 0 0).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have h1 := hf_lip p.1 p.2 (X p.1 p.2) 0 0 0 0 0
    simp only [sub_self, abs_zero, mul_zero, add_zero, sub_zero] at h1
    have htri := abs_sub_abs_le_abs_sub (f p.1 p.2 (X p.1 p.2) 0 0) (f p.1 p.2 0 0 0)
    have h2 : |f p.1 p.2 (X p.1 p.2) 0 0| ≤
        |f p.1 p.2 0 0 0| + (Lfx : ℝ) * |X p.1 p.2| := by linarith
    rw [Real.norm_eq_abs]
    exact h2
  have hXT_sm : StronglyMeasurable[wienerFiltration T] (X T) :=
    hXsol.predictable.stronglyAdapted T
  have hgX_sm : StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω (X T ω)) :=
    stronglyMeasurable_caratheodory (mΩ := wienerFiltration T) (fun ω x ↦ g ω x) hg_meas
      (fun ω ↦ (hg_lip ω).continuous) hXT_sm
  have hXT_mem : MemLp (X T) 2 wienerMeasure := by
    have h0 := ((memLp_const x₀).add (wienerDriftProcess_memLp T G le_rfl)).add
      (wienerItoIntegralProcess_memLp T H le_rfl)
    exact h0.ae_eq (hX_ito.mono fun ω h ↦ (h T le_rfl).symm)
  have hgX_mem : MemLp (fun ω ↦ g ω (X T ω)) 2 wienerMeasure := by
    refine (hg0.abs.add (hXT_mem.abs.const_mul (Lg : ℝ))).mono'
      (hgX_sm.mono (wienerFiltration.le T)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h1 := (hg_lip ω).dist_le_mul (X T ω) 0
    simp only [Real.dist_eq, sub_zero] at h1
    have htri := abs_sub_abs_le_abs_sub (g ω (X T ω)) (g ω 0)
    have h2 : |g ω (X T ω)| ≤ |g ω 0| + (Lg : ℝ) * |X T ω| := by linarith
    rw [Real.norm_eq_abs]
    exact h2
  obtain ⟨⟨Y, Z, β, Y₀, hYsol, hYpred⟩, _⟩ := existsUnique_wiener_bsde_of_mrt
    (Ly := Lfy) (Lz := Lfz) hMRT hfX_meas hfX_lip hfX0 hgX_sm hgX_mem
  refine ⟨⟨X, H, Y, Z, β, Y₀, ⟨hXsol, hYsol, hYpred⟩⟩, ?_⟩
  intro X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ h1 h2
  have hX1 := hXuniq X₁ H₁ h1.forward
  have hX2 := hXuniq X₂ H₂ h2.forward
  have hX12 : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
    filter_upwards [hX1, hX2] with ω hw1 hw2 t ht
    rw [hw1 t ht, hw2 t ht]
  have hX12_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X₁ z.1 z.2) =ᵐ[μ_trim]
      fun z ↦ X₂ z.1 z.2 := by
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
    filter_upwards [h1.forward.diffusion, h2.forward.diffusion, hX12_trim] with z hz1 hz2 hx
    exact hz1.trans ((congrArg (σ z.1 z.2) hx).trans hz2.symm)
  have h1_as_2 : IsWienerBSDESolution T (fun t ω y z ↦ f t ω (X₂ t ω) y z)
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
    h1_as_2 h2.backward
    (fun t ω y₁ y₂ z₁ z₂ ↦ by simpa [sub_self] using hf_lip t ω (X₂ t ω) (X₂ t ω) y₁ y₂ z₁ z₂)
  exact ⟨hX12, hH12, hY012, hZ12, hβ12, hY12⟩

/-! ### 3. Markovian PDE decoupling (Ma–Protter–Yong four-step scheme, `16.16`) -/

/-- **Ma–Protter–Yong PDE decoupling for Markovian coupled FBSDEs (`16.16`, [maprotteryong1994]).**
Given a `C^{1,2}` decoupling field `V(t, x)` with bounded derivatives solving the quasilinear
decoupling PDE together with a predictable gradient consistency map
`ζ(t, ω, x) = V_x(t, x) * σ(t, ω, x, V(t, x), ζ(t, ω, x))`,
the forward SDE with decoupled coefficients yields a strong solution to the coupled FBSDE via
`Y_t = V(t, X_t)` and `Z_t = V_x(t, X_t) * H_t`. This differs from [maprotteryong1994] by
parameterizing the Markovian decoupling via an explicit gradient consistency map `ζ`. -/
@[main_result, cite maprotteryong1994 "Theorem 4.1, Four-step scheme for Markovian coupled FBSDEs"
  (relation := adapted)]
theorem exists_markovian_coupled_fbsde {T Lb Lσ : ℝ≥0}
    (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ) (x₀ : ℝ)
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (hg_eq : ∀ ω x, g ω x = V (T : ℝ) x)
    (ζ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hζ_eq : ∀ t ω x, ζ t ω x = V_x (t : ℝ) x * σ t ω x (V (t : ℝ) x) (ζ t ω x))
    (hb_dec_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z ↦ b z.1 z.2 x (V (z.1 : ℝ) x) (ζ z.1 z.2 x)))
    (hσ_dec_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z ↦ σ z.1 z.2 x (V (z.1 : ℝ) x) (ζ z.1 z.2 x)))
    (hb_dec_lip : ∀ t ω, LipschitzWith Lb (fun x ↦ b t ω x (V (t : ℝ) x) (ζ t ω x)))
    (hσ_dec_lip : ∀ t ω, LipschitzWith Lσ (fun x ↦ σ t ω x (V (t : ℝ) x) (ζ t ω x)))
    (hb_dec0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 0 (V (z.1 : ℝ) 0) (ζ z.1 z.2 0)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    {Mσ : ℝ} (hσ_bdd : ∀ t ω x, |σ t ω x (V (t : ℝ) x) (ζ t ω x)| ≤ Mσ)
    (hpde : ∀ (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (x : ℝ),
      V_t (t : ℝ) x + V_x (t : ℝ) x * b t ω x (V (t : ℝ) x) (ζ t ω x) +
        1 / 2 * (V_xx (t : ℝ) x * σ t ω x (V (t : ℝ) x) (ζ t ω x) ^ 2) +
        f t ω x (V (t : ℝ) x) (V_x (t : ℝ) x * σ t ω x (V (t : ℝ) x) (ζ t ω x)) = 0) :
    ∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ f g x₀ X H Y Z β Y₀ := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let b_dec : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ b t ω x (V (t : ℝ) x) (ζ t ω x)
  let σ_dec : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ σ t ω x (V (t : ℝ) x) (ζ t ω x)
  have hσ_dec0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ_dec z.1 z.2 0) 2 μ_trim :=
    (memLp_const Mσ).mono' (hσ_dec_meas 0).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have hMσ : 0 ≤ Mσ := (abs_nonneg _).trans (hσ_bdd 0 0 0)
      simpa [Real.norm_eq_abs, abs_of_nonneg hMσ] using hσ_bdd z.1 z.2 0)
  obtain ⟨X_sde, H, hX_sde, _, _⟩ := exists_unique_random_lipschitz_sde
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) b_dec σ_dec hb_dec_meas hσ_dec_meas hb_dec_lip hσ_dec_lip
    hb_dec0 hσ_dec0 x₀
  obtain ⟨G, hG_ae, hX_ito⟩ := sde_eq_wienerItoProcess_ae hX_sde hb_dec_meas hb_dec_lip hb_dec0
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := wienerItoProcess T x₀ G H
  have hXX_sde : ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X t ω = X_sde t ω :=
    hX_ito.mono fun ω h t ht ↦ (h t ht).symm
  have hXX_trim : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X z.1 z.2) =ᵐ[μ_trim]
      fun z ↦ X_sde z.1 z.2 :=
    MathFin.FilteredIto.CommonPredictable.ae_trimMeasureT_of_ae_prod T wienerFiltration
      (measurableSet_eq_fun (wienerItoProcess_predictable T x₀ G H).measurable
        (hX_sde.predictable.measurable.mono le_rfl le_rfl))
      (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (μ := brownianTimeMeasure)
            (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))),
          Measure.quasiMeasurePreserving_snd.ae hXX_sde] with z hz hω
        exact hω z.1 hz.2)
  have hH_ae : ⇑H =ᵐ[μ_trim] fun z ↦ σ_dec z.1 z.2 (X z.1 z.2) := by
    filter_upwards [hX_sde.diffusion, hXX_trim] with z hH hz
    exact hH.trans (congrArg (σ_dec z.1 z.2) hz.symm)
  have hG_ae' : ⇑G =ᵐ[μ_trim] fun z ↦ b_dec z.1 z.2 (X z.1 z.2) := by
    filter_upwards [hG_ae, hXX_trim] with z hG hz
    exact hG.trans (congrArg (b_dec z.1 z.2) hz.symm)
  have hH4 : MemLp (⇑H) 4 μ_trim := by
    refine (memLp_const Mσ).mono' (Lp.stronglyMeasurable H).aestronglyMeasurable ?_
    filter_upwards [hH_ae] with z hz
    rw [hz]
    have hMσ : 0 ≤ Mσ := (abs_nonneg _).trans (hσ_bdd 0 0 0)
    simpa [Real.norm_eq_abs, abs_of_nonneg hMσ] using hσ_bdd z.1 z.2 (X z.1 z.2)
  have hpde_X : ∀ᵐ (z : ℝ≥0 × C(ℝ≥0, ℝ)) ∂μ_trim,
      V_t (z.1 : ℝ) (X z.1 z.2) + V_x (z.1 : ℝ) (X z.1 z.2) * G z +
        1 / 2 * (V_xx (z.1 : ℝ) (X z.1 z.2) * H z ^ 2) +
        f z.1 z.2 (X z.1 z.2) (V (z.1 : ℝ) (X z.1 z.2))
          (V_x (z.1 : ℝ) (X z.1 z.2) * H z) = 0 := by
    filter_upwards [hG_ae', hH_ae] with z hG hH
    rw [hG, hH]
    exact hpde z.1 z.2 (X z.1 z.2)
  obtain ⟨Z, β, hYsol, hZ_ae⟩ := exists_markovian_bsde_from_pde x₀ G H hH4
    (fun t ω y z ↦ f t ω (X t ω) y z) hVt hVx hVxx hVtc hVxc hVxxc hC₀ hC₁ hC₂ hpde_X
  let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ V (t : ℝ) (X t ω)
  let Y₀ : C(ℝ≥0, ℝ) → ℝ := fun _ ↦ V 0 x₀
  have hZ_eq_zeta : ∀ᵐ z ∂μ_trim, Z z = ζ z.1 z.2 (X z.1 z.2) := by
    filter_upwards [hZ_ae, hH_ae] with z hZ hH
    have hZ' : Z z = V_x (z.1 : ℝ) (X z.1 z.2) * H z := hZ
    have hH' : H z = σ_dec z.1 z.2 (X z.1 z.2) := hH
    rw [hZ', hH']
    exact (hζ_eq z.1 z.2 (X z.1 z.2)).symm
  have hb_coupled_ae : ∀ᵐ z ∂μ_trim,
      b z.1 z.2 (X z.1 z.2) (Y z.1 z.2) (Z z) = G z := by
    filter_upwards [hG_ae', hZ_eq_zeta] with z hG hZ
    dsimp only [Y]; rw [hG, hZ]
  have h_fwd : IsRandomSDESolution T ContinuousMap.measurable_eval
      (fun t ω x ↦ b t ω x (Y t ω) (Z (t, ω)))
      (fun t ω x ↦ σ t ω x (Y t ω) (Z (t, ω))) x₀ X H := by
    refine ⟨wienerItoProcess_predictable T x₀ G H,
      memLp_trim_of_ito_process T stronglyMeasurable_const (memLp_const x₀) G H, ?_, ?_⟩
    · filter_upwards [hH_ae, hZ_eq_zeta] with z hH hZ
      dsimp only [σ_dec] at hH
      dsimp only [Y]
      rw [hH, hZ]
    · have hG_prod : ∀ᵐ z ∂((MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod
          wienerMeasure), b z.1 z.2 (X z.1 z.2) (Y z.1 z.2) (Z z) = G z :=
        ae_of_ae_trim wienerFiltration.predictable_le_prod hb_coupled_ae
      have hG_swap := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := wienerMeasure)
          (ν := MathFin.FilteredIto.CommonPredictable.timeMeasureT T)).quasiMeasurePreserving.ae
          hG_prod)
      have h_dr_all := MathFin.FilteredIto.driftContinuousMod_eq_setIntegral_all
        T ContinuousMap.measurable_eval G
      filter_upwards [h_dr_all, hG_swap] with ω hdrall hGω t htT
      have h_ioc : ∫ s in Set.Ioc 0 t, b s ω (X s ω) (Y s ω) (Z (s, ω)) ∂brownianTimeMeasure =
          ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure := by
        refine integral_congr_ae ?_
        have hGω' : ∀ᵐ s ∂(MathFin.FilteredIto.CommonPredictable.timeMeasureT T),
            b s ω (X s ω) (Y s ω) (Z (s, ω)) = G (s, ω) := hGω
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        exact ae_restrict_of_ae hGω'
      have hdr' : wienerDriftProcess T G t ω =
          ∫ s in Set.Ioc 0 t, G (s, ω) ∂brownianTimeMeasure := hdrall t htT
      change X t ω = x₀ + ∫ s in Set.Ioc 0 t, b s ω (X s ω) (Y s ω) (Z (s, ω))
        ∂brownianTimeMeasure + wienerItoIntegralProcess T H t ω
      rw [h_ioc, ← hdr']
      rfl
  have h_bwd : IsWienerBSDESolution T (fun t ω y z ↦ f t ω (X t ω) y z)
      (fun ω ↦ g ω (X T ω)) Y Z β Y₀ := by
    refine ⟨hYsol.init_meas, hYsol.init_memLp, hYsol.process_eq, hYsol.driver_ae, ?_⟩
    filter_upwards [hYsol.terminal_ae] with ω hω
    rw [hg_eq]
  have hY_pred : IsStronglyPredictable wienerFiltration Y := by
    have hV_cont : Continuous (Function.uncurry V) :=
      continuous_uncurry_of_bounded_derivs hVt hVx hC₀ hC₁
    have hX_pred := wienerItoProcess_predictable T x₀ G H
    have h_pair : Measurable[wienerFiltration.predictable, inferInstance]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ((z.1 : ℝ), X z.1 z.2)) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst_predictable).prodMk
        (hX_pred.measurable.mono le_rfl le_rfl)
    exact (hV_cont.measurable.comp h_pair).stronglyMeasurable
  exact ⟨X, H, Y, Z, β, Y₀, ⟨h_fwd, h_bwd, hY_pred⟩⟩

/-! ### 4. Forward SDE `L²` stability via Itô product and Gronwall (`16.16`) -/

private theorem measure_map_coe_timeMeasureT (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
  ext s hs
  rw [MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.map_apply,
    MathFin.FilteredIto.CommonPredictable.timeMeasureT,
    Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
    show MathFin.ItoIntegralL2.timeMeasure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume from rfl,
    MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.comap_apply,
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨y, ⟨hyx, hy0, hyT⟩, rfl⟩
    exact ⟨hyx, hy0, hyT⟩
  · rintro ⟨hx, hx0, hxT⟩
    exact ⟨⟨x, hx0.le⟩, ⟨hx, hx0, hxT⟩, rfl⟩

private theorem integrableOn_real_of_timeMeasureT {T : ℝ≥0} {ψ : ℝ≥0 → ℝ}
    (hψ_sm : StronglyMeasurable ψ)
    (hψ : Integrable ψ (MathFin.FilteredIto.CommonPredictable.timeMeasureT T)) :
    IntegrableOn (fun r : ℝ ↦ ψ r.toNNReal) (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
  dsimp only [IntegrableOn]
  rw [← measure_map_coe_timeMeasureT T]
  have hsm : AEStronglyMeasurable (fun r : ℝ ↦ ψ r.toNNReal)
      (Measure.map ((↑) : ℝ≥0 → ℝ) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T)) :=
    (hψ_sm.comp_measurable
      (Measurable.subtype_mk (measurable_id.max measurable_const))).aestronglyMeasurable
  refine (integrable_map_measure hsm NNReal.continuous_coe.measurable.aemeasurable).mpr ?_
  simpa [Function.comp_def] using hψ

private theorem forward_sde_cross_pointwise_le {T : ℝ} (hT : 0 < T) (Lbx Lσx : ℝ≥0)
    (dx dg dh db dσ : ℝ) (hdg : |dg| ≤ (Lbx : ℝ) * |dx| + |db|)
    (hdh : |dh| ≤ (Lσx : ℝ) * |dx| + |dσ|) :
    2 * dx * dg + dh ^ 2 ≤
      (1 / T + 2 * T * (Lbx : ℝ) ^ 2 + 2 * (Lσx : ℝ) ^ 2) * dx ^ 2 +
        (2 * T * db ^ 2 + 2 * dσ ^ 2) := by
  have h_young : 2 * dx * dg ≤ (1 / T) * dx ^ 2 + T * dg ^ 2 := by
    have h_sq : 0 ≤ (1 / Real.sqrt T * dx - Real.sqrt T * dg) ^ 2 := sq_nonneg _
    have h_st : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have h_mul : (1 / Real.sqrt T) * Real.sqrt T = 1 := one_div_mul_cancel h_st
    have h_sq1 : (1 / Real.sqrt T) ^ 2 = 1 / T := by
      rw [div_pow, one_pow, Real.sq_sqrt hT.le]
    have h_sq2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
    have h_ex : (1 / Real.sqrt T * dx - Real.sqrt T * dg) ^ 2 =
        (1 / Real.sqrt T) ^ 2 * dx ^ 2 - 2 * (1 / Real.sqrt T * Real.sqrt T) * dx * dg +
          Real.sqrt T ^ 2 * dg ^ 2 := by ring
    rw [h_ex, h_mul, h_sq1, h_sq2] at h_sq
    linarith
  have h_dg2 : dg ^ 2 ≤ 2 * (Lbx : ℝ) ^ 2 * dx ^ 2 + 2 * db ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dg) hdg 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg ((Lbx : ℝ) * |dx| - |db|), sq_abs dx, sq_abs db]
  have h_dh2 : dh ^ 2 ≤ 2 * (Lσx : ℝ) ^ 2 * dx ^ 2 + 2 * dσ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dh) hdh 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg ((Lσx : ℝ) * |dx| - |dσ|), sq_abs dx, sq_abs dσ]
  nlinarith

/-- **Gronwall `L²` stability for forward SDEs (`16.16`).** If `(X₁, H₁)` and `(X₂, H₂)` solve
forward SDEs with drivers `(b₁, σ₁)` and `(b₂, σ₂)` starting from the same `x₀` on `[0, T]` with
`0 < T` and `(b₁, σ₁)` Lipschitz in `x` with constants `(Lbx, Lσx)`, then for every `t ≤ T`,
`E[(X₁ t - X₂ t)²] ≤ (2 T ‖Δb‖² + 2 ‖Δσ‖²) * exp(1 + 2 T² Lbx² + 2 T Lσx²)`. -/
theorem forward_sde_sub_l2_le {T Lbx Lσx Lb₂ : ℝ≥0} (hT : 0 < (T : ℝ))
    (b₁ σ₁ b₂ σ₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ) (x₀ : ℝ)
    (X₁ X₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H₁ H₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hsol₁ : IsRandomSDESolution T ContinuousMap.measurable_eval b₁ σ₁ x₀ X₁ H₁)
    (hsol₂ : IsRandomSDESolution T ContinuousMap.measurable_eval b₂ σ₂ x₀ X₂ H₂)
    (hb₁_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ b₁ z.1 z.2 x))
    (hb₁_lip : ∀ t ω, LipschitzWith Lbx (b₁ t ω))
    (hσ₁_lip : ∀ t ω, LipschitzWith Lσx (σ₁ t ω))
    (hb₁0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b₁ z.1 z.2 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hb₂_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ b₂ z.1 z.2 x))
    (hb₂_lip : ∀ t ω, LipschitzWith Lb₂ (b₂ t ω))
    (hb₂0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b₂ z.1 z.2 0) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hΔb : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration))
    (hΔσ : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration)) :
    ∀ t ≤ T, ∫ ω, (X₁ t ω - X₂ t ω) ^ 2 ∂wienerMeasure ≤
      (2 * (T : ℝ) * (∫ z, (b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)) ^ 2
        ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration)) +
       2 * (∫ z, (σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)) ^ 2
        ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration))) *
        Real.exp (1 + 2 * (T : ℝ) ^ 2 * (Lbx : ℝ) ^ 2 + 2 * (T : ℝ) * (Lσx : ℝ) ^ 2) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  obtain ⟨G₁, hG₁_ae, hX₁_ito⟩ := sde_eq_wienerItoProcess_ae hsol₁ hb₁_meas hb₁_lip hb₁0
  obtain ⟨G₂, hG₂_ae, hX₂_ito⟩ := sde_eq_wienerItoProcess_ae hsol₂ hb₂_meas hb₂_lip hb₂0
  let ΔX : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    wienerDriftProcess T (G₁ - G₂) t ω + wienerItoIntegralProcess T (H₁ - H₂) t ω
  have hΔX_pred : IsStronglyPredictable wienerFiltration ΔX :=
    (MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_isStronglyPredictable
      T ContinuousMap.measurable_eval (G₁ - G₂)).add
      (wienerItoIntegralProcess_predictable T (H₁ - H₂))
  have hΔX_sm : StronglyMeasurable (Function.uncurry ΔX) :=
    hΔX_pred.measurable.mono wienerFiltration.predictable_le_prod le_rfl |>.stronglyMeasurable
  have hΔX_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ΔX z.1 z.2) 2 (μT.prod wienerMeasure) := by
    have h0 := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
      (memLp_trim_of_ito_process T stronglyMeasurable_zero (memLp_const 0) (G₁ - G₂) (H₁ - H₂))
    exact h0.ae_eq (ae_of_all _ fun z ↦ by dsimp only [ΔX, Pi.zero_apply]; rw [zero_add])
  have hX_sub_ae : ∀ t ≤ T, (fun ω ↦ X₁ t ω - X₂ t ω) =ᵐ[wienerMeasure] ΔX t := by
    intro t htT
    filter_upwards [hX₁_ito, hX₂_ito, wienerDriftProcess_sub_ae htT G₁ G₂,
      wienerItoIntegralProcess_sub_ae htT H₁ H₂] with ω h1 h2 hd hm
    have h1' := h1 t htT
    have h2' := h2 t htT
    have hd' : wienerDriftProcess T G₁ t ω - wienerDriftProcess T G₂ t ω =
        wienerDriftProcess T (G₁ - G₂) t ω := hd
    have hm' : wienerItoIntegralProcess T H₁ t ω - wienerItoIntegralProcess T H₂ t ω =
        wienerItoIntegralProcess T (H₁ - H₂) t ω := hm
    dsimp only [ΔX]
    linarith
  have hX_sub_prod : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X₁ z.1 z.2 - X₂ z.1 z.2) =ᵐ[μT.prod wienerMeasure]
      fun z ↦ ΔX z.1 z.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact measurableSet_eq_fun
        ((hsol₁.predictable.measurable.mono wienerFiltration.predictable_le_prod le_rfl).sub
          (hsol₂.predictable.measurable.mono wienerFiltration.predictable_le_prod le_rfl))
        (hΔX_pred.measurable.mono wienerFiltration.predictable_le_prod le_rfl)
    · filter_upwards [ae_restrict_mem (μ := brownianTimeMeasure)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))] with s hs
      exact hX_sub_ae s hs.2
  let ψ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ΔX s ω ^ 2 ∂wienerMeasure
  let φ : ℝ → ℝ := fun r ↦ ψ r.toNNReal
  have hψ_sm : StronglyMeasurable ψ := (hΔX_sm.pow 2).integral_prod_right
  have hψ_int : Integrable ψ μT := hΔX_mem.integrable_sq.integral_prod_left
  have hφ_int : IntegrableOn φ (Set.Ioc (0 : ℝ) (T : ℝ)) volume :=
    integrableOn_real_of_timeMeasureT hψ_sm hψ_int
  have hΔG_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (G₁ - G₂))
  have hΔH_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp (H₁ - H₂))
  have h_ito_eq : ∀ s ≤ T, ψ s = ∫ u in Set.Ioc 0 s,
      ∫ ω, (2 * ΔX u ω * (G₁ - G₂) (u, ω) + (H₁ - H₂) (u, ω) ^ 2)
        ∂wienerMeasure ∂brownianTimeMeasure := by
    intro s hsT
    have heq := wienerItoProduct_expected_eq hsT stronglyMeasurable_zero stronglyMeasurable_zero
      (memLp_const 0) (memLp_const 0) (G₁ - G₂) (G₁ - G₂) (H₁ - H₂) (H₁ - H₂)
    have h_lhs : ψ s =
        ∫ ω, ((0 : C(ℝ≥0, ℝ) → ℝ) ω + wienerDriftProcess T (G₁ - G₂) s ω +
          wienerItoIntegralProcess T (H₁ - H₂) s ω) *
          ((0 : C(ℝ≥0, ℝ) → ℝ) ω + wienerDriftProcess T (G₁ - G₂) s ω +
            wienerItoIntegralProcess T (H₁ - H₂) s ω) ∂wienerMeasure -
          ∫ ω, (0 : C(ℝ≥0, ℝ) → ℝ) ω * (0 : C(ℝ≥0, ℝ) → ℝ) ω ∂wienerMeasure := by
      dsimp only [ψ, ΔX, Pi.zero_apply]
      simp only [zero_add, zero_mul, integral_zero, sub_zero]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ sq _)
    rw [h_lhs, heq]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [ΔX, Pi.zero_apply]; ring
  let M : ℝ := ∫ u in Set.Ioc 0 T,
    ∫ ω, (ΔX u ω ^ 2 + (G₁ - G₂) (u, ω) ^ 2 + (H₁ - H₂) (u, ω) ^ 2)
      ∂wienerMeasure ∂brownianTimeMeasure
  have h_lhs_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      2 * ΔX z.1 z.2 * (G₁ - G₂) z + (H₁ - H₂) z ^ 2) (μT.prod wienerMeasure) :=
    ((hΔX_mem.integrable_mul hΔG_prod |>.const_mul 2).add hΔH_prod.integrable_sq).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
  have h_prod_bd : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      ΔX z.1 z.2 ^ 2 + (G₁ - G₂) z ^ 2 + (H₁ - H₂) z ^ 2) (μT.prod wienerMeasure) :=
    ((hΔX_mem.integrable_sq.add hΔG_prod.integrable_sq).add hΔH_prod.integrable_sq).congr
      (ae_of_all _ fun z ↦ rfl)
  have hφ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ M := by
    intro r hr
    let t := r.toNNReal
    have htT : t ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)
    have h_int_sub : IntegrableOn (fun u ↦
        ∫ ω, (ΔX u ω ^ 2 + (G₁ - G₂) (u, ω) ^ 2 + (H₁ - H₂) (u, ω) ^ 2) ∂wienerMeasure)
        (Set.Ioc 0 t) brownianTimeMeasure :=
      h_prod_bd.integral_prod_left.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
    have h1 : ψ t ≤ ∫ u in Set.Ioc 0 t,
        ∫ ω, (ΔX u ω ^ 2 + (G₁ - G₂) (u, ω) ^ 2 + (H₁ - H₂) (u, ω) ^ 2)
          ∂wienerMeasure ∂brownianTimeMeasure := by
      rw [h_ito_eq t htT]
      refine setIntegral_mono_ae_restrict
        (h_lhs_prod.integral_prod_left.mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl))
        h_int_sub ?_
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
      filter_upwards [ae_restrict_of_ae (hΔX_mem.integrable_mul hΔG_prod).prod_right_ae,
        ae_restrict_of_ae hΔH_prod.integrable_sq.prod_right_ae,
        ae_restrict_of_ae hΔX_mem.integrable_sq.prod_right_ae,
        ae_restrict_of_ae hΔG_prod.integrable_sq.prod_right_ae] with u h1 h2 h3 h4
      have h1m : Integrable (fun ω ↦ 2 * ΔX u ω * (G₁ - G₂) (u, ω)) wienerMeasure :=
        (h1.const_mul 2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
      have h34 : Integrable (fun ω ↦ ΔX u ω ^ 2 + (G₁ - G₂) (u, ω) ^ 2) wienerMeasure :=
        h3.add h4
      exact integral_mono_ae (h1m.add h2) (h34.add h2)
        (ae_of_all _ fun ω ↦ by nlinarith [sq_nonneg (ΔX u ω - (G₁ - G₂) (u, ω))])
    have h2 : (∫ u in Set.Ioc 0 t,
          ∫ ω, (ΔX u ω ^ 2 + (G₁ - G₂) (u, ω) ^ 2 + (H₁ - H₂) (u, ω) ^ 2)
            ∂wienerMeasure ∂brownianTimeMeasure) ≤ M := by
      refine setIntegral_mono_set h_prod_bd.integral_prod_left ?_
        (Set.Ioc_subset_Ioc_right htT).eventuallyLE
      exact ae_of_all _ fun u ↦ integral_nonneg fun ω ↦ by positivity
    exact h1.trans h2
  let db : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦ b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)
  let dσ : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦ σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)
  let db_lp : PredictableL2 wienerMeasure wienerFiltration T := hΔb.toLp _
  let dσ_lp : PredictableL2 wienerMeasure wienerFiltration T := hΔσ.toLp _
  have hdb_coe : ⇑db_lp =ᵐ[μ_trim] db := hΔb.coeFn_toLp
  have hdσ_coe : ⇑dσ_lp =ᵐ[μ_trim] dσ := hΔσ.coeFn_toLp
  have hdb_lp_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp db_lp)
  have hdσ_lp_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp dσ_lp)
  let A_F : ℝ := 2 * (T : ℝ) * (∫ z, db z ^ 2 ∂μ_trim) + 2 * (∫ z, dσ z ^ 2 ∂μ_trim)
  let K_F : ℝ := 1 / (T : ℝ) + 2 * (T : ℝ) * (Lbx : ℝ) ^ 2 + 2 * (Lσx : ℝ) ^ 2
  have hdb_eq : ∫ z, db z ^ 2 ∂μ_trim =
      ∫ u in Set.Ioc 0 T, ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
    have h1 : ∫ z, db z ^ 2 ∂μ_trim = ∫ z, db_lp z ^ 2 ∂μ_trim :=
      integral_congr_ae (hdb_coe.symm.mono fun _ h ↦ congrArg (· ^ 2) h)
    have htr : ∫ z, db_lp z ^ 2 ∂μ_trim = ∫ z, db_lp z ^ 2 ∂(μT.prod wienerMeasure) :=
      (integral_trim (μ := μT.prod wienerMeasure) wienerFiltration.predictable_le_prod
        ((Lp.stronglyMeasurable db_lp).pow 2)).symm
    rw [h1, htr]
    exact integral_prod _ hdb_lp_prod.integrable_sq
  have hdσ_eq : ∫ z, dσ z ^ 2 ∂μ_trim =
      ∫ u in Set.Ioc 0 T, ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure := by
    have h1 : ∫ z, dσ z ^ 2 ∂μ_trim = ∫ z, dσ_lp z ^ 2 ∂μ_trim :=
      integral_congr_ae (hdσ_coe.symm.mono fun _ h ↦ congrArg (· ^ 2) h)
    have htr : ∫ z, dσ_lp z ^ 2 ∂μ_trim = ∫ z, dσ_lp z ^ 2 ∂(μT.prod wienerMeasure) :=
      (integral_trim (μ := μT.prod wienerMeasure) wienerFiltration.predictable_le_prod
        ((Lp.stronglyMeasurable dσ_lp).pow 2)).symm
    rw [h1, htr]
    exact integral_prod _ hdσ_lp_prod.integrable_sq
  have hG_sub_bd : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μT.prod wienerMeasure),
      |(G₁ - G₂) z| ≤ (Lbx : ℝ) * |ΔX z.1 z.2| + |db_lp z| := by
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub G₁ G₂),
      ae_of_ae_trim wienerFiltration.predictable_le_prod hG₁_ae,
      ae_of_ae_trim wienerFiltration.predictable_le_prod hG₂_ae,
      hX_sub_prod, ae_of_ae_trim wienerFiltration.predictable_le_prod hdb_coe]
      with z hsub h1 h2 hx hdbz
    have hsub' : (G₁ - G₂) z = G₁ z - G₂ z := hsub
    have h1' : G₁ z = b₁ z.1 z.2 (X₁ z.1 z.2) := h1
    have h2' : G₂ z = b₂ z.1 z.2 (X₂ z.1 z.2) := h2
    have hdb' : db_lp z = b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2) := hdbz
    have hlip := (hb₁_lip z.1 z.2).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
    simp only [Real.dist_eq] at hlip
    rw [hsub', h1', h2', hdb']
    have htri := abs_add_le (b₁ z.1 z.2 (X₁ z.1 z.2) - b₁ z.1 z.2 (X₂ z.1 z.2))
      (b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2))
    have h_rw : b₁ z.1 z.2 (X₁ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2) =
        (b₁ z.1 z.2 (X₁ z.1 z.2) - b₁ z.1 z.2 (X₂ z.1 z.2)) +
          (b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)) := by ring
    rw [h_rw]
    calc |b₁ z.1 z.2 (X₁ z.1 z.2) - b₁ z.1 z.2 (X₂ z.1 z.2) +
            (b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2))|
        ≤ |b₁ z.1 z.2 (X₁ z.1 z.2) - b₁ z.1 z.2 (X₂ z.1 z.2)| +
            |b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)| := htri
      _ ≤ (Lbx : ℝ) * |X₁ z.1 z.2 - X₂ z.1 z.2| +
            |b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)| := by linarith
      _ = (Lbx : ℝ) * |ΔX z.1 z.2| +
            |b₁ z.1 z.2 (X₂ z.1 z.2) - b₂ z.1 z.2 (X₂ z.1 z.2)| := by rw [hx]
  have hH_sub_bd : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μT.prod wienerMeasure),
      |(H₁ - H₂) z| ≤ (Lσx : ℝ) * |ΔX z.1 z.2| + |dσ_lp z| := by
    filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (Lp.coeFn_sub H₁ H₂),
      ae_of_ae_trim wienerFiltration.predictable_le_prod hsol₁.diffusion,
      ae_of_ae_trim wienerFiltration.predictable_le_prod hsol₂.diffusion,
      hX_sub_prod, ae_of_ae_trim wienerFiltration.predictable_le_prod hdσ_coe]
      with z hsub h1 h2 hx hdσz
    have hsub' : (H₁ - H₂) z = H₁ z - H₂ z := hsub
    have h1' : H₁ z = σ₁ z.1 z.2 (X₁ z.1 z.2) := h1
    have h2' : H₂ z = σ₂ z.1 z.2 (X₂ z.1 z.2) := h2
    have hdσ' : dσ_lp z = σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2) := hdσz
    have hlip := (hσ₁_lip z.1 z.2).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
    simp only [Real.dist_eq] at hlip
    rw [hsub', h1', h2', hdσ']
    have htri := abs_add_le (σ₁ z.1 z.2 (X₁ z.1 z.2) - σ₁ z.1 z.2 (X₂ z.1 z.2))
      (σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2))
    have h_rw : σ₁ z.1 z.2 (X₁ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2) =
        (σ₁ z.1 z.2 (X₁ z.1 z.2) - σ₁ z.1 z.2 (X₂ z.1 z.2)) +
          (σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)) := by ring
    rw [h_rw]
    calc |σ₁ z.1 z.2 (X₁ z.1 z.2) - σ₁ z.1 z.2 (X₂ z.1 z.2) +
            (σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2))|
        ≤ |σ₁ z.1 z.2 (X₁ z.1 z.2) - σ₁ z.1 z.2 (X₂ z.1 z.2)| +
            |σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)| := htri
      _ ≤ (Lσx : ℝ) * |X₁ z.1 z.2 - X₂ z.1 z.2| +
            |σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)| := by linarith
      _ = (Lσx : ℝ) * |ΔX z.1 z.2| +
            |σ₁ z.1 z.2 (X₂ z.1 z.2) - σ₂ z.1 z.2 (X₂ z.1 z.2)| := by rw [hx]
  have h_pt_prod : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(μT.prod wienerMeasure),
      2 * ΔX z.1 z.2 * (G₁ - G₂) z + (H₁ - H₂) z ^ 2 ≤
        K_F * ΔX z.1 z.2 ^ 2 + (2 * (T : ℝ) * db_lp z ^ 2 + 2 * dσ_lp z ^ 2) := by
    filter_upwards [hG_sub_bd, hH_sub_bd] with z hg hh
    exact forward_sde_cross_pointwise_le hT Lbx Lσx _ _ _ _ _ hg hh
  have h_pt_swap := Measure.ae_ae_of_ae_prod h_pt_prod
  have h_rhs_int : Integrable (fun u ↦
      ∫ ω, (K_F * ΔX u ω ^ 2 + (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2))
        ∂wienerMeasure) μT :=
    (((hΔX_mem.integrable_sq.const_mul K_F).add
      ((hdb_lp_prod.integrable_sq.const_mul (2 * (T : ℝ))).add
        (hdσ_lp_prod.integrable_sq.const_mul 2))).congr
      (ae_of_all _ fun _ ↦ rfl)).integral_prod_left
  have h_gronwall : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ A_F + K_F * ∫ s in Set.Ioc (0 : ℝ) r, φ s := by
    intro r hr
    let t := r.toNNReal
    have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1
    have htT : t ≤ T := NNReal.coe_le_coe.mp (ht_coe ▸ hr.2)
    have h_lhs_sub : IntegrableOn (fun u ↦ ∫ ω, (2 * ΔX u ω * (G₁ - G₂) (u, ω) +
          (H₁ - H₂) (u, ω) ^ 2) ∂wienerMeasure) (Set.Ioc 0 t) brownianTimeMeasure :=
      h_lhs_prod.integral_prod_left.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
    have h_rhs_sub : IntegrableOn (fun u ↦
        ∫ ω, (K_F * ΔX u ω ^ 2 + (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2))
          ∂wienerMeasure) (Set.Ioc 0 t) brownianTimeMeasure :=
      h_rhs_int.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
    have h1 : ψ t ≤ ∫ u in Set.Ioc 0 t,
        ∫ ω, (K_F * ΔX u ω ^ 2 + (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2))
          ∂wienerMeasure ∂brownianTimeMeasure := by
      rw [h_ito_eq t htT]
      refine setIntegral_mono_ae_restrict h_lhs_sub h_rhs_sub ?_
      rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
      filter_upwards [ae_restrict_of_ae h_pt_swap,
        ae_restrict_of_ae (hΔX_mem.integrable_mul hΔG_prod).prod_right_ae,
        ae_restrict_of_ae hΔH_prod.integrable_sq.prod_right_ae,
        ae_restrict_of_ae hΔX_mem.integrable_sq.prod_right_ae,
        ae_restrict_of_ae hdb_lp_prod.integrable_sq.prod_right_ae,
        ae_restrict_of_ae hdσ_lp_prod.integrable_sq.prod_right_ae]
        with u hu hxg hh2 hx2 hdb2 hdσ2
      have h_lhs_ω : Integrable (fun ω ↦ 2 * ΔX u ω * (G₁ - G₂) (u, ω) +
          (H₁ - H₂) (u, ω) ^ 2) wienerMeasure :=
        ((hxg.const_mul 2).congr (ae_of_all _ fun _ ↦ by
          dsimp only [Pi.mul_apply]; ring)).add hh2
      have h_rhs_ω : Integrable (fun ω ↦ K_F * ΔX u ω ^ 2 +
          (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2)) wienerMeasure :=
        (hx2.const_mul K_F).add ((hdb2.const_mul (2 * (T : ℝ))).add (hdσ2.const_mul 2))
      exact integral_mono_ae h_lhs_ω h_rhs_ω hu
    have h_split : (∫ u in Set.Ioc 0 t,
          ∫ ω, (K_F * ΔX u ω ^ 2 + (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2))
            ∂wienerMeasure ∂brownianTimeMeasure) =
        K_F * (∫ u in Set.Ioc 0 t, ψ u ∂brownianTimeMeasure) +
          (2 * (T : ℝ) * (∫ u in Set.Ioc 0 t, ∫ ω, db_lp (u, ω) ^ 2
              ∂wienerMeasure ∂brownianTimeMeasure) +
            2 * (∫ u in Set.Ioc 0 t, ∫ ω, dσ_lp (u, ω) ^ 2
              ∂wienerMeasure ∂brownianTimeMeasure)) := by
      have h_in_x : IntegrableOn (fun u ↦ K_F * ψ u) (Set.Ioc 0 t) brownianTimeMeasure :=
        (hψ_int.const_mul K_F).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
      have h_in_b : IntegrableOn (fun u ↦ 2 * (T : ℝ) * ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure)
          (Set.Ioc 0 t) brownianTimeMeasure :=
        (hdb_lp_prod.integrable_sq.integral_prod_left.const_mul _).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
      have h_in_s : IntegrableOn (fun u ↦ 2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure)
          (Set.Ioc 0 t) brownianTimeMeasure :=
        (hdσ_lp_prod.integrable_sq.integral_prod_left.const_mul _).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
      have h_cong : (fun u ↦ ∫ ω, (K_F * ΔX u ω ^ 2 +
            (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2)) ∂wienerMeasure) =ᵐ[
            brownianTimeMeasure.restrict (Set.Ioc 0 t)]
          fun u ↦ K_F * ψ u + (2 * (T : ℝ) * ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure +
            2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure) := by
        rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T htT]
        filter_upwards [ae_restrict_of_ae hΔX_mem.integrable_sq.prod_right_ae,
          ae_restrict_of_ae hdb_lp_prod.integrable_sq.prod_right_ae,
          ae_restrict_of_ae hdσ_lp_prod.integrable_sq.prod_right_ae]
          with u hx2 hdb2 hdσ2
        have hx2m : Integrable (fun ω ↦ K_F * ΔX u ω ^ 2) wienerMeasure := hx2.const_mul K_F
        have hdb2m : Integrable (fun ω ↦ 2 * (T : ℝ) * db_lp (u, ω) ^ 2) wienerMeasure :=
          hdb2.const_mul _
        have hdσ2m : Integrable (fun ω ↦ 2 * dσ_lp (u, ω) ^ 2) wienerMeasure :=
          hdσ2.const_mul _
        have heq1 : (∫ ω, (K_F * ΔX u ω ^ 2 +
              (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2)) ∂wienerMeasure) =
            (∫ ω, K_F * ΔX u ω ^ 2 ∂wienerMeasure) +
              ∫ ω, (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2) ∂wienerMeasure :=
          integral_add hx2m (hdb2m.add hdσ2m)
        have heq2 : (∫ ω, (2 * (T : ℝ) * db_lp (u, ω) ^ 2 + 2 * dσ_lp (u, ω) ^ 2)
              ∂wienerMeasure) =
            (∫ ω, 2 * (T : ℝ) * db_lp (u, ω) ^ 2 ∂wienerMeasure) +
              ∫ ω, 2 * dσ_lp (u, ω) ^ 2 ∂wienerMeasure :=
          integral_add hdb2m hdσ2m
        rw [heq1, heq2, integral_const_mul, integral_const_mul, integral_const_mul]
      have h_out1 : (∫ u in Set.Ioc 0 t, (K_F * ψ u + (2 * (T : ℝ) *
            ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure +
            2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure)) ∂brownianTimeMeasure) =
          (∫ u in Set.Ioc 0 t, K_F * ψ u ∂brownianTimeMeasure) +
            ∫ u in Set.Ioc 0 t, (2 * (T : ℝ) * ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure +
              2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure :=
        integral_add h_in_x (h_in_b.add h_in_s)
      have h_out2 : (∫ u in Set.Ioc 0 t, (2 * (T : ℝ) * ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure +
            2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure) ∂brownianTimeMeasure) =
          (∫ u in Set.Ioc 0 t, 2 * (T : ℝ) * ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure
            ∂brownianTimeMeasure) +
            ∫ u in Set.Ioc 0 t, 2 * ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure :=
        integral_add h_in_b h_in_s
      rw [integral_congr_ae h_cong, h_out1, h_out2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have h_sub_b : ∫ u in Set.Ioc 0 t, ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure ≤
        ∫ u in Set.Ioc 0 T, ∫ ω, db_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure :=
      setIntegral_mono_set hdb_lp_prod.integrable_sq.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Set.Ioc_subset_Ioc_right htT).eventuallyLE
    have h_sub_s : ∫ u in Set.Ioc 0 t, ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure ≤
        ∫ u in Set.Ioc 0 T, ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure :=
      setIntegral_mono_set hdσ_lp_prod.integrable_sq.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Set.Ioc_subset_Ioc_right htT).eventuallyLE
    have h_tm_eq : ∫ u in Set.Ioc 0 t, ψ u ∂brownianTimeMeasure =
        ∫ s in Set.Ioc (0 : ℝ) r, φ s := by
      have h1 := timeMeasure_integral_Ioc 0 t φ
      have h2 : ∫ u in Set.Ioc 0 t, φ (u : ℝ) ∂brownianTimeMeasure =
          ∫ u in Set.Ioc 0 t, ψ u ∂brownianTimeMeasure :=
        integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [φ]; simp)
      calc ∫ u in Set.Ioc 0 t, ψ u ∂brownianTimeMeasure
          = ∫ u in Set.Ioc 0 t, φ (u : ℝ) ∂brownianTimeMeasure := h2.symm
        _ = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), φ s := h1
        _ = ∫ s in Set.Ioc (0 : ℝ) r, φ s := by rw [ht_coe]
    have hφr : φ r = ψ t := rfl
    have hA_eq : A_F = 2 * (T : ℝ) * (∫ u in Set.Ioc 0 T, ∫ ω, db_lp (u, ω) ^ 2
        ∂wienerMeasure ∂brownianTimeMeasure) +
        2 * (∫ u in Set.Ioc 0 T, ∫ ω, dσ_lp (u, ω) ^ 2 ∂wienerMeasure ∂brownianTimeMeasure) := by
      dsimp only [A_F]; rw [hdb_eq, hdσ_eq]
    have h_b2 := mul_le_mul_of_nonneg_left h_sub_b (by positivity : 0 ≤ 2 * (T : ℝ))
    have h_s2 := mul_le_mul_of_nonneg_left h_sub_s (by positivity : 0 ≤ (2 : ℝ))
    have h_km := congrArg (K_F * ·) h_tm_eq
    rw [hφr]
    linarith [h1, h_split, h_b2, h_s2, hA_eq, h_km]
  have h_gr := integral_gronwall_le (by positivity : 0 ≤ A_F) (by positivity : 0 ≤ K_F)
    hφ_int hφ_bdd h_gronwall
  intro t htT
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr htT⟩
  have h_eq_t : ∫ ω, (X₁ t ω - X₂ t ω) ^ 2 ∂wienerMeasure = φ (t : ℝ) := by
    refine integral_congr_ae ((hX_sub_ae t htT).mono fun ω h ↦ ?_)
    dsimp only [φ, ψ]; rw [Real.toNNReal_coe]; exact congrArg (· ^ 2) h
  have h_exp_le : Real.exp (K_F * (t : ℝ)) ≤
      Real.exp (1 + 2 * (T : ℝ) ^ 2 * (Lbx : ℝ) ^ 2 + 2 * (T : ℝ) * (Lσx : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : K_F * (t : ℝ) ≤ K_F * (T : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (by positivity)
    have h2 : K_F * (T : ℝ) =
        1 + 2 * (T : ℝ) ^ 2 * (Lbx : ℝ) ^ 2 + 2 * (T : ℝ) * (Lσx : ℝ) ^ 2 := by
      dsimp only [K_F]
      field_simp [hT.ne']
    linarith
  rw [h_eq_t]
  exact (h_gr (t : ℝ) ht_mem).trans (mul_le_mul_of_nonneg_left h_exp_le (by positivity))

end OptimizationDynamics.OptimalControl.Stochastic
