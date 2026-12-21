/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Hyperbolic.Variational
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Inhomogeneous second-order wave solutions, backward adjoints, and space–time duality

Using the linear contraction `waveSemigroup` on `EnergySpace` constructed in
`OptimizationDynamics.PDE.Hyperbolic.Variational`, we construct:
- The inhomogeneous mild state `mildWaveVec` via Duhamel's formula on `EnergySpace`,
  yielding `(mildWavePos, mildWaveVel) ∈ C([0, T], V) × C([0, T], H)`.
- Existence and uniqueness of weak second-order hyperbolic variational solutions `(y, z)`
  satisfying both the kinematic equation `ι(y(t)) = ι(y₀) + ∫₀^t z(s) ds` and the
  variational momentum equation
  `⟪z(t), ι φ⟫ - ⟪y₁, ι φ⟫ + ∫₀^t (a(y(s), φ) + γ ⟪z(s), ι φ⟫) ds = ∫₀^t ⟪g(s), ι φ⟫ ds`.
- The backward wave adjoint `backwardWaveVec` (using exact time-reversal adjointness
  `W(t)* = timeFlip ∘ W(t) ∘ timeFlip`) and exact space–time duality.
- Bounded linear `L²`-control-to-energy-state and terminal operators and their exact
  Hilbert adjoints.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.SetValuedOperator
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Hyperbolic

section DuhamelAndWeak

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)

private theorem continuous_waveSemigroup_toNNReal :
    Continuous (fun p : ℝ × EnergySpace H ha_symm ha ↦
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (Real.toNNReal p.1 : ℝ) p.2) := by
  have hnn : Continuous (fun x : ℝ ↦ (⟨max x 0, le_max_right x 0⟩ : NNReal)) :=
    (continuous_id.max continuous_const).subtype_mk _
  exact (continuous_waveSemigroup_joint ι hι_inj hι_dense ha_symm ha γ hγ).comp
    ((hnn.comp continuous_fst).prodMk continuous_snd)

private theorem integrableOn_waveDuhamelIntegrand {g : ℝ → H} {T t : ℝ}
    (_ht0 : 0 ≤ t) (htT : t ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun s ↦
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) (velInj ha_symm ha (g s)))
      (Icc 0 t) := by
  have hg_sub : IntegrableOn g (Icc 0 t) := hg.mono_set (Icc_subset_Icc_right htT)
  have hvel_sub : IntegrableOn (fun s ↦ velInj ha_symm ha (g s)) (Icc 0 t) :=
    (velInj ha_symm ha).integrable_comp hg_sub
  have hcont := continuous_waveSemigroup_toNNReal ι hι_inj hι_dense ha_symm ha γ hγ
  have hmeas : AEStronglyMeasurable
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (t - s) : ℝ) (velInj ha_symm ha (g s)))
      (volume.restrict (Icc 0 t)) :=
    hcont.comp_aestronglyMeasurable
      (((continuous_const (y := t)).sub continuous_id).aestronglyMeasurable.prodMk
        hvel_sub.aestronglyMeasurable)
  have hcongr :
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (t - s) : ℝ) (velInj ha_symm ha (g s))) =ᵐ[volume.restrict (Icc 0 t)]
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s)
        (velInj ha_symm ha (g s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.coe_toNNReal (t - s) (sub_nonneg.mpr hs.2)]
  refine hg_sub.norm.mono' (hmeas.congr hcongr) (Eventually.of_forall fun s ↦ ?_)
  exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ (t - s)
    (velInj ha_symm ha (g s))).trans (by rw [velInj_norm])

theorem intervalIntegrable_waveDuhamelIntegrand {g : ℝ → H} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    IntervalIntegrable (fun s ↦
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) (velInj ha_symm ha (g s)))
      volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
    (integrableOn_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hg)

/-- The constructed mild wave trajectory in `EnergySpace` on `[0, T]` via Duhamel's formula:
`x(t) = W(t) x₀ + ∫₀^t W(t - s) (0, g(s)) ds`. -/
def mildWaveVec (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H) (t : ℝ) :
    EnergySpace H ha_symm ha :=
  waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀ +
    ∫ s in (0 : ℝ)..t,
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) (velInj ha_symm ha (g s))

/-- The mild position trajectory `y(t) ∈ V`. -/
def mildWavePos (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H) (t : ℝ) : V :=
  (mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t).pos

/-- The mild velocity trajectory `z(t) ∈ H`. -/
def mildWaveVel (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H) (t : ℝ) : H :=
  (mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t).vel

@[simp]
theorem mildWaveVec_initial (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H) :
    mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g 0 = x₀ := by
  simp [mildWaveVec, waveSemigroup_zero]

theorem mildWaveVec_add (x₀ z₀ : EnergySpace H ha_symm ha) (g₁ g₂ : ℝ → H) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hg₁ : IntegrableOn g₁ (Icc 0 T)) (hg₂ : IntegrableOn g₂ (Icc 0 T)) :
    mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ (x₀ + z₀) (g₁ + g₂) t =
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g₁ t +
        mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ z₀ g₂ t := by
  have hi₁ := intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hg₁
  have hi₂ := intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hg₂
  simp only [mildWaveVec, map_add, Pi.add_apply]
  rw [intervalIntegral.integral_add hi₁ hi₂]
  abel

theorem mildWaveVec_smul (c : ℝ) (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H) (t : ℝ) :
    mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ (c • x₀) (c • g) t =
      c • mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t := by
  simp only [mildWaveVec, map_smul, Pi.smul_apply, intervalIntegral.integral_smul, smul_add]

theorem mildWaveVec_norm_le (x₀ : EnergySpace H ha_symm ha) {g : ℝ → H} {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    ‖mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t‖ ≤
      ‖x₀‖ + ∫ s in (0 : ℝ)..t, ‖g s‖ := by
  have h1 := waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ t x₀
  have hi : IntervalIntegrable (fun s ↦ ‖g s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hg.mono_set (Icc_subset_Icc_right htT)).norm
  have h2 : ‖∫ s in (0 : ℝ)..t,
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) (velInj ha_symm ha (g s))‖ ≤
      ∫ s in (0 : ℝ)..t, ‖g s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
    refine intervalIntegral.integral_mono_on ht0
      (intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hg).norm
      hi fun s _ ↦ ?_
    exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ (t - s) _).trans
      (by rw [velInj_norm])
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem mildWaveVec_stability (x₀₁ x₀₂ : EnergySpace H ha_symm ha) {g₁ g₂ : ℝ → H}
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hg₁ : IntegrableOn g₁ (Icc 0 T)) (hg₂ : IntegrableOn g₂ (Icc 0 T)) :
    ‖mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀₁ g₁ t -
        mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀₂ g₂ t‖ ≤
      ‖x₀₁ - x₀₂‖ + ∫ s in (0 : ℝ)..t, ‖g₁ s - g₂ s‖ := by
  have hsub : mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀₁ g₁ t -
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀₂ g₂ t =
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ (x₀₁ - x₀₂) (g₁ - g₂) t := by
    have h1 := mildWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ (x₀₁ - x₀₂) x₀₂
      (g₁ - g₂) g₂ ht0 htT (hg₁.sub hg₂) hg₂
    rw [sub_add_cancel, sub_add_cancel] at h1
    rw [h1]
    abel
  rw [hsub]
  exact mildWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ (x₀₁ - x₀₂) ht0 htT (hg₁.sub hg₂)

theorem continuousOn_mildWaveVec (x₀ : EnergySpace H ha_symm ha) {g : ℝ → H} {T : ℝ}
    (hg : IntegrableOn g (Icc 0 T)) :
    ContinuousOn (mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) (Icc 0 T) := by
  have hhom : ContinuousOn
      (fun t ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀) (Icc 0 T) :=
    (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ x₀).mono
      fun _ hs ↦ hs.1
  refine hhom.add ?_
  intro t ht
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont := continuous_waveSemigroup_toNNReal ι hι_inj hι_dense ha_symm ha γ hγ
  let F : ℝ → ℝ → EnergySpace H ha_symm ha := fun r s ↦
    (Ioc 0 r).indicator
      (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (r - s) : ℝ) (velInj ha_symm ha (g s))) s
  have hF_meas : ∀ r ∈ Icc 0 T, AEStronglyMeasurable (F r) (volume.restrict (Ioc 0 T)) := by
    intro r _
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    have hvel : AEStronglyMeasurable (fun s ↦ velInj (H := H) ha_symm ha (g s))
        (volume.restrict (Ioc 0 T)) :=
      (velInj (H := H) ha_symm ha).continuous.comp_aestronglyMeasurable
        (hg.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    exact hcont.comp_aestronglyMeasurable
      (((continuous_const (y := r)).sub continuous_id).aestronglyMeasurable.prodMk hvel)
  have hF_bound : ∀ r ∈ Icc 0 T, ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖F r s‖ ≤ ‖g s‖ := by
    intro r _
    refine Eventually.of_forall fun s ↦ ?_
    dsimp [F]
    by_cases hs : s ∈ Ioc 0 r
    · rw [Set.indicator_of_mem hs]
      change ‖waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (r - s) : ℝ) (velInj ha_symm ha (g s))‖ ≤ ‖g s‖
      exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ _ _).trans
        (by rw [velInj_norm])
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact norm_nonneg _
  have hF_eq : ∀ r ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..r,
        waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (r - s) (velInj ha_symm ha (g s)) =
      ∫ s in Ioc 0 T, F r s := by
    intro r hr
    rw [intervalIntegral.integral_of_le hr.1,
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 r)),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hsr : s ∈ Ioc 0 r
    · have hsT : s ∈ Ioc 0 T := ⟨hsr.1, hsr.2.trans hr.2⟩
      simp only [Set.indicator_of_mem hsT, Set.indicator_of_mem hsr, F,
        Real.coe_toNNReal _ (sub_nonneg.mpr hsr.2)]
    · by_cases hsT : s ∈ Ioc 0 T
      · simp only [Set.indicator_of_mem hsT, Set.indicator_of_notMem hsr, F]
      · simp only [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hsr]
  have hlim_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun r ↦ F r s) (𝓝[Icc 0 T] t) (𝓝 (F t s)) := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 T), s ≠ t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null (fun s hs ↦ by simpa using hs.1) (measure_singleton t)
    filter_upwards [hne] with s hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hev : ∀ᶠ r in 𝓝[Icc 0 T] t, r ∈ Ioi s := nhdsWithin_le_nhds (Ioi_mem_nhds hlt)
      by_cases hs0 : 0 < s
      · have hcont_s : ContinuousAt
            (fun r ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
              (Real.toNNReal (r - s) : ℝ) (velInj ha_symm ha (g s))) t :=
          (hcont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt
        rw [show F t s = waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
          (Real.toNNReal (t - s) : ℝ) (velInj ha_symm ha (g s)) by simp [F, hs0, hlt.le]]
        refine Tendsto.congr' ?_ (hcont_s.tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [hev] with r hr
        simp [F, hs0, hr.le]
      · rw [show F t s = 0 by simp [F, hs0]]
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards with r
        simp [F, hs0]
    · have hev : ∀ᶠ r in 𝓝[Icc 0 T] t, r < s := nhdsWithin_le_nhds (Iio_mem_nhds hgt)
      rw [show F t s = 0 by simp [F, not_le.mpr hgt]]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with r hr
      simp [F, not_le.mpr hr]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ ‖g s‖)
    (eventually_mem_nhdsWithin.mono fun r hr ↦ hF_meas r hr)
    (eventually_mem_nhdsWithin.mono fun r hr ↦ hF_bound r hr)
    (hg.mono_set Ioc_subset_Icc_self).norm
    hlim_ae
  have hdct' := Metric.tendsto_nhds.mp hdct ε hε
  filter_upwards [hdct', self_mem_nhdsWithin] with r hr_dist hr_mem
  rw [hF_eq r hr_mem, hF_eq t ht]
  exact hr_dist

private theorem integrableOn_waveAdjointIntegrand
    {r : ℝ → EnergySpace H ha_symm ha} {T t : ℝ}
    (ht0 : 0 ≤ t) (_htT : t ≤ T) (hr : IntegrableOn r (Icc 0 T)) :
    IntegrableOn (fun s ↦ timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)
        (timeFlip ha_symm ha (r s)))) (Ioc t T) := by
  have hr_sub : IntegrableOn r (Icc t T) := hr.mono_set (Icc_subset_Icc_left ht0)
  have htf_sub : IntegrableOn (fun s ↦ timeFlip ha_symm ha (r s)) (Icc t T) :=
    (timeFlip ha_symm ha).integrable_comp hr_sub
  have hcont := continuous_waveSemigroup_toNNReal ι hι_inj hι_dense ha_symm ha γ hγ
  have hmeas_t : AEStronglyMeasurable
      (fun s : ℝ ↦ (s - t, timeFlip ha_symm ha (r s))) (volume.restrict (Icc t T)) :=
    (continuous_id.sub (continuous_const (y := t))).aestronglyMeasurable.prodMk
      htf_sub.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun s ↦ timeFlip (H := H) ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (s - t) : ℝ) (timeFlip ha_symm ha (r s))))
      (volume.restrict (Icc t T)) :=
    (timeFlip (H := H) ha_symm ha).continuous.comp_aestronglyMeasurable
      (hcont.comp_aestronglyMeasurable hmeas_t)
  have hcongr :
      (fun s ↦ timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (s - t) : ℝ) (timeFlip ha_symm ha (r s)))) =ᵐ[volume.restrict (Icc t T)]
      (fun s ↦ timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)
        (timeFlip ha_symm ha (r s)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.1)]
  have hicc : IntegrableOn (fun s ↦ timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)
        (timeFlip ha_symm ha (r s)))) (Icc t T) := by
    refine hr_sub.norm.mono' (hmeas.congr hcongr) (Eventually.of_forall fun s ↦ ?_)
    rw [timeFlip_norm]
    exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ (s - t) _).trans
      (by rw [timeFlip_norm])
  exact hicc.mono_set Ioc_subset_Icc_self

private theorem waveDuhamel_duality_swap {T : ℝ} (hT : 0 ≤ T) {g : ℝ → H}
    {r : ℝ → EnergySpace H ha_symm ha}
    (hg : IntegrableOn g (Icc 0 T)) (hr : IntegrableOn r (Icc 0 T)) :
    ∫ s in (0 : ℝ)..T,
        ⟪r s, ∫ t in (0 : ℝ)..s,
          waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (velInj ha_symm ha (g t))⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪∫ s in t..T, timeFlip ha_symm ha
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (timeFlip ha_symm ha (r s))),
          velInj ha_symm ha (g t)⟫_ℝ := by
  have hcont_joint := continuous_waveSemigroup_toNNReal ι hι_inj hι_dense ha_symm ha γ hγ
  let Φ : ℝ → ℝ → ℝ := fun s t ↦
    if t < s then ⟪r s, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
      (Real.toNNReal (s - t) : ℝ) (velInj ha_symm ha (g t))⟫_ℝ else 0
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    have hr_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ r p.1)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      (hr.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hg_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ velInj (H := H) ha_symm ha (g p.2))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      (velInj (H := H) ha_symm ha).continuous.comp_aestronglyMeasurable
        ((hg.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have hdiff_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 - p.2, velInj ha_symm ha (g p.2)))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      (continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hg_prod
    have hS_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
          (Real.toNNReal (p.1 - p.2) : ℝ) (velInj ha_symm ha (g p.2)))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      hcont_joint.comp_aestronglyMeasurable hdiff_meas
    have hInn := hr_prod.inner (𝕜 := ℝ) hS_meas
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    refine (hInn.indicator hset).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [Φ, Function.uncurry]
    simp [Set.indicator_apply]
  have hΦ_int : Integrable (Function.uncurry Φ)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    have hbound_int : Integrable (fun p : ℝ × ℝ ↦ ‖r p.1‖ * ‖g p.2‖)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
      (hr.mono_set Ioc_subset_Icc_self).norm.mul_prod (hg.mono_set Ioc_subset_Icc_self).norm
    refine hbound_int.mono' hΦ_meas (Eventually.of_forall fun p ↦ ?_)
    by_cases hlt : p.2 < p.1
    · simp only [Function.uncurry, Φ, hlt, ite_true, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ _ _).trans
        (by rw [velInj_norm])
    · simp only [Function.uncurry, Φ, hlt, ite_false, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL : ∫ s in (0 : ℝ)..T,
        ⟪r s, ∫ t in (0 : ℝ)..s, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
          (s - t) (velInj ha_symm ha (g t))⟫_ℝ =
      ∫ s in Ioc 0 T, ∫ t in Ioc 0 T, Φ s t := by
    rw [intervalIntegral.integral_of_le hT]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hi_s := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mp
      (intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ hs.1.le hs.2 hg)
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_inner hi_s (r s),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 s)),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    refine MeasureTheory.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ s := by
      rw [ae_iff]
      exact measure_mono_null (fun t ht ↦ by simpa using ht) (measure_singleton s)
    filter_upwards [hne] with t hts
    by_cases htT : t ∈ Ioc 0 T
    · by_cases hts_mem : t ∈ Ioc 0 s
      · have hlt : t < s := lt_of_le_of_ne hts_mem.2 hts
        simp only [Set.indicator_of_mem htT, Set.indicator_of_mem hts_mem, Φ,
          ite_true, hlt, Real.coe_toNNReal _ (sub_nonneg.mpr hts_mem.2)]
      · have hnot : ¬ t < s := fun hlt ↦ hts_mem ⟨htT.1, hlt.le⟩
        simp only [Set.indicator_of_mem htT, Set.indicator_of_notMem hts_mem, Φ,
          ite_false, hnot]
    · have hnot : t ∉ Ioc 0 s := fun hmem ↦ htT ⟨hmem.1, hmem.2.trans hs.2⟩
      simp only [Set.indicator_of_notMem htT, Set.indicator_of_notMem hnot]
  have hR : ∫ t in (0 : ℝ)..T,
        ⟪∫ s in t..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
          (s - t) (timeFlip ha_symm ha (r s))), velInj ha_symm ha (g t)⟫_ℝ =
      ∫ t in Ioc 0 T, ∫ s in Ioc 0 T, Φ s t := by
    rw [intervalIntegral.integral_of_le hT]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hi_t := integrableOn_waveAdjointIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht.1.le ht.2 hr
    rw [real_inner_comm, intervalIntegral.integral_of_le ht.2,
      ← integral_inner hi_t (velInj ha_symm ha (g t)),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc t T)),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hsT : s ∈ Ioc 0 T
    · by_cases hst : s ∈ Ioc t T
      · have hlt : t < s := hst.1
        rw [Set.indicator_of_mem hsT, Set.indicator_of_mem hst]
        change ⟪velInj ha_symm ha (g t), ((timeFlip ha_symm ha).comp
          ((waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)).comp
            (timeFlip ha_symm ha))) (r s)⟫_ℝ = Φ s t
        have hadj : (timeFlip ha_symm ha).comp
            ((waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)).comp (timeFlip ha_symm ha)) =
            (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)).adjoint :=
          (waveSemigroup_adjoint ι hι_inj hι_dense ha_symm ha γ hγ (s - t)).symm
        rw [hadj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        simp only [Φ, hlt, ite_true, Real.coe_toNNReal _ (sub_nonneg.mpr hlt.le)]
      · have hnot : ¬ t < s := fun hlt ↦ hst ⟨hlt, hsT.2⟩
        rw [Set.indicator_of_mem hsT, Set.indicator_of_notMem hst]
        dsimp [Φ]
        simp [hnot]
    · have hnot : s ∉ Ioc t T := fun hmem ↦ hsT ⟨ht.1.trans hmem.1, hmem.2⟩
      rw [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hnot]
  rw [hL, hR, MeasureTheory.integral_integral_swap hΦ_int]

private theorem mildWaveVec_isWeakFirstOrder {T : ℝ} (_hT : 0 ≤ T)
    (x₀ : EnergySpace H ha_symm ha) {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) {v₀ w₀ : EnergySpace H ha_symm ha}
    (hw : w₀ ∈ waveOperator ι ha_symm ha γ v₀) :
    ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t, timeFlip ha_symm ha v₀⟫_ℝ -
        ⟪x₀, timeFlip ha_symm ha v₀⟫_ℝ +
        ∫ s in (0 : ℝ)..t,
          ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, timeFlip ha_symm ha w₀⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪velInj ha_symm ha (g s), timeFlip ha_symm ha v₀⟫_ℝ := by
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hadj_tf : ∀ s : ℝ, ∀ u : EnergySpace H ha_symm ha,
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s).adjoint (timeFlip ha_symm ha u) =
        timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s u) := by
    intro s u
    rw [waveSemigroup_adjoint]
    simp
  have hhom : ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀, timeFlip ha_symm ha v₀⟫_ℝ -
      ⟪x₀, timeFlip ha_symm ha v₀⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀, timeFlip ha_symm ha w₀⟫_ℝ = 0 := by
    have hadj_t :
        ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀, timeFlip ha_symm ha v₀⟫_ℝ =
        ⟪x₀, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t v₀)⟫_ℝ := by
      rw [← hadj_tf t v₀, ContinuousLinearMap.adjoint_inner_right]
    have hadj_int : ∫ s in (0 : ℝ)..t,
          ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀, timeFlip ha_symm ha w₀⟫_ℝ =
        ⟪x₀, ∫ s in (0 : ℝ)..t,
          timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀)⟫_ℝ := by
      have hcont_w : ContinuousOn
          (fun s ↦ timeFlip (H := H) ha_symm ha
            (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀)) (Icc 0 t) :=
        (timeFlip (H := H) ha_symm ha).continuous.comp_continuousOn
          ((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀).mono
            fun _ hs ↦ hs.1)
      have hi_w := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0 (μ := volume)).mp
        (hcont_w.intervalIntegrable_of_Icc ht0)
      have hcongr : ∫ s in (0 : ℝ)..t,
            ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀, timeFlip ha_symm ha w₀⟫_ℝ =
          ∫ s in (0 : ℝ)..t,
            ⟪x₀, timeFlip ha_symm ha
              (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀)⟫_ℝ := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← hadj_tf s w₀, ContinuousLinearMap.adjoint_inner_right]
      rw [hcongr, intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
        integral_inner hi_w x₀]
    have heq := waveSemigroup_integral_eq_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw ht0
    have heq_tf :
        timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t v₀) =
        timeFlip ha_symm ha v₀ - ∫ s in (0 : ℝ)..t,
          timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) := by
      have hcont_s : ContinuousOn
          (fun s ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s w₀) (Icc 0 t) :=
        (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀).mono
          fun _ hs ↦ hs.1
      rw [heq, map_sub, (timeFlip ha_symm ha).intervalIntegral_comp_comm
        (hcont_s.intervalIntegrable_of_Icc ht0)]
    rw [hadj_t, hadj_int, heq_tf, inner_sub_right]
    ring
  let D (s : ℝ) : EnergySpace H ha_symm ha :=
    ∫ r in (0 : ℝ)..s,
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - r) (velInj ha_symm ha (g r))
  have hcont_D : ContinuousOn D (Icc 0 T) :=
    (continuousOn_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 hg).congr fun s _ ↦ by
      simp [mildWaveVec, D]
  have hint_Dw : IntervalIntegrable (fun s ↦ ⟪D s, timeFlip ha_symm ha w₀⟫_ℝ) volume 0 t :=
    ((hcont_D.mono (Icc_subset_Icc_right htT)).inner continuousOn_const).intervalIntegrable_of_Icc
      ht0
  have hD_eq : ⟪D t, timeFlip ha_symm ha v₀⟫_ℝ +
      ∫ s in (0 : ℝ)..t, ⟪D s, timeFlip ha_symm ha w₀⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪velInj ha_symm ha (g s), timeFlip ha_symm ha v₀⟫_ℝ := by
    have hg_sub : IntegrableOn g (Icc 0 t) := hg.mono_set (Icc_subset_Icc_right htT)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ timeFlip ha_symm ha w₀) (Icc 0 t) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hswap := waveDuhamel_duality_swap ι hι_inj hι_dense ha_symm ha γ hγ ht0 hg_sub hconst_int
    have hL_eq : ∫ s in (0 : ℝ)..t, ⟪timeFlip ha_symm ha w₀, D s⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ⟪D s, timeFlip ha_symm ha w₀⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _
    have hR_eq : ∫ r in (0 : ℝ)..t,
          ⟪∫ s in r..t, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
            (s - r) (timeFlip ha_symm ha (timeFlip ha_symm ha w₀))),
            velInj ha_symm ha (g r)⟫_ℝ =
        (∫ r in (0 : ℝ)..t, ⟪velInj ha_symm ha (g r), timeFlip ha_symm ha v₀⟫_ℝ) -
          ⟪D t, timeFlip ha_symm ha v₀⟫_ℝ := by
      have hi_t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
        (intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hg)
      have hsub : ∀ r ∈ Ioc 0 t,
          ⟪∫ s in r..t, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
            (s - r) (timeFlip ha_symm ha (timeFlip ha_symm ha w₀))),
            velInj ha_symm ha (g r)⟫_ℝ =
            ⟪velInj ha_symm ha (g r), timeFlip ha_symm ha v₀⟫_ℝ -
              ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - r)
                (velInj ha_symm ha (g r)), timeFlip ha_symm ha v₀⟫_ℝ := by
        intro r hr
        have hcont_r : ContinuousOn
            (fun u ↦ waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ u w₀) (Icc 0 (t - r)) :=
          (continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ w₀).mono
            fun _ hu ↦ hu.1
        have hshift : ∫ s in r..t, timeFlip ha_symm ha
            (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - r) w₀) =
            timeFlip ha_symm ha (∫ u in (0 : ℝ)..(t - r),
              waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ u w₀) := by
          rw [← (timeFlip ha_symm ha).intervalIntegral_comp_comm
            (hcont_r.intervalIntegrable_of_Icc (sub_nonneg.mpr hr.2))]
          simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
            (fun u ↦ timeFlip ha_symm ha
              (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ u w₀)) r (a := r) (b := t)
        have heq := waveSemigroup_integral_eq_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw
          (sub_nonneg.mpr hr.2)
        have hint_val : ∫ u in (0 : ℝ)..(t - r),
            waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ u w₀ =
            v₀ - waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - r) v₀ := by
          rw [heq]; abel
        simp only [timeFlip_timeFlip]
        rw [real_inner_comm, hshift, hint_val, map_sub, inner_sub_right,
          ← hadj_tf (t - r) v₀, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      rw [intervalIntegral.integral_of_le ht0,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hsub]
      have h1 : IntegrableOn
          (fun r ↦ ⟪velInj (H := H) ha_symm ha (g r), timeFlip ha_symm ha v₀⟫_ℝ) (Ioc 0 t) :=
        ((velInj (H := H) ha_symm ha).integrable_comp
          (hg_sub.mono_set Ioc_subset_Icc_self)).inner_const _
      have h2 : IntegrableOn (fun r ↦ ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - r)
          (velInj ha_symm ha (g r)), timeFlip ha_symm ha v₀⟫_ℝ) (Ioc 0 t) :=
        hi_t.inner_const _
      rw [MeasureTheory.integral_sub h1 h2, ← intervalIntegral.integral_of_le ht0]
      congr 1
      dsimp only [D]
      rw [real_inner_comm, intervalIntegral.integral_of_le ht0,
        ← integral_inner hi_t (timeFlip ha_symm ha v₀)]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ real_inner_comm _ _
    rw [← hL_eq]
    have hswap' : (∫ s in (0 : ℝ)..t, ⟪timeFlip ha_symm ha w₀, D s⟫_ℝ) =
        ∫ r in (0 : ℝ)..t,
          ⟪∫ s in r..t, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
            (s - r) (timeFlip ha_symm ha (timeFlip ha_symm ha w₀))),
            velInj ha_symm ha (g r)⟫_ℝ := hswap
    rw [hswap', hR_eq]
    abel
  have hy_split : mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t =
      waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀ + D t := rfl
  have hy_int_split : ∫ s in (0 : ℝ)..t,
        ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, timeFlip ha_symm ha w₀⟫_ℝ =
      (∫ s in (0 : ℝ)..t,
        ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀, timeFlip ha_symm ha w₀⟫_ℝ) +
        ∫ s in (0 : ℝ)..t, ⟪D s, timeFlip ha_symm ha w₀⟫_ℝ := by
    have hi_hom : IntervalIntegrable (fun s ↦
        ⟪waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s x₀, timeFlip ha_symm ha w₀⟫_ℝ)
        volume 0 t :=
      (((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ x₀).mono
        fun _ hs ↦ hs.1).inner continuousOn_const).intervalIntegrable_of_Icc ht0
    rw [← intervalIntegral.integral_add hi_hom hint_Dw]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mildWaveVec, D, inner_add_left]
  rw [hy_split, hy_int_split, inner_add_left]
  linarith only [hhom, hD_eq]

/-- Weak second-order variational hyperbolic solution `(y, z) ∈ C([0, T], V) × C([0, T], H)`
on `[0, T]`, encoding `y' = z` in `H` and `z' + γ z + A y = g` tested against every `φ ∈ V`. -/
def IsWeakWaveSolution (T : ℝ) (x₀ : EnergySpace H ha_symm ha) (g : ℝ → H)
    (y : ℝ → V) (z : ℝ → H) : Prop :=
  ContinuousOn (fun t ↦ (⟨y t, z t⟩ : EnergySpace H ha_symm ha)) (Icc 0 T) ∧
    y 0 = x₀.pos ∧ z 0 = x₀.vel ∧
    (∀ t ∈ Icc 0 T, ι (y t) = ι x₀.pos + ∫ s in (0 : ℝ)..t, z s) ∧
    (∀ t ∈ Icc 0 T, ∀ φ : V,
      ⟪z t, ι φ⟫_ℝ - ⟪x₀.vel, ι φ⟫_ℝ +
        ∫ s in (0 : ℝ)..t, (a (y s) φ + γ * ⟪z s, ι φ⟫_ℝ) =
        ∫ s in (0 : ℝ)..t, ⟪g s, ι φ⟫_ℝ)

/-- **Existence of weak second-order hyperbolic variational solutions.** The constructed
`mildWaveVec` components `(mildWavePos, mildWaveVel)` satisfy the full weak second-order
wave equation on `[0, T]` for every `x₀ ∈ V × H` and `g ∈ L¹([0, T], H)`. -/
@[main_result, folklore]
theorem mildWaveVec_isWeakWaveSolution {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EnergySpace H ha_symm ha) {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T)) :
    IsWeakWaveSolution ι ha_symm ha γ T x₀ g
      (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g)
      (mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) := by
  have hcont := continuousOn_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ hg
  have hcont_vel : ContinuousOn (mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) (Icc 0 T) :=
    (velProj (H := H) ha_symm ha).continuous.comp_continuousOn hcont
  refine ⟨hcont, ?_, ?_, ?_, ?_⟩
  · simp [mildWavePos]
  · simp [mildWaveVel]
  · intro t ht
    have hz_int : IntegrableOn (mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 (μ := volume)).mp
        ((hcont_vel.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have h_ortho : ∀ φ : V,
        ⟪ι (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t) -
          (ι x₀.pos + ∫ s in (0 : ℝ)..t, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s),
          ι φ⟫_ℝ = 0 := by
      intro φ
      let ℓ : StrongDual ℝ V := (innerSL ℝ (ι φ)).comp ι
      let u := solutionOperator a ha ℓ
      have hu := solutionOperator_spec a ha ℓ
      have hw : (⟨0, ι φ⟩ : EnergySpace H ha_symm ha) ∈
          waveOperator ι ha_symm ha γ ⟨u, 0⟩ := by
        refine ⟨by simp, fun ψ ↦ ?_⟩
        simpa [ℓ, u] using (hu ψ).symm
      have h1 := mildWaveVec_isWeakFirstOrder ι hι_inj hι_dense ha_symm ha γ hγ hT x₀ hg ht hw
      have h_lhs : ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t,
            timeFlip ha_symm ha ⟨u, 0⟩⟫_ℝ =
          ⟪ι (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t), ι φ⟫_ℝ := by
        simp only [timeFlip_apply, neg_zero, energy_inner_def, inner_zero_right, add_zero,
          ha_symm _ u]
        simpa [ℓ, u, mildWavePos, real_inner_comm] using
          hu (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t)
      have h_0 : ⟪x₀, timeFlip ha_symm ha ⟨u, 0⟩⟫_ℝ = ⟪ι x₀.pos, ι φ⟫_ℝ := by
        simp only [timeFlip_apply, neg_zero, energy_inner_def, inner_zero_right, add_zero,
          ha_symm x₀.pos u]
        simpa [ℓ, u, real_inner_comm] using hu x₀.pos
      have h_int : ∫ s in (0 : ℝ)..t,
            ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s,
              timeFlip ha_symm ha ⟨0, ι φ⟩⟫_ℝ =
          -⟪∫ s in (0 : ℝ)..t, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, ι φ⟫_ℝ := by
        have hcongr : ∫ s in (0 : ℝ)..t,
              ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s,
                timeFlip ha_symm ha ⟨0, ι φ⟩⟫_ℝ =
            -∫ s in (0 : ℝ)..t,
              ⟪ι φ, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s⟫_ℝ := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [timeFlip_apply, energy_inner_def, map_zero,
            zero_add, inner_neg_right, real_inner_comm, mildWaveVel]
        rw [hcongr, intervalIntegral.integral_of_le ht.1, integral_inner hz_int (ι φ),
          ← intervalIntegral.integral_of_le ht.1, real_inner_comm (ι φ)]
      have h_rhs : ∫ s in (0 : ℝ)..t,
            ⟪velInj ha_symm ha (g s), timeFlip ha_symm ha ⟨u, 0⟩⟫_ℝ = 0 := by
        simp [energy_inner_def]
      rw [h_lhs, h_0, h_int, h_rhs] at h1
      rw [inner_sub_left, inner_add_left]
      linarith only [h1]
    have h_zero_all : ∀ w : H,
        ⟪ι (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t) -
          (ι x₀.pos + ∫ s in (0 : ℝ)..t, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s),
          w⟫_ℝ = 0 := by
      intro w
      have hw : w ∈ closure (range ι) := hι_dense.closure_range.symm ▸ mem_univ w
      have hc : Continuous (fun z : H ↦
          ⟪ι (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t) -
            (ι x₀.pos + ∫ s in (0 : ℝ)..t, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s),
            z⟫_ℝ) := continuous_const.inner continuous_id
      exact (isClosed_singleton.preimage hc).closure_subset_iff.mpr
        (by rintro _ ⟨φ, rfl⟩; exact h_ortho φ) hw
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h_zero_all _))
  · intro t ht φ
    have hw : (⟨-φ, γ • ι φ⟩ : EnergySpace H ha_symm ha) ∈
        waveOperator ι ha_symm ha γ ⟨0, ι φ⟩ :=
      ⟨by simp, fun ψ ↦ by simp [real_inner_smul_left]⟩
    have h1 := mildWaveVec_isWeakFirstOrder ι hι_inj hι_dense ha_symm ha γ hγ hT x₀ hg ht hw
    have h_lhs : ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t,
          timeFlip ha_symm ha ⟨0, ι φ⟩⟫_ℝ =
        -⟪mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t, ι φ⟫_ℝ := by
      simp [energy_inner_def, mildWaveVel]
    have h_0 : ⟪x₀, timeFlip ha_symm ha ⟨0, ι φ⟩⟫_ℝ = -⟪x₀.vel, ι φ⟫_ℝ := by
      simp [energy_inner_def]
    have h_int : ∫ s in (0 : ℝ)..t,
          ⟪mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s,
            timeFlip ha_symm ha ⟨-φ, γ • ι φ⟩⟫_ℝ =
        -∫ s in (0 : ℝ)..t,
          (a (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s) φ +
            γ * ⟪mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, ι φ⟫_ℝ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [timeFlip_apply, energy_inner_def, map_neg, inner_neg_right, real_inner_smul_right,
        mildWavePos, mildWaveVel]
      ring
    have h_rhs : ∫ s in (0 : ℝ)..t,
          ⟪velInj ha_symm ha (g s), timeFlip ha_symm ha ⟨0, ι φ⟩⟫_ℝ =
        -∫ s in (0 : ℝ)..t, ⟪g s, ι φ⟫_ℝ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [energy_inner_def]
    rw [h_lhs, h_0, h_int, h_rhs] at h1
    linarith only [h1]

include hι_inj hι_dense hγ in
private theorem eqOn_zero_of_weak_tf {T : ℝ} (hT : 0 ≤ T)
    (e : ℝ → EnergySpace H ha_symm ha) (he_cont : ContinuousOn e (Icc 0 T))
    (he_zero_0 : e 0 = 0)
    (he_weak_tf : ∀ t ∈ Icc 0 T, ∀ u w : EnergySpace H ha_symm ha,
      w ∈ waveOperator ι ha_symm ha γ u →
        ⟪e t, timeFlip ha_symm ha u⟫_ℝ +
          ∫ s in (0 : ℝ)..t, ⟪e s, timeFlip ha_symm ha w⟫_ℝ = 0) :
    EqOn e 0 (Icc 0 T) := by
  let Z (t : ℝ) : EnergySpace H ha_symm ha := ∫ s in (0 : ℝ)..t, e s
  have hZ_eq : ∀ t ∈ Icc 0 T, ∀ u w : EnergySpace H ha_symm ha,
      w ∈ waveOperator ι ha_symm ha γ u →
        ⟪e t, timeFlip ha_symm ha u⟫_ℝ + ⟪Z t, timeFlip ha_symm ha w⟫_ℝ = 0 := by
    intro t ht u w hw
    have he_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 (μ := volume)).mp
      ((he_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hcomm : ∫ s in (0 : ℝ)..t, ⟪e s, timeFlip ha_symm ha w⟫_ℝ =
        ⟪Z t, timeFlip ha_symm ha w⟫_ℝ := by
      have hZ_comm : ⟪Z t, timeFlip ha_symm ha w⟫_ℝ =
          ⟪timeFlip ha_symm ha w, ∫ s in (0 : ℝ)..t, e s⟫_ℝ := real_inner_comm _ _
      rw [hZ_comm, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_inner he_int (timeFlip ha_symm ha w)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ real_inner_comm _ _
    rw [← hcomm]
    exact he_weak_tf t ht u w hw
  have hZ_zero : ∀ t ∈ Icc 0 T, Z t = 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [Z]
    have hZ_inner : ∀ u ∈ (waveOperator ι ha_symm ha γ).domain,
        ⟪Z t, timeFlip ha_symm ha u⟫_ℝ = 0 := by
      rintro u ⟨w, hw⟩
      let Φ (s : ℝ) : ℝ := ⟪Z s, timeFlip ha_symm ha
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) u)⟫_ℝ
      have hZ_cont : ContinuousOn Z (Icc 0 t) := by
        have hzi : IntegrableOn e (uIcc 0 T) volume := by
          rw [uIcc_of_le hT]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
            (he_cont.intervalIntegrable_of_Icc hT)
        exact (intervalIntegral.continuousOn_primitive_interval hzi).mono (by
          rw [uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have hψ_cont : ContinuousOn (fun s ↦ timeFlip ha_symm ha
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) u)) (Icc 0 t) :=
        (timeFlip (H := H) ha_symm ha).continuous.comp_continuousOn
          ((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ u).comp
            (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.2)
      have hΦ_cont : ContinuousOn Φ (Icc 0 t) := hZ_cont.inner hψ_cont
      have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ 0 s := by
        intro s hs
        have hZs : HasDerivAt Z (e s) s := by
          have he_Ioo : ContinuousOn e (Ioo 0 t) :=
            he_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          exact intervalIntegral.integral_hasDerivAt_right
            ((he_cont.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))).intervalIntegrable_of_Icc
              hs.1.le)
            (he_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs)
            ((he_Ioo s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
        have hsub_pos : 0 < t - s := _root_.sub_pos.mpr hs.2
        have hwave := hasDerivAt_waveSemigroup_of_mem ι hι_inj hι_dense ha_symm ha γ hγ hw hsub_pos
        have hline : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
        have hcomp := (timeFlip (H := H) ha_symm ha).hasFDerivAt.comp_hasDerivAt s
          (hwave.1.scomp s hline)
        have hψs : HasDerivAt
            (fun r ↦ timeFlip ha_symm ha
              (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - r) u))
            (timeFlip ha_symm ha
              (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (t - s) w)) s := by
          convert hcomp using 1
          · rfl
          · rw [neg_smul, one_smul, neg_neg]
        have hprod := hZs.inner ℝ hψs
        have hzero := hZ_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩ _ _ hwave.2
        convert hprod using 1
        linarith only [hzero]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hΦ_deriv
        intervalIntegrable_const
        ((hΦ_cont 0 (left_mem_Icc.mpr ht_pos.le)).mono_left
          (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT ht_pos)))
        ((hΦ_cont t (right_mem_Icc.mpr ht_pos.le)).mono_left
          (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT ht_pos)))
      rw [intervalIntegral.integral_zero] at hftc
      have hΦ0 : Φ 0 = 0 := by simp [Φ, Z]
      have hΦt : Φ t = ⟪Z t, timeFlip ha_symm ha u⟫_ℝ := by simp [Φ, waveSemigroup_zero]
      rw [← hΦt, eq_of_sub_eq_zero hftc.symm, hΦ0]
    have hcl := waveOperator_closure_domain ι ha_symm ha γ hι_inj hι_dense
    have hZ_all : ∀ x : EnergySpace H ha_symm ha, ⟪Z t, x⟫_ℝ = 0 := by
      intro x
      have hx : timeFlip ha_symm ha x ∈ closure (waveOperator ι ha_symm ha γ).domain :=
        hcl.symm ▸ mem_univ _
      have hc : Continuous (fun y : EnergySpace H ha_symm ha ↦
          ⟪Z t, timeFlip ha_symm ha y⟫_ℝ) :=
        continuous_const.inner (timeFlip (H := H) ha_symm ha).continuous
      have hz := (isClosed_singleton.preimage hc).closure_subset_iff.mpr
        (fun y hy ↦ hZ_inner y hy) hx
      simpa using hz
    exact inner_self_eq_zero.mp (hZ_all (Z t))
  intro t ht
  rcases hT.eq_or_lt with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact he_zero_0
  · have hderiv_Z : ∀ s ∈ Ioo 0 T, HasDerivAt Z (e s) s := by
      intro s hs
      have he_Ioo : ContinuousOn e (Ioo 0 T) := he_cont.mono Ioo_subset_Icc_self
      exact intervalIntegral.integral_hasDerivAt_right
        ((he_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (he_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs)
        ((he_Ioo s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
    have hZ_zero_all : ∀ s ∈ Ioo 0 T, e s = 0 := by
      intro s hs
      have hZ_ev : Z =ᶠ[𝓝 s] 0 := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact hZ_zero r (Ioo_subset_Icc_self hr)
      exact (hderiv_Z s hs).unique
        ((hasDerivAt_const s (0 : EnergySpace H ha_symm ha)).congr_of_eventuallyEq hZ_ev)
    have hclosure : Icc 0 T = closure (Ioo 0 T) := (closure_Ioo hT_pos.ne).symm
    have he_zero_Icc : ∀ s ∈ Icc 0 T, e s = 0 := by
      intro s hs
      have hmem : s ∈ closure (Ioo 0 T) := by rwa [← hclosure]
      have : (𝓝[Ioo 0 T] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
      have htend1 : Tendsto e (𝓝[Ioo 0 T] s) (𝓝 (e s)) :=
        (he_cont s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
      have htend2 : Tendsto e (𝓝[Ioo 0 T] s) (𝓝 (0 : EnergySpace H ha_symm ha)) :=
        tendsto_const_nhds.congr'
          (eventually_mem_nhdsWithin.mono fun r hr ↦ (hZ_zero_all r hr).symm)
      exact tendsto_nhds_unique htend1 htend2
    exact he_zero_Icc t ht

/-- **Uniqueness of weak second-order hyperbolic variational solutions.** Every continuous
energy trajectory `(y, z) ∈ C([0, T], V × H)` satisfying the weak kinematic and momentum
equations equals `(mildWavePos, mildWaveVel)` everywhere on `[0, T]`. -/
@[main_result, folklore]
theorem eqOn_mildWaveVec_of_isWeakWaveSolution {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EnergySpace H ha_symm ha) {g : ℝ → H} {y : ℝ → V} {z : ℝ → H}
    (hg : IntegrableOn g (Icc 0 T))
    (hyz : IsWeakWaveSolution ι ha_symm ha γ T x₀ g y z) :
    EqOn (fun t ↦ (⟨y t, z t⟩ : EnergySpace H ha_symm ha))
      (mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) (Icc 0 T) := by
  have hm := mildWaveVec_isWeakWaveSolution ι hι_inj hι_dense ha_symm ha γ hγ hT x₀ hg
  let e (t : ℝ) : EnergySpace H ha_symm ha :=
    ⟨y t, z t⟩ - mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t
  have he_cont : ContinuousOn e (Icc 0 T) := hyz.1.sub hm.1
  have he_zero_0 : e 0 = 0 := by
    ext <;> simp [e, hyz.2.1, hyz.2.2.1, mildWaveVec_initial]
  have he_pos : ∀ t ∈ Icc 0 T, ι (e t).pos = ∫ s in (0 : ℝ)..t, (e s).vel := by
    intro t ht
    have h_diff_pos : ι (e t).pos = (∫ s in (0 : ℝ)..t, z s) -
        ∫ s in (0 : ℝ)..t, mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s := by
      have h1 := hyz.2.2.2.1 t ht
      have h2 := hm.2.2.2.1 t ht
      simp only [e, sub_pos, map_sub]
      change ι (y t) - ι (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t) = _
      rw [h1, h2]
      abel
    have hvel1 : IntervalIntegrable z volume 0 t :=
      ((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
        (hyz.1.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hvel2 : IntervalIntegrable (mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g)
        volume 0 t :=
      ((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
        (hm.1.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    rw [h_diff_pos, ← intervalIntegral.integral_sub hvel1 hvel2]
    rfl
  have he_vel : ∀ t ∈ Icc 0 T, ∀ φ : V,
      ⟪(e t).vel, ι φ⟫_ℝ + ∫ s in (0 : ℝ)..t, (a (e s).pos φ + γ * ⟪(e s).vel, ι φ⟫_ℝ) = 0 := by
    intro t ht φ
    have h1 := hyz.2.2.2.2 t ht φ
    have h2 := hm.2.2.2.2 t ht φ
    have hi1 : IntervalIntegrable (fun s ↦ a (y s) φ + γ * ⟪z s, ι φ⟫_ℝ) volume 0 t := by
      have hp : ContinuousOn (fun s ↦ a (y s) φ) (Icc 0 t) :=
        ((a.flip φ).continuous.comp (posProj (H := H) ha_symm ha).continuous).comp_continuousOn
          (hyz.1.mono (Icc_subset_Icc_right ht.2))
      have hv : ContinuousOn (fun s ↦ γ * ⟪z s, ι φ⟫_ℝ) (Icc 0 t) :=
        continuousOn_const.mul
          (((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
            (hyz.1.mono (Icc_subset_Icc_right ht.2))).inner continuousOn_const)
      exact (hp.add hv).intervalIntegrable_of_Icc ht.1
    have hi2 : IntervalIntegrable (fun s ↦
        a (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s) φ +
          γ * ⟪mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, ι φ⟫_ℝ) volume 0 t := by
      have hp : ContinuousOn (fun s ↦
          a (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s) φ) (Icc 0 t) :=
        ((a.flip φ).continuous.comp (posProj (H := H) ha_symm ha).continuous).comp_continuousOn
          (hm.1.mono (Icc_subset_Icc_right ht.2))
      have hv : ContinuousOn (fun s ↦
          γ * ⟪mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, ι φ⟫_ℝ) (Icc 0 t) :=
        continuousOn_const.mul
          (((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
            (hm.1.mono (Icc_subset_Icc_right ht.2))).inner continuousOn_const)
      exact (hp.add hv).intervalIntegrable_of_Icc ht.1
    have hsub_int : ∫ s in (0 : ℝ)..t, (a (e s).pos φ + γ * ⟪(e s).vel, ι φ⟫_ℝ) =
        (∫ s in (0 : ℝ)..t, (a (y s) φ + γ * ⟪z s, ι φ⟫_ℝ)) -
          ∫ s in (0 : ℝ)..t,
            (a (mildWavePos ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s) φ +
              γ * ⟪mildWaveVel ι hι_inj hι_dense ha_symm ha γ hγ x₀ g s, ι φ⟫_ℝ) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [e, sub_pos, sub_vel, map_sub, sub_apply, inner_sub_left,
        mildWavePos, mildWaveVel]
      ring
    rw [hsub_int]
    simp only [e, sub_vel, inner_sub_left, mildWaveVel] at h1 h2 ⊢
    linarith only [h1, h2]
  have he_weak_tf : ∀ t ∈ Icc 0 T, ∀ u w : EnergySpace H ha_symm ha,
      w ∈ waveOperator ι ha_symm ha γ u →
        ⟪e t, timeFlip ha_symm ha u⟫_ℝ +
          ∫ s in (0 : ℝ)..t, ⟪e s, timeFlip ha_symm ha w⟫_ℝ = 0 := by
    intro t ht u w hw
    have hu_vel : ι (-w.pos) = u.vel := by rw [map_neg, hw.1, neg_neg]
    have hev := he_vel t ht (-w.pos)
    rw [hu_vel] at hev
    have hw_vel_int : IntervalIntegrable (fun s ↦ (e s).vel) volume 0 t :=
      ((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
        (he_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have h_a_pos : a (e t).pos u.pos = ∫ s in (0 : ℝ)..t, ⟪(e s).vel, w.vel - γ • u.vel⟫_ℝ := by
      have h_inner_pos : a (e t).pos u.pos = ⟪w.vel - γ • u.vel, ι (e t).pos⟫_ℝ := by
        rw [ha_symm (e t).pos u.pos, inner_sub_left, real_inner_smul_left, hw.2 (e t).pos]
        ring
      have h_int_e : IntegrableOn (fun s ↦ (e s).vel) (Ioc 0 t) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 (μ := volume)).mp hw_vel_int
      rw [h_inner_pos, he_pos t ht, intervalIntegral.integral_of_le ht.1,
        ← integral_inner h_int_e (w.vel - γ • u.vel), ← intervalIntegral.integral_of_le ht.1]
      exact intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ _
    have h_int_eq : ∫ s in (0 : ℝ)..t, ⟪e s, timeFlip ha_symm ha w⟫_ℝ =
        ∫ s in (0 : ℝ)..t, (a (e s).pos w.pos - ⟪(e s).vel, w.vel⟫_ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [energy_inner_def, timeFlip_apply, inner_neg_right, sub_eq_add_neg]
    have h_e_inner : ⟪e t, timeFlip ha_symm ha u⟫_ℝ =
        a (e t).pos u.pos - ⟪(e t).vel, u.vel⟫_ℝ := by
      rw [energy_inner_def, timeFlip_apply, inner_neg_right, sub_eq_add_neg]
    have h_sum_int :
        (∫ s in (0 : ℝ)..t, ⟪(e s).vel, w.vel - γ • u.vel⟫_ℝ) +
          (∫ s in (0 : ℝ)..t, (a (e s).pos (-w.pos) + γ * ⟪(e s).vel, u.vel⟫_ℝ)) +
          ∫ s in (0 : ℝ)..t, (a (e s).pos w.pos - ⟪(e s).vel, w.vel⟫_ℝ) = 0 := by
      have hi_a : IntervalIntegrable (fun s ↦ ⟪(e s).vel, w.vel - γ • u.vel⟫_ℝ) volume 0 t :=
        (((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
          (he_cont.mono (Icc_subset_Icc_right ht.2))).inner
            continuousOn_const).intervalIntegrable_of_Icc ht.1
      have hi_b : IntervalIntegrable
          (fun s ↦ a (e s).pos (-w.pos) + γ * ⟪(e s).vel, u.vel⟫_ℝ) volume 0 t := by
        have hp : ContinuousOn (fun s ↦ a (e s).pos (-w.pos)) (Icc 0 t) :=
          ((a.flip (-w.pos)).continuous.comp
            (posProj (H := H) ha_symm ha).continuous).comp_continuousOn
            (he_cont.mono (Icc_subset_Icc_right ht.2))
        have hv : ContinuousOn (fun s ↦ γ * ⟪(e s).vel, u.vel⟫_ℝ) (Icc 0 t) :=
          continuousOn_const.mul
            (((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
              (he_cont.mono (Icc_subset_Icc_right ht.2))).inner continuousOn_const)
        exact (hp.add hv).intervalIntegrable_of_Icc ht.1
      have hi_c : IntervalIntegrable
          (fun s ↦ a (e s).pos w.pos - ⟪(e s).vel, w.vel⟫_ℝ) volume 0 t := by
        have hp : ContinuousOn (fun s ↦ a (e s).pos w.pos) (Icc 0 t) :=
          ((a.flip w.pos).continuous.comp
            (posProj (H := H) ha_symm ha).continuous).comp_continuousOn
            (he_cont.mono (Icc_subset_Icc_right ht.2))
        have hv : ContinuousOn (fun s ↦ ⟪(e s).vel, w.vel⟫_ℝ) (Icc 0 t) :=
          ((velProj (H := H) ha_symm ha).continuous.comp_continuousOn
            (he_cont.mono (Icc_subset_Icc_right ht.2))).inner continuousOn_const
        exact (hp.sub hv).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_add hi_a hi_b,
        ← intervalIntegral.integral_add (hi_a.add hi_b) hi_c]
      have hzero_fn : (fun s ↦ (⟪(e s).vel, w.vel - γ • u.vel⟫_ℝ +
            (a (e s).pos (-w.pos) + γ * ⟪(e s).vel, u.vel⟫_ℝ)) +
            (a (e s).pos w.pos - ⟪(e s).vel, w.vel⟫_ℝ)) = fun _ ↦ 0 := by
        ext s
        simp only [inner_sub_right, real_inner_smul_right, map_neg]
        ring
      rw [hzero_fn, intervalIntegral.integral_zero]
    rw [h_e_inner, h_a_pos, h_int_eq]
    linarith only [hev, h_sum_int]
  have he_zero :=
    eqOn_zero_of_weak_tf ι hι_inj hι_dense ha_symm ha γ hγ hT e he_cont he_zero_0
      he_weak_tf
  intro t ht
  exact sub_eq_zero.mp (he_zero ht)

end DuhamelAndWeak

section BackwardAdjointAndDuality

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)

/-- Backward wave adjoint trajectory on `[0, T]` in `EnergySpace`:
`p(t) = W*(T - t) pT + ∫ s in t..T, W*(s - t) (r s)` where `W*(τ) = timeFlip ∘ W(τ) ∘ timeFlip`. -/
def backwardWaveVec (T : ℝ) (pT : EnergySpace H ha_symm ha)
    (r : ℝ → EnergySpace H ha_symm ha) (t : ℝ) : EnergySpace H ha_symm ha :=
  timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t) (timeFlip ha_symm ha pT)) +
    ∫ s in t..T, timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (timeFlip ha_symm ha (r s)))

@[simp]
theorem backwardWaveVec_terminal (T : ℝ) (pT : EnergySpace H ha_symm ha)
    (r : ℝ → EnergySpace H ha_symm ha) :
    backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r T = pT := by
  simp [backwardWaveVec, waveSemigroup_zero]

private theorem integrableOn_sub_left {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {r : ℝ → E} (hr : IntegrableOn r (Icc 0 T)) :
    IntegrableOn (fun u ↦ r (T - u)) (Icc 0 T) := by
  have hpre : (fun u ↦ T - u) ⁻¹' Icc 0 T = Icc 0 T := by
    ext u; simp only [mem_preimage, mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).restrict_preimage
    (s := Icc 0 T) measurableSet_Icc
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable hr

private theorem continuousOn_backwardWaveIntegrand {T : ℝ} (pT : EnergySpace H ha_symm ha)
    {r : ℝ → EnergySpace H ha_symm ha} (hr : IntegrableOn r (Icc 0 T)) :
    ContinuousOn (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r) (Icc 0 T) := by
  have h_tf_hom : ContinuousOn (fun t ↦ timeFlip (H := H) ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t) (timeFlip ha_symm ha pT)))
      (Icc 0 T) :=
    (timeFlip (H := H) ha_symm ha).continuous.comp_continuousOn
      ((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ
        (timeFlip ha_symm ha pT)).comp (continuous_const.sub continuous_id).continuousOn
        fun _ ht ↦ sub_nonneg.mpr ht.2)
  refine h_tf_hom.add ?_
  intro t ht
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont := continuous_waveSemigroup_toNNReal ι hι_inj hι_dense ha_symm ha γ hγ
  let F : ℝ → ℝ → EnergySpace H ha_symm ha := fun a_t s ↦
    (Ioc a_t T).indicator (fun s ↦ timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (Real.toNNReal (s - a_t) : ℝ)
        (timeFlip ha_symm ha (r s)))) s
  have hF_meas : ∀ a_t ∈ Icc 0 T, AEStronglyMeasurable (F a_t) (volume.restrict (Ioc 0 T)) := by
    intro a_t _
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    have htr : AEStronglyMeasurable (fun s ↦ timeFlip (H := H) ha_symm ha (r s))
        (volume.restrict (Ioc 0 T)) :=
      (timeFlip (H := H) ha_symm ha).continuous.comp_aestronglyMeasurable
        (hr.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    exact (timeFlip (H := H) ha_symm ha).continuous.comp_aestronglyMeasurable
      (hcont.comp_aestronglyMeasurable
        ((continuous_id.sub (continuous_const (y := a_t))).aestronglyMeasurable.prodMk htr))
  have hF_bound : ∀ a_t ∈ Icc 0 T, ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖F a_t s‖ ≤ ‖r s‖ := by
    intro a_t _
    refine Eventually.of_forall fun s ↦ ?_
    dsimp [F]
    by_cases hs : s ∈ Ioc a_t T
    · rw [Set.indicator_of_mem hs]
      change ‖timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (Real.toNNReal (s - a_t) : ℝ) (timeFlip ha_symm ha (r s)))‖ ≤ ‖r s‖
      rw [timeFlip_norm]
      exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ _ _).trans
        (by rw [timeFlip_norm])
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact norm_nonneg _
  have hF_eq : ∀ a_t ∈ Icc 0 T,
      ∫ s in a_t..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
        (s - a_t) (timeFlip ha_symm ha (r s))) =
      ∫ s in Ioc 0 T, F a_t s := by
    intro a_t ha_t
    rw [intervalIntegral.integral_of_le ha_t.2,
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc a_t T)),
      ← MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hsa : s ∈ Ioc a_t T
    · have hsT : s ∈ Ioc 0 T := ⟨ha_t.1.trans_lt hsa.1, hsa.2⟩
      simp only [Set.indicator_of_mem hsT, Set.indicator_of_mem hsa, F,
        Real.coe_toNNReal _ (sub_nonneg.mpr hsa.1.le)]
    · by_cases hsT : s ∈ Ioc 0 T
      · simp only [Set.indicator_of_mem hsT, Set.indicator_of_notMem hsa, F]
      · simp only [Set.indicator_of_notMem hsT, Set.indicator_of_notMem hsa]
  have hlim_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun a_t ↦ F a_t s) (𝓝[Icc 0 T] t) (𝓝 (F t s)) := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 T), s ≠ t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null (fun s hs ↦ by simpa using hs.1) (measure_singleton t)
    filter_upwards [hne] with s hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hev : ∀ᶠ a_t in 𝓝[Icc 0 T] t, s < a_t := nhdsWithin_le_nhds (Ioi_mem_nhds hlt)
      rw [show F t s = 0 by simp [F, not_lt.mpr hlt.le]]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with a_t ha_t
      simp [F, not_lt.mpr ha_t.le]
    · have hev : ∀ᶠ a_t in 𝓝[Icc 0 T] t, a_t < s := nhdsWithin_le_nhds (Iio_mem_nhds hgt)
      by_cases hsT : s ≤ T
      · have hcont_s : ContinuousAt
            (fun a_t ↦ timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
              (Real.toNNReal (s - a_t) : ℝ) (timeFlip ha_symm ha (r s)))) t :=
          ((timeFlip (H := H) ha_symm ha).continuous.comp
            (hcont.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const))).continuousAt
        rw [show F t s = timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
          (Real.toNNReal (s - t) : ℝ) (timeFlip ha_symm ha (r s))) by simp [F, hgt, hsT]]
        refine Tendsto.congr' ?_ (hcont_s.tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [hev] with a_t ha_t
        simp [F, ha_t, hsT]
      · rw [show F t s = 0 by simp [F, hsT]]
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards with a_t
        simp [F, hsT]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ ‖r s‖)
    (eventually_mem_nhdsWithin.mono fun a_t ha_t ↦ hF_meas a_t ha_t)
    (eventually_mem_nhdsWithin.mono fun a_t ha_t ↦ hF_bound a_t ha_t)
    (hr.mono_set Ioc_subset_Icc_self).norm
    hlim_ae
  have hdct' := Metric.tendsto_nhds.mp hdct ε hε
  filter_upwards [hdct', self_mem_nhdsWithin] with a_t ha_dist ha_mem
  rw [hF_eq a_t ha_mem, hF_eq t ht]
  exact ha_dist

theorem continuousOn_backwardWaveVec {T : ℝ} (pT : EnergySpace H ha_symm ha)
    {r : ℝ → EnergySpace H ha_symm ha} (hr : IntegrableOn r (Icc 0 T)) :
    ContinuousOn (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r) (Icc 0 T) :=
  continuousOn_backwardWaveIntegrand ι hι_inj hι_dense ha_symm ha γ hγ pT hr

theorem backwardWaveVec_add (p₁ p₂ : EnergySpace H ha_symm ha)
    (r₁ r₂ : ℝ → EnergySpace H ha_symm ha) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hr₁ : IntegrableOn r₁ (Icc 0 T)) (hr₂ : IntegrableOn r₂ (Icc 0 T)) :
    backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T (p₁ + p₂) (r₁ + r₂) t =
      backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T p₁ r₁ t +
        backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T p₂ r₂ t := by
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mpr
    (integrableOn_waveAdjointIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hr₁)
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mpr
    (integrableOn_waveAdjointIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hr₂)
  simp only [backwardWaveVec, map_add, Pi.add_apply]
  rw [intervalIntegral.integral_add hi₁ hi₂]
  abel

theorem backwardWaveVec_smul (c : ℝ) (pT : EnergySpace H ha_symm ha)
    (r : ℝ → EnergySpace H ha_symm ha) (T t : ℝ) :
    backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T (c • pT) (c • r) t =
      c • backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t := by
  simp only [backwardWaveVec, map_smul, Pi.smul_apply, intervalIntegral.integral_smul, smul_add]

theorem backwardWaveVec_norm_le (pT : EnergySpace H ha_symm ha)
    {r : ℝ → EnergySpace H ha_symm ha} {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hr : IntegrableOn r (Icc 0 T)) :
    ‖backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t‖ ≤
      ‖pT‖ + ∫ s in t..T, ‖r s‖ := by
  have h1 : ‖timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
      (T - t) (timeFlip ha_symm ha pT))‖ ≤ ‖pT‖ := by
    rw [timeFlip_norm]
    exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ _ _).trans
      (by rw [timeFlip_norm])
  have hi_r : IntervalIntegrable (fun s ↦ ‖r s‖) volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
      (hr.mono_set (Icc_subset_Icc_left ht0)).norm
  have hi_w := (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mpr
    (integrableOn_waveAdjointIntegrand ι hι_inj hι_dense ha_symm ha γ hγ ht0 htT hr)
  have h2 : ‖∫ s in t..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ
      (s - t) (timeFlip ha_symm ha (r s)))‖ ≤ ∫ s in t..T, ‖r s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm htT).trans ?_
    refine intervalIntegral.integral_mono_on htT hi_w.norm hi_r fun s _ ↦ ?_
    rw [timeFlip_norm]
    exact (waveSemigroup_norm_le ι hι_inj hι_dense ha_symm ha γ hγ _ _).trans
      (by rw [timeFlip_norm])
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem intervalIntegrable_wave_inner_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ⟪u t, v t⟫_ℝ) volume 0 T := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hu.norm).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (hv.norm.const_mul M).mono'
    ((hu.aestronglyMeasurable measurableSet_Icc).inner hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hM ⟨t, ht, rfl⟩) (norm_nonneg _))

omit [CompleteSpace V] [CompleteSpace H] in
private theorem intervalIntegrable_wave_inner_continuousOn_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ⟪v t, u t⟫_ℝ) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (intervalIntegrable_wave_inner_continuousOn hT hu hv)
  exact h1.congr_fun (fun _ _ ↦ real_inner_comm _ _) measurableSet_Ioc

/-- **Space–time hyperbolic state–adjoint duality.** For every `x₀, pT : EnergySpace`,
`g ∈ L¹([0, T], H)`, and `r ∈ L¹([0, T], EnergySpace)`, the constructed forward wave state
and backward wave adjoint satisfy the exact integration-by-parts duality identity. -/
@[main_result, folklore]
theorem wave_state_adjoint_duality {T : ℝ} (hT : 0 ≤ T)
    (x₀ pT : EnergySpace H ha_symm ha) {g : ℝ → H} {r : ℝ → EnergySpace H ha_symm ha}
    (hg : IntegrableOn g (Icc 0 T)) (hr : IntegrableOn r (Icc 0 T)) :
    ⟪pT, mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g T⟫_ℝ -
        ⟪backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r 0, x₀⟫_ℝ +
        ∫ t in (0 : ℝ)..T, ⟪r t, mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g t⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t).vel, g t⟫_ℝ := by
  let x := mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g
  let p := backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ pT hr
  have hx_T : x T = waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x₀ +
      ∫ t in (0 : ℝ)..T, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t)
        (velInj ha_symm ha (g t)) := rfl
  have hp_0 : p 0 = timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T
        (timeFlip ha_symm ha pT)) +
      ∫ s in (0 : ℝ)..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s
        (timeFlip ha_symm ha (r s))) := by
    simp [p, backwardWaveVec]
  have hi_gT := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (intervalIntegrable_waveDuhamelIntegrand ι hι_inj hι_dense ha_symm ha γ hγ hT le_rfl hg)
  have hi_r0 : IntegrableOn (fun s ↦ timeFlip ha_symm ha
      (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s (timeFlip ha_symm ha (r s))))
      (Ioc 0 T) :=
    (integrableOn_waveAdjointIntegrand ι hι_inj hι_dense ha_symm ha γ hγ le_rfl hT hr).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioc
  have hadj_W : ∀ τ : ℝ, ∀ z : EnergySpace H ha_symm ha,
      timeFlip ha_symm ha
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ τ (timeFlip ha_symm ha z)) =
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ τ).adjoint z := fun τ z ↦ by
    rw [waveSemigroup_adjoint]; rfl
  have term1 :
      ⟪pT, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T x₀⟫_ℝ =
      ⟪timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ T
        (timeFlip ha_symm ha pT)), x₀⟫_ℝ := by
    rw [hadj_W, ContinuousLinearMap.adjoint_inner_left]
  have term2 :
      ⟪pT, ∫ t in (0 : ℝ)..T, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t)
        (velInj ha_symm ha (g t))⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t)
          (timeFlip ha_symm ha pT)), velInj ha_symm ha (g t)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← integral_inner hi_gT pT]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [hadj_W, ContinuousLinearMap.adjoint_inner_left]
  have term3 :
      ∫ t in (0 : ℝ)..T, ⟪r t, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀⟫_ℝ =
      ⟪∫ s in (0 : ℝ)..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s
        (timeFlip ha_symm ha (r s))), x₀⟫_ℝ := by
    have h_rhs :
        ⟪∫ s in (0 : ℝ)..T, timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s
          (timeFlip ha_symm ha (r s))), x₀⟫_ℝ =
          ⟪x₀, ∫ s in (0 : ℝ)..T, timeFlip ha_symm ha
            (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ s (timeFlip ha_symm ha (r s)))⟫_ℝ :=
      real_inner_comm _ _
    rw [h_rhs, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← integral_inner hi_r0 x₀]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hadj_W, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have term4 := waveDuhamel_duality_swap ι hι_inj hι_dense ha_symm ha γ hγ hT hg hr
  have hx_int_r : ∫ t in (0 : ℝ)..T, ⟪r t, x t⟫_ℝ =
      (∫ t in (0 : ℝ)..T, ⟪r t, waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ t x₀⟫_ℝ) +
        ∫ s in (0 : ℝ)..T, ⟪r s, ∫ t in (0 : ℝ)..s,
          waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (velInj ha_symm ha (g t))⟫_ℝ := by
    have hi1 := intervalIntegrable_wave_inner_continuousOn_right hT
      ((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ x₀).mono
        fun _ hs ↦ hs.1) hr
    have hi2 : IntervalIntegrable (fun s ↦ ⟪r s, ∫ t in (0 : ℝ)..s,
        waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)
          (velInj ha_symm ha (g t))⟫_ℝ) volume 0 T := by
      have hD_cont : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s,
          waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t)
            (velInj ha_symm ha (g t))) (Icc 0 T) :=
        (continuousOn_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 hg).congr fun s _ ↦ by
          simp [mildWaveVec]
      exact intervalIntegrable_wave_inner_continuousOn_right hT hD_cont hr
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [x, mildWaveVec, inner_add_right]
  have hp_int_g : ∫ t in (0 : ℝ)..T, ⟪(p t).vel, g t⟫_ℝ =
      (∫ t in (0 : ℝ)..T,
        ⟪timeFlip ha_symm ha (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t)
          (timeFlip ha_symm ha pT)), velInj ha_symm ha (g t)⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ⟪∫ s in t..T, timeFlip ha_symm ha
          (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (timeFlip ha_symm ha (r s))),
          velInj ha_symm ha (g t)⟫_ℝ := by
    have hvg : IntegrableOn (fun t ↦ velInj ha_symm ha (g t)) (Icc 0 T) :=
      (velInj ha_symm ha).integrable_comp hg
    have hc_hom : ContinuousOn (fun t ↦ timeFlip (H := H) ha_symm ha
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (T - t) (timeFlip ha_symm ha pT)))
        (Icc 0 T) :=
      (timeFlip (H := H) ha_symm ha).continuous.comp_continuousOn
        ((continuousOn_waveSemigroup_apply ι hι_inj hι_dense ha_symm ha γ hγ
          (timeFlip ha_symm ha pT)).comp (continuous_const.sub continuous_id).continuousOn
          fun _ hs ↦ sub_nonneg.mpr hs.2)
    have hc_rem : ContinuousOn (fun t ↦ ∫ s in t..T, timeFlip ha_symm ha
        (waveSemigroup ι hι_inj hι_dense ha_symm ha γ hγ (s - t) (timeFlip ha_symm ha (r s))))
        (Icc 0 T) :=
      (hp_cont.sub hc_hom).congr fun t _ ↦ by simp [p, backwardWaveVec]
    have hi1 := intervalIntegrable_wave_inner_continuousOn hT hc_hom hvg
    have hi2 := intervalIntegrable_wave_inner_continuousOn hT hc_rem hvg
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hvel_eq : ⟪p t, velInj ha_symm ha (g t)⟫_ℝ = ⟪(p t).vel, g t⟫_ℝ := by
      simp [energy_inner_def]
    rw [← hvel_eq]
    simp only [p, backwardWaveVec, inner_add_left]
  dsimp only [x, p] at hx_T hp_0 hx_int_r hp_int_g
  rw [hx_T, hp_0, inner_add_right, inner_add_left, hx_int_r, hp_int_g, term1, term2, term3, term4]
  ring

end BackwardAdjointAndDuality

end OptimizationDynamics.PDE.Hyperbolic
