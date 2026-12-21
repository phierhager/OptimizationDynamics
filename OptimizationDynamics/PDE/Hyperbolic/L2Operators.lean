/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Hyperbolic.Evolution
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity.Finset

/-!
# Bounded `L²` wave control-to-energy-state and adjoint operators

This module lifts the inhomogeneous wave state `mildWaveVec` and backward adjoint
`backwardWaveVec` (from `OptimizationDynamics.PDE.Hyperbolic.Evolution`) to bounded linear
operators between `L²(0, T; H)` and `L²(0, T; EnergySpace)` / `EnergySpace`, together with
their exact Hilbert adjoint identities.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.PDE.Elliptic
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Hyperbolic

section L2WaveOperators

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : IsSymmetric a) (ha : IsCoercive a)
  (γ : ℝ) (hγ : 0 ≤ γ)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem wave_integrableOn_of_lp {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (g : Lp E 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn g (Icc 0 T) :=
  (Lp.memLp g).integrable one_le_two

omit [CompleteSpace V] [CompleteSpace H] in
theorem wave_norm_integral_lp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (g : Lp E 2 (volume.restrict (Icc 0 T))) :
    ∫ s in (0 : ℝ)..T, ‖g s‖ ≤ Real.sqrt T * ‖g‖ := by
  have hc1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc 0 T)) := memLp_const (1 : ℝ)
  have hnorm_g : MemLp (fun s : ℝ ↦ ‖g s‖) 2 (volume.restrict (Icc 0 T)) := (Lp.memLp g).norm
  let L1 : Lp ℝ 2 (volume.restrict (Icc 0 T)) := hc1.toLp (fun _ ↦ (1 : ℝ))
  let Lg : Lp ℝ 2 (volume.restrict (Icc 0 T)) := hnorm_g.toLp (fun s ↦ ‖g s‖)
  have h1_norm : ‖L1‖ ^ 2 = T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr :
        (fun s : ℝ ↦ ⟪L1 s, L1 s⟫_ℝ) =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [MemLp.coeFn_toLp hc1] with s hs
      rw [hs]; norm_num
    rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const]
    simp [Measure.real, Real.volume_Icc, hT]
  have hL1 : ‖L1‖ = Real.sqrt T := by
    calc ‖L1‖ = Real.sqrt (‖L1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt T := congrArg Real.sqrt h1_norm
  have hLg : ‖Lg‖ = ‖g‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hnorm_g] with s hs
    rw [hs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_norm]
  have hinner : ∫ s in (0 : ℝ)..T, ‖g s‖ = ⟪L1, Lg⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)), L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hc1, MemLp.coeFn_toLp hnorm_g] with s hs1 hsg
    have hL1s : L1 s = 1 := hs1
    have hLgs : Lg s = ‖g s‖ := hsg
    rw [hL1s, hLgs]
    simp
  rw [hinner, ← hL1, ← hLg]
  exact real_inner_le_norm L1 Lg

omit [CompleteSpace V] [CompleteSpace H] in
private theorem wave_intervalIntegral_norm_lp_le_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T t : ℝ} (hT : 0 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (g : Lp E 2 (volume.restrict (Icc 0 T))) :
    ∫ s in (0 : ℝ)..t, ‖g s‖ ≤ Real.sqrt T * ‖g‖ := by
  have hi : IntervalIntegrable (fun s ↦ ‖g s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (wave_integrableOn_of_lp g).norm
  have h1 : ∫ s in (0 : ℝ)..t, ‖g s‖ ≤ ∫ s in (0 : ℝ)..T, ‖g s‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htT
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hi
  exact h1.trans (wave_norm_integral_lp_le hT g)

private theorem wave_memLp_continuousOn_bound {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hb : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hb t ht

private theorem wave_norm_toLp_le_sqrt_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (hb : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt T * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hle : (fun t : ℝ ↦ ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ) ≤ᵐ[volume.restrict (Icc 0 T)]
      fun _ ↦ C ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp hf, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
    rw [ht1, real_inner_self_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (f t), hb t ht2]) (hb t ht2)
  have hint : Integrable (fun t : ℝ ↦ ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ)
      (volume.restrict (Icc 0 T)) := L2.integrable_inner _ _
  have hint_c : Integrable (fun _ : ℝ ↦ C ^ 2) (volume.restrict (Icc 0 T)) := integrable_const _
  calc ∫ t, ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ ∂(volume.restrict (Icc 0 T))
    _ ≤ ∫ _ : ℝ, C ^ 2 ∂(volume.restrict (Icc 0 T)) :=
      MeasureTheory.integral_mono_ae hint hint_c hle
    _ = T * C ^ 2 := by
      rw [MeasureTheory.integral_const]
      simp [Measure.real, Real.volume_Icc, hT]
    _ = (Real.sqrt T * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT]

/-- The forward wave trajectory belongs to `L²(0, T; EnergySpace)`. -/
theorem memLp_mildWaveVec {T : ℝ} (hT : 0 ≤ T) (x₀ : EnergySpace H ha_symm ha)
    {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T)) :
    MemLp (mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g) 2
      (volume.restrict (Icc 0 T)) := by
  refine wave_memLp_continuousOn_bound
    (continuousOn_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ hg)
    (C := ‖x₀‖ + ∫ s in (0 : ℝ)..T, ‖g s‖) fun t ht ↦ ?_
  have h1 := mildWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ x₀ ht.1 ht.2 hg
  have hi : IntervalIntegrable (fun s ↦ ‖g s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg.norm
  have h2 := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hi
  linarith only [h1, h2]

/-- The backward wave adjoint velocity component belongs to `L²(0, T; H)`. -/
theorem memLp_backwardWaveVel {T : ℝ} (hT : 0 ≤ T) (pT : EnergySpace H ha_symm ha)
    {r : ℝ → EnergySpace H ha_symm ha} (hr : IntegrableOn r (Icc 0 T)) :
    MemLp (fun t ↦ (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t).vel) 2
      (volume.restrict (Icc 0 T)) := by
  have hcont : ContinuousOn
      (fun t ↦ (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t).vel) (Icc 0 T) :=
    (velProj (H := H) ha_symm ha).continuous.comp_continuousOn
      (continuousOn_backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ pT hr)
  refine wave_memLp_continuousOn_bound hcont
    (C := ‖pT‖ + ∫ s in (0 : ℝ)..T, ‖r s‖) fun t ht ↦ ?_
  have h_vel_le : ‖(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t).vel‖ ≤
      ‖backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t‖ := by
    have h1 := (velProj ha_symm ha).le_opNorm
      (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r t)
    have h2 : ‖velProj (H := H) ha_symm ha‖ ≤ 1 := by
      dsimp only [velProj]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  have h1 := backwardWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ pT ht.1 ht.2 hr
  have hi : IntervalIntegrable (fun s ↦ ‖r s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr.norm
  have h2 := intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hi
  linarith only [h_vel_le, h1, h2]

private theorem mildWaveVec_ae_congr {T : ℝ} (x₀ : EnergySpace H ha_symm ha) {g₁ g₂ : ℝ → H}
    (hg : g₁ =ᵐ[volume.restrict (Icc 0 T)] g₂) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g₁ t =
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ x₀ g₂ t := by
  dsimp [mildWaveVec]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : g₁ =ᵐ[volume.restrict (uIoc 0 t)] g₂ := by
    rw [uIoc_of_le ht0]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hg
  rw [← ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hsub] with s hs
  rw [hs]

private theorem backwardWaveVec_ae_congr {T : ℝ} (pT : EnergySpace H ha_symm ha)
    {r₁ r₂ : ℝ → EnergySpace H ha_symm ha} (hr : r₁ =ᵐ[volume.restrict (Icc 0 T)] r₂)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r₁ t =
      backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT r₂ t := by
  dsimp [backwardWaveVec]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : r₁ =ᵐ[volume.restrict (uIoc t T)] r₂ := by
    rw [uIoc_of_le htT]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht0)) hr
  rw [← ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hsub] with s hs
  rw [hs]

/-- The bounded linear `L²(0, T; H) → L²(0, T; EnergySpace)` wave Duhamel operator for zero
initial energy state. -/
def waveDuhamelL2 {T : ℝ} (hT : 0 ≤ T) :
    Lp H 2 (volume.restrict (Icc 0 T)) →L[ℝ]
      Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
        (wave_integrableOn_of_lp g)).toLp _
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have hsum_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp (g₁ + g₂))
        have h1_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp g₁)
        have h2_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp g₂)
        filter_upwards [MemLp.coeFn_toLp hsum_m, MemLp.coeFn_toLp h1_m,
          MemLp.coeFn_toLp h2_m, Lp.coeFn_add (h1_m.toLp _) (h2_m.toLp _),
          ae_restrict_mem measurableSet_Icc] with t hs ht1 ht2 hadd_lp ht
        have hcongr := mildWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_add g₁ g₂) ht.1 ht.2
        have hadd := mildWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ 0 0
          (g₁ : ℝ → H) (g₂ : ℝ → H) ht.1 ht.2
          (wave_integrableOn_of_lp g₁) (wave_integrableOn_of_lp g₂)
        rw [add_zero] at hadd
        rw [hs, hadd_lp, Pi.add_apply, ht1, ht2, ← hadd, ← hcongr]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have hsmul_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp (c • g))
        have hg_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp g)
        filter_upwards [MemLp.coeFn_toLp hsmul_m, MemLp.coeFn_toLp hg_m,
          Lp.coeFn_smul c (hg_m.toLp _), ae_restrict_mem measurableSet_Icc] with
            t hs hgt hsmul_lp ht
        have hcongr := mildWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_smul c g) ht.1 ht.2
        have hsmul := mildWaveVec_smul ι hι_inj hι_dense ha_symm ha γ hγ c 0 (g : ℝ → H) t
        rw [smul_zero] at hsmul
        rw [RingHom.id_apply, hs, hsmul_lp, Pi.smul_apply, hgt, ← hsmul, ← hcongr] }
    T
    (fun g ↦ by
      have hg_m := memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
        (wave_integrableOn_of_lp g)
      have hbound : ‖hg_m.toLp _‖ ≤ Real.sqrt T * (Real.sqrt T * ‖g‖) := by
        refine wave_norm_toLp_le_sqrt_mul hT (by positivity) hg_m fun t ht ↦ ?_
        have h1 := mildWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ 0 ht.1 ht.2
          (wave_integrableOn_of_lp g)
        have h2 := wave_intervalIntegral_norm_lp_le_on hT ht.1 ht.2 g
        linarith only [h1, h2, (norm_zero : ‖(0 : EnergySpace H ha_symm ha)‖ = 0)]
      calc ‖hg_m.toLp _‖
        _ ≤ Real.sqrt T * (Real.sqrt T * ‖g‖) := hbound
        _ = (Real.sqrt T * Real.sqrt T) * ‖g‖ := (mul_assoc _ _ _).symm
        _ = T * ‖g‖ := by rw [Real.mul_self_sqrt hT])

theorem waveDuhamelL2_ae_eq {T : ℝ} (hT : 0 ≤ T) (g : Lp H 2 (volume.restrict (Icc 0 T))) :
    (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT g : ℝ → EnergySpace H ha_symm ha)
      =ᵐ[volume.restrict (Icc 0 T)]
      mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 g :=
  MemLp.coeFn_toLp (memLp_mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ hT 0
    (wave_integrableOn_of_lp g))

/-- The bounded linear terminal-energy-state observation map `g ↦ x(T; 0, g)` from
`L²(0, T; H)` to `EnergySpace`. -/
def waveTerminal {T : ℝ} (hT : 0 ≤ T) :
    Lp H 2 (volume.restrict (Icc 0 T)) →L[ℝ] EnergySpace H ha_symm ha :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 g T
      map_add' := fun g₁ g₂ ↦ by
        have hcongr := mildWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_add g₁ g₂) hT le_rfl
        have hadd := mildWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ 0 0
          (g₁ : ℝ → H) (g₂ : ℝ → H) hT le_rfl
          (wave_integrableOn_of_lp g₁) (wave_integrableOn_of_lp g₂)
        rw [add_zero] at hadd
        rw [hcongr, hadd]
      map_smul' := fun c g ↦ by
        have hcongr := mildWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_smul c g) hT le_rfl
        have hsmul := mildWaveVec_smul ι hι_inj hι_dense ha_symm ha γ hγ c 0 (g : ℝ → H) T
        rw [smul_zero] at hsmul
        rw [RingHom.id_apply, hcongr, hsmul] }
    (Real.sqrt T)
    (fun g ↦ by
      change ‖mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 g T‖ ≤ Real.sqrt T * ‖g‖
      have h1 := mildWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ 0 hT le_rfl
        (wave_integrableOn_of_lp g)
      have h2 := wave_norm_integral_lp_le hT g
      linarith only [h1, h2, (norm_zero : ‖(0 : EnergySpace H ha_symm ha)‖ = 0)])

/-- The bounded linear `L²(0, T; EnergySpace) → L²(0, T; H)` backward wave adjoint
velocity operator for zero terminal state: `r ↦ p(·; 0, r).vel`. -/
def backwardWaveDuhamelL2 {T : ℝ} (hT : 0 ≤ T) :
    Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T)) →L[ℝ]
      Lp H 2 (volume.restrict (Icc 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ (memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
        (wave_integrableOn_of_lp r)).toLp _
      map_add' := fun r₁ r₂ ↦ by
        apply Lp.ext
        have hsum_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp (r₁ + r₂))
        have h1_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp r₁)
        have h2_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp r₂)
        filter_upwards [MemLp.coeFn_toLp hsum_m, MemLp.coeFn_toLp h1_m,
          MemLp.coeFn_toLp h2_m, Lp.coeFn_add (h1_m.toLp _) (h2_m.toLp _),
          ae_restrict_mem measurableSet_Icc] with t hs ht1 ht2 hadd_lp ht
        have hcongr := backwardWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_add r₁ r₂) ht.1 ht.2
        have hadd := backwardWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ 0 0
          (r₁ : ℝ → EnergySpace H ha_symm ha) (r₂ : ℝ → EnergySpace H ha_symm ha) ht.1 ht.2
          (wave_integrableOn_of_lp r₁) (wave_integrableOn_of_lp r₂)
        rw [add_zero] at hadd
        have hvel : (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 ⇑(r₁ + r₂) t).vel =
            (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 ⇑r₁ t).vel +
              (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 ⇑r₂ t).vel := by
          rw [hcongr, hadd, add_vel]
        rw [hs, hadd_lp, Pi.add_apply, ht1, ht2, hvel]
      map_smul' := fun c r ↦ by
        apply Lp.ext
        have hsmul_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp (c • r))
        have hr_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
          (wave_integrableOn_of_lp r)
        filter_upwards [MemLp.coeFn_toLp hsmul_m, MemLp.coeFn_toLp hr_m,
          Lp.coeFn_smul c (hr_m.toLp _), ae_restrict_mem measurableSet_Icc] with
            t hs hrt hsmul_lp ht
        have hcongr := backwardWaveVec_ae_congr ι hι_inj hι_dense ha_symm ha γ hγ 0
          (Lp.coeFn_smul c r) ht.1 ht.2
        have hsmul := backwardWaveVec_smul ι hι_inj hι_dense ha_symm ha γ hγ c 0
          (r : ℝ → EnergySpace H ha_symm ha) T t
        rw [smul_zero] at hsmul
        have hvel : (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 ⇑(c • r) t).vel =
            c • (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 ⇑r t).vel := by
          rw [hcongr, hsmul, smul_vel]
        rw [RingHom.id_apply, hs, hsmul_lp, Pi.smul_apply, hrt, hvel] }
    T
    (fun r ↦ by
      have hr_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
        (wave_integrableOn_of_lp r)
      have hbound : ‖hr_m.toLp _‖ ≤ Real.sqrt T * (Real.sqrt T * ‖r‖) := by
        refine wave_norm_toLp_le_sqrt_mul hT (by positivity) hr_m fun t ht ↦ ?_
        have h_vel_le :
            ‖(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 r t).vel‖ ≤
              ‖backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 r t‖ := by
          have h1 := (velProj ha_symm ha).le_opNorm
            (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 r t)
          have h2 : ‖velProj (H := H) ha_symm ha‖ ≤ 1 := by
            dsimp only [velProj]
            exact LinearMap.mkContinuous_norm_le _ zero_le_one _
          exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
        have h1 := backwardWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ 0 ht.1 ht.2
          (wave_integrableOn_of_lp r)
        have hi : IntervalIntegrable (fun s ↦ ‖r s‖) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (wave_integrableOn_of_lp r).norm
        have h2 := intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hi
        have h3 := wave_norm_integral_lp_le hT r
        linarith only [h_vel_le, h1, h2, h3, (norm_zero : ‖(0 : EnergySpace H ha_symm ha)‖ = 0)]
      calc ‖hr_m.toLp _‖
        _ ≤ Real.sqrt T * (Real.sqrt T * ‖r‖) := hbound
        _ = (Real.sqrt T * Real.sqrt T) * ‖r‖ := (mul_assoc _ _ _).symm
        _ = T * ‖r‖ := by rw [Real.mul_self_sqrt hT])

theorem backwardWaveDuhamelL2_ae_eq {T : ℝ} (hT : 0 ≤ T)
    (r : Lp (EnergySpace H ha_symm ha) 2 (volume.restrict (Icc 0 T))) :
    (backwardWaveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT r : ℝ → H)
      =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 r t).vel :=
  MemLp.coeFn_toLp (memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT 0
    (wave_integrableOn_of_lp r))

/-- The bounded linear terminal-datum backward wave adjoint velocity map `pT ↦ p(·; pT, 0).vel`
from `EnergySpace` to `L²(0, T; H)`. -/
def backwardWaveTerminalL2 {T : ℝ} (hT : 0 ≤ T) :
    EnergySpace H ha_symm ha →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun pT ↦ (memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT pT
        (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha))
          (Icc 0 T))).toLp _
      map_add' := fun p₁ p₂ ↦ by
        apply Lp.ext
        have hz : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T) :=
          integrableOn_zero
        have hsum_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT (p₁ + p₂) hz
        have h1_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT p₁ hz
        have h2_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT p₂ hz
        filter_upwards [MemLp.coeFn_toLp hsum_m, MemLp.coeFn_toLp h1_m,
          MemLp.coeFn_toLp h2_m, Lp.coeFn_add (h1_m.toLp _) (h2_m.toLp _),
          ae_restrict_mem measurableSet_Icc] with t hs ht1 ht2 hadd_lp ht
        have hadd := backwardWaveVec_add ι hι_inj hι_dense ha_symm ha γ hγ p₁ p₂
          (fun _ ↦ 0) (fun _ ↦ 0) ht.1 ht.2 hz hz
        have hzr : (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) + (fun _ ↦ 0) = fun _ ↦ 0 := by
          funext _
          simp
        rw [hzr] at hadd
        rw [hs, hadd_lp, Pi.add_apply, ht1, ht2, hadd, add_vel]
      map_smul' := fun c pT ↦ by
        apply Lp.ext
        have hz : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T) :=
          integrableOn_zero
        have hsmul_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT (c • pT) hz
        have hp_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT pT hz
        filter_upwards [MemLp.coeFn_toLp hsmul_m, MemLp.coeFn_toLp hp_m,
          Lp.coeFn_smul c (hp_m.toLp _), ae_restrict_mem measurableSet_Icc] with
            t hs hpt hsmul_lp _
        have hsmul := backwardWaveVec_smul ι hι_inj hι_dense ha_symm ha γ hγ c pT
          (fun _ ↦ 0) T t
        have hzr : c • (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) = fun _ ↦ 0 := by
          funext _
          simp
        rw [hzr] at hsmul
        rw [RingHom.id_apply, hs, hsmul_lp, Pi.smul_apply, hpt, hsmul, smul_vel] }
    (Real.sqrt T)
    (fun pT ↦ by
      have hz : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T) :=
        integrableOn_zero
      have hp_m := memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT pT hz
      refine wave_norm_toLp_le_sqrt_mul hT (norm_nonneg pT) hp_m fun t ht ↦ ?_
      have h_vel_le : ‖(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT (fun _ ↦ 0) t).vel‖ ≤
          ‖backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT (fun _ ↦ 0) t‖ := by
        have h1 := (velProj ha_symm ha).le_opNorm
          (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT (fun _ ↦ 0) t)
        have h2 : ‖velProj (H := H) ha_symm ha‖ ≤ 1 := by
          dsimp only [velProj]
          exact LinearMap.mkContinuous_norm_le _ zero_le_one _
        exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
      have h1 := backwardWaveVec_norm_le ι hι_inj hι_dense ha_symm ha γ hγ pT ht.1 ht.2 hz
      simpa using h_vel_le.trans h1)

theorem backwardWaveTerminalL2_ae_eq {T : ℝ} (hT : 0 ≤ T) (pT : EnergySpace H ha_symm ha) :
    (backwardWaveTerminalL2 ι hι_inj hι_dense ha_symm ha γ hγ hT pT : ℝ → H)
      =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ (backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT (fun _ ↦ 0) t).vel :=
  MemLp.coeFn_toLp (memLp_backwardWaveVel ι hι_inj hι_dense ha_symm ha γ hγ hT pT
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T)))

omit [CompleteSpace V] [CompleteSpace H] in
private theorem wave_l2_inner_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    (u v : Lp E 2 (volume.restrict (Icc 0 T))) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT,
    MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

/-- The `L²`-adjoint of the forward wave Duhamel operator is the backward wave velocity map. -/
theorem waveDuhamelL2_adjoint {T : ℝ} (hT : 0 ≤ T) :
    (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT).adjoint =
      backwardWaveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro r g
  rw [wave_l2_inner_eq_intervalIntegral hT, wave_l2_inner_eq_intervalIntegral hT]
  have h1 : ∫ t in (0 : ℝ)..T,
        ⟪(backwardWaveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT r) t, g t⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T 0 r t).vel, g t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [backwardWaveDuhamelL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT r] with t ht
    rw [ht]
  have h2 : ∫ t in (0 : ℝ)..T,
        ⟪r t, (waveDuhamelL2 ι hι_inj hι_dense ha_symm ha γ hγ hT g) t⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪r t, mildWaveVec ι hι_inj hι_dense ha_symm ha γ hγ 0 g t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [waveDuhamelL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT g] with t ht
    rw [ht]
  rw [h1, h2]
  have hduality := wave_state_adjoint_duality ι hι_inj hι_dense ha_symm ha γ hγ hT 0 0
    (wave_integrableOn_of_lp g) (wave_integrableOn_of_lp r)
  simp only [inner_zero_left, inner_zero_right, sub_zero, zero_add] at hduality
  exact hduality.symm

/-- The `L²`-adjoint of the terminal wave observation map `g ↦ x(T; 0, g)` is
`pT ↦ p(·; pT, 0).vel`. -/
theorem waveTerminal_adjoint {T : ℝ} (hT : 0 ≤ T) :
    (waveTerminal ι hι_inj hι_dense ha_symm ha γ hγ hT).adjoint =
      backwardWaveTerminalL2 ι hι_inj hι_dense ha_symm ha γ hγ hT := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro pT g
  rw [wave_l2_inner_eq_intervalIntegral hT]
  have h1 : ∫ t in (0 : ℝ)..T,
        ⟪(backwardWaveTerminalL2 ι hι_inj hι_dense ha_symm ha γ hγ hT pT) t, g t⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        ⟪(backwardWaveVec ι hι_inj hι_dense ha_symm ha γ hγ T pT (fun _ ↦ 0) t).vel, g t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards
      [backwardWaveTerminalL2_ae_eq ι hι_inj hι_dense ha_symm ha γ hγ hT pT] with t ht
    rw [ht]
  rw [h1]
  have hduality := wave_state_adjoint_duality ι hι_inj hι_dense ha_symm ha γ hγ hT 0 pT
    (wave_integrableOn_of_lp g)
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : EnergySpace H ha_symm ha)) (Icc 0 T))
  simp only [inner_zero_left, inner_zero_right, sub_zero,
    intervalIntegral.integral_zero, add_zero] at hduality
  exact hduality.symm

end L2WaveOperators

end OptimizationDynamics.PDE.Hyperbolic
