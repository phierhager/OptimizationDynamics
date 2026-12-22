/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.GeneralSchrodingerBridge
import OptimizationDynamics.Transport.GeneralWassersteinDRO
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete Polish and compact-metric checks for Schrödinger bridges and Wasserstein DRO

Instantiates `GeneralSchrodingerBridge` (`23.22`) and `GeneralWassersteinDRO` (`23.23`) on:
1. Continuous atomless Lebesgue probability space `volume.restrict (Icc 0 1)` on `ℝ`:
   static/dynamic Schrödinger bridge Pythagorean theorem, existence/uniqueness, endpoint-conditioned
   kernel invariance, two-step Markov Doob `h`-transform, non-compact Polish strong Wasserstein DRO
   duality, and `W₁` Lipschitz-regularization specialization.
2. Compact interval `unitInterval` (`Icc (0 : ℝ) 1`): weak compactness of the Wasserstein ball and
   exact attainment of the worst-case adversarial law `QStar`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open OptimizationDynamics OptimizationDynamics.Transport

namespace OptimizationDynamicsTest.GeneralSchrodingerDRO

private def unitLebesgue : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitLebesgue :=
  ⟨by simp [unitLebesgue, Real.volume_Icc]⟩

private def unitProb : ProbabilityMeasure ℝ := ⟨unitLebesgue, inferInstance⟩

private def refKernel (p : ℝ × ℝ) : ℝ :=
  1 + max 0 (min 1 p.1) * max 0 (min 1 p.2)

private def refKernelBounds : KernelBounds refKernel where
  measurable := (continuous_const.add
    ((continuous_const.max (continuous_const.min continuous_fst)).mul
      (continuous_const.max (continuous_const.min continuous_snd)))).measurable
  kMin := 1
  kMax := 2
  hkMin := zero_lt_one
  le_K x y := by
    dsimp [refKernel]
    linarith [mul_nonneg (le_max_left (0 : ℝ) (min 1 x)) (le_max_left (0 : ℝ) (min 1 y))]
  K_le x y := by
    dsimp [refKernel]
    have h1 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left _ _
    have h1' : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : 0 ≤ max (0 : ℝ) (min 1 y) := le_max_left _ _
    have h2' : max (0 : ℝ) (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith

example :
    klDiv (unitLebesgue.prod unitLebesgue)
        (schrodingerRefPlan unitLebesgue unitLebesgue refKernel) =
      klDiv (unitLebesgue.prod unitLebesgue)
          (schrodingerStaticBridge unitLebesgue unitLebesgue refKernel) +
        klDiv (schrodingerStaticBridge unitLebesgue unitLebesgue refKernel)
          (schrodingerRefPlan unitLebesgue unitLebesgue refKernel) :=
  schrodinger_static_pythagorean unitLebesgue unitLebesgue refKernelBounds
    ⟨Measure.map_fst_prod (μ := unitLebesgue) (ν := unitLebesgue) |>.trans (by simp),
     Measure.map_snd_prod (μ := unitLebesgue) (ν := unitLebesgue) |>.trans (by simp)⟩

example :
    IsCoupling (schrodingerStaticBridge unitLebesgue unitLebesgue refKernel)
        unitLebesgue unitLebesgue ∧
      klDiv (schrodingerStaticBridge unitLebesgue unitLebesgue refKernel)
          (schrodingerRefPlan unitLebesgue unitLebesgue refKernel) ≠ ⊤ := by
  have h := schrodinger_static_exists_unique unitLebesgue unitLebesgue refKernelBounds
  exact ⟨h.1, h.2.1⟩

private def dynRef : Measure ((ℝ × ℝ) × ℝ) :=
  (unitLebesgue.prod unitLebesgue).prod unitLebesgue

private instance : IsProbabilityMeasure dynRef := by
  dsimp [dynRef]; infer_instance

private lemma staticBridge_prob :
    IsProbabilityMeasure (schrodingerStaticBridge unitLebesgue unitLebesgue refKernel) :=
  (schrodinger_static_exists_unique
    unitLebesgue unitLebesgue refKernelBounds).1.isProbabilityMeasure

private instance :
    IsProbabilityMeasure
      (schrodingerDynamicBridge unitLebesgue unitLebesgue refKernel dynRef.condKernel) := by
  have := staticBridge_prob
  dsimp [schrodingerDynamicBridge]; infer_instance

example :
    (schrodingerDynamicBridge unitLebesgue unitLebesgue refKernel dynRef.condKernel).condKernel
      =ᵐ[schrodingerStaticBridge unitLebesgue unitLebesgue refKernel] dynRef.condKernel := by
  have := staticBridge_prob
  exact schrodinger_dynamic_condKernel_invariant
    unitLebesgue unitLebesgue refKernelBounds dynRef rfl

example :
    let κ₁ : Kernel ℝ ℝ := Kernel.const ℝ unitLebesgue
    let κ₂ : Kernel ℝ ℝ := Kernel.const ℝ unitLebesgue
    let b : ℝ → ℝ := fun y ↦ 1 + max 0 (min 1 y)
    let h0 : ℝ := ∫ y, b y ∂unitLebesgue
    let a : ℝ → ℝ := fun _ ↦ h0⁻¹
    let P_M : Measure ((ℝ × ℝ) × ℝ) :=
      (unitLebesgue ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.snd measurable_snd)
    IsMarkovKernel (doobTwistedKernel1 κ₁ κ₂ b) ∧
      IsMarkovKernel (doobTwistedKernel2 κ₂ b) ∧
      P_M.withDensity (fun p ↦ ENNReal.ofReal (a p.1.1 * b p.2)) =
        (unitLebesgue ⊗ₘ doobTwistedKernel1 κ₁ κ₂ b) ⊗ₘ
          ((doobTwistedKernel2 κ₂ b).comap Prod.snd measurable_snd) := by
  dsimp only
  let κ₁ : Kernel ℝ ℝ := Kernel.const ℝ unitLebesgue
  let κ₂ : Kernel ℝ ℝ := Kernel.const ℝ unitLebesgue
  let b : ℝ → ℝ := fun y ↦ 1 + max 0 (min 1 y)
  have hb_meas : Measurable b :=
    (continuous_const.add (continuous_const.max (continuous_const.min continuous_id))).measurable
  have hb_lo (y : ℝ) : 1 ≤ b y := by dsimp [b]; linarith [le_max_left (0 : ℝ) (min 1 y)]
  have hb_hi (y : ℝ) : b y ≤ 2 := by
    dsimp [b]; linarith [max_le zero_le_one (min_le_left (1 : ℝ) y)]
  have hb : BoundedPosMeasurable b :=
    { measurable := hb_meas
      uMin := 1
      uMax := 2
      huMin := zero_lt_one
      le_u := hb_lo
      u_le := hb_hi }
  let h0 : ℝ := ∫ y, b y ∂unitLebesgue
  have hb_int : Integrable b unitLebesgue :=
    Integrable.of_bound hb_meas.aestronglyMeasurable 2
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hb.pos y).le]; exact hb_hi y)
  have hh0_lo : 1 ≤ h0 := by
    simpa [h0] using integral_mono (integrable_const (1 : ℝ)) hb_int hb_lo
  have hh0_hi : h0 ≤ 2 := by
    simpa [h0] using integral_mono hb_int (integrable_const (2 : ℝ)) hb_hi
  have hh0_pos : 0 < h0 := zero_lt_one.trans_le hh0_lo
  have ha : BoundedPosMeasurable (fun _ : ℝ ↦ h0⁻¹) :=
    { measurable := measurable_const
      uMin := 1 / 2
      uMax := 1
      huMin := by norm_num
      le_u := fun _ ↦ by rw [one_div]; exact inv_anti₀ hh0_pos hh0_hi
      u_le := fun _ ↦ inv_le_one_of_one_le₀ hh0_lo }
  have hnorm : ∀ᵐ x₀ ∂unitLebesgue, h0⁻¹ * doobHarmonicStep0 κ₁ κ₂ b x₀ = 1 := by
    refine Eventually.of_forall fun x₀ ↦ ?_
    have hstep1 : ∀ z, doobHarmonicStep1 κ₂ b z = h0 := fun z ↦ by
      simp [doobHarmonicStep1, κ₂, Kernel.const_apply, h0]
    simp [doobHarmonicStep0, κ₁, Kernel.const_apply, hstep1, inv_mul_cancel₀ hh0_pos.ne']
  exact schrodinger_markov_doob_htransform unitLebesgue κ₁ κ₂ ha hb hnorm

example :
    droPrimalSup 2 (1 / 2) (unitProb : Measure ℝ) Real.sin =
      droDualInf 2 Real.sin (unitProb : Measure ℝ) (1 / 2) ∧
      ∀ δ > 0, ∃ Q ∈ wassersteinBall 2 (1 / 2) (unitProb : Measure ℝ),
        droDualInf 2 Real.sin (unitProb : Measure ℝ) (1 / 2) - δ ≤
          ∫ y, Real.sin y ∂(Q : Measure ℝ) :=
  let h := wasserstein_dro_strong_duality (X := ℝ) (p := 2) (ε := 1 / 2) zero_lt_two
    (by norm_num) unitProb Real.continuous_sin (fun x ↦ Real.abs_sin_le_one x)
  ⟨h.1, h.2 (by norm_num)⟩

example :
    droDualObj 1 Real.sin (unitProb : Measure ℝ) (1 / 2) 1 =
        ∫ x, Real.sin x ∂(unitProb : Measure ℝ) + 1 * (1 / 2) ∧
      droPrimalSup 1 (1 / 2) (unitProb : Measure ℝ) Real.sin ≤
        ∫ x, Real.sin x ∂(unitProb : Measure ℝ) + 1 * (1 / 2) :=
  wasserstein_one_dro_lipschitz_bound (X := ℝ) (ε := 1 / 2) (L := 1) (by norm_num) zero_le_one
    unitProb Real.continuous_sin.measurable (fun x ↦ Real.abs_sin_le_one x) fun x y ↦ by
      have h := Real.abs_sin_sub_sin_le y x
      rw [abs_sub_comm y x] at h
      rw [one_mul, Real.dist_eq]
      exact (le_abs_self _).trans h

private lemma unitLebesgue_comap_unitInterval_prob :
    IsProbabilityMeasure (unitLebesgue.comap (Subtype.val : unitInterval → ℝ)) := by
  constructor
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, image_univ, Subtype.range_coe_subtype]
  change unitLebesgue {x : ℝ | 0 ≤ x ∧ x ≤ 1} = 1
  rw [show ({x : ℝ | 0 ≤ x ∧ x ≤ 1} : Set ℝ) = Icc 0 1 from rfl,
    unitLebesgue, Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
  norm_num

example :
    let P_cpt : ProbabilityMeasure unitInterval :=
      ⟨unitLebesgue.comap Subtype.val, unitLebesgue_comap_unitInterval_prob⟩
    IsCompact (wassersteinBall 2 1 (P_cpt : Measure unitInterval)) ∧
      ∃ QStar ∈ wassersteinBall 2 1 (P_cpt : Measure unitInterval),
        ∫ y, (y : ℝ) ∂(QStar : Measure unitInterval) =
          droDualInf 2 (fun y : unitInterval ↦ (y : ℝ)) (P_cpt : Measure unitInterval) 1 := by
  dsimp only
  let P_cpt : ProbabilityMeasure unitInterval :=
    ⟨unitLebesgue.comap Subtype.val, unitLebesgue_comap_unitInterval_prob⟩
  exact wasserstein_dro_compact_attained (X := unitInterval) zero_lt_two zero_le_one P_cpt
    continuous_subtype_val (M := 1) fun x ↦ by
      rw [abs_of_nonneg x.2.1]; exact x.2.2

end OptimizationDynamicsTest.GeneralSchrodingerDRO
