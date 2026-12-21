/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.GaussianSmoothing

/-!
# MALA Invariance and `O(η^(5/4))` Closeness to ULA under Hessian Lipschitz Regularity

This module proves the MALA-based identification bridge required for nonasymptotic `W₂`
convergence of the unadjusted Langevin algorithm (`23.20`):

1. **Unit uniform law `unitUniform`** on `[0, 1] ⊂ ℝ`.
2. **Metropolis-adjusted Langevin algorithm (`malaKernel`)**: Markov kernel built as a random map
   against `(stdNormalVec d).prod unitUniform`, proved to leave `gibbsMeasure U hU` invariant
   (`malaKernel_invariant_gibbsMeasure`) by pointwise detailed balance and Tonelli's theorem.
3. **Peano trapezoidal log-ratio bound (`malaLogRatio_abs_le`)**: for `C^{2,1}` potentials
   satisfying `IsHessianLipschitz gradU hessU M_H`, integration by parts cancels the leading
   Hessian term and bounds `|malaLogRatio|` by
   `O(M_H ‖y - x‖^3 + η L ‖y - x‖ (‖∇U(x)‖ + L‖y - x‖))`.
4. **`O(η^(5/4))` one-step closeness (`ula_gibbsMeasure_oneStep_dist_le`)**: coupling one step
   of ULA and MALA from `gibbsMeasure U hU` yields `W₂(ULA_η(π_U), π_U) ≤ C * η √(√η)` for
   `0 < η ≤ 1 / L`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.Transport

section UnitUniform

/-- Uniform probability measure on `[0, 1] ⊂ ℝ`. -/
def unitUniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp⟩⟩

@[simp]
lemma unitUniform_coe :
    (unitUniform : Measure ℝ) = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

lemma unitUniform_Iic {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (unitUniform : Measure ℝ) {u : ℝ | u ≤ a} = ENNReal.ofReal a := by
  have hmeas : MeasurableSet {u : ℝ | u ≤ a} := measurableSet_Iic
  have hinter : {u : ℝ | u ≤ a} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hua, h0u, _⟩; exact ⟨h0u, hua⟩
    · rintro ⟨h0u, hua⟩; exact ⟨hua, h0u, hua.trans ha1⟩
  rw [unitUniform_coe, Measure.restrict_apply hmeas, hinter, Real.volume_Icc, sub_zero]

lemma unitUniform_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (unitUniform : Measure ℝ) {u : ℝ | ¬ (u ≤ a)} = ENNReal.ofReal (1 - a) := by
  have hmeas : MeasurableSet {u : ℝ | u ≤ a} := measurableSet_Iic
  have hcompl : {u : ℝ | ¬ (u ≤ a)} = {u : ℝ | u ≤ a}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas, unitUniform_Iic ha0 ha1,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha0]

end UnitUniform

section MalaKernel

variable {d : ℕ}

/-- Log Metropolis-Hastings acceptance ratio for ULA proposal `y` from `x` at stepsize `η`. -/
def malaLogRatio (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U x - U y +
    (‖y - x + η • gradU x‖ ^ 2 - ‖x - y + η • gradU y‖ ^ 2) / (4 * η)

/-- Metropolis-Hastings acceptance probability `min 1 (exp (malaLogRatio U gradU η x y))`. -/
def malaAccept (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (Real.exp (malaLogRatio U gradU η x y))

lemma malaAccept_nonneg (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ malaAccept U gradU η x y :=
  le_min zero_le_one (Real.exp_pos _).le

lemma malaAccept_le_one (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    malaAccept U gradU η x y ≤ 1 :=
  min_le_left 1 _

lemma malaLogRatio_skew (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    malaLogRatio U gradU η y x = -malaLogRatio U gradU η x y := by
  dsimp [malaLogRatio]
  ring

/-- Proposal transition density `q_η(x, y)` of ULA step `x - η ∇U(x) + √(2η) Z`. -/
def malaProposalDensity (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt (2 * η) ^ d)⁻¹) *
    Real.exp (-‖y - x + η • gradU x‖ ^ 2 / (4 * η))

lemma malaProposalDensity_nonneg
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ malaProposalDensity gradU η x y := by
  dsimp [malaProposalDensity]
  positivity

lemma mala_detailed_balance (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (x y : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity U x * malaProposalDensity gradU η x y * malaAccept U gradU η x y =
      gibbsDensity U y * malaProposalDensity gradU η y x * malaAccept U gradU η y x := by
  by_cases hZ : gibbsPartition U = 0
  · simp [gibbsDensity, hZ]
  · let a : ℝ := gibbsDensity U x * malaProposalDensity gradU η x y
    let Δ : ℝ := malaLogRatio U gradU η x y
    have ha_nn : 0 ≤ a := by
      dsimp [a, gibbsDensity]
      have hZn : 0 ≤ gibbsPartition U := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hZn) (Real.exp_pos _).le)
        (malaProposalDensity_nonneg gradU η x y)
    have hexp_bal : a * Real.exp Δ = gibbsDensity U y * malaProposalDensity gradU η y x := by
      dsimp [a, Δ, gibbsDensity, malaProposalDensity, malaLogRatio]
      let c : ℝ := (√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt (2 * η) ^ d)⁻¹
      calc ((gibbsPartition U)⁻¹ * Real.exp (-U x)) *
            (c * Real.exp (-‖y - x + η • gradU x‖ ^ 2 / (4 * η))) *
            Real.exp (U x - U y +
              (‖y - x + η • gradU x‖ ^ 2 - ‖x - y + η • gradU y‖ ^ 2) / (4 * η))
          = (c / gibbsPartition U) * (Real.exp (-U x) *
              Real.exp (-‖y - x + η • gradU x‖ ^ 2 / (4 * η)) *
              Real.exp (U x - U y +
                (‖y - x + η • gradU x‖ ^ 2 - ‖x - y + η • gradU y‖ ^ 2) / (4 * η))) := by
            ring
        _ = (c / gibbsPartition U) *
              Real.exp (-U y + -‖x - y + η • gradU y‖ ^ 2 / (4 * η)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            field_simp [hη.ne']
            ring
        _ = (c / gibbsPartition U) *
              (Real.exp (-U y) * Real.exp (-‖x - y + η • gradU y‖ ^ 2 / (4 * η))) := by
            rw [Real.exp_add]
        _ = ((gibbsPartition U)⁻¹ * Real.exp (-U y)) *
              (c * Real.exp (-‖x - y + η • gradU y‖ ^ 2 / (4 * η))) := by
            ring
    have h1 : a * malaAccept U gradU η x y = min a (a * Real.exp Δ) := by
      dsimp [malaAccept, Δ]
      exact (mul_min_of_nonneg 1 (Real.exp Δ) ha_nn).trans (by rw [mul_one])
    have h2 : gibbsDensity U y * malaProposalDensity gradU η y x *
        malaAccept U gradU η y x = min (a * Real.exp Δ) a := by
      have hae : 0 ≤ a * Real.exp Δ := mul_nonneg ha_nn (Real.exp_pos _).le
      have hcanc : (a * Real.exp Δ) * Real.exp (-Δ) = a := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [← hexp_bal, malaAccept, malaLogRatio_skew U gradU η x y,
        mul_min_of_nonneg 1 (Real.exp (-Δ)) hae, mul_one, hcanc]
    rw [h1, h2, min_comm]

/-- Single MALA transition map from `(x, (z, u))`. -/
def malaStep (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  let y := langevinStep η gradU p.1 p.2.1
  if p.2.2 ≤ malaAccept U gradU η p.1 y then y else p.1

private lemma continuous_grad_of_sc {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) : Continuous gradU := by
  have hL0 := hU.hL_pos
  refine Metric.continuous_iff.mpr fun x δ hδ ↦ ?_
  refine ⟨δ / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradU y - gradU x‖
      ≤ L * ‖y - x‖ := hU.lip y x
    _ ≤ (L + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x), hL0]
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

lemma measurable_malaStep {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (η : ℝ) :
    Measurable (malaStep U gradU η) := by
  have hgrad_cont := continuous_grad_of_sc hU
  have hprop : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      langevinStep η gradU p.1 p.2.1) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        p.1 - η • gradU p.1 + Real.sqrt (2 * η) • p.2.1) :=
      (continuous_fst.sub (continuous_const_smul η |>.comp (hgrad_cont.comp continuous_fst))).add
        (continuous_const_smul _ |>.comp (continuous_fst.comp continuous_snd))
    exact hcont.measurable
  have hacc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      malaAccept U gradU η p.1 (langevinStep η gradU p.1 p.2.1)) := by
    have hlog : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        malaLogRatio U gradU η p.1 p.2) := by
      unfold malaLogRatio
      have hcU := hU.continuous
      fun_prop
    have hα : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        malaAccept U gradU η p.1 p.2) :=
      (continuous_const.min (Real.continuous_exp.comp hlog)).measurable
    exact hα.comp (measurable_fst.prodMk hprop)
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) |
      p.2.2 ≤ malaAccept U gradU η p.1 (langevinStep η gradU p.1 p.2.1)} :=
    measurableSet_le (measurable_snd.comp measurable_snd) hacc
  exact Measurable.ite hset hprop measurable_fst

/-- Joint noise law `N(0, I_d) ⊗ Unif[0, 1]` for MALA. -/
def malaNoise (d : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ⟨(stdNormalVec d : Measure _).prod (unitUniform : Measure ℝ), inferInstance⟩

/-- MALA Markov kernel on `EuclideanSpace ℝ (Fin d)`. -/
def malaKernel (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.Kernel.randomMap (malaNoise d) (malaStep U gradU η)

lemma measurable_malaProposalDensity
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (η : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      malaProposalDensity gradU η p.1 p.2) := by
  have hgrad_cont := continuous_grad_of_sc hU
  unfold malaProposalDensity
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((√(2 * Real.pi))⁻¹ ^ d * (Real.sqrt (2 * η) ^ d)⁻¹) *
        Real.exp (-‖p.2 - p.1 + η • gradU p.1‖ ^ 2 / (4 * η))) := by
    fun_prop
  exact hcont.measurable

lemma measurable_malaAccept
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (η : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      malaAccept U gradU η p.1 p.2) := by
  have hgrad_cont := continuous_grad_of_sc hU
  have hlog : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      malaLogRatio U gradU η p.1 p.2) := by
    unfold malaLogRatio
    have hcU := hU.continuous
    fun_prop
  exact (continuous_const.min (Real.continuous_exp.comp hlog)).measurable

private lemma lintegral_stdNormalVec_langevinStep
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (_hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), f (langevinStep η gradU x z)
        ∂(stdNormalVec d : Measure _) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (malaProposalDensity gradU η x y) * f y ∂volume := by
  let s := Real.sqrt (2 * η)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
  let μ₀ := x - η • gradU x
  let c₀ : ℝ := (√(2 * Real.pi))⁻¹ ^ d
  have hf_lang : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (langevinStep η gradU x z)) :=
    hf.comp (((continuous_const_add μ₀).comp (continuous_const_smul s)).measurable)
  rw [stdNormalVec_eq_withDensity d,
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hf_lang]
  simp only [Pi.mul_apply]
  have hclean : (∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (c₀ * Real.exp (-‖z‖ ^ 2 / 2)) * f (langevinStep η gradU x z) ∂volume) =
      ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (c₀ * Real.exp (-‖(μ₀ + s • z) - x + η • gradU x‖ ^ 2 / (4 * η))) *
          f (μ₀ + s • z) ∂volume := by
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [langevinStep, μ₀, s]
    congr 2
    rw [show (x - η • gradU x + Real.sqrt (2 * η) • z) - x + η • gradU x =
        Real.sqrt (2 * η) • z by abel,
      norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hs_sq]
    congr 2
    field_simp [hη.ne']
    ring
  have hmap : Measure.map (fun z : EuclideanSpace ℝ (Fin d) ↦ μ₀ + s • z)
      (volume : Measure _) = ENNReal.ofReal ((s ^ d)⁻¹) • (volume : Measure _) :=
    euclidean_volume_map_affine d μ₀ hs
  have hfun_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (c₀ * Real.exp (-‖y - x + η • gradU x‖ ^ 2 / (4 * η))) * f y) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hf
  have hmap_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ μ₀ + s • z) := by fun_prop
  rw [hclean, ← MeasureTheory.lintegral_map hfun_meas hmap_meas,
    hmap, lintegral_smul_measure]
  rw [smul_eq_mul, ← lintegral_const_mul _ hfun_meas]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [malaProposalDensity, c₀, s]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

private lemma malaProposalDensity_lintegral_one
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (malaProposalDensity gradU η x y) ∂volume =
      1 := by
  have h := (lintegral_stdNormalVec_langevinStep hU hη x (f := fun _ ↦ 1) measurable_const).symm
  simp only [mul_one, lintegral_const, measure_univ] at h
  exact h

private lemma malaKernel_apply_set
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    (malaKernel U gradU η x) s =
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (malaProposalDensity gradU η x y * malaAccept U gradU η x y) *
          s.indicator 1 y ∂volume) +
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (malaProposalDensity gradU η x y * (1 - malaAccept U gradU η x y)) *
          s.indicator 1 x ∂volume := by
  have hmala := measurable_malaStep hU η
  have hx_step : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      malaStep U gradU η (x, q)) := hmala.comp measurable_prodMk_left
  rw [malaKernel, ProbabilityTheory.Kernel.randomMap_apply (malaNoise d) hmala,
    Measure.map_apply hx_step hs]
  have hpre : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ malaStep U gradU η (x, q)) ⁻¹' s =
      {q : EuclideanSpace ℝ (Fin d) × ℝ | malaStep U gradU η (x, q) ∈ s} := rfl
  rw [← lintegral_indicator_one (hs.preimage hx_step)]
  dsimp only [malaNoise, ProbabilityMeasure.coe_mk]
  have hinner_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((fun q ↦ malaStep U gradU η (x, q)) ⁻¹' s).indicator 1 q) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator (hs.preimage hx_step)
  rw [lintegral_prod _ hinner_meas.aemeasurable]
  have hinner (z : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ u : ℝ, ((fun q ↦ malaStep U gradU η (x, q)) ⁻¹' s).indicator 1 (z, u)
        ∂(unitUniform : Measure ℝ)) =
      ENNReal.ofReal (malaAccept U gradU η x (langevinStep η gradU x z)) *
          s.indicator 1 (langevinStep η gradU x z) +
        ENNReal.ofReal (1 - malaAccept U gradU η x (langevinStep η gradU x z)) *
          s.indicator 1 x := by
    let y := langevinStep η gradU x z
    let α := malaAccept U gradU η x y
    have hα0 : 0 ≤ α := malaAccept_nonneg U gradU η x y
    have hα1 : α ≤ 1 := malaAccept_le_one U gradU η x y
    have hsplit (u : ℝ) :
        ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ malaStep U gradU η (x, q)) ⁻¹' s).indicator
            (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞) (z, u) =
          ((Set.Iic α).indicator (1 : ℝ → ℝ≥0∞) u * s.indicator 1 y) +
            ((Set.Iic α)ᶜ.indicator (1 : ℝ → ℝ≥0∞) u * s.indicator 1 x) := by
      by_cases hu : u ≤ α
      · have hmem1 : u ∈ Set.Iic α := hu
        have hmem2 : ¬ u ∈ (Set.Iic α)ᶜ := not_not.mpr hu
        have hstep : malaStep U gradU η (x, (z, u)) = y := by
          dsimp only [malaStep]
          split_ifs with h
          · rfl
          · exact absurd hu h
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, Pi.one_apply, one_mul,
          zero_mul, add_zero]
        by_cases hy : y ∈ s
        · have hpre : (z, u) ∈ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              malaStep U gradU η (x, q)) ⁻¹' s := by
            simp only [Set.mem_preimage, hstep]
            exact hy
          rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hy]
          simp only [Pi.one_apply]
        · have hpre : ¬ (z, u) ∈ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              malaStep U gradU η (x, q)) ⁻¹' s := by
            simp only [Set.mem_preimage, hstep]
            exact hy
          rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hy]
      · have hmem1 : ¬ u ∈ Set.Iic α := hu
        have hmem2 : u ∈ (Set.Iic α)ᶜ := hu
        have hstep : malaStep U gradU η (x, (z, u)) = x := by
          dsimp only [malaStep]
          split_ifs with h
          · exact absurd h hu
          · rfl
        rw [Set.indicator_of_notMem hmem1, Set.indicator_of_mem hmem2, Pi.one_apply, one_mul,
          zero_mul, zero_add]
        by_cases hx : x ∈ s
        · have hpre : (z, u) ∈ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              malaStep U gradU η (x, q)) ⁻¹' s := by
            simp only [Set.mem_preimage, hstep]
            exact hx
          rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hx]
          simp only [Pi.one_apply]
        · have hpre : ¬ (z, u) ∈ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              malaStep U gradU η (x, q)) ⁻¹' s := by
            simp only [Set.mem_preimage, hstep]
            exact hx
          rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hx]
    have hm_iic : Measurable ((Set.Iic α).indicator (1 : ℝ → ℝ≥0∞)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Iic
    have hm_iic_c : Measurable ((Set.Iic α)ᶜ.indicator (1 : ℝ → ℝ≥0∞)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Iic.compl
    rw [lintegral_congr_ae (Filter.Eventually.of_forall hsplit)]
    rw [lintegral_add_left (hm_iic.mul_const _),
      lintegral_mul_const _ hm_iic,
      lintegral_mul_const _ hm_iic_c,
      lintegral_indicator_one measurableSet_Iic,
      lintegral_indicator_one measurableSet_Iic.compl]
    change (unitUniform : Measure ℝ) {u : ℝ | u ≤ α} * s.indicator 1 y +
        (unitUniform : Measure ℝ) {u : ℝ | ¬ u ≤ α} * s.indicator 1 x = _
    rw [unitUniform_Iic hα0 hα1, unitUniform_Ioi hα0 hα1]
  simp_rw [hinner]
  have hacc_y : Measurable (malaAccept U gradU η x) :=
    (measurable_malaAccept hU η).comp measurable_prodMk_left
  have hf1_meas : Measurable (fun y ↦ ENNReal.ofReal (malaAccept U gradU η x y) *
      s.indicator 1 y) :=
    (ENNReal.measurable_ofReal.comp hacc_y).mul
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
  have hf2_meas : Measurable (fun y ↦ ENNReal.ofReal (1 - malaAccept U gradU η x y) *
      s.indicator 1 x) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub hacc_y)).mul measurable_const
  have hlang_meas : Measurable (langevinStep η gradU x) := by
    have hcont : Continuous (langevinStep η gradU x) := by
      have hgrad_cont := continuous_grad_of_sc hU
      unfold langevinStep
      fun_prop
    exact hcont.measurable
  have hlhs : (∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (malaAccept U gradU η x (langevinStep η gradU x z)) *
          s.indicator 1 (langevinStep η gradU x z) +
        ENNReal.ofReal (1 - malaAccept U gradU η x (langevinStep η gradU x z)) *
          s.indicator 1 x ∂(stdNormalVec d : Measure _)) =
      (∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (malaAccept U gradU η x (langevinStep η gradU x z)) *
            s.indicator 1 (langevinStep η gradU x z) ∂(stdNormalVec d : Measure _)) +
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (1 - malaAccept U gradU η x (langevinStep η gradU x z)) *
            s.indicator 1 x ∂(stdNormalVec d : Measure _) :=
    lintegral_add_left (hf1_meas.comp hlang_meas) _
  rw [hlhs, lintegral_stdNormalVec_langevinStep hU hη x hf1_meas,
    lintegral_stdNormalVec_langevinStep hU hη x hf2_meas]
  refine congrArg₂ (· + ·)
    (lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    (lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  · dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (malaProposalDensity_nonneg gradU η x y)]
  · dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (malaProposalDensity_nonneg gradU η x y)]

private def malaJointDensity (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (gibbsDensity U x * malaProposalDensity gradU η x y *
    malaAccept U gradU η x y)

private def malaRejectDensity (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (gibbsDensity U x * malaProposalDensity gradU η x y *
    (1 - malaAccept U gradU η x y))

private lemma malaJointDensity_add_reject
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    malaJointDensity U gradU η x y + malaRejectDensity U gradU η x y =
      ENNReal.ofReal (gibbsDensity U x) * ENNReal.ofReal (malaProposalDensity gradU η x y) := by
  have hp_nn : 0 ≤ gibbsDensity U x := by
    dsimp [gibbsDensity]
    have hZn : 0 ≤ gibbsPartition U := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact mul_nonneg (inv_nonneg.mpr hZn) (Real.exp_pos _).le
  dsimp only [malaJointDensity, malaRejectDensity]
  rw [← ENNReal.ofReal_add
    (mul_nonneg (mul_nonneg hp_nn (malaProposalDensity_nonneg gradU η x y))
      (malaAccept_nonneg U gradU η x y))
    (mul_nonneg (mul_nonneg hp_nn (malaProposalDensity_nonneg gradU η x y))
      (sub_nonneg.mpr (malaAccept_le_one U gradU η x y)))]
  have hsum : gibbsDensity U x * malaProposalDensity gradU η x y *
        malaAccept U gradU η x y +
      gibbsDensity U x * malaProposalDensity gradU η x y *
        (1 - malaAccept U gradU η x y) =
      gibbsDensity U x * malaProposalDensity gradU η x y := by ring
  rw [hsum, ENNReal.ofReal_mul hp_nn]

private lemma malaKernel_invariant_combine
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ} (hη : 0 < η)
    {c : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin d)}
    (hm_g : Measurable (fun y ↦ malaJointDensity U gradU η x y * c))
    (hm_q : Measurable (fun y ↦ ENNReal.ofReal (malaProposalDensity gradU η x y))) :
    (∫⁻ y, malaJointDensity U gradU η x y * c ∂volume) +
        (∫⁻ y, malaRejectDensity U gradU η x y * c ∂volume) =
      ENNReal.ofReal (gibbsDensity U x) * c := by
  have hsum := lintegral_add_left (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hm_g (fun y ↦ malaRejectDensity U gradU η x y * c)
  have hpt :
      (fun y ↦ malaJointDensity U gradU η x y * c + malaRejectDensity U gradU η x y * c) =
        fun y ↦ (ENNReal.ofReal (gibbsDensity U x) * c) *
          ENNReal.ofReal (malaProposalDensity gradU η x y) := by
    funext y
    rw [← add_mul, malaJointDensity_add_reject, mul_assoc,
      mul_comm (ENNReal.ofReal (malaProposalDensity gradU η x y)) c, ← mul_assoc]
  rw [← hsum, hpt, lintegral_const_mul _ hm_q, malaProposalDensity_lintegral_one hU hη x, mul_one]

/-- **MALA leaves the Gibbs measure `gibbsMeasure U hU` invariant.** -/
theorem malaKernel_invariant_gibbsMeasure {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) {η : ℝ} (hη : 0 < η) :
    ProbabilityTheory.Kernel.Invariant (malaKernel U gradU η)
      ((gibbsMeasure U hU).toProbabilityMeasure : Measure _) := by
  change ((gibbsMeasure U hU).toProbabilityMeasure : Measure _).bind (malaKernel U gradU η) =
    (gibbsMeasure U hU).toProbabilityMeasure
  ext s hs
  rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (gibbsDensity U x)) := by
    have hc : Continuous (gibbsDensity U) := by
      unfold gibbsDensity
      have hcU := hU.continuous
      fun_prop
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hmk_meas : Measurable (fun x ↦ (malaKernel U gradU η x) s) :=
    ProbabilityTheory.Kernel.measurable_coe _ hs
  rw [gibbsMeasure_coe, lintegral_withDensity_eq_lintegral_mul volume hp_meas hmk_meas]
  have hp_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gibbsDensity U x := by
    dsimp [gibbsDensity]
    have hZn : 0 ≤ gibbsPartition U := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact mul_nonneg (inv_nonneg.mpr hZn) (Real.exp_pos _).le
  have hq_meas := measurable_malaProposalDensity hU η
  have hα_meas := measurable_malaAccept hU η
  have hdens_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gibbsDensity U p.1 * malaProposalDensity gradU η p.1 p.2) :=
    (((by
      have hc : Continuous (gibbsDensity U) := by
        unfold gibbsDensity
        have hcU := hU.continuous
        fun_prop
      exact hc.measurable.comp measurable_fst) :
        Measurable (fun p ↦ gibbsDensity U p.1)).mul hq_meas)
  have hg_meas : Measurable (Function.uncurry (malaJointDensity U gradU η)) := by
    unfold malaJointDensity
    exact ENNReal.measurable_ofReal.comp (hdens_meas.mul hα_meas)
  have hsplit (x : EuclideanSpace ℝ (Fin d)) :
      (ENNReal.ofReal (gibbsDensity U x) * (malaKernel U gradU η x) s) =
        (∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 y ∂volume) +
          ∫⁻ y, malaRejectDensity U gradU η x y * s.indicator 1 x ∂volume := by
    have hm1 : Measurable (fun y ↦
        ENNReal.ofReal (malaProposalDensity gradU η x y * malaAccept U gradU η x y) *
          s.indicator 1 y) :=
      (ENNReal.measurable_ofReal.comp ((hq_meas.comp measurable_prodMk_left).mul
        (hα_meas.comp measurable_prodMk_left))).mul (measurable_one.indicator hs)
    have hm2 : Measurable (fun y ↦
        ENNReal.ofReal (malaProposalDensity gradU η x y * (1 - malaAccept U gradU η x y)) *
          s.indicator 1 x) :=
      (ENNReal.measurable_ofReal.comp ((hq_meas.comp measurable_prodMk_left).mul
        (measurable_const.sub (hα_meas.comp measurable_prodMk_left)))).mul measurable_const
    rw [malaKernel_apply_set hU hη x hs, mul_add, ← lintegral_const_mul _ hm1,
      ← lintegral_const_mul _ hm2]
    congr 1
    · refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [malaJointDensity]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hp_nn x), mul_assoc (gibbsDensity U x)]
    · refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [malaRejectDensity]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hp_nn x), mul_assoc (gibbsDensity U x)]
  have hmeas_g : Measurable (fun x ↦
      ∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 y ∂volume) :=
    (hg_meas.mul ((measurable_one.indicator hs).comp measurable_snd)).lintegral_prod_right'
  have hswap : (∫⁻ x, ∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 y ∂volume ∂volume) =
      ∫⁻ x, ∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 x ∂volume ∂volume := by
    rw [lintegral_lintegral_swap
      (hg_meas.mul ((measurable_one.indicator hs).comp measurable_snd)).aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [malaJointDensity]
    rw [mala_detailed_balance U gradU hη x y]
  have hmeas_gx : Measurable (fun x ↦
      ∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 x ∂volume) :=
    (hg_meas.mul ((measurable_one.indicator hs).comp measurable_fst)).lintegral_prod_right'
  have h1 : (∫⁻ x, (fun x ↦ ENNReal.ofReal (gibbsDensity U x)) x *
        (malaKernel U gradU η x) s ∂volume) =
      ∫⁻ x, ((∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 y ∂volume) +
        ∫⁻ y, malaRejectDensity U gradU η x y * s.indicator 1 x ∂volume) ∂volume :=
    lintegral_congr_ae (Filter.Eventually.of_forall hsplit)
  have h2 := lintegral_add_left (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hmeas_g
    (fun x ↦ ∫⁻ y, malaRejectDensity U gradU η x y * s.indicator 1 x ∂volume)
  have h4 := (lintegral_add_left (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hmeas_gx
    (fun x ↦ ∫⁻ y, malaRejectDensity U gradU η x y * s.indicator 1 x ∂volume)).symm
  have h5 : (∫⁻ x, (∫⁻ y, malaJointDensity U gradU η x y * s.indicator 1 x ∂volume) +
        ∫⁻ y, malaRejectDensity U gradU η x y * s.indicator 1 x ∂volume ∂volume) =
      ∫⁻ x, ENNReal.ofReal (gibbsDensity U x) * s.indicator 1 x ∂volume := by
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hm_g_x : Measurable (fun y ↦ malaJointDensity U gradU η x y * s.indicator 1 x) :=
      (hg_meas.comp measurable_prodMk_left).mul measurable_const
    have hcont_q_x : Continuous (fun y ↦ malaProposalDensity gradU η x y) := by
      unfold malaProposalDensity
      fun_prop
    have hm_q_x : Measurable (fun y ↦ ENNReal.ofReal (malaProposalDensity gradU η x y)) :=
      ENNReal.measurable_ofReal.comp hcont_q_x.measurable
    exact malaKernel_invariant_combine hU hη hm_g_x hm_q_x
  have hm_ind : Measurable (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hs
  have h6 : (∫⁻ x, ENNReal.ofReal (gibbsDensity U x) * s.indicator 1 x ∂volume) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (gibbsDensity U x)) s := by
    have hind_eq : (fun x ↦ ENNReal.ofReal (gibbsDensity U x) * s.indicator 1 x) =
        ((fun x ↦ ENNReal.ofReal (gibbsDensity U x)) * s.indicator 1) := rfl
    rw [hind_eq, ← lintegral_withDensity_eq_lintegral_mul volume hp_meas hm_ind,
      lintegral_indicator_one hs]
  simp only [Pi.mul_apply]
  rw [h1, h2, hswap, h4, h5, h6]

end MalaKernel

section MalaPeanoBound

variable {d : ℕ}

/-- Peano trapezoidal log-acceptance ratio bound for `C^{2,1}` strongly convex smooth
potentials. -/
lemma malaLogRatio_abs_le
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {m L M_H : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (hH : IsHessianLipschitz gradU hessU M_H)
    {η : ℝ} (hη : 0 < η) (x y : EuclideanSpace ℝ (Fin d)) :
    |malaLogRatio U gradU η x y| ≤
      (1 / 2) * M_H * ‖y - x‖ ^ 3 +
        (η / 4) * (L * ‖y - x‖) * (2 * ‖gradU x‖ + L * ‖y - x‖) := by
  let v := y - x
  have hv_sq : ‖y - x + η • gradU x‖ ^ 2 - ‖x - y + η • gradU y‖ ^ 2 =
      2 * η * inner ℝ (gradU x + gradU y) v +
        η ^ 2 * (‖gradU x‖ ^ 2 - ‖gradU y‖ ^ 2) := by
    have h1 : y - x + η • gradU x = v + η • gradU x := rfl
    have h2 : x - y + η • gradU y = -v + η • gradU y := by dsimp [v]; abel
    rw [h1, h2, norm_add_sq_real, norm_add_sq_real, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg hη.le]
    simp only [inner_neg_left, inner_smul_right, real_inner_comm v, inner_add_right]
    ring
  have hlog_eq : malaLogRatio U gradU η x y =
      ((1 / 2) * inner ℝ (gradU x + gradU y) v - (U y - U x)) +
        (η / 4) * (‖gradU x‖ ^ 2 - ‖gradU y‖ ^ 2) := by
    dsimp [malaLogRatio]
    rw [hv_sq]
    field_simp [hη.ne']
    ring
  have hftc : U y - U x = ∫ t in (0 : ℝ)..1, inner ℝ (gradU (x + t • v)) v := by
    simpa [v] using hU.sub_eq_integral x y
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (gradU (x + t • v)) v
  let φ' : ℝ → ℝ := fun t ↦ inner ℝ ((hessU (x + t • v)) v) v
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hgrad_d : HasDerivAt (fun s : ℝ ↦ gradU (x + s • v))
        ((hessU (x + t • v)) v) t :=
      (hH.hasFDeriv (x + t • v)).comp_hasDerivAt t hline
    have hinner : HasDerivAt (fun s : ℝ ↦ (innerSL ℝ v) (gradU (x + s • v)))
        ((innerSL ℝ v) ((hessU (x + t • v)) v)) t :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hgrad_d
    convert hinner using 1
    · funext s; simp only [φ, coe_innerSL_apply]; exact real_inner_comm _ _
    · simp only [φ', coe_innerSL_apply]; exact real_inner_comm _ _
  have hu_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  have hφ'_cont : Continuous φ' := by
    have hcont_g : Continuous (fun t : ℝ ↦ gradU (x + t • v)) :=
      (continuous_grad_of_sc hU).comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcont_h : Continuous (fun t : ℝ ↦ (hessU (x + t • v)) v) :=
      (hH.continuous_hessU.comp (continuous_const.add
        (continuous_id.smul continuous_const))).clm_apply continuous_const
    exact hcont_h.inner continuous_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hu_deriv t) (fun t _ ↦ hφ_deriv t)
    (continuous_const.intervalIntegrable 0 1) (hφ'_cont.intervalIntegrable 0 1)
  have htrap : (1 / 2) * inner ℝ (gradU x + gradU y) v - (U y - U x) =
      ∫ t in (0 : ℝ)..1, (t - 1 / 2) * φ' t := by
    rw [hftc]
    have hφ0 : φ 0 = inner ℝ (gradU x) v := by simp [φ]
    have hφ1 : φ 1 = inner ℝ (gradU y) v := by simp [φ, v]
    have hval : (1 - (1 / 2 : ℝ)) * φ 1 - (0 - 1 / 2) * φ 0 -
        ∫ t in (0 : ℝ)..1, (1 : ℝ) * φ t =
        (1 / 2) * inner ℝ (gradU x + gradU y) v -
          ∫ t in (0 : ℝ)..1, inner ℝ (gradU (x + t • v)) v := by
      simp only [one_mul, hφ0, hφ1, φ, inner_add_left]
      ring
    rw [← hval, ← hibp]
  have hzero_mean : ∫ t in (0 : ℝ)..1, (t - 1 / 2) * inner ℝ ((hessU x) v) v = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hint : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) =
        (∫ t in (0 : ℝ)..1, t) - ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
    rw [hint]
    simp
  have hpeano : (1 / 2) * inner ℝ (gradU x + gradU y) v - (U y - U x) =
      ∫ t in (0 : ℝ)..1, (t - 1 / 2) * inner ℝ ((hessU (x + t • v) - hessU x) v) v := by
    have hsub_int : (∫ t in (0 : ℝ)..1, (t - 1 / 2) * φ' t) -
          ∫ t in (0 : ℝ)..1, (t - 1 / 2) * inner ℝ ((hessU x) v) v =
        ∫ t in (0 : ℝ)..1,
          ((t - 1 / 2) * φ' t - (t - 1 / 2) * inner ℝ ((hessU x) v) v) :=
      (intervalIntegral.integral_sub
        (f := fun t ↦ (t - 1 / 2) * φ' t)
        (g := fun t ↦ (t - 1 / 2) * inner ℝ ((hessU x) v) v)
        (((continuous_id.sub continuous_const).mul hφ'_cont).intervalIntegrable 0 1)
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable 0 1)).symm
    have hpt_eq : (fun t : ℝ ↦ (t - 1 / 2) * φ' t - (t - 1 / 2) * inner ℝ ((hessU x) v) v) =
        fun t ↦ (t - 1 / 2) * inner ℝ ((hessU (x + t • v) - hessU x) v) v := by
      funext t
      simp only [φ', sub_apply, inner_sub_left]
      ring
    rw [htrap, ← sub_zero (∫ t in (0 : ℝ)..1, (t - 1 / 2) * φ' t)]
    conv_lhs =>
      arg 2
      rw [← hzero_mean]
    rw [hsub_int, hpt_eq]
  have hpeano_abs : |(1 / 2) * inner ℝ (gradU x + gradU y) v - (U y - U x)| ≤
      (1 / 2) * M_H * ‖v‖ ^ 3 := by
    rw [hpeano, ← Real.norm_eq_abs]
    have hpt (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖(t - 1 / 2) * inner ℝ ((hessU (x + t • v) - hessU x) v) v‖ ≤
          (1 / 2) * M_H * ‖v‖ ^ 3 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht01 : 0 ≤ t ∧ t ≤ 1 := ⟨ht.1.le, ht.2⟩
      have hhalf : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hlin : ‖(hessU (x + t • v) - hessU x) v‖ ≤ M_H * (t * ‖v‖) * ‖v‖ := by
        calc ‖(hessU (x + t • v) - hessU x) v‖
            ≤ ‖hessU (x + t • v) - hessU x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M_H * ‖(x + t • v) - x‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hH.lipschitz _ _) (norm_nonneg _)
          _ = M_H * (t * ‖v‖) * ‖v‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht01.1]
      have hinner : |inner ℝ ((hessU (x + t • v) - hessU x) v) v| ≤
          M_H * ‖v‖ ^ 3 := by
        have h1 : |inner ℝ ((hessU (x + t • v) - hessU x) v) v| ≤
            ‖(hessU (x + t • v) - hessU x) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        have h2 : M_H * (t * ‖v‖) * ‖v‖ * ‖v‖ ≤ M_H * (1 * ‖v‖) * ‖v‖ * ‖v‖ := by
          have hM0 := hH.hM_nonneg
          gcongr
          exact ht01.2
        calc |inner ℝ ((hessU (x + t • v) - hessU x) v) v|
            ≤ (M_H * (t * ‖v‖) * ‖v‖) * ‖v‖ :=
              h1.trans (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
          _ ≤ M_H * (1 * ‖v‖) * ‖v‖ * ‖v‖ := h2
          _ = M_H * ‖v‖ ^ 3 := by ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |t - 1 / 2| * |inner ℝ ((hessU (x + t • v) - hessU x) v) v|
          ≤ (1 / 2) * (M_H * ‖v‖ ^ 3) := by
            exact mul_le_mul hhalf hinner (abs_nonneg _) (by positivity)
        _ = (1 / 2) * M_H * ‖v‖ ^ 3 := by ring
    calc ‖∫ t in (0 : ℝ)..1, (t - 1 / 2) * inner ℝ ((hessU (x + t • v) - hessU x) v) v‖
        ≤ ((1 / 2) * M_H * ‖v‖ ^ 3) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = (1 / 2) * M_H * ‖v‖ ^ 3 := by norm_num
  have hgrad_diff_abs : |(η / 4) * (‖gradU x‖ ^ 2 - ‖gradU y‖ ^ 2)| ≤
      (η / 4) * (L * ‖v‖) * (2 * ‖gradU x‖ + L * ‖v‖) := by
    have hL0 := hU.hL_pos
    have hsq : ‖gradU x‖ ^ 2 - ‖gradU y‖ ^ 2 =
        (‖gradU x‖ - ‖gradU y‖) * (‖gradU x‖ + ‖gradU y‖) := by ring
    have hsub : |‖gradU x‖ - ‖gradU y‖| ≤ L * ‖v‖ := by
      have htri := abs_norm_sub_norm_le (gradU x) (gradU y)
      have hlip : ‖gradU x - gradU y‖ ≤ L * ‖v‖ := by
        simpa [v, norm_sub_rev] using hU.lip x y
      exact htri.trans hlip
    have hsum : ‖gradU x‖ + ‖gradU y‖ ≤ 2 * ‖gradU x‖ + L * ‖v‖ := by
      have h1 : ‖gradU y‖ ≤ ‖gradU x‖ + ‖gradU y - gradU x‖ := by
        calc ‖gradU y‖ = ‖gradU x + (gradU y - gradU x)‖ := by congr 1; abel
          _ ≤ ‖gradU x‖ + ‖gradU y - gradU x‖ := norm_add_le _ _
      have h2 : ‖gradU y - gradU x‖ ≤ L * ‖v‖ := hU.lip y x
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < η / 4), hsq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (η / 4) * (|‖gradU x‖ - ‖gradU y‖| * (‖gradU x‖ + ‖gradU y‖))
        ≤ (η / 4) * ((L * ‖v‖) * (2 * ‖gradU x‖ + L * ‖v‖)) := by gcongr
      _ = (η / 4) * (L * ‖v‖) * (2 * ‖gradU x‖ + L * ‖v‖) := by ring
  calc |malaLogRatio U gradU η x y|
      ≤ |(1 / 2) * inner ℝ (gradU x + gradU y) v - (U y - U x)| +
          |(η / 4) * (‖gradU x‖ ^ 2 - ‖gradU y‖ ^ 2)| := by
        rw [hlog_eq]; exact abs_add_le _ _
    _ ≤ (1 / 2) * M_H * ‖y - x‖ ^ 3 +
          (η / 4) * (L * ‖y - x‖) * (2 * ‖gradU x‖ + L * ‖y - x‖) :=
        add_le_add hpeano_abs hgrad_diff_abs

private lemma one_sub_min_one_exp_le_abs (Δ : ℝ) : 1 - min 1 (Real.exp Δ) ≤ |Δ| := by
  by_cases h : 0 ≤ Δ
  · have he : 1 ≤ Real.exp Δ := Real.one_le_exp h
    rw [min_eq_left he, sub_self]
    exact abs_nonneg Δ
  · push Not at h
    have he : Real.exp Δ ≤ 1 := Real.exp_le_one_iff.mpr h.le
    rw [min_eq_right he, abs_of_neg h]
    linarith [Real.add_one_le_exp Δ]

private lemma polynomial_two_var_integrable
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m L : ℝ} (hU : IsStronglyConvexSmooth U gradU m L) (k₁ k₂ : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ k₁ * ‖p.2‖ ^ k₂)
      ((gibbsMeasure U hU).toProbabilityMeasure.toMeasure.prod (stdNormalVec d : Measure _)) := by
  have hi1 := gibbsMeasure_norm_pow_integrable U hU k₁
  have hi2 := stdNormalVec_norm_pow_integrable d k₂
  exact Integrable.mul_prod hi1 hi2

lemma stdNormalVec_edist_sq_lt_top (d : ℕ) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), edist (id z) (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ)
      ∂(stdNormalVec d : Measure _) < ∞ := by
  have h : (∫⁻ z : EuclideanSpace ℝ (Fin d),
      edist (id z) (0 : EuclideanSpace ℝ (Fin d)) ^ (2 : ℝ) ∂(stdNormalVec d : Measure _)) =
      ENNReal.ofReal d := stdNormalVec_lintegral_edist_sq d
  rw [h]
  exact ENNReal.ofReal_lt_top

private lemma mala_reject_step_sq_le
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {m L M_H : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (hH : IsHessianLipschitz gradU hessU M_H)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (x z : EuclideanSpace ℝ (Fin d)) :
    let c₀ : ℝ := ‖gradU 0‖ / Real.sqrt L
    let c₁ : ℝ := Real.sqrt L
    let c₂ : ℝ := Real.sqrt 2
    let r : ℝ := c₀ + c₁ * ‖x‖ + c₂ * ‖z‖
    let poly_xz : ℝ := ((1 / 2) * M_H * r ^ 3 +
      (1 / 4) * L * r * (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r)) * r ^ 2
    let y := langevinStep η gradU x z
    (1 - malaAccept U gradU η x y) * ‖y - x‖ ^ 2 ≤ poly_xz * (η ^ 2 * Real.sqrt η) := by
  intro c₀ c₁ c₂ r poly_xz y
  have hL0 := hU.hL_pos
  have hM0 := hH.hM_nonneg
  have hr0 : 0 ≤ r := by dsimp [r, c₀, c₁, c₂]; positivity
  have hsqrt_le : Real.sqrt η ≤ 1 / Real.sqrt L := by
    calc Real.sqrt η ≤ Real.sqrt (1 / L) := Real.sqrt_le_sqrt hηL
      _ = 1 / Real.sqrt L := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hη_le : η ≤ Real.sqrt η / Real.sqrt L := by
    calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη0.le).symm
      _ ≤ Real.sqrt η * (1 / Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = Real.sqrt η / Real.sqrt L := by ring
  have hg_x : ‖gradU x‖ ≤ ‖gradU 0‖ + L * ‖x‖ := by
    have h1 : ‖gradU x - gradU 0‖ ≤ L * ‖x‖ := by simpa [sub_zero] using hU.lip x 0
    linarith [norm_sub_norm_le (gradU x) (gradU 0)]
  have hL_sq : L / Real.sqrt L = Real.sqrt L := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hL0).ne', Real.mul_self_sqrt hL0.le]
  have hc01 : (1 / Real.sqrt L) * (‖gradU 0‖ + L * ‖x‖) = c₀ + c₁ * ‖x‖ := by
    dsimp [c₀, c₁]
    calc (1 / Real.sqrt L) * (‖gradU 0‖ + L * ‖x‖)
        = ‖gradU 0‖ / Real.sqrt L + (L / Real.sqrt L) * ‖x‖ := by ring
      _ = ‖gradU 0‖ / Real.sqrt L + Real.sqrt L * ‖x‖ := by rw [hL_sq]
  have hv_norm : ‖y - x‖ ≤ Real.sqrt η * r := by
    have hv_eq : y - x = -(η • gradU x) + Real.sqrt (2 * η) • z := by
      dsimp only [y, langevinStep, gradientStep]
      abel
    have hsqrt2η : Real.sqrt (2 * η) = c₂ * Real.sqrt η := by
      dsimp [c₂]; exact Real.sqrt_mul zero_le_two η
    calc ‖y - x‖
        ≤ ‖-(η • gradU x)‖ + ‖Real.sqrt (2 * η) • z‖ := by
          rw [hv_eq]; exact norm_add_le _ _
      _ = η * ‖gradU x‖ + Real.sqrt (2 * η) * ‖z‖ := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hη0.le,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (Real.sqrt η / Real.sqrt L) * (‖gradU 0‖ + L * ‖x‖) + (c₂ * Real.sqrt η) * ‖z‖ := by
          rw [hsqrt2η]; gcongr
      _ = Real.sqrt η * ((1 / Real.sqrt L) * (‖gradU 0‖ + L * ‖x‖) + c₂ * ‖z‖) := by ring
      _ = Real.sqrt η * r := by rw [hc01]
  have hsq_le : ‖y - x‖ ^ 2 ≤ r ^ 2 * η := by
    calc ‖y - x‖ ^ 2
        ≤ (Real.sqrt η * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      _ = r ^ 2 * (Real.sqrt η) ^ 2 := by ring
      _ = r ^ 2 * η := by rw [Real.sq_sqrt hη0.le]
  have hcube_le : ‖y - x‖ ^ 3 ≤ r ^ 3 * (η * Real.sqrt η) := by
    calc ‖y - x‖ ^ 3
        ≤ (Real.sqrt η * r) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 3
      _ = r ^ 3 * ((Real.sqrt η) ^ 2 * Real.sqrt η) := by ring
      _ = r ^ 3 * (η * Real.sqrt η) := by rw [Real.sq_sqrt hη0.le]
  have h1 : 2 * ‖gradU x‖ + L * ‖y - x‖ ≤
      2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r := by
    have hLsqrt : L * (Real.sqrt η * r) ≤ (L / Real.sqrt L) * r := by
      calc L * (Real.sqrt η * r)
          ≤ L * ((1 / Real.sqrt L) * r) := by gcongr
        _ = (L / Real.sqrt L) * r := by ring
    have hLy : L * ‖y - x‖ ≤ (L / Real.sqrt L) * r :=
      (mul_le_mul_of_nonneg_left hv_norm hL0.le).trans hLsqrt
    linarith [hg_x]
  have hterm2 : (η / 4) * (L * ‖y - x‖) * (2 * ‖gradU x‖ + L * ‖y - x‖) ≤
      (1 / 4) * L * r * (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r) *
        (η * Real.sqrt η) := by
    have hLy_pos : ‖y - x‖ ≤ Real.sqrt η * r := hv_norm
    calc (η / 4) * (L * ‖y - x‖) * (2 * ‖gradU x‖ + L * ‖y - x‖)
        ≤ (η / 4) * (L * (Real.sqrt η * r)) *
            (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r) := by gcongr
      _ = _ := by ring
  have hlog_le : |malaLogRatio U gradU η x y| ≤
      ((1 / 2) * M_H * r ^ 3 +
        (1 / 4) * L * r * (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r)) *
          (η * Real.sqrt η) := by
    have hpeano := malaLogRatio_abs_le hU hH hη0 x y
    calc |malaLogRatio U gradU η x y|
        ≤ (1 / 2) * M_H * ‖y - x‖ ^ 3 +
            (η / 4) * (L * ‖y - x‖) * (2 * ‖gradU x‖ + L * ‖y - x‖) := hpeano
      _ ≤ (1 / 2) * M_H * (r ^ 3 * (η * Real.sqrt η)) +
            (1 / 4) * L * r * (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r) *
              (η * Real.sqrt η) := add_le_add (by gcongr) hterm2
      _ = _ := by ring
  have h1mα : 1 - malaAccept U gradU η x y ≤ |malaLogRatio U gradU η x y| :=
    one_sub_min_one_exp_le_abs _
  calc (1 - malaAccept U gradU η x y) * ‖y - x‖ ^ 2
      ≤ |malaLogRatio U gradU η x y| * ‖y - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1mα (sq_nonneg _)
    _ ≤ (((1 / 2) * M_H * r ^ 3 +
          (1 / 4) * L * r * (2 * (‖gradU 0‖ + L * ‖x‖) + L / Real.sqrt L * r)) *
            (η * Real.sqrt η)) * (r ^ 2 * η) := by gcongr
    _ = poly_xz * (η ^ 2 * Real.sqrt η) := by dsimp [poly_xz]; ring

/-- **One-step `O(η^(5/4))` closeness of ULA and `gibbsMeasure U` for `C^{2,1}` potentials.**
Under `IsStronglyConvexSmooth U gradU m L` and `IsHessianLipschitz gradU hessU M_H`, there is
a constant `C ≥ 0` independent of `η ∈ (0, 1 / L]` such that one ULA step from `π_U` stays
within `W₂`-distance `C * η * √(√η)` of `π_U`. -/
theorem ula_gibbsMeasure_oneStep_dist_le [Fact ((1 : ℝ) ≤ 2)]
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessU : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {m L M_H : ℝ} (hU : IsStronglyConvexSmooth U gradU m L)
    (hH : IsHessianLipschitz gradU hessU M_H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L),
      let K := ProbabilityTheory.Kernel.randomMap (stdNormalVec d)
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU p.1 p.2)
      let _ : ProbabilityTheory.IsMarkovKernel K :=
        ProbabilityTheory.Kernel.isMarkovKernel_randomMap _
          (measurable_ulaMap hU η measurable_id)
      dist (⟨(ProbabilityTheory.Kernel.probabilityPush K)^[1]
          (gibbsMeasure U hU).toProbabilityMeasure,
          ula_iterate_finiteMoment hU hη0 hηL (stdNormalVec d) id measurable_id
            (stdNormalVec_edist_sq_lt_top d) (gibbsMeasure U hU) 1⟩ :
          WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)))
        (gibbsMeasure U hU) ≤ C * η * Real.sqrt (Real.sqrt η) := by
  have hL0 := hU.hL_pos
  have hM0 := hH.hM_nonneg
  let c₀ : ℝ := ‖gradU 0‖ / Real.sqrt L
  let c₁ : ℝ := Real.sqrt L
  let c₂ : ℝ := Real.sqrt 2
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  let poly : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ((1 / 2) * M_H * (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖) ^ 3 +
      (1 / 4) * L * (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖) *
        (2 * (‖gradU 0‖ + L * ‖p.1‖) + L / Real.sqrt L * (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖))) *
      (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖) ^ 2
  have hpoly_nn (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : 0 ≤ poly p := by
    dsimp [poly]
    positivity
  let μprod : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (gibbsMeasure U hU).toProbabilityMeasure.toMeasure.prod (stdNormalVec d : Measure _)
  have hpoly_int : Integrable poly μprod := by
    let S : ℝ := c₀ + c₁ + c₂
    let K0 : ℝ := ((1 / 2) * M_H * S ^ 3 +
      (1 / 4) * L * S * (2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S)) * S ^ 2
    have hS0 : 0 ≤ S := by positivity
    have hK0 : 0 ≤ K0 := by positivity
    have hint_dom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K0 * (1 + ‖p.1‖ ^ 5 + ‖p.2‖ ^ 5)) μprod := by
      have h0 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ)) μprod := integrable_const _
      have h1 := polynomial_two_var_integrable hU 5 0
      have h2 := polynomial_two_var_integrable hU 0 5
      simp only [pow_zero, mul_one, one_mul] at h1 h2
      exact ((h0.add h1).add h2).const_mul K0
    have hm_meas : AEStronglyMeasurable poly μprod := by
      dsimp [poly]
      fun_prop
    refine hint_dom.mono hm_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    let r : ℝ := max 1 (max ‖p.1‖ ‖p.2‖)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hp1_r : ‖p.1‖ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hp2_r : ‖p.2‖ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hlin_r : c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖ ≤ S * r := by
      dsimp [S]
      nlinarith [hc₀, hc₁, hc₂]
    have hgrad_r : 2 * (‖gradU 0‖ + L * ‖p.1‖) +
        L / Real.sqrt L * (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖) ≤
        (2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) * r := by
      have hLsqrt : 0 ≤ L / Real.sqrt L := by positivity
      have hterm1 : 2 * (‖gradU 0‖ + L * ‖p.1‖) ≤ 2 * (‖gradU 0‖ + L) * r := by
        nlinarith [norm_nonneg (gradU 0)]
      have hterm2 : L / Real.sqrt L * (c₀ + c₁ * ‖p.1‖ + c₂ * ‖p.2‖) ≤
          (L / Real.sqrt L * S) * r := by
        nlinarith
      linarith
    have hr23 : r ^ 2 ≤ r ^ 3 := by nlinarith
    have hr5 : r ^ 5 ≤ 1 + ‖p.1‖ ^ 5 + ‖p.2‖ ^ 5 := by
      dsimp [r]
      rcases max_choice 1 (max ‖p.1‖ ‖p.2‖) with h1 | h2
      · rw [h1, one_pow]
        linarith [pow_nonneg (norm_nonneg p.1) 5, pow_nonneg (norm_nonneg p.2) 5]
      · rw [h2]
        rcases max_choice ‖p.1‖ ‖p.2‖ with hxy | hxy <;> rw [hxy]
        · linarith [pow_nonneg (norm_nonneg p.2) 5]
        · linarith [pow_nonneg (norm_nonneg p.1) 5]
    rw [Real.norm_of_nonneg (hpoly_nn p),
      Real.norm_of_nonneg (mul_nonneg hK0 (by positivity))]
    calc poly p
        ≤ ((1 / 2) * M_H * (S * r) ^ 3 +
            (1 / 4) * L * (S * r) *
              ((2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) * r)) * (S * r) ^ 2 := by
          dsimp [poly]
          gcongr
      _ ≤ ((1 / 2) * M_H * (S ^ 3 * r ^ 3) +
            (1 / 4) * L * S * (2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) * r ^ 3) *
            (S ^ 2 * r ^ 2) := by
          have h1 : (S * r) ^ 3 = S ^ 3 * r ^ 3 := by ring
          have h2 : (1 / 4) * L * (S * r) *
              ((2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) * r) =
              (1 / 4) * L * S * (2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) * r ^ 2 := by
            ring
          have h3 : (S * r) ^ 2 = S ^ 2 * r ^ 2 := by ring
          rw [h1, h2, h3]
          have hcoeff_nn : 0 ≤ (1 / 4) * L * S *
              (2 * (‖gradU 0‖ + L) + (L / Real.sqrt L) * S) := by positivity
          gcongr
      _ = K0 * r ^ 5 := by dsimp [K0]; ring
      _ ≤ K0 * (1 + ‖p.1‖ ^ 5 + ‖p.2‖ ^ 5) := mul_le_mul_of_nonneg_left hr5 hK0
  let Csq : ℝ := ∫ p, poly p ∂μprod
  have hCsq_nn : 0 ≤ Csq := integral_nonneg hpoly_nn
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, fun {η} hη0 hηL ↦ ?_⟩
  intro K _
  let μ₁ : WassersteinPProbability 2 (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨(ProbabilityTheory.Kernel.probabilityPush K)^[1]
        (gibbsMeasure U hU).toProbabilityMeasure,
      ula_iterate_finiteMoment hU hη0 hηL (stdNormalVec d) id measurable_id
        (stdNormalVec_edist_sq_lt_top d) (gibbsMeasure U hU) 1⟩
  let π₀ : Measure (EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    (gibbsMeasure U hU).toProbabilityMeasure.toMeasure.prod
      ((stdNormalVec d).toMeasure.prod (unitUniform : Measure ℝ))
  let φ : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (langevinStep η gradU p.1 p.2.1, malaStep U gradU η p)
  have hgrad_cont := continuous_grad_of_sc hU
  have hlang_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      langevinStep η gradU p.1 p.2.1) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        p.1 - η • gradU p.1 + Real.sqrt (2 * η) • p.2.1) :=
      (continuous_fst.sub (continuous_const_smul η |>.comp (hgrad_cont.comp continuous_fst))).add
        (continuous_const_smul _ |>.comp (continuous_fst.comp continuous_snd))
    exact hcont.measurable
  have hmala_meas := measurable_malaStep hU η
  have hφ_meas : Measurable φ := hlang_meas.prodMk hmala_meas
  let π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := π₀.map φ
  have hfst : Measure.map Prod.fst π = (μ₁.toProbabilityMeasure : Measure _) := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs,
      show (π : Measure _) (Prod.fst ⁻¹' s) = π₀ (φ ⁻¹' (Prod.fst ⁻¹' s)) from
        Measure.map_apply hφ_meas (hs.preimage measurable_fst)]
    have hpre_eq : φ ⁻¹' (Prod.fst ⁻¹' s) =
        (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          langevinStep η gradU p.1 p.2.1) ⁻¹' s := rfl
    dsimp only [π₀]
    have hprod_meas1 : Measurable (((fun p : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ langevinStep η gradU p.1 p.2.1) ⁻¹' s).indicator
        (1 : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hs.preimage hlang_meas)
    rw [hpre_eq, ← lintegral_indicator_one (hs.preimage hlang_meas),
      lintegral_prod _ hprod_meas1.aemeasurable]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ q : EuclideanSpace ℝ (Fin d) × ℝ,
            (s.indicator 1) (langevinStep η gradU x q.1)
            ∂((stdNormalVec d).toMeasure.prod (unitUniform : Measure ℝ))) =
          (K x) s := by
      have hm_q : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (s.indicator 1) (langevinStep η gradU x q.1)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
          (hlang_meas.comp measurable_prodMk_left)
      rw [lintegral_prod _ hm_q.aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
      have hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU p.1 p.2) := by
        simpa using measurable_ulaMap hU η measurable_id
      have hx_lang : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          langevinStep η gradU x z) :=
        hK_meas.comp measurable_prodMk_left
      have hK_eq : K = ProbabilityTheory.Kernel.randomMap (stdNormalVec d)
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            langevinStep η gradU p.1 p.2) := rfl
      rw [hK_eq, ProbabilityTheory.Kernel.randomMap_apply (stdNormalVec d) hK_meas,
        Measure.map_apply hx_lang hs, ← lintegral_indicator_one (hs.preimage hx_lang)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : langevinStep η gradU x z ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    have hpre_ind (p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ)) :
        ((fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          langevinStep η gradU p.1 p.2.1) ⁻¹' s).indicator
          (1 : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞) p =
          (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞))
            (langevinStep η gradU p.1 p.2.1) := by
      by_cases hp : langevinStep η gradU p.1 p.2.1 ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
    simp_rw [hpre_ind, hinner]
    change _ = (K ∘ₘ (gibbsMeasure U hU).toProbabilityMeasure) s
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
  have hsnd : Measure.map Prod.snd π =
      ((gibbsMeasure U hU).toProbabilityMeasure : Measure _) := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs,
      show (π : Measure _) (Prod.snd ⁻¹' s) = π₀ (φ ⁻¹' (Prod.snd ⁻¹' s)) from
        Measure.map_apply hφ_meas (hs.preimage measurable_snd)]
    have hpre_eq : φ ⁻¹' (Prod.snd ⁻¹' s) = malaStep U gradU η ⁻¹' s := rfl
    dsimp only [π₀]
    have hprod_meas2 : Measurable ((malaStep U gradU η ⁻¹' s).indicator
        (1 : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hs.preimage hmala_meas)
    rw [hpre_eq, ← lintegral_indicator_one (hs.preimage hmala_meas),
      lintegral_prod _ hprod_meas2.aemeasurable]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ q : EuclideanSpace ℝ (Fin d) × ℝ,
            (s.indicator 1) (malaStep U gradU η (x, q))
            ∂((stdNormalVec d).toMeasure.prod (unitUniform : Measure ℝ))) =
          (malaKernel U gradU η x) s := by
      change (∫⁻ q, (s.indicator 1) (malaStep U gradU η (x, q)) ∂(malaNoise d : Measure _)) = _
      have hfun : (fun ξ ↦ malaStep U gradU η (x, ξ)) = malaStep U gradU η ∘ Prod.mk x := rfl
      rw [malaKernel, ProbabilityTheory.Kernel.randomMap_apply (malaNoise d) hmala_meas,
        hfun, Measure.map_apply (hmala_meas.comp measurable_prodMk_left) hs,
        ← lintegral_indicator_one (hs.preimage (hmala_meas.comp measurable_prodMk_left))]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      by_cases hq : malaStep U gradU η (x, q) ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hq]
    have hpre_ind (p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ)) :
        (malaStep U gradU η ⁻¹' s).indicator
          (1 : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞) p =
          (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) (malaStep U gradU η p) := by
      by_cases hp : malaStep U gradU η p ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
    simp_rw [hpre_ind, hinner]
    have hinv := malaKernel_invariant_gibbsMeasure hU hη0
    change ∫⁻ x, (malaKernel U gradU η x) s ∂(gibbsMeasure U hU).toProbabilityMeasure = _
    rw [← Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _)]
    exact congrArg (fun m : Measure _ ↦ m s) hinv
  have hcp : IsCoupling π (μ₁.toProbabilityMeasure : Measure _)
      ((gibbsMeasure U hU).toProbabilityMeasure : Measure _) := ⟨hfst, hsnd⟩
  have hcost_le : wassersteinPCost 2
      (μ₁.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
      ((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (Csq * (η ^ 2 * Real.sqrt η)) := by
    have hbound_pt (x z : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ u : ℝ, edist (langevinStep η gradU x z) (malaStep U gradU η (x, (z, u))) ^ (2 : ℝ)
            ∂(unitUniform : Measure ℝ)) ≤
          ENNReal.ofReal (poly (x, z) * (η ^ 2 * Real.sqrt η)) := by
      let y := langevinStep η gradU x z
      let α := malaAccept U gradU η x y
      have hα0 : 0 ≤ α := malaAccept_nonneg U gradU η x y
      have hα1 : α ≤ 1 := malaAccept_le_one U gradU η x y
      have hsplit (u : ℝ) :
          edist y (malaStep U gradU η (x, (z, u))) ^ (2 : ℝ) =
            ((Set.Iic α)ᶜ.indicator (1 : ℝ → ℝ≥0∞) u) * ENNReal.ofReal (‖y - x‖ ^ 2) := by
        by_cases hu : u ≤ α
        · have hmem : ¬ u ∈ (Set.Iic α)ᶜ := not_not.mpr hu
          have hstep : malaStep U gradU η (x, (z, u)) = y := by
            dsimp only [malaStep]
            split_ifs with h
            · rfl
            · exact absurd hu h
          rw [hstep, edist_self, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
            Set.indicator_of_notMem hmem, zero_mul]
        · have hmem : u ∈ (Set.Iic α)ᶜ := hu
          have hstep : malaStep U gradU η (x, (z, u)) = x := by
            dsimp only [malaStep]
            split_ifs with h
            · exact absurd h hu
            · rfl
          rw [hstep, Set.indicator_of_mem hmem, Pi.one_apply, one_mul, edist_dist, dist_eq_norm,
            ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hm_iic_c : Measurable ((Set.Iic α)ᶜ.indicator (1 : ℝ → ℝ≥0∞)) :=
        (measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Iic.compl
      rw [lintegral_congr_ae (Filter.Eventually.of_forall hsplit)]
      rw [lintegral_mul_const _ hm_iic_c,
        lintegral_indicator_one measurableSet_Iic.compl]
      change (unitUniform : Measure ℝ) {u : ℝ | ¬ u ≤ α} * ENNReal.ofReal (‖y - x‖ ^ 2) ≤ _
      rw [unitUniform_Ioi hα0 hα1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1)]
      exact ENNReal.ofReal_le_ofReal (mala_reject_step_sq_le hU hH hη0 hηL x z)
    calc wassersteinPCost 2
          (μ₁.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
          ((gibbsMeasure U hU).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂π := wassersteinPCost_le_lintegral hcp
      _ = ∫⁻ p, edist (φ p).1 (φ p).2 ^ (2 : ℝ) ∂π₀ :=
          MeasureTheory.lintegral_map (by fun_prop) hφ_meas
      _ = ∫⁻ x, ∫⁻ q, edist (φ (x, q)).1 (φ (x, q)).2 ^ (2 : ℝ)
            ∂((stdNormalVec d).toMeasure.prod (unitUniform : Measure ℝ))
            ∂(gibbsMeasure U hU).toProbabilityMeasure := by
          dsimp only [π₀]
          rw [lintegral_prod _ (by fun_prop)]
      _ = ∫⁻ x, ∫⁻ z, ∫⁻ u,
            edist (langevinStep η gradU x z) (malaStep U gradU η (x, (z, u))) ^ (2 : ℝ)
            ∂(unitUniform : Measure ℝ) ∂(stdNormalVec d : Measure _)
            ∂(gibbsMeasure U hU).toProbabilityMeasure := by
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          exact lintegral_prod _ (by fun_prop)
      _ ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (poly (x, z) * (η ^ 2 * Real.sqrt η))
            ∂(stdNormalVec d : Measure _) ∂(gibbsMeasure U hU).toProbabilityMeasure := by
          refine lintegral_mono fun x ↦ lintegral_mono fun z ↦ hbound_pt x z
      _ = ∫⁻ p, ENNReal.ofReal (poly p * (η ^ 2 * Real.sqrt η)) ∂μprod := by
          have hm_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (poly p * (η ^ 2 * Real.sqrt η))) :=
            ENNReal.measurable_ofReal.comp (by dsimp [poly]; fun_prop)
          dsimp only [μprod]
          rw [← lintegral_prod _ hm_prod.aemeasurable]
      _ = ENNReal.ofReal (∫ p, poly p * (η ^ 2 * Real.sqrt η) ∂μprod) :=
          (ofReal_integral_eq_lintegral_ofReal (hpoly_int.mul_const _)
            (Filter.Eventually.of_forall fun p ↦ mul_nonneg (hpoly_nn p) (by positivity))).symm
      _ = ENNReal.ofReal (Csq * (η ^ 2 * Real.sqrt η)) := by
          rw [integral_mul_const]
  have hdist_sq : dist μ₁ (gibbsMeasure U hU) ^ 2 ≤ Csq * (η ^ 2 * Real.sqrt η) := by
    rw [show dist μ₁ (gibbsMeasure U hU) ^ 2 = dist μ₁ (gibbsMeasure U hU) ^ (2 : ℝ) from
        (Real.rpow_two _).symm,
      WassersteinPProbability.dist_rpow_eq_cost]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg hCsq_nn (by positivity))] at hreal
  have hrhs_sq : Csq * (η ^ 2 * Real.sqrt η) =
      (Real.sqrt Csq * η * Real.sqrt (Real.sqrt η)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hCsq_nn, Real.sq_sqrt (Real.sqrt_nonneg η)]
    ring
  rw [hrhs_sq] at hdist_sq
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hdist_sq

end MalaPeanoBound

end OptimizationDynamics.Transport
