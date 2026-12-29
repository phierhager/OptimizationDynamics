/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.RieszThorinInterpolation
import OptimizationDynamics.Meta.Provenance

/-!
# Continuous Hausdorff–Young Inequality & Heisenberg–Pauli–Weyl Uncertainty Principle

Chaining `RieszThorinInterpolation.riesz_thorin_simple` directly with Mathlib's
`Real.fourierIntegral` (`e(-2π i ⟨x, ξ⟩)` convention), `Lp.fourierTransformₗᵢ`, and
`SchwartzMap` on an arbitrary finite-dimensional real inner product space `E`
(`d := Module.finrank ℝ E`):

1. **Continuous `L¹ → L^∞` & `L² → L²` Fourier Bounds**:
   - `fourier_l1_to_linfty`: `eLpNorm (𝓕 f) ⊤ volume ≤ eLpNorm f 1 volume` (exact constant `1`).
   - `fourier_eq_ae_L2`: `𝓕 f =ᵐ[volume] (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume)` for all
     `f ∈ L¹(E) ∩ L²(E)` (via Fubini + `ae_eq_of_integral_contDiff_smul_eq` +
     `HasCompactSupport.toSchwartzMap`).
   - `fourier_plancherel_eq`: exact equality `eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume`
     for all `f ∈ L¹(E) ∩ L²(E)`.

2. **Continuous `d`-D Hausdorff–Young Inequality (exact constant `1`)**:
   - `hausdorff_young_of_integrable`: for all `1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`, and all
     `f : E → ℂ` with `Integrable f volume`,
     `eLpNorm (𝓕 f) q volume ≤ eLpNorm f p volume`
     (via `T_R s := 𝓕 ((closedBall 0 R).indicator s)` fed into `riesz_thorin_simple`,
     then dominated convergence + Fatou as `R → ∞`).
   - `hausdorff_young_schwartz`: corollary for all `f : 𝓢(E, ℂ)`.

3. **`d`-D Heisenberg–Pauli–Weyl Uncertainty Principle & Exact Gaussian Saturation**:
   - `schwartz_dilation_ibp`: exact `d`-D virial / integration-by-parts identity
     `(Module.finrank ℝ E : ℝ) * ∫ x, ‖f x‖ ^ 2 = -2 * ∫ x, (fderiv ℝ f x x * conj (f x)).re`
     proved by differentiating `t ↦ ∫ ‖f (t • x)‖ ^ 2 = t ^ (-d) * ∫ ‖f‖ ^ 2` at `t = 1`.
   - `heisenberg_uncertainty_innerProduct`: for all `f : 𝓢(E, ℂ)`,
     `(Module.finrank ℝ E / (4 * Real.pi)) * ∫ x, ‖f x‖ ^ 2 ≤
       √(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * √(∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2)`.
   - `gaussian_heisenberg_eq`: exact self-duality `𝓕 g = g` and exact saturation for
     `g(x) = exp(-π ‖x‖²)` in ALL dimensions `d : ℕ`.

## References
* Existing keys in `docs/references.bib`: `brezis2011`, `evans2010`.
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Real SchwartzMap Set Topology
open scoped ENNReal NNReal ComplexConjugate ComplexInnerProductSpace RealInnerProductSpace

namespace OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung

open OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation

section FourierBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Continuous `L¹ → L^∞` Fourier bound** on any finite-dimensional real inner product space `E`
(exact constant `1` under Mathlib's `e(-2π i ⟨x, ξ⟩)` convention). -/
@[main_result, cite brezis2011 "Chapter 4 (L^1 → L^∞ Fourier bound)"]
theorem fourier_l1_to_linfty {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (𝓕 f) ⊤ volume ≤ eLpNorm f 1 volume := by
  by_cases hint : Integrable f volume
  · have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hint
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable, eLpNorm_one_eq_lintegral_enorm hf]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun ξ ↦ ?_)
    have hle : ‖𝓕 f ξ‖ ≤ ∫ x : E, ‖f x‖ := by
      calc ‖𝓕 f ξ‖ = ‖∫ x : E, 𝐞 (-⟪x, ξ⟫) • f x‖ := by rw [Real.fourier_eq]
        _ ≤ ∫ x : E, ‖𝐞 (-⟪x, ξ⟫) • f x‖ := norm_integral_le_integral_norm _
        _ = ∫ x : E, ‖f x‖ := by simp [Circle.smul_def]
    calc ‖𝓕 f ξ‖ₑ = ENNReal.ofReal ‖𝓕 f ξ‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫ x : E, ‖f x‖) := ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ x : E, ‖f x‖ₑ := ofReal_integral_norm_eq_lintegral_enorm hint
  · have hzero : 𝓕 f = 0 := funext fun ξ ↦ by
      rw [Real.fourier_eq]
      refine integral_undef fun h ↦ hint ?_
      have h_eq : (fun x : E ↦ ‖f x‖) = fun x : E ↦ ‖𝐞 (-⟪x, ξ⟫) • f x‖ :=
        funext fun _ ↦ by simp [Circle.smul_def]
      exact ⟨hf, by simpa [HasFiniteIntegral, h_eq] using h.hasFiniteIntegral⟩
    rw [hzero, eLpNorm_zero]; exact bot_le

/-- Fubini identity connecting `𝓕 f` (for `f ∈ L¹`) to `𝓕⁻ g` (for `g ∈ 𝓢(E, ℂ)`). -/
private lemma integral_conj_fourier_mul_schwartz {f : E → ℂ} (hf : Integrable f volume)
    (g : 𝓢(E, ℂ)) :
    ∫ ξ : E, conj (𝓕 f ξ) * g ξ = ∫ x : E, conj (f x) * 𝓕⁻ g x := by
  have hprod_int : Integrable (fun p : E × E ↦ 𝐞 ⟪p.2, p.1⟫ • (conj (f p.2) * g p.1))
      (volume.prod volume) := by
    refine (Integrable.mul_prod g.integrable.norm hf.norm).mono' ?_ (Eventually.of_forall ?_)
    · have hm_e : AEStronglyMeasurable (fun p : E × E ↦ (𝐞 ⟪p.2, p.1⟫ : ℂ))
          (volume.prod volume) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp continuous_swap))).aestronglyMeasurable
      have hm_f : AEStronglyMeasurable (fun p : E × E ↦ conj (f p.2)) (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_snd
      have hm_g : AEStronglyMeasurable (fun p : E × E ↦ g p.1) (volume.prod volume) :=
        g.continuous.aestronglyMeasurable.comp_fst
      exact hm_e.mul (hm_f.mul hm_g)
    · intro p
      simp [Circle.smul_def, mul_comm]
  have hL : ∀ ξ : E, conj (𝓕 f ξ) * g ξ = ∫ x : E, 𝐞 ⟪x, ξ⟫ • (conj (f x) * g ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul]
    have hconj_e : conj (𝐞 (-⟪x, ξ⟫) : ℂ) = (𝐞 ⟪x, ξ⟫ : ℂ) := by
      have : (𝐞 (-⟪x, ξ⟫) : ℂ) = (𝐞 ⟪x, ξ⟫)⁻¹ := by rw [AddChar.map_neg_eq_inv]
      rw [this, Circle.coe_inv_eq_conj, Complex.conj_conj]
    rw [hconj_e]; ring
  have hR : ∀ x : E, conj (f x) * 𝓕⁻ g x = ∫ ξ : E, 𝐞 ⟪x, ξ⟫ • (conj (f x) * g ξ) := fun x ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, real_inner_comm x ξ]; ring
  simp_rw [hL, hR]
  exact integral_integral_swap hprod_int

/-- For any `f ∈ L¹(E) ∩ L²(E)`, the pointwise Fourier integral `𝓕 f` agrees almost everywhere
with the unitary `L²` Fourier transform `𝓕 (hf₂.toLp f)`. -/
@[main_result, cite brezis2011 "Chapter 4 (Consistency of L^1 and L^2 Fourier transforms)"]
theorem fourier_eq_ae_L2 {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] ((𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) : E → ℂ) := by
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf₁
  have hloc₁ : LocallyIntegrable (fun ξ : E ↦ conj (𝓕 f ξ)) volume :=
    (Complex.continuous_conj.comp hcont).locallyIntegrable
  set U : Lp ℂ 2 volume := 𝓕 (hf₂.toLp f)
  have hloc₂ : LocallyIntegrable (fun ξ : E ↦ conj (U ξ)) volume := by
    have hmem : MemLp (fun ξ : E ↦ conj (U ξ)) 2 volume :=
      (Lp.memLp U).norm.mono'
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
        (Eventually.of_forall fun ξ ↦ by simp)
    exact hmem.locallyIntegrable (by norm_num)
  have hconj_eq : (fun ξ : E ↦ conj (𝓕 f ξ)) =ᵐ[volume] fun ξ : E ↦ conj (U ξ) :=
    ae_eq_of_integral_contDiff_smul_eq hloc₁ hloc₂ fun g hg_diff hg_supp ↦ by
      let gS : 𝓢(E, ℂ) :=
        (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hg_diff)
      have hgS_apply : ∀ ξ, gS ξ = (g ξ : ℂ) := fun _ ↦ rfl
      have hL : ∫ ξ : E, g ξ • conj (𝓕 f ξ) = ∫ ξ : E, conj (𝓕 f ξ) * gS ξ :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          change g ξ • conj (𝓕 f ξ) = conj (𝓕 f ξ) * (g ξ : ℂ)
          rw [Complex.real_smul, mul_comm])
      have hR : ∫ ξ : E, g ξ • conj (U ξ) = inner ℂ U (gS.toLp 2 volume) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [gS.coeFn_toLp 2 volume] with ξ hξ
        rw [RCLike.inner_apply, hξ, hgS_apply, Complex.real_smul]
      have hmid : ∫ x : E, conj (f x) * 𝓕⁻ gS x =
          inner ℂ (hf₂.toLp f) ((𝓕⁻ gS).toLp 2 volume) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf₂.coeFn_toLp, (𝓕⁻ gS).coeFn_toLp 2 volume] with x hx hgx
        rw [RCLike.inner_apply, hx, hgx, mul_comm]
      calc ∫ ξ : E, g ξ • conj (𝓕 f ξ)
          = ∫ ξ : E, conj (𝓕 f ξ) * gS ξ := hL
        _ = ∫ x : E, conj (f x) * 𝓕⁻ gS x := integral_conj_fourier_mul_schwartz hf₁ gS
        _ = inner ℂ (hf₂.toLp f) ((𝓕⁻ gS).toLp 2 volume) := hmid
        _ = inner ℂ (hf₂.toLp f) (𝓕⁻ (gS.toLp 2 volume)) := by
            rw [← SchwartzMap.toLp_fourierInv_eq]
        _ = inner ℂ U (gS.toLp 2 volume) := by
            have := Lp.inner_fourier_eq (hf₂.toLp f) (𝓕⁻ (gS.toLp 2 volume))
            rw [fourier_fourierInv_eq] at this; exact this.symm
        _ = ∫ ξ : E, g ξ • conj (U ξ) := hR.symm
  filter_upwards [hconj_eq] with ξ hξ
  simpa using congrArg conj hξ

/-- **Exact `L²` Plancherel equality** for all `f ∈ L¹(E) ∩ L²(E)`:
`eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume`. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)"]
theorem fourier_plancherel_eq {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  set U : Lp ℂ 2 volume := 𝓕 (hf₂.toLp f)
  have hL : eLpNorm (𝓕 f) 2 volume = eLpNorm (U : E → ℂ) 2 volume :=
    eLpNorm_congr_ae (fourier_eq_ae_L2 hf₁ hf₂)
  rw [hL]
  have h1 : ‖U‖ = ‖hf₂.toLp f‖ := Lp.norm_fourier_eq (hf₂.toLp f)
  have h2 : eLpNorm (U : E → ℂ) 2 volume = ENNReal.ofReal ‖U‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top U).ne]
  have h3 : eLpNorm f 2 volume = ENNReal.ofReal ‖hf₂.toLp f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
        eLpNorm_congr_ae hf₂.coeFn_toLp]
  rw [h2, h3, h1]

/-! ### Part 2: Continuous `d`-D Hausdorff–Young Inequality (Constant `1`) -/

/-- **Continuous `d`-D Hausdorff–Young Inequality** on ANY finite-dimensional real inner product
space `E`, ALL `1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`, and ALL `f : E → ℂ` with `Integrable f volume`
(exact constant `1`, chained directly from `RieszThorinInterpolation.riesz_thorin_simple`). -/
@[main_result, cite brezis2011 "Chapter 4 (Continuous Hausdorff–Young inequality)"]
theorem hausdorff_young_of_integrable {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1)
    {f : E → ℂ} (hf : Integrable f volume) :
    eLpNorm (𝓕 f) q volume ≤ eLpNorm f p volume := by
  have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq0 : q ≠ 0 := fun h ↦ by
    rw [h, ENNReal.inv_zero, add_top] at hpq; exact ENNReal.top_ne_one hpq
  by_cases hqt : q = ⊤
  · subst hqt
    have hp_eq1 : p = 1 := by
      rw [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpq; exact hpq
    subst hp_eq1
    exact fourier_l1_to_linfty hf.aestronglyMeasurable
  by_cases hf_top : eLpNorm f p volume = ⊤
  · rw [hf_top]; exact le_top
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_nt
  have hpr_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_nt hp1
  have hpr_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  set θ : ℝ := 2 * (1 - 1 / p.toReal)
  have hθ0 : 0 ≤ θ :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (div_le_one_of_le₀ hpr_ge1 hpr_pos.le))
  have hθ1 : θ ≤ 1 := by
    have : 1 / 2 ≤ 1 / p.toReal := one_div_le_one_div_of_le hpr_pos hpr_le2
    linarith
  have h2_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_one, mul_one, h2_inv, ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (mul_nonneg hθ0 (by norm_num))]
    have hr : (1 - θ) + θ * (1 / 2) = p.toReal⁻¹ := by dsimp [θ]; field_simp [hpr_pos.ne']; ring
    rw [hr, ENNReal.ofReal_inv_of_pos hpr_pos, ENNReal.ofReal_toReal hp_nt]
  have hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, h2_inv, ← ENNReal.ofReal_mul hθ0]
    have hadd := congrArg ENNReal.toReal hpq
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_inv, ENNReal.toReal_one] at hadd
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq0)]
    congr 1
    have hq_r : q⁻¹.toReal = 1 - p.toReal⁻¹ := by linarith
    rw [hq_r]; dsimp [θ]; field_simp [hpr_pos.ne']
  -- Step 1: For every `R : ℕ`, `T_R u := 𝓕 ((closedBall 0 R).indicator u)` is genuinely
  -- `ℂ`-linear on ALL `SimpleFunc E ℂ`, with `L¹ → L^∞` bound `1` and `L² → L²` bound `1`.
  have hsimple_ball : ∀ (R : ℕ) (s : SimpleFunc E ℂ),
      eLpNorm (𝓕 ((Metric.closedBall (0 : E) (R : ℝ)).indicator (s : E → ℂ))) q volume ≤
        eLpNorm s p volume := fun R s ↦ by
    set B := Metric.closedBall (0 : E) (R : ℝ)
    have hB_m : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hB_fin : volume B < ⊤ := (isCompact_closedBall (0 : E) (R : ℝ)).measure_lt_top
    have hbdd : ∀ u : SimpleFunc E ℂ, ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C := fun u ↦ by
      refine ⟨(u.range.image (‖·‖)).sup'
        ⟨‖u 0‖, Finset.mem_image_of_mem _ (u.mem_range_self 0)⟩ id,
        fun x ↦ Finset.le_sup' (f := id) (Finset.mem_image_of_mem _ (u.mem_range_self x))⟩
    have hs_int : ∀ u : SimpleFunc E ℂ, Integrable (B.indicator (u : E → ℂ)) volume := fun u ↦ by
      obtain ⟨C, hC⟩ := hbdd u
      refine (integrable_indicator_iff hB_m).mpr ?_
      exact (integrableOn_const hB_fin.ne).mono' u.aestronglyMeasurable.restrict
        (Eventually.of_forall hC)
    have hs_l2 : ∀ u : SimpleFunc E ℂ, MemLp (B.indicator (u : E → ℂ)) 2 volume := fun u ↦ by
      obtain ⟨C, hC⟩ := hbdd u
      change eLpNorm (B.indicator (u : E → ℂ)) 2 volume < ⊤
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            (u.aestronglyMeasurable.indicator hB_m), show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hle : ∫⁻ x : E, ‖B.indicator (u : E → ℂ) x‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ _x in B, ENNReal.ofReal (max C 0) ^ (2 : ℝ) := by
        rw [← lintegral_indicator hB_m]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ B
        · simp only [Set.indicator_of_mem hx]
          exact ENNReal.rpow_le_rpow
            ((ofReal_norm (u x)).symm ▸ ENNReal.ofReal_le_ofReal ((hC x).trans (le_max_left _ _)))
            (by norm_num)
        · simp [hx]
      rw [setLIntegral_const] at hle
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hle (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hB_fin)).ne
    have hchar_int : ∀ (u : SimpleFunc E ℂ) (ξ : E),
        Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫) • B.indicator (u : E → ℂ) x) volume := fun u ξ ↦
      (hs_int u).norm.mono'
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((innerSL ℝ).flip ξ).continuous.neg)).aestronglyMeasurable.mul
          (hs_int u).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by simp [Circle.smul_def])
    let T : SimpleFunc E ℂ →ₗ[ℂ] (E → ℂ) :=
      { toFun := fun u ↦ 𝓕 (B.indicator (u : E → ℂ))
        map_add' := fun u₁ u₂ ↦ funext fun ξ ↦ by
          simp only [Real.fourier_eq, Pi.add_apply]
          have hadd : (fun x ↦ 𝐞 (-⟪x, ξ⟫) • B.indicator (⇑(u₁ + u₂)) x) =
              fun x ↦ 𝐞 (-⟪x, ξ⟫) • B.indicator u₁ x + 𝐞 (-⟪x, ξ⟫) • B.indicator u₂ x :=
            funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx, smul_add]
          rw [hadd, integral_add (hchar_int u₁ ξ) (hchar_int u₂ ξ)]
        map_smul' := fun c u ↦ funext fun ξ ↦ by
          simp only [Real.fourier_eq, Pi.smul_apply, RingHom.id_apply]
          rw [← integral_smul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ B
          · simp [hx, Circle.smul_def, smul_eq_mul, mul_left_comm]
          · simp [hx] }
    have hT_meas : ∀ u : SimpleFunc E ℂ, AEStronglyMeasurable (T u) volume := fun u ↦
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hs_int u)).aestronglyMeasurable
    have hT0 : ∀ u : SimpleFunc E ℂ,
        eLpNorm (T u) ⊤ volume ≤ ENNReal.ofReal 1 * eLpNorm u 1 volume := fun u ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      exact (fourier_l1_to_linfty (hs_int u).aestronglyMeasurable).trans
        (eLpNorm_mono (u.aestronglyMeasurable.indicator hB_m) fun x ↦ by
          by_cases hx : x ∈ B <;> simp [hx])
    have hT1 : ∀ u : SimpleFunc E ℂ,
        eLpNorm (T u) 2 volume ≤ ENNReal.ofReal 1 * eLpNorm u 2 volume := fun u ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      exact (fourier_plancherel_eq (hs_int u) (hs_l2 u)).le.trans
        (eLpNorm_mono (u.aestronglyMeasurable.indicator hB_m) fun x ↦ by
          by_cases hx : x ∈ B <;> simp [hx])
    have hrt := riesz_thorin_simple (μ := volume) (ν := volume)
      le_rfl (by norm_num) le_top (by norm_num) hθ0 hθ1 zero_le_one zero_le_one
      hp_eq hq_eq T hT_meas hT0 hT1 s
    simpa [T, Real.one_rpow] using hrt
  -- Step 2: Approximate `f ∈ L¹ ∩ L^p` by `SimpleFunc.approxOn`, then DCT + Fatou in `L^q`!
  set f' : E → ℂ := hf.aestronglyMeasurable.mk f
  have hf'_m : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_eq : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' volume := hf.congr hf_eq
  have hf'_lp : eLpNorm f' p volume < ⊤ := by
    rw [← eLpNorm_congr_ae hf_eq]; exact lt_top_iff_ne_top.mpr hf_top
  let u : ℕ → SimpleFunc E ℂ :=
    fun n ↦ SimpleFunc.approxOn f' hf'_m (range f' ∪ {0}) 0 (by simp) n
  have hu_bound : ∀ (n : ℕ) (x : E), ‖u n x‖ ≤ ‖f' x‖ + ‖f' x‖ := fun n x ↦
    SimpleFunc.norm_approxOn_zero_le hf'_m (by simp : (0 : ℂ) ∈ range f' ∪ {0}) x n
  have hu_pt : ∀ x, Tendsto (fun n : ℕ ↦ u n x) atTop (𝓝 (f' x)) := fun x ↦
    SimpleFunc.tendsto_approxOn hf'_m (by simp : (0 : ℂ) ∈ range f' ∪ {0})
      (subset_closure (Or.inl ⟨x, rfl⟩))
  have hu_lp_lim : Tendsto (fun n : ℕ ↦ eLpNorm (⇑(u n) - f') p volume) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp_nt hf'_m hf'_lp
  have hFu_pt : ∀ ξ : E, Tendsto (fun n : ℕ ↦
      𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ)) ξ) atTop (𝓝 (𝓕 f ξ)) :=
    fun ξ ↦ by
      have hfeq : 𝓕 f ξ = 𝓕 f' ξ := by
        simp only [Real.fourier_eq]
        exact integral_congr_ae (by filter_upwards [hf_eq] with x hx; rw [hx])
      rw [hfeq]; simp_rw [Real.fourier_eq]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * ‖f' x‖) ?_ ?_ ?_ ?_
      · intro n
        exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((innerSL ℝ).flip ξ).continuous.neg)).aestronglyMeasurable.mul
          ((u n).aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
      · exact hf'_int.norm.const_mul 2
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
        by_cases hx : x ∈ Metric.closedBall (0 : E) (n : ℝ)
        · rw [Set.indicator_of_mem hx]; linarith [hu_bound n x]
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
      · refine Eventually.of_forall fun x ↦ ?_
        refine Tendsto.smul tendsto_const_nhds ?_
        refine (hu_pt x).congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hx : x ∈ Metric.closedBall (0 : E) (n : ℝ) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hn)
        exact (Set.indicator_of_mem hx (u n)).symm
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hcont_n : ∀ n : ℕ,
      Continuous (𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ))) := fun n ↦
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      ((hf'_int.norm.const_mul 2).mono'
        ((u n).aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : E) (n : ℝ)
          · rw [Set.indicator_of_mem hx]; linarith [hu_bound n x]
          · rw [Set.indicator_of_notMem hx, norm_zero]; positivity))
  have hfatou : ∫⁻ ξ : E, ‖𝓕 f ξ‖ₑ ^ q.toReal ≤
      Filter.liminf (fun n : ℕ ↦ ∫⁻ ξ : E,
        ‖𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ)) ξ‖ₑ ^ q.toReal)
        atTop := by
    have heq : (fun ξ : E ↦ ‖𝓕 f ξ‖ₑ ^ q.toReal) = fun ξ : E ↦
        Filter.liminf (fun n : ℕ ↦
          ‖𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ)) ξ‖ₑ ^ q.toReal)
          atTop :=
      funext fun ξ ↦
        ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _ |>.comp
          (continuous_enorm.tendsto _ |>.comp (hFu_pt ξ))).liminf_eq.symm
    rw [heq]
    exact lintegral_liminf_le fun n ↦ (hcont_n n).measurable.enorm.pow_const q.toReal
  have hu_eLp_lim :
      Tendsto (fun n : ℕ ↦ eLpNorm (u n) p volume) atTop (𝓝 (eLpNorm f p volume)) := by
    rw [eLpNorm_congr_ae hf_eq]
    have hlo : ∀ n : ℕ,
        eLpNorm f' p volume - eLpNorm (⇑(u n) - f') p volume ≤ eLpNorm (u n) p volume :=
      fun n ↦ tsub_le_iff_right.mpr <| by
        have h : eLpNorm (⇑(u n) + (f' - ⇑(u n))) p volume ≤
            eLpNorm (u n) p volume + eLpNorm (f' - ⇑(u n)) p volume := eLpNorm_add_le hp1
        have hs : eLpNorm (f' - ⇑(u n)) p volume = eLpNorm (⇑(u n) - f') p volume := by
          rw [show f' - ⇑(u n) = -(⇑(u n) - f') by ext x; simp [neg_sub], eLpNorm_neg]
        simpa [add_sub_cancel, hs] using h
    have hhi : ∀ n : ℕ,
        eLpNorm (u n) p volume ≤ eLpNorm f' p volume + eLpNorm (⇑(u n) - f') p volume :=
      fun n ↦ by
        have h : eLpNorm (f' + (⇑(u n) - f')) p volume ≤
            eLpNorm f' p volume + eLpNorm (⇑(u n) - f') p volume := eLpNorm_add_le hp1
        simpa [add_sub_cancel] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by
        simpa [tsub_zero] using
          ENNReal.Tendsto.sub tendsto_const_nhds hu_lp_lim (Or.inl hf'_lp.ne))
      (by simpa [add_zero] using (tendsto_const_nhds (x := eLpNorm f' p volume)).add hu_lp_lim)
      hlo hhi
  have hlim_le : Filter.liminf (fun n : ℕ ↦ ∫⁻ ξ : E,
      ‖𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ)) ξ‖ₑ ^ q.toReal) atTop ≤
      eLpNorm f p volume ^ q.toReal := by
    calc Filter.liminf (fun n : ℕ ↦ ∫⁻ ξ : E,
            ‖𝓕 ((Metric.closedBall (0 : E) (n : ℝ)).indicator (u n : E → ℂ)) ξ‖ₑ ^ q.toReal)
            atTop
        ≤ Filter.liminf (fun n : ℕ ↦ eLpNorm (u n) p volume ^ q.toReal) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n : ℕ ↦ by
            have hstep := hsimple_ball n (u n)
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt
              (hcont_n n).aestronglyMeasurable] at hstep
            have hp := ENNReal.rpow_le_rpow hstep hqr_pos.le
            rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one] at hp)
      _ = eLpNorm f p volume ^ q.toReal :=
          ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _ |>.comp hu_eLp_lim).liminf_eq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hFf_cont.aestronglyMeasurable]
  have h := ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (div_nonneg zero_le_one hqr_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one] at h

/-- **Continuous Hausdorff–Young Inequality for Schwartz Functions** `f : 𝓢(E, ℂ)`. -/
@[main_result, cite brezis2011 "Chapter 4 (Hausdorff–Young inequality on Schwartz space)"]
theorem hausdorff_young_schwartz {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (f : 𝓢(E, ℂ)) :
    eLpNorm (𝓕 (f : E → ℂ)) q volume ≤ eLpNorm (f : E → ℂ) p volume :=
  hausdorff_young_of_integrable hp1 hp2 hpq f.integrable

/-! ### Part 3: `d`-D Heisenberg–Pauli–Weyl Uncertainty Principle & Gaussian Saturation -/

/-- Exact `d`-dimensional virial / integration-by-parts identity for any `f : 𝓢(E, ℂ)`:
`(Module.finrank ℝ E : ℝ) * ∫ x, ‖f x‖ ^ 2 = -2 * ∫ x, (fderiv ℝ f x x * conj (f x)).re`.
Proved by differentiating `t ↦ ∫ x, ‖f (t • x)‖ ^ 2 = t ^ (-d) * ∫ x, ‖f x‖ ^ 2` at `t = 1`. -/
@[main_result, cite evans2010 "Chapter 4 (Dilation integration-by-parts identity)"]
theorem schwartz_dilation_ibp (f : 𝓢(E, ℂ)) :
    (Module.finrank ℝ E : ℝ) * ∫ x : E, ‖f x‖ ^ 2 =
      -2 * ∫ x : E, (fderiv ℝ f x x * conj (f x)).re := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set I : ℝ := ∫ x : E, ‖f x‖ ^ 2
  have hRHS_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (-d) * I) (-d * I) 1 := by
    simpa using (hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -d) (Or.inl one_ne_zero)).mul_const I
  have hfun_eq : (fun t : ℝ ↦ ∫ x : E, ‖f (t • x)‖ ^ 2) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ t ^ (-d) * I := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    have hsm := Measure.integral_comp_smul_of_nonneg volume (fun x : E ↦ ‖f x‖ ^ 2) t
      (hR := ht.le)
    rw [hsm, smul_eq_mul, ← Real.rpow_natCast t, ← Real.rpow_neg ht.le]
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  set m : ℕ := Module.finrank ℝ E + 2
  obtain ⟨C₁a, hC₁a⟩ := f.decay' 0 1
  obtain ⟨C₁b, hC₁b⟩ := f.decay' m 1
  set C₁ : ℝ := max 0 (max C₁a C₁b)
  have hfd_decay : ∀ y : E, (1 + ‖y‖) ^ m * ‖fderiv ℝ f y‖ ≤ (2 : ℝ) ^ m * C₁ := fun y ↦ by
    have h0 : ‖fderiv ℝ f y‖ ≤ C₁ := by
      have h := hC₁a y; rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hm : ‖y‖ ^ m * ‖fderiv ℝ f y‖ ≤ C₁ := by
      have h := hC₁b y; rw [norm_iteratedFDeriv_one] at h
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow : (1 + ‖y‖) ^ m ≤ (2 : ℝ) ^ m * max 1 (‖y‖ ^ m) := by
      by_cases h1 : ‖y‖ ≤ 1
      · calc (1 + ‖y‖) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
          _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ m * max 1 (‖y‖ ^ m) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · push Not at h1
        calc (1 + ‖y‖) ^ m ≤ (2 * ‖y‖) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
          _ = (2 : ℝ) ^ m * ‖y‖ ^ m := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ m * max 1 (‖y‖ ^ m) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    calc (1 + ‖y‖) ^ m * ‖fderiv ℝ f y‖
        ≤ ((2 : ℝ) ^ m * max 1 (‖y‖ ^ m)) * ‖fderiv ℝ f y‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ m * max ‖fderiv ℝ f y‖ (‖y‖ ^ m * ‖fderiv ℝ f y‖) := by
          rw [mul_assoc]; congr 1
          rcases le_total 1 (‖y‖ ^ m) with h | h
          · rw [max_eq_right h, max_eq_right (le_mul_of_one_le_left (norm_nonneg _) h)]
          · rw [max_eq_left h, one_mul,
                max_eq_left (mul_le_of_le_one_left (norm_nonneg _) h)]
      _ ≤ (2 : ℝ) ^ m * C₁ := mul_le_mul_of_nonneg_left (max_le h0 hm) (by positivity)
  let bound : E → ℝ := fun x ↦
    2 * C₀ * ((4 : ℝ) ^ m * C₁) * (1 + ‖x‖ ^ 2) ^ (-((m - 1 : ℕ) : ℝ) / 2)
  have hbound_int : Integrable bound volume := by
    have hlt : (Module.finrank ℝ E : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : Module.finrank ℝ E < m - 1 := by dsimp [m]; omega
      exact_mod_cast this
    exact (integrable_rpow_neg_one_add_norm_sq (E := E) hlt).const_mul _
  have hhas_pt : ∀ (t : ℝ) (x : E),
      HasDerivAt (fun s : ℝ ↦ ‖f (s • x)‖ ^ 2)
        (2 * (fderiv ℝ f (t • x) x * conj (f (t • x))).re) t := fun t x ↦ by
    have hf_d : HasDerivAt (fun s : ℝ ↦ f (s • x)) (fderiv ℝ f (t • x) x) t := by
      have h1 := ((f.smooth 1).differentiable (by norm_num) (t • x)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact h1.comp_hasDerivAt t h2
    have hsq : (fun s : ℝ ↦ ‖f (s • x)‖ ^ 2) =
        fun s : ℝ ↦ (f (s • x)).re ^ 2 + (f (s • x)).im ^ 2 :=
      funext fun s ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq]
    have hre : HasDerivAt (fun s : ℝ ↦ (f (s • x)).re) (fderiv ℝ f (t • x) x).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf_d
    have him : HasDerivAt (fun s : ℝ ↦ (f (s • x)).im) (fderiv ℝ f (t • x) x).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf_d
    convert (hre.pow 2).add (him.pow 2) using 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hLHS_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x : E, ‖f (t • x)‖ ^ 2)
      (∫ x : E, 2 * (fderiv ℝ f x x * conj (f x)).re) 1 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ ‖f (t • x)‖ ^ 2)
      (F' := fun t x ↦ 2 * (fderiv ℝ f (t • x) x * conj (f (t • x))).re)
      (s := Ioo (1 / 2 : ℝ) 2) (x₀ := 1) (bound := bound)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun t ↦
        (f.continuous.comp (continuous_const.smul continuous_id)).norm.pow 2
          |>.aestronglyMeasurable)
      (by simpa [one_smul] using (f.memLp 2).integrable_norm_pow (by norm_num))
      (by
        have hcont_fd : Continuous (fun x : E ↦ fderiv ℝ f x) :=
          (f.smooth 1).continuous_fderiv (by norm_num)
        have hcm : Continuous (fun x : E ↦
            2 * (fderiv ℝ f x x * conj (f x)).re) :=
          continuous_const.mul (Complex.continuous_re.comp
            ((hcont_fd.clm_apply continuous_id).mul (Complex.continuous_conj.comp f.continuous)))
        simpa [one_smul] using hcm.aestronglyMeasurable)
      (Eventually.of_forall fun x t ht ↦ by
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        have hfn : ‖f (t • x)‖ ≤ C₀ := by
          have h := hC₀ (t • x)
          rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
          exact h
        have htx : (1 + ‖x‖) / 2 ≤ 1 + ‖t • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; nlinarith [norm_nonneg x, ht.1]
        have hfd_bd : ‖fderiv ℝ f (t • x)‖ ≤ (4 : ℝ) ^ m * C₁ / (1 + ‖x‖) ^ m := by
          have h1 := hfd_decay (t • x)
          have h2 : ((1 + ‖x‖) / 2) ^ m ≤ (1 + ‖t • x‖) ^ m :=
            pow_le_pow_left₀ (by positivity) htx m
          have h3 : ((1 + ‖x‖) / 2) ^ m * ‖fderiv ℝ f (t • x)‖ ≤ (2 : ℝ) ^ m * C₁ :=
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
          rw [le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ m)]
          have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (2 : ℝ) ^ m)
          rw [div_pow] at h4
          have heq : (1 + ‖x‖) ^ m / (2 : ℝ) ^ m * ‖fderiv ℝ f (t • x)‖ * (2 : ℝ) ^ m =
              ‖fderiv ℝ f (t • x)‖ * (1 + ‖x‖) ^ m := by field_simp
          have h24 : (2 : ℝ) ^ m * C₁ * (2 : ℝ) ^ m = (4 : ℝ) ^ m * C₁ := by
            have : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ m * C₁ * (2 : ℝ) ^ m = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * C₁ := by ring
              _ = (4 : ℝ) ^ m * C₁ := by rw [this]
          linarith [h4, heq, h24]
        have hx_le : ‖x‖ / (1 + ‖x‖) ^ m ≤ (1 + ‖x‖ ^ 2) ^ (-((m - 1 : ℕ) : ℝ) / 2) := by
          have hm1 : 1 ≤ m := by dsimp [m]; omega
          have hstep1 : ‖x‖ / (1 + ‖x‖) ^ m ≤ 1 / (1 + ‖x‖) ^ (m - 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have : (1 + ‖x‖) ^ m = (1 + ‖x‖) * (1 + ‖x‖) ^ (m - 1) := by
              conv_lhs => rw [← Nat.add_sub_cancel' hm1, pow_add, pow_one]
            rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hstep2 : (1 + ‖x‖ ^ 2) ^ (((m - 1 : ℕ) : ℝ) / 2) ≤ (1 + ‖x‖) ^ (m - 1) := by
            have hbase : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
            calc (1 + ‖x‖ ^ 2) ^ (((m - 1 : ℕ) : ℝ) / 2)
                ≤ ((1 + ‖x‖) ^ 2) ^ (((m - 1 : ℕ) : ℝ) / 2) :=
                  Real.rpow_le_rpow (by positivity) hbase (by positivity)
              _ = (1 + ‖x‖) ^ (m - 1) := by
                  rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity),
                      Nat.cast_ofNat,
                      show (2 : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) = ((m - 1 : ℕ) : ℝ) by ring,
                      Real.rpow_natCast]
          refine hstep1.trans ?_
          rw [neg_div, Real.rpow_neg (by positivity), one_div]
          exact inv_anti₀ (by positivity) hstep2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        calc 2 * |(fderiv ℝ f (t • x) x * conj (f (t • x))).re|
            ≤ 2 * (‖fderiv ℝ f (t • x)‖ * ‖x‖ * ‖f (t • x)‖) :=
              mul_le_mul_of_nonneg_left
                ((Complex.abs_re_le_norm _).trans (by
                  rw [norm_mul, RCLike.norm_conj]
                  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _))) two_pos.le
          _ ≤ 2 * (((4 : ℝ) ^ m * C₁ / (1 + ‖x‖) ^ m) * ‖x‖ * C₀) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_right hfd_bd (norm_nonneg _)) hfn
                  (norm_nonneg _) (by positivity)) two_pos.le
          _ = 2 * C₀ * ((4 : ℝ) ^ m * C₁) * (‖x‖ / (1 + ‖x‖) ^ m) := by ring
          _ ≤ bound x := by
              have hC0_nn : 0 ≤ C₀ := by
                have h := hC₀ 0
                rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
                exact (norm_nonneg _).trans h
              exact mul_le_mul_of_nonneg_left hx_le (by positivity))
      hbound_int
      (Eventually.of_forall fun x t _ ↦ hhas_pt t x)
    simpa [one_smul] using h.2
  have huniq : ∫ x : E, 2 * (fderiv ℝ f x x * conj (f x)).re = -d * I :=
    hLHS_deriv.unique (hRHS_deriv.congr_of_eventuallyEq hfun_eq)
  rw [integral_const_mul] at huniq
  linarith

/-- **`d`-Dimensional Heisenberg–Pauli–Weyl Uncertainty Principle** on ANY finite-dimensional
real inner product space `E` and ANY Schwartz function `f : 𝓢(E, ℂ)`:
`(Module.finrank ℝ E / (4 * Real.pi)) * ∫ x, ‖f x‖ ^ 2 ≤
  √(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * √(∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2)`. -/
@[main_result, cite brezis2011 "Chapter 4 (Heisenberg–Pauli–Weyl uncertainty principle)"]
theorem heisenberg_uncertainty_innerProduct (f : 𝓢(E, ℂ)) :
    (Module.finrank ℝ E : ℝ) / (4 * Real.pi) * ∫ x : E, ‖f x‖ ^ 2 ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2) := by
  set d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hparseval : ∀ v : E, ‖v‖ ^ 2 = ∑ i : Fin d, ⟪v, b i⟫ ^ 2 := fun v ↦ by
    have h := b.sum_sq_inner_right v
    simpa [real_inner_comm] using h.symm
  have hpos_int : ∀ i : Fin d, Integrable (fun x : E ↦ ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) volume :=
    fun i ↦ by
      have htg : (fun x : E ↦ ⟪x, b i⟫).HasTemperateGrowth :=
        ((innerSL ℝ).flip (b i)).hasTemperateGrowth
      have hm := ((smulLeftCLM ℂ (fun x : E ↦ ⟪x, b i⟫) f).memLp 2).integrable_norm_pow
        (by norm_num)
      refine hm.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smulLeftCLM_apply_apply htg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hfreq_int : ∀ i : Fin d,
      Integrable (fun ξ : E ↦ ⟪ξ, b i⟫ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2) volume := fun i ↦ by
    have htg : (fun ξ : E ↦ ⟪ξ, b i⟫).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b i)).hasTemperateGrowth
    have hm := ((smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, b i⟫) (𝓕 f)).memLp 2).integrable_norm_pow
      (by norm_num)
    refine hm.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smulLeftCLM_apply_apply htg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; rfl
  have hplanch : ∀ i : Fin d, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2 := fun i ↦ by
    rw [← SchwartzMap.integral_norm_sq_fourier (LineDeriv.lineDerivOp (b i) f),
        SchwartzMap.fourier_lineDerivOp_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have htg : (fun x : E ↦ ⟪x, b i⟫).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b i)).hasTemperateGrowth
    change ‖(2 * (Real.pi : ℂ) * Complex.I) •
      smulLeftCLM ℂ (fun x : E ↦ ⟪x, b i⟫) (𝓕 f) ξ‖ ^ 2 = _
    rw [smulLeftCLM_apply_apply htg, norm_smul, norm_smul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
    simp only [SchwartzMap.fourier_coe]
  have hpt_le : ∀ x : E, |(fderiv ℝ f x x * conj (f x)).re| ≤
      ∑ i : Fin d, |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖ := fun x ↦ by
    have hexp : fderiv ℝ f x x = ∑ i : Fin d, ⟪x, b i⟫ • LineDeriv.lineDerivOp (b i) f x := by
      have hx : x = ∑ i : Fin d, ⟪x, b i⟫ • b i := by
        simpa [real_inner_comm] using (b.sum_repr' x).symm
      conv_lhs => arg 2; rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; congr 1
    calc |(fderiv ℝ f x x * conj (f x)).re|
        ≤ ‖fderiv ℝ f x x * conj (f x)‖ := Complex.abs_re_le_norm _
      _ = ‖fderiv ℝ f x x‖ * ‖f x‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ (∑ i : Fin d, ‖⟪x, b i⟫ • LineDeriv.lineDerivOp (b i) f x‖) * ‖f x‖ := by
          rw [hexp]; exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ i : Fin d, |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]; ring
  have hterm_cs : ∀ i : Fin d,
      ∫ x : E, |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖ ≤
        Real.sqrt (∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2) := fun i ↦ by
    have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    have hL2a : MemLp (fun x : E ↦ |⟪x, b i⟫| * ‖f x‖) (ENNReal.ofReal 2) volume := by
      rw [h2eq]
      exact (memLp_two_iff_integrable_sq
        (((continuous_abs.comp ((innerSL ℝ).flip (b i)).continuous).mul
          f.continuous.norm).aestronglyMeasurable)).mpr
        ((hpos_int i).congr (Eventually.of_forall fun x ↦ by
          change ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2 = (|⟪x, b i⟫| * ‖f x‖) ^ 2
          rw [mul_pow, sq_abs]))
    have hL2b :
        MemLp (fun x : E ↦ ‖LineDeriv.lineDerivOp (b i) f x‖) (ENNReal.ofReal 2) volume := by
      rw [h2eq]; exact ((LineDeriv.lineDerivOp (b i) f).memLp 2).norm
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hL2a hL2b
    simpa only [mul_pow, sq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hsum_cs : ∑ i : Fin d,
      Real.sqrt (∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin d, ∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∑ i : Fin d, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i ↦ Real.sqrt (∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2))
      (fun i ↦ Real.sqrt (∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2))
    have ha : ∀ i : Fin d, Real.sqrt (∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) ^ 2 =
        ∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2 := fun i ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hb : ∀ i : Fin d, Real.sqrt (∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2) ^ 2 =
        ∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2 := fun i ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    simp_rw [ha, hb] at h
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le h
  have hibp := schwartz_dilation_ibp f
  have hterm_int : ∀ i : Fin d,
      Integrable (fun x : E ↦ |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖) volume :=
    fun i ↦ ((memLp_two_iff_integrable_sq
      (((continuous_abs.comp ((innerSL ℝ).flip (b i)).continuous).mul
        f.continuous.norm).aestronglyMeasurable)).mpr
      ((hpos_int i).congr (Eventually.of_forall fun x ↦ by
        change ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2 = (|⟪x, b i⟫| * ‖f x‖) ^ 2
        rw [mul_pow, sq_abs]))).integrable_mul
      (((LineDeriv.lineDerivOp (b i) f).memLp 2).norm)
  have hint_re : Integrable (fun x : E ↦ (fderiv ℝ f x x * conj (f x)).re) volume := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).mono' ?_
      (Eventually.of_forall hpt_le)
    have hc : Continuous (fun x : E ↦ fderiv ℝ f x) :=
      (f.smooth 1).continuous_fderiv (by norm_num)
    exact (Complex.continuous_re.comp
      ((hc.clm_apply continuous_id).mul
        (Complex.continuous_conj.comp f.continuous))).aestronglyMeasurable
  have hmain : (d : ℝ) * ∫ x : E, ‖f x‖ ^ 2 ≤
      2 * (Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (2 * Real.pi * Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2))) := by
    have hsum_pos : ∑ i : Fin d, ∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2 =
        ∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2 := by
      rw [← integral_finsetSum _ fun i _ ↦ hpos_int i]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Finset.sum_mul, ← hparseval x])
    have hsum_grad : ∑ i : Fin d, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2 := by
      simp_rw [hplanch, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hfreq_int i]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [← Finset.sum_mul, ← hparseval ξ])
    have hsqrt_g : Real.sqrt ((2 * Real.pi) ^ 2 * ∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2) =
        2 * Real.pi * Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc (d : ℝ) * ∫ x : E, ‖f x‖ ^ 2
        = 2 * (-(∫ x : E, (fderiv ℝ f x x * conj (f x)).re)) := by linarith
      _ ≤ 2 * |∫ x : E, (fderiv ℝ f x x * conj (f x)).re| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) two_pos.le
      _ ≤ 2 * ∫ x : E, |(fderiv ℝ f x x * conj (f x)).re| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs two_pos.le
      _ ≤ 2 * ∫ x : E, ∑ i : Fin d, |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖ :=
          mul_le_mul_of_nonneg_left (integral_mono hint_re.abs
            (integrable_finsetSum _ fun i _ ↦ hterm_int i) hpt_le) two_pos.le
      _ = 2 * ∑ i : Fin d, ∫ x : E, |⟪x, b i⟫| * ‖f x‖ * ‖LineDeriv.lineDerivOp (b i) f x‖ := by
          rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
      _ ≤ 2 * ∑ i : Fin d, Real.sqrt (∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) *
            Real.sqrt (∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_cs i) two_pos.le
      _ ≤ 2 * (Real.sqrt (∑ i : Fin d, ∫ x : E, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2) *
            Real.sqrt (∑ i : Fin d, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) f x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_cs two_pos.le
      _ = 2 * (Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
            (2 * Real.pi * Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (f : E → ℂ) ξ‖ ^ 2))) := by
          rw [hsum_pos, hsum_grad, hsqrt_g]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * Real.pi)]
  linarith

/-- **Exact Gaussian Self-Duality & Heisenberg Uncertainty Saturation** in ALL dimensions `d : ℕ`:
for `g(x) = exp(-π ‖x‖²)` on ANY finite-dimensional real inner product space `E`,
`𝓕 g = g` AND `(d / (4 * π)) * ∫ ‖g‖ ^ 2 = √(∫ ‖x‖ ^ 2 * ‖g x‖ ^ 2) * √(∫ ‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2)`.
-/
@[main_result, cite brezis2011 "Chapter 4 (Gaussian optimality in Heisenberg uncertainty)"]
theorem gaussian_heisenberg_eq :
    let g : E → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)
    𝓕 g = g ∧
    (Module.finrank ℝ E : ℝ) / (4 * Real.pi) * ∫ x : E, ‖g x‖ ^ 2 =
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖g x‖ ^ 2) *
        Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
  intro g
  have hfour : 𝓕 g = g := funext fun w ↦ by
    have h := fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ))
      (by simp [Real.pi_pos]) w
    have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 := div_self hpi0
    have hexp : -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
        -(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2 := by field_simp [hpi0]
    simp only [hdiv, Complex.one_cpow, one_mul, hexp] at h
    exact h
  refine ⟨hfour, ?_⟩
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hnorm_sq : ∀ x : E, ‖g x‖ ^ 2 = Real.exp (-2 * Real.pi * ‖x‖ ^ 2) := fun x ↦ by
    dsimp [g]
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; simp [pow_two]; ring
  set I : ℝ := ∫ x : E, ‖g x‖ ^ 2
  have hI_int : Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume := by
    have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := ((2 * Real.pi : ℝ) : ℂ)) (by simp [Real.pi_pos]) 0 0
    exact hi.norm.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [hnorm_sq x, Complex.norm_exp]
      simp [← Complex.ofReal_pow])
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hRHS_d : HasDerivAt (fun t : ℝ ↦ t ^ (-d) * I) (-d * I) 1 := by
    simpa using (hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -d) (Or.inl one_ne_zero)).mul_const I
  have hfun_eq : (fun t : ℝ ↦ ∫ x : E, ‖g (t • x)‖ ^ 2) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ t ^ (-d) * I := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    have hsm := Measure.integral_comp_smul_of_nonneg volume (fun x : E ↦ ‖g x‖ ^ 2) t
      (hR := ht.le)
    rw [hsm, smul_eq_mul, ← Real.rpow_natCast t, ← Real.rpow_neg ht.le]
  let bound : E → ℝ := fun x ↦
    8 * Real.pi * ‖x‖ ^ 2 * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)
  have hbound_int : Integrable bound volume := by
    have hpoly : ∀ u : ℝ, 0 ≤ u → u * Real.exp (-(Real.pi / 4) * u) ≤ 4 / Real.pi := fun u hu ↦ by
      have h := Real.add_one_le_exp (Real.pi / 4 * u)
      have hpos : 0 < Real.exp (Real.pi / 4 * u) := Real.exp_pos _
      rw [show -(Real.pi / 4) * u = -(Real.pi / 4 * u) by ring, Real.exp_neg,
          mul_inv_le_iff₀ hpos]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [div_mul_cancel₀ (4 : ℝ) hpi.ne']
    have hgauss : Integrable (fun x : E ↦ Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2)) volume := by
      have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
        (b := ((Real.pi / 4 : ℝ) : ℂ)) (by simp [Real.pi_pos]) 0 0
      exact hi.norm.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.norm_exp]; simp [← Complex.ofReal_pow])
    refine (hgauss.const_mul (32 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    dsimp [bound]
    rw [abs_of_nonneg (by positivity),
        show -(Real.pi / 2) * ‖x‖ ^ 2 = -(Real.pi / 4) * ‖x‖ ^ 2 + -(Real.pi / 4) * ‖x‖ ^ 2 by ring,
        Real.exp_add]
    calc 8 * Real.pi * ‖x‖ ^ 2 *
            (Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) * Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2))
        = 8 * Real.pi * (‖x‖ ^ 2 * Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2)) *
            Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) := by ring
      _ ≤ 8 * Real.pi * (4 / Real.pi) * Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpoly (‖x‖ ^ 2) (sq_nonneg _)) (by positivity))
            (Real.exp_pos _).le
      _ = 32 * Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) := by field_simp [Real.pi_pos.ne']; ring
  have hLHS_d : HasDerivAt (fun t : ℝ ↦ ∫ x : E, ‖g (t • x)‖ ^ 2)
      (∫ x : E, -4 * Real.pi * ‖x‖ ^ 2 * ‖g x‖ ^ 2) 1 := by
    have hpt_d : ∀ (t : ℝ) (x : E),
        HasDerivAt (fun s : ℝ ↦ ‖g (s • x)‖ ^ 2)
          (-4 * Real.pi * t * ‖x‖ ^ 2 * Real.exp (-2 * Real.pi * t ^ 2 * ‖x‖ ^ 2)) t :=
      fun t x ↦ by
        have heq : (fun s : ℝ ↦ ‖g (s • x)‖ ^ 2) =
            fun s : ℝ ↦ Real.exp (-2 * Real.pi * s ^ 2 * ‖x‖ ^ 2) :=
          funext fun s ↦ by rw [hnorm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring_nf
        rw [heq]
        have hd_in : HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * s ^ 2 * ‖x‖ ^ 2)
            (-4 * Real.pi * t * ‖x‖ ^ 2) t := by
          convert (((hasDerivAt_pow 2 t).const_mul (-2 * Real.pi)).mul_const (‖x‖ ^ 2)) using 1
          ring
        convert hd_in.exp using 1; ring
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ ‖g (t • x)‖ ^ 2)
      (F' := fun t x ↦ -4 * Real.pi * t * ‖x‖ ^ 2 * Real.exp (-2 * Real.pi * t ^ 2 * ‖x‖ ^ 2))
      (s := Ioo (1 / 2 : ℝ) 2) (x₀ := 1) (bound := bound)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun t ↦ by simp_rw [hnorm_sq]; fun_prop)
      (by simpa [one_smul] using hI_int)
      (by fun_prop)
      (Eventually.of_forall fun x t ht ↦ by
        have ht0 : 0 < t := lt_trans (by norm_num) ht.1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_neg (by linarith [Real.pi_pos] : -4 * Real.pi < 0),
            abs_of_pos ht0, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
        have ht_sq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
        have hexp_le : Real.exp (-2 * Real.pi * t ^ 2 * ‖x‖ ^ 2) ≤
            Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hpn : 0 ≤ Real.pi * ‖x‖ ^ 2 := by positivity
          nlinarith [ht_sq, hpn]
        dsimp [bound]
        have h1 : -(-4 * Real.pi) * t * ‖x‖ ^ 2 ≤ 8 * Real.pi * ‖x‖ ^ 2 := by
          have h2 : t ≤ 2 := ht.2.le
          have h3 : 0 ≤ Real.pi * ‖x‖ ^ 2 := by positivity
          nlinarith [h2, h3]
        exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity))
      hbound_int
      (Eventually.of_forall fun x t _ ↦ hpt_d t x)
    have hsimp : (fun x : E ↦
        -4 * Real.pi * 1 * ‖x‖ ^ 2 * Real.exp (-2 * Real.pi * (1 : ℝ) ^ 2 * ‖x‖ ^ 2)) =
        fun x : E ↦ -4 * Real.pi * ‖x‖ ^ 2 * ‖g x‖ ^ 2 :=
      funext fun x ↦ by rw [hnorm_sq]; ring_nf
    exact hsimp ▸ h.2
  have huniq : ∫ x : E, -4 * Real.pi * ‖x‖ ^ 2 * ‖g x‖ ^ 2 = -d * I :=
    hLHS_d.unique (hRHS_d.congr_of_eventuallyEq hfun_eq)
  have hvar : ∫ x : E, ‖x‖ ^ 2 * ‖g x‖ ^ 2 = d / (4 * Real.pi) * I := by
    rw [show (fun x : E ↦ -4 * Real.pi * ‖x‖ ^ 2 * ‖g x‖ ^ 2) =
          fun x : E ↦ (-4 * Real.pi) * (‖x‖ ^ 2 * ‖g x‖ ^ 2) from funext fun _ ↦ by ring,
        integral_const_mul] at huniq
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    field_simp [hpi] at huniq ⊢; linarith
  rw [hfour, hvar, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hI_nn)]

end FourierBounds

end OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung
