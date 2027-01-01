/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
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

4. **Full `L^p → L^q` Hausdorff–Young Extension & `H¹ ∩ x⁻¹L²` Heisenberg Uncertainty**:
   - `fourierTransformLp`: unique continuous `ℂ`-linear extension of `𝓕` from `𝓢(E, ℂ)` to
     `Lp ℂ p volume →L[ℂ] Lp ℂ q volume` (`1 < p ≤ 2`, `p⁻¹ + q⁻¹ = 1`), with
     `hausdorff_young_lp_opNorm_le` (`‖𝓕_p‖ ≤ 1`), `hausdorff_young_lp`, and
     `hausdorff_young_lp_ae_eq_fourier` (agreement with `𝓕 f` on `L¹ ∩ L^p`).
   - `HasWeakDirDeriv`: distributional directional derivative on `E` against `C_c^∞(E, ℝ)`.
   - `fourierLp_weakDirDeriv` & `integral_norm_sq_weakDirDeriv_eq_freq`: exact `L²` Fourier
     differentiation `𝓕(∂_v f) =ᵐ 2π i ⟪ξ, v⟫ 𝓕 f` for ALL `f, ∂_v f ∈ L²(E, ℂ)`.
   - `heisenberg_uncertainty_H1_position` & `heisenberg_uncertainty_H1`: full Heisenberg–Pauli–Weyl
     uncertainty principle on ALL of `H¹(E, ℂ) ∩ {f | ‖x‖ f ∈ L²(E, ℂ)}` (no Schwartz assumption).

## References
* Existing keys in `docs/references.bib`: `brezis2011`, `evans2010`.
-/

set_option linter.style.longFile 2800

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Real SchwartzMap Set Topology
open scoped ENNReal NNReal ComplexConjugate ComplexInnerProductSpace RealInnerProductSpace

namespace OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung

open OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation

section FourierBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Continuous `L¹ → L^∞` Fourier bound** on any finite-dimensional real inner product space `E`
(exact constant `1` under Mathlib's `e(-2π i ⟨x, ξ⟩)` convention). Ref: [brezis2011]. -/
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
with the unitary `L²` Fourier transform `𝓕 (hf₂.toLp f)`. Ref: [brezis2011]. -/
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
`eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume`. Ref: [brezis2011]. -/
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
(exact constant `1`, chained directly from `RieszThorinInterpolation.riesz_thorin_simple`).
Ref: [brezis2011]. -/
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

/-- **Continuous Hausdorff–Young Inequality for Schwartz Functions** `f : 𝓢(E, ℂ)`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Hausdorff–Young inequality on Schwartz space)"]
theorem hausdorff_young_schwartz {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (f : 𝓢(E, ℂ)) :
    eLpNorm (𝓕 (f : E → ℂ)) q volume ≤ eLpNorm (f : E → ℂ) p volume :=
  hausdorff_young_of_integrable hp1 hp2 hpq f.integrable

/-! ### Part 3: `d`-D Heisenberg–Pauli–Weyl Uncertainty Principle & Gaussian Saturation -/

/-- Exact `d`-dimensional virial / integration-by-parts identity for any `f : 𝓢(E, ℂ)`:
`(Module.finrank ℝ E : ℝ) * ∫ x, ‖f x‖ ^ 2 = -2 * ∫ x, (fderiv ℝ f x x * conj (f x)).re`.
Proved by differentiating `t ↦ ∫ x, ‖f (t • x)‖ ^ 2 = t ^ (-d) * ∫ x, ‖f x‖ ^ 2` at `t = 1`.
Ref: [evans2010]. -/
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
  √(∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * √(∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2)`. Ref: [brezis2011]. -/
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
Ref: [brezis2011].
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

/-! ### Part 4: Full `L^p → L^q` Hausdorff–Young Extension & `H¹ ∩ x⁻¹L²` Heisenberg Uncertainty -/

section ExtendedHausdorffYoungAndHeisenberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `ℂ`-linear inclusion `𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ p volume`. -/
@[nolint unusedArguments]
noncomputable def schwartzToLpLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure E) where
  toFun f := f.toLp p volume
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f + g).coeFn_toLp p volume,
      Lp.coeFn_add (f.toLp p volume) (g.toLp p volume),
      f.coeFn_toLp p volume, g.coeFn_toLp p volume] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).coeFn_toLp p volume,
      Lp.coeFn_smul c (f.toLp p volume),
      f.coeFn_toLp p volume] with x hcf hsm hf
    simp only [RingHom.id_apply] at hcf ⊢
    rw [hcf, hsm, Pi.smul_apply, hf]; rfl

lemma denseRange_schwartzToLpLinear {p : ℝ≥0∞} (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    DenseRange (schwartzToLpLinear (E := E) p) := by
  have heq : (schwartzToLpLinear (E := E) p : 𝓢(E, ℂ) → Lp ℂ p volume) =
      SchwartzMap.toLpCLM ℝ ℂ p volume := rfl
  rw [heq]
  exact SchwartzMap.denseRange_toLpCLM hp

/-- `ℂ`-linear Fourier transform `𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ q volume`. -/
noncomputable def fourierSchwartzToLp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ q (volume : Measure E) where
  toFun f := (𝓕 f).toLp q volume
  map_add' f g := by
    have hadd : 𝓕 (f + g) = 𝓕 f + 𝓕 g :=
      (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)).map_add f g
    rw [hadd]
    exact (schwartzToLpLinear q).map_add (𝓕 f) (𝓕 g)
  map_smul' c f := by
    have hsm : 𝓕 (c • f) = c • 𝓕 f :=
      (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)).map_smul c f
    simp only [RingHom.id_apply, hsm]
    exact (schwartzToLpLinear q).map_smul c (𝓕 f)

lemma norm_fourierSchwartzToLp_le {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : 𝓢(E, ℂ)) :
    ‖fourierSchwartzToLp (E := E) q f‖ ≤ 1 * ‖schwartzToLpLinear (E := E) p f‖ := by
  rw [one_mul]
  change ‖(𝓕 f).toLp q volume‖ ≤ ‖f.toLp p volume‖
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae ((𝓕 f).coeFn_toLp q volume),
    eLpNorm_congr_ae (f.coeFn_toLp p volume)]
  have hbd : eLpNorm (𝓕 (f : E → ℂ)) q volume ≤ eLpNorm (f : E → ℂ) p volume :=
    hausdorff_young_schwartz hp1 hp2 hpq f
  have hfin : eLpNorm (f : E → ℂ) p volume ≠ ⊤ := (f.memLp p).eLpNorm_ne_top
  exact ENNReal.toReal_mono hfin (by simpa [SchwartzMap.fourier_coe] using hbd)

/-- **Full `L^p(E, ℂ) → L^q(E, ℂ)` Fourier transform** (`1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`, `q ≠ ⊤`),
defined as the unique continuous `ℂ`-linear extension of `𝓕` from `𝓢(E, ℂ)`. -/
noncomputable def fourierTransformLp {p q : ℝ≥0∞}
    (_hp1 : 1 ≤ p) (_hp2 : p ≤ 2) (_hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ q (volume : Measure E) :=
  (fourierSchwartzToLp (E := E) q).extendOfNorm (schwartzToLpLinear (E := E) p)

lemma fourierTransformLp_toLp {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : 𝓢(E, ℂ)) :
    fourierTransformLp hp1 hp2 hpq (f.toLp p volume) = (𝓕 f).toLp q volume := by
  have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  exact LinearMap.extendOfNorm_eq (denseRange_schwartzToLpLinear hp_nt)
    ⟨1, norm_fourierSchwartzToLp_le hp1 hp2 hpq⟩ f

/-- **Operator norm bound `‖𝓕_p‖_{L^p → L^q} ≤ 1`** on ALL of `L^p(E, ℂ)` (`1 ≤ p ≤ 2`).
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Hausdorff–Young operator norm on L^p)"]
theorem hausdorff_young_lp_opNorm_le {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖fourierTransformLp (E := E) hp1 hp2 hpq‖ ≤ 1 := by
  have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_schwartzToLpLinear hp_nt) 1
    (norm_fourierSchwartzToLp_le hp1 hp2 hpq) f

/-- **Full `L^p(E, ℂ) → L^q(E, ℂ)` Hausdorff–Young Inequality** (exact constant `1`) on ALL of
`Lp ℂ p volume` (`1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Full L^p Hausdorff–Young inequality)"]
theorem hausdorff_young_lp {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp hp1 hp2 hpq f) q volume ≤ eLpNorm f p volume := by
  have hnorm : ‖fourierTransformLp hp1 hp2 hpq f‖ ≤ ‖f‖ := by
    have h := (fourierTransformLp hp1 hp2 hpq).le_opNorm f
    have ho := hausdorff_young_lp_opNorm_le (E := E) hp1 hp2 hpq
    exact h.trans ((mul_le_mul_of_nonneg_right ho (norm_nonneg f)).trans_eq (one_mul _))
  have h1 := ENNReal.ofReal_le_ofReal hnorm
  rw [Lp.norm_def, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp (fourierTransformLp hp1 hp2 hpq f)).eLpNorm_ne_top,
    ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top] at h1
  exact h1

/-- Simultaneous Schwartz approximation in `L¹(E, ℂ) ∩ L^p(E, ℂ)` (`1 ≤ p < ∞`). -/
lemma exists_schwartz_approx_l1_lp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_nt : p ≠ ⊤)
    {f : E → ℂ} (hf1 : Integrable f volume) (hfp : MemLp f p volume) :
    ∃ φ : ℕ → 𝓢(E, ℂ),
      Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ f x - φ m x) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ f x - φ m x) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_nt
  have hpr_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_nt hp1
  have hstep : ∀ m : ℕ, ∃ ψ : 𝓢(E, ℂ),
      eLpNorm (fun x ↦ f x - ψ x) 1 volume ≤ ENNReal.ofReal ((m : ℝ) + 1)⁻¹ ∧
      eLpNorm (fun x ↦ f x - ψ x) p volume ≤ ENNReal.ofReal ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    set ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have htail1 : Tendsto (fun R : ℕ ↦
        eLpNorm ((Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator f) 1 volume) atTop (𝓝 0) := by
      have ht : Tendsto (fun R : ℕ ↦
          ∫⁻ x : E, (Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator (fun y ↦ ‖f y‖ₑ) x)
          atTop (𝓝 0) := by
        rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) by simp]
        refine tendsto_lintegral_of_dominated_convergence' (fun y ↦ ‖f y‖ₑ)
          (fun R ↦ hf1.aestronglyMeasurable.enorm.indicator measurableSet_closedBall.compl)
          (fun R ↦ Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ (Metric.closedBall (0 : E) (R : ℝ))ᶜ <;> simp [hy])
          (by rw [← ofReal_integral_norm_eq_lintegral_enorm hf1]; exact ENNReal.ofReal_ne_top)
          (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (by
            obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖y‖
            filter_upwards [eventually_ge_atTop R₀] with R hR
            have hm : y ∈ Metric.closedBall (0 : E) (R : ℝ) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hR₀.trans (by exact_mod_cast hR)
            simp [hm]))
      refine ht.congr fun R ↦ ?_
      rw [eLpNorm_one_eq_lintegral_enorm
        (hf1.aestronglyMeasurable.indicator measurableSet_closedBall.compl)]
      exact lintegral_congr fun y ↦ by
        by_cases hy : y ∈ (Metric.closedBall (0 : E) (R : ℝ))ᶜ <;> simp [hy]
    have htailp : Tendsto (fun R : ℕ ↦
        eLpNorm ((Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator f) p volume) atTop (𝓝 0) := by
      have hfin_p : ∫⁻ y : E, ‖f y‖ₑ ^ p.toReal ≠ ⊤ := by
        have hne := hfp.eLpNorm_ne_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_nt hfp.aestronglyMeasurable] at hne
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hne
        exact hne rfl
      have ht : Tendsto (fun R : ℕ ↦
          ∫⁻ x : E, (Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator
            (fun y ↦ ‖f y‖ₑ ^ p.toReal) x) atTop (𝓝 0) := by
        rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) by simp]
        refine tendsto_lintegral_of_dominated_convergence' (fun y ↦ ‖f y‖ₑ ^ p.toReal)
          (fun R ↦ (hfp.aestronglyMeasurable.enorm.pow_const p.toReal).indicator
            measurableSet_closedBall.compl)
          (fun R ↦ Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ (Metric.closedBall (0 : E) (R : ℝ))ᶜ <;> simp [hy])
          hfin_p
          (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (by
            obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖y‖
            filter_upwards [eventually_ge_atTop R₀] with R hR
            have hm : y ∈ Metric.closedBall (0 : E) (R : ℝ) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hR₀.trans (by exact_mod_cast hR)
            simp [hm]))
      have ht' := (ENNReal.continuous_rpow_const (y := 1 / p.toReal) |>.tendsto (0 : ℝ≥0∞)).comp ht
      rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at ht'
      refine ht'.congr fun R ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_nt
        (hfp.aestronglyMeasurable.indicator measurableSet_closedBall.compl)]
      exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / p.toReal)) (lintegral_congr fun y ↦ by
        by_cases hy : y ∈ (Metric.closedBall (0 : E) (R : ℝ))ᶜ
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, enorm_zero,
            ENNReal.zero_rpow_of_pos hpr_pos])
    obtain ⟨R1, hR1⟩ := (htail1.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).exists
    obtain ⟨R2, hR2⟩ := (htailp.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).exists
    set R : ℝ := ((max R1 R2 : ℕ) : ℝ)
    let fR : E → ℂ := (Metric.closedBall (0 : E) R).indicator f
    have hsub_tail : ∀ x, f x - fR x = (Metric.closedBall (0 : E) R)ᶜ.indicator f x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : E) R <;> simp [fR, hx]
    have ht1_le : eLpNorm (fun x ↦ f x - fR x) 1 volume ≤ ENNReal.ofReal (ε / 2) := by
      simp_rw [hsub_tail]
      exact (eLpNorm_mono_enorm_ae
        (hf1.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : E) R
          · simp [hx]
          · have hx1 : x ∉ Metric.closedBall (0 : E) (R1 : ℝ) := fun hm ↦
              hx (Metric.closedBall_subset_closedBall
                (show (R1 : ℝ) ≤ R by dsimp only [R]; exact_mod_cast le_max_left R1 R2) hm)
            simp [hx, hx1])).trans hR1.le
    have htp_le : eLpNorm (fun x ↦ f x - fR x) p volume ≤ ENNReal.ofReal (ε / 2) := by
      simp_rw [hsub_tail]
      exact (eLpNorm_mono_enorm_ae
        (hfp.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : E) R
          · simp [hx]
          · have hx2 : x ∉ Metric.closedBall (0 : E) (R2 : ℝ) := fun hm ↦
              hx (Metric.closedBall_subset_closedBall
                (show (R2 : ℝ) ≤ R by dsimp only [R]; exact_mod_cast le_max_right R1 R2) hm)
            simp [hx, hx2])).trans hR2.le
    set volB : ℝ := (volume (Metric.closedBall (0 : E) (R + 1))).toReal
    have hvolB_pos : 0 < volB := ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : E) (by positivity)).ne'
      measure_closedBall_lt_top.ne
    set η : ℝ := min (ε / 2) (ε / (2 * (volB ^ (1 - 1 / p.toReal) + 1)))
    have hη_pos : 0 < η := by positivity
    have hfR_p : MemLp fR p volume := hfp.indicator measurableSet_closedBall
    obtain ⟨g₀, _, hg₀_c, hg₀_bd⟩ := MeasureTheory.MemLp.exist_eLpNorm_sub_le hp_nt hp1 hfR_p hη_pos
    let ψ : ContDiffBump (0 : E) := ⟨R + 1 / 2, R + 1, by positivity, by linarith⟩
    let φ_fn : E → ℂ := fun x ↦ (ψ x : ℝ) • g₀ x
    have hφ_cs : HasCompactSupport φ_fn := ψ.hasCompactSupport.smul_right
    have hφ_c : ContDiff ℝ (⊤ : ℕ∞) φ_fn := ψ.contDiff.smul hg₀_c
    have hdiff_le : ∀ x, ‖fR x - φ_fn x‖ₑ ≤ ‖fR x - g₀ x‖ₑ := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : E) R
      · simp [φ_fn, ψ.one_of_mem_closedBall
          (Metric.closedBall_subset_closedBall (by dsimp only [ψ]; linarith) hx)]
      · have hfR0 : fR x = 0 := Set.indicator_of_notMem hx f
        simp only [hfR0, zero_sub, enorm_neg, φ_fn]
        rw [show ‖(ψ x : ℝ) • g₀ x‖ₑ = ‖ψ x‖ₑ * ‖g₀ x‖ₑ from enorm_smul _ _]
        exact mul_le_of_le_one_left zero_le (by
          rw [← ofReal_norm, Real.norm_of_nonneg ψ.nonneg, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ψ.le_one)
    have hφ_err_p : eLpNorm (fun x ↦ fR x - φ_fn x) p volume ≤ ENNReal.ofReal η :=
      (eLpNorm_mono_enorm_ae
        (hfR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable)
        (Eventually.of_forall hdiff_le)).trans hg₀_bd
    have hφ_err_1 : eLpNorm (fun x ↦ fR x - φ_fn x) 1 volume ≤ ENNReal.ofReal (ε / 2) := by
      have hsupp : ∀ x ∉ Metric.closedBall (0 : E) (R + 1), fR x - φ_fn x = 0 := fun x hx ↦ by
        have hxR : x ∉ Metric.closedBall (0 : E) R := fun hm ↦
          hx (Metric.closedBall_subset_closedBall (by linarith) hm)
        have hψ0 : ψ x = 0 := ψ.zero_of_le_dist (by
          rw [dist_zero_right]
          exact le_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
        simp [fR, φ_fn, hxR, hψ0]
      have hrew : (fun x ↦ fR x - φ_fn x) =
          (Metric.closedBall (0 : E) (R + 1)).indicator (fR - φ_fn) := funext fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
        · simp [hx]
        · simp [hx, hsupp x hx]
      have hLp_L1 : eLpNorm (fun x ↦ fR x - φ_fn x) 1 volume ≤
          eLpNorm (fun x ↦ fR x - φ_fn x) p volume *
            ENNReal.ofReal (volB ^ (1 - 1 / p.toReal)) := by
        by_cases hp_eq1 : p.toReal = 1
        · have hp1' : p = 1 := by
            rw [← ENNReal.ofReal_toReal hp_nt, hp_eq1, ENNReal.ofReal_one]
          subst hp1'
          simp [hp_eq1]
        · have hp_gt1 : 1 < p.toReal := lt_of_le_of_ne hpr_ge1 (Ne.symm hp_eq1)
          have hpq : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
            Real.holderConjugate_iff.mpr ⟨hp_gt1, by
              field_simp [hpr_pos.ne', (by linarith : p.toReal - 1 ≠ 0)]; ring⟩
          conv_lhs => rw [hrew]
          rw [eLpNorm_one_eq_lintegral_enorm
            ((hfR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable).indicator
              measurableSet_closedBall)]
          have h1 : ∫⁻ x : E, ‖(Metric.closedBall (0 : E) (R + 1)).indicator (fR - φ_fn) x‖ₑ =
              ∫⁻ x : E, ‖fR x - φ_fn x‖ₑ *
                (Metric.closedBall (0 : E) (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
            lintegral_congr fun x ↦ by
              by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1) <;> simp [hx]
          rw [h1]
          calc ∫⁻ x : E, ‖fR x - φ_fn x‖ₑ *
                  (Metric.closedBall (0 : E) (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
              ≤ (∫⁻ x : E, ‖fR x - φ_fn x‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
                (∫⁻ x : E, ((Metric.closedBall (0 : E) (R + 1)).indicator
                  (fun _ ↦ (1 : ℝ≥0∞)) x) ^ (p.toReal / (p.toReal - 1))) ^
                  (1 / (p.toReal / (p.toReal - 1))) :=
                ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
                  (hfR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable).enorm
                  (measurable_const.indicator measurableSet_closedBall).aemeasurable
            _ = eLpNorm (fun x ↦ fR x - φ_fn x) p volume *
                  ENNReal.ofReal (volB ^ (1 - 1 / p.toReal)) := by
                congr 1
                · change (∫⁻ x, ‖(fR - φ_fn) x‖ₑ ^ p.toReal) ^ (1 / p.toReal) =
                    eLpNorm (fR - φ_fn) p volume
                  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_nt
                    (hfR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable)]
                · have hind : (fun x : E ↦
                      ((Metric.closedBall (0 : E) (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^
                        (p.toReal / (p.toReal - 1))) =
                      (Metric.closedBall (0 : E) (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
                    funext fun x ↦ by
                      by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
                      · simp [hx]
                      · rw [Set.indicator_of_notMem hx,
                          ENNReal.zero_rpow_of_pos (div_pos hpr_pos (by linarith))]
                  rw [hind, lintegral_indicator measurableSet_closedBall, setLIntegral_one,
                    show 1 / (p.toReal / (p.toReal - 1)) = 1 - 1 / p.toReal by
                      field_simp [hpr_pos.ne', (by linarith : p.toReal - 1 ≠ 0)],
                    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                      (sub_nonneg.mpr ((div_le_one hpr_pos).mpr hpr_ge1)),
                    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
      calc eLpNorm (fun x ↦ fR x - φ_fn x) 1 volume
          ≤ ENNReal.ofReal η * ENNReal.ofReal (volB ^ (1 - 1 / p.toReal)) :=
            hLp_L1.trans (mul_le_mul' hφ_err_p le_rfl)
        _ = ENNReal.ofReal (η * volB ^ (1 - 1 / p.toReal)) :=
            (ENNReal.ofReal_mul hη_pos.le).symm
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by
            have hη2 : η ≤ ε / (2 * (volB ^ (1 - 1 / p.toReal) + 1)) := min_le_right _ _
            have hv_nn : 0 ≤ volB ^ (1 - 1 / p.toReal) := Real.rpow_nonneg hvolB_pos.le _
            calc η * volB ^ (1 - 1 / p.toReal)
                ≤ ε / (2 * (volB ^ (1 - 1 / p.toReal) + 1)) *
                    (volB ^ (1 - 1 / p.toReal) + 1) :=
                  mul_le_mul hη2 (by linarith) hv_nn (by positivity)
              _ = ε / 2 := by field_simp [(by linarith : volB ^ (1 - 1 / p.toReal) + 1 ≠ 0)])
    refine ⟨hφ_cs.toSchwartzMap hφ_c, ?_, ?_⟩
    · have hspl : (fun x ↦ f x - φ_fn x) = (fun x ↦ f x - fR x) + (fun x ↦ fR x - φ_fn x) :=
        funext fun x ↦ by simp
      change eLpNorm (fun x ↦ f x - φ_fn x) 1 volume ≤ ENNReal.ofReal ε
      rw [hspl]
      exact (eLpNorm_add_le le_rfl).trans ((add_le_add ht1_le hφ_err_1).trans_eq
        (by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf))
    · have hspl : (fun x ↦ f x - φ_fn x) = (fun x ↦ f x - fR x) + (fun x ↦ fR x - φ_fn x) :=
        funext fun x ↦ by simp
      change eLpNorm (fun x ↦ f x - φ_fn x) p volume ≤ ENNReal.ofReal ε
      rw [hspl]
      exact (eLpNorm_add_le hp1).trans ((add_le_add htp_le
        (hφ_err_p.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans_eq
        (by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf))
  choose φ hφ1 hφp using hstep
  have hinv0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact ⟨φ,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0 (fun _ ↦ zero_le) hφ1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0 (fun _ ↦ zero_le) hφp⟩

/-- For every `f ∈ L¹(E, ℂ) ∩ L^p(E, ℂ)` (`1 ≤ p ≤ 2`, `p⁻¹ + q⁻¹ = 1`), the extended `L^p → L^q`
Fourier transform `fourierTransformLp` agrees a.e. with the classical Fourier integral `𝓕 f`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Consistency of L^1 and L^p Fourier transforms)"]
theorem hausdorff_young_lp_ae_eq_fourier {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {f : E → ℂ} (hf1 : Integrable f volume) (hfp : MemLp f p volume) :
    𝓕 f =ᵐ[volume] ((fourierTransformLp hp1 hp2 hpq (hfp.toLp f) : Lp ℂ q volume) : E → ℂ) := by
  have hp_nt : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  obtain ⟨φ, hφ1, hφp⟩ := exists_schwartz_approx_l1_lp hp1 hp_nt hf1 hfp
  have hφ_to_f : Tendsto (fun m : ℕ ↦ (φ m).toLp p volume) atTop (𝓝 (hfp.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hfp]
    refine hφp.congr fun m ↦ ?_
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(φ m).coeFn_toLp p volume] with x hx
    simp [hx]
  have hlp_lim : Tendsto (fun m : ℕ ↦ (𝓕 (φ m)).toLp q volume) atTop
      (𝓝 (fourierTransformLp hp1 hp2 hpq (hfp.toLp f))) := by
    have h := (fourierTransformLp hp1 hp2 hpq).continuous.continuousAt.tendsto.comp hφ_to_f
    exact h.congr fun m ↦ fourierTransformLp_toLp hp1 hp2 hpq (φ m)
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlp_lim).exists_seq_tendsto_ae
  have hpt : ∀ ξ : E, Tendsto (fun m : ℕ ↦ 𝓕 (φ m : E → ℂ) ξ) atTop (𝓝 (𝓕 f ξ)) := fun ξ ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (hφ1.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : ‖𝓕 (φ m : E → ℂ) ξ - 𝓕 f ξ‖ ≤ ∫ x : E, ‖f x - φ m x‖ := by
      have hi1 : Integrable (fun v : E ↦ Real.fourierChar (-⟪v, ξ⟫) • f v) volume :=
        hf1.norm.mono'
          ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            ((innerSL ℝ).flip ξ).continuous.neg)).aestronglyMeasurable.mul
            hf1.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ by simp [Circle.smul_def])
      have hi2 : Integrable (fun v : E ↦ Real.fourierChar (-⟪v, ξ⟫) • (φ m v)) volume :=
        (φ m).integrable.norm.mono'
          ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            ((innerSL ℝ).flip ξ).continuous.neg)).aestronglyMeasurable.mul
            (φ m).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ by simp [Circle.smul_def])
      rw [norm_sub_rev, Real.fourier_eq, Real.fourier_eq, ← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← smul_sub, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]))
    have hi_lt : ∫ x : E, ‖f x - φ m x‖ < ε := by
      have h1 := hN m hm
      change eLpNorm (f - ⇑(φ m)) 1 volume < ENNReal.ofReal ε at h1
      rw [eLpNorm_one_eq_lintegral_enorm (hf1.sub (φ m).integrable).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hf1.sub (φ m).integrable)] at h1
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ENNReal.toReal_ofReal hε.le] at this
    exact lt_of_le_of_lt hsub hi_lt
  filter_upwards [hns_ae,
    ae_all_iff.mpr fun k : ℕ ↦ (𝓕 (φ (ns k))).coeFn_toLp q volume] with ξ h1 h2
  have hL : Tendsto (fun k : ℕ ↦ ((𝓕 (φ (ns k))).toLp q volume : E → ℂ) ξ)
      atTop (𝓝 (𝓕 f ξ)) := by
    refine ((hpt ξ).comp (StrictMono.tendsto_atTop ‹StrictMono ns›)).congr fun k ↦ ?_
    rw [h2 k]; rfl
  exact tendsto_nhds_unique hL h1

/-! #### Weak Directional Derivatives, Mollification on `E`, and `H¹ ∩ x⁻¹L²` Heisenberg -/

/-- Weak directional derivative `∂_v f = g` on a finite-dimensional real inner product space `E`:
both `f` and `g` are locally integrable, and for every `φ ∈ C_c^∞(E, ℝ)`,
`∫ x, φ x • g x = -∫ x, (fderiv ℝ φ x v) • f x`. -/
def HasWeakDirDeriv (v : E) (f g : E → ℂ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x : E, φ x • g x = -∫ x : E, fderiv ℝ φ x v • f x

/-- Standard normalized smooth bump mollifier on `E` with radius `ε > 0`. -/
noncomputable def chyMollifier (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- Smooth mollification `(η_ε * v)(x) = ∫ y, η_ε(x - y) • v(y)` on `E`. -/
noncomputable def chyMollify (ε : ℝ) (hε : 0 < ε) (v : E → ℂ) (x : E) : ℂ :=
  ∫ y : E, (chyMollifier (E := E) ε hε).normed volume (x - y) • v y

private lemma lintegral_enorm_chyMollifier_normed {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y : E, ‖(chyMollifier (E := E) ε hε).normed volume y‖ₑ = 1 := by
  have hi : Integrable ((chyMollifier (E := E) ε hε).normed (volume : Measure E)) volume :=
    (chyMollifier (E := E) ε hε).integrable_normed
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
  have h1 : ∫ y : E, ‖(chyMollifier (E := E) ε hε).normed volume y‖ =
      ∫ y : E, (chyMollifier (E := E) ε hε).normed volume y :=
    integral_congr_ae (Eventually.of_forall fun y ↦
      Real.norm_of_nonneg ((chyMollifier (E := E) ε hε).nonneg_normed y))
  rw [h1, (chyMollifier (E := E) ε hε).integral_normed, ENNReal.ofReal_one]

lemma chyMollify_contDiff_top {ε : ℝ} (hε : 0 < ε) {v : E → ℂ} (hv : LocallyIntegrable v volume) :
    ContDiff ℝ (⊤ : ℕ∞) (chyMollify ε hε v) := by
  have heq : chyMollify ε hε v =
      MeasureTheory.convolution ((chyMollifier (E := E) ε hε).normed volume) v
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := funext fun x ↦ by
    unfold chyMollify
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun y : E ↦ (chyMollifier (E := E) ε hε).normed volume (x - y) • v y) volume x
    change ∫ y : E, (chyMollifier (E := E) ε hε).normed volume (x - y) • v y =
      ∫ y : E, (chyMollifier (E := E) ε hε).normed volume y • v (x - y)
    have h' : ∫ y : E, (chyMollifier (E := E) ε hε).normed volume (x - (x - y)) • v (x - y) =
        ∫ y : E, (chyMollifier (E := E) ε hε).normed volume (x - y) • v y := h
    simpa only [sub_sub_cancel] using h'.symm
  rw [heq]
  exact (chyMollifier (E := E) ε hε).hasCompactSupport_normed.contDiff_convolution_left _
    (chyMollifier (E := E) ε hε).contDiff_normed hv

lemma chyMollify_hasCompactSupport {ε R : ℝ} (hε : 0 < ε) {v : E → ℂ}
    (hsupp : ∀ x : E, R < ‖x‖ → v x = 0) :
    HasCompactSupport (chyMollify ε hε v) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (max R 0 + ε)) fun x hx ↦ ?_
  by_contra hnot
  apply hx
  change ∫ y : E, (chyMollifier (E := E) ε hε).normed volume (x - y) • v y = 0
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : R < ‖y‖
  · simp [hsupp y hy]
  · push Not at hy
    have hdist : ε ≤ dist (x - y) 0 := by
      rw [dist_zero_right]
      have hxgt : max R 0 + ε < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      have htri := norm_add_le (x - y) y
      rw [sub_add_cancel] at htri
      linarith [le_max_left R 0]
    have h0 : (chyMollifier (E := E) ε hε).normed volume (x - y) = 0 := by
      rw [ContDiffBump.normed_def,
        (chyMollifier (E := E) ε hε).zero_of_le_dist hdist, zero_div]
    simp [h0]

/-- Exact `L²` norm contraction for mollification on `E`. -/
lemma eLpNorm_two_chyMollify_le {ε : ℝ} (hε : 0 < ε) {v : E → ℂ} (hv : MemLp v 2 volume) :
    eLpNorm (chyMollify ε hε v) 2 volume ≤ eLpNorm v 2 volume := by
  set φ := chyMollifier (E := E) ε hε
  have heq : chyMollify ε hε v = fun x : E ↦ ∫ y : E, φ.normed volume y • v (x - y) :=
    funext fun x ↦ by
      unfold chyMollify
      have h := MeasureTheory.integral_sub_left_eq_self
        (fun y : E ↦ φ.normed volume (x - y) • v y) volume x
      simpa only [sub_sub_cancel] using h.symm
  rw [heq]
  have hsub_meas : Measurable (fun q : E × E ↦ q.1 - q.2) := measurable_fst.sub measurable_snd
  have hqmp : Measure.QuasiMeasurePreserving (fun q : E × E ↦ q.1 - q.2)
      (volume.prod volume) volume := by
    refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
    have hz : ∀ x : E, volume (Prod.mk x ⁻¹' ((fun q : E × E ↦ q.1 - q.2) ⁻¹' s)) = 0 :=
      fun x ↦ by
        change volume ((fun y : E ↦ x - y) ⁻¹' s) = 0
        rw [(volume.measurePreserving_sub_left x).measure_preimage hs.nullMeasurableSet]
        exact hs0
    simp [hz]
  have hm_prod : AEStronglyMeasurable (fun q : E × E ↦ φ.normed volume q.2 • v (q.1 - q.2))
      (volume.prod volume) :=
    (φ.integrable_normed.aestronglyMeasurable.comp_snd (μ := (volume : Measure E))).smul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  have hpt : ∀ x : E, ‖∫ y : E, φ.normed volume y • v (x - y)‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ ^ (2 : ℝ) := fun x ↦ by
    have hnorm : ‖∫ y : E, φ.normed volume y • v (x - y)‖ₑ ≤
        ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun _ ↦ enorm_smul _ _)
    have hfac : ∀ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ =
        ‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) *
          (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y)‖ₑ) := fun y ↦ by
      by_cases h0 : ‖φ.normed volume y‖ₑ = 0
      · simp [h0]
      · rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0 enorm_ne_top,
          show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hcs := calc ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ
        = ∫⁻ y : E, ‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) *
            (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y)‖ₑ) := lintegral_congr hfac
      _ ≤ (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y)‖ₑ) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
            (φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _)
            ((φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _).mul
              (hv.aestronglyMeasurable.comp_measurePreserving
                (volume.measurePreserving_sub_left x)).enorm)
      _ = (∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          have h1 : (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) = 1 := by
            have : (fun y : E ↦ (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) =
                fun y : E ↦ ‖φ.normed volume y‖ₑ := funext fun y ↦ by
              rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
            rw [this, lintegral_enorm_chyMollifier_normed, ENNReal.one_rpow]
          rw [h1, one_mul]
          congr 1; refine lintegral_congr fun y ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hpow := ENNReal.rpow_le_rpow (hnorm.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
  have hton : ∫⁻ x : E, ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ ^ (2 : ℝ) =
      ∫⁻ x : E, ‖v x‖ₑ ^ (2 : ℝ) := by
    have hm_t : AEMeasurable (fun q : E × E ↦ ‖φ.normed volume q.2‖ₑ * ‖v (q.1 - q.2)‖ₑ ^ (2 : ℝ))
        (volume.prod volume) :=
      (φ.integrable_normed.aestronglyMeasurable.enorm.comp_snd (μ := (volume : Measure E))).mul
        ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).enorm.pow_const (2 : ℝ))
    rw [lintegral_lintegral_swap hm_t]
    have hinner : ∀ y : E, ∫⁻ x : E, ‖φ.normed volume y‖ₑ * ‖v (x - y)‖ₑ ^ (2 : ℝ) =
        ‖φ.normed volume y‖ₑ * ∫⁻ x : E, ‖v x‖ₑ ^ (2 : ℝ) := fun y ↦ by
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      congr 1
      have hmp : MeasurePreserving (fun x : E ↦ x - y) volume volume := by
        simpa only [sub_eq_add_neg] using
          MeasureTheory.measurePreserving_add_right (volume : Measure E) (-y)
      exact hmp.lintegral_comp_emb (Homeomorph.subRight y).measurableEmbedding
        (fun x ↦ ‖v x‖ₑ ^ (2 : ℝ))
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ φ.integrable_normed.aestronglyMeasurable.enorm,
      lintegral_enorm_chyMollifier_normed, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hm_prod.integral_prod_right',
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans_eq hton) (by norm_num)

/-- Strong `L²` convergence `chyMollify (k + 1)⁻¹ v → v` on any finite-dimensional `E`. -/
theorem tendsto_eLpNorm_two_chyMollify_sub {v : E → ℂ} (hv : MemLp v 2 volume) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x : E ↦ chyMollify ((k : ℝ) + 1)⁻¹ (by positivity) v x - v x) 2 volume)
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  set r : ℝ := (min ε 1).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos
    (lt_min hε (by norm_num)).ne' (lt_of_le_of_lt (min_le_right _ _) (by norm_num)).ne
  have hr_le : ENNReal.ofReal r ≤ ε :=
    (ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) (by norm_num)).ne).le.trans
      (min_le_left _ _)
  -- Step 1: Uniform `L²` continuity of translation for `v ∈ L²(E, ℂ)`.
  have htrans : ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ‖y‖ < δ →
      eLpNorm (fun x : E ↦ v (x - y) - v x) 2 volume ≤ ENNReal.ofReal r := by
    obtain ⟨g, hg_cs, hg_c, hg_bd⟩ := MeasureTheory.MemLp.exist_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hv (by positivity : 0 < r / 3)
    have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_c.continuous
    obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : E)
    set B : Set E := Metric.closedBall (0 : E) (max R 0 + 1)
    have hvolB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : E) (by positivity)).ne'
      measure_closedBall_lt_top.ne
    set α : ℝ := r / (3 * ((volume B).toReal ^ (1 / (2 : ℝ)) + 1))
    obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc α (by positivity)
    refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun y hy ↦ ?_⟩
    have hyδ : ‖y‖ < δ₀ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    have hmp : MeasurePreserving (fun x : E ↦ x - y) volume volume := by
      simpa only [sub_eq_add_neg] using
        MeasureTheory.measurePreserving_add_right (volume : Measure E) (-y)
    have htr_eq : eLpNorm (fun x : E ↦ v (x - y) - g (x - y)) 2 volume =
        eLpNorm (v - g) 2 volume :=
      eLpNorm_comp_measurePreserving
        (hv.aestronglyMeasurable.sub hg_c.continuous.aestronglyMeasurable) hmp
    have hg_tr : eLpNorm (fun x : E ↦ g (x - y) - g x) 2 volume ≤ ENNReal.ofReal (r / 3) := by
      have hgm : AEStronglyMeasurable (fun x : E ↦ g (x - y) - g x) volume :=
        (hg_c.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.sub
          hg_c.continuous.aestronglyMeasurable
      have hpt : ∀ x : E, ‖g (x - y) - g x‖ₑ ≤ B.indicator (fun _ ↦ ENNReal.ofReal α) x :=
        fun x ↦ by
          by_cases hx : x ∈ B
          · simp only [Set.indicator_of_mem hx, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← dist_eq_norm]
            exact (huc (by
              rw [dist_eq_norm, show x - y - x = -y by abel, norm_neg]; exact hyδ)).le
          · have hxR : x ∉ Metric.closedBall (0 : E) R := fun hm ↦
              hx (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) hm)
            have hxyR : x - y ∉ Metric.closedBall (0 : E) R := fun hm ↦ by
              apply hx
              rw [Metric.mem_closedBall, dist_zero_right]
              have h1 : ‖x - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hm
              calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
                _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
                _ ≤ max R 0 + 1 := add_le_add (h1.trans (le_max_left R 0)) hy1.le
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxR (hR hm),
              image_eq_zero_of_notMem_tsupport fun hm ↦ hxyR (hR hm)]
      calc eLpNorm (fun x : E ↦ g (x - y) - g x) 2 volume
          ≤ eLpNorm (B.indicator fun _ ↦ α) 2 volume :=
            eLpNorm_mono_enorm_ae hgm (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ B
              · simpa [hx, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ α)] using hpt x
              · simpa [hx] using hpt x)
        _ = ENNReal.ofReal α * (volume B) ^ (1 / (2 : ℝ)) := by
            rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
              (by norm_num) (by norm_num),
              ENNReal.toReal_ofNat, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ α)]
        _ = ENNReal.ofReal (α * (volume B).toReal ^ (1 / (2 : ℝ))) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ α)]
            congr 1
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
              ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
        _ ≤ ENNReal.ofReal (r / 3) := ENNReal.ofReal_le_ofReal (by
            dsimp only [α]
            have hnn : 0 ≤ (volume B).toReal ^ (1 / (2 : ℝ)) := Real.rpow_nonneg hvolB_pos.le _
            calc r / (3 * ((volume B).toReal ^ (1 / (2 : ℝ)) + 1)) *
                    (volume B).toReal ^ (1 / (2 : ℝ))
                ≤ r / (3 * ((volume B).toReal ^ (1 / (2 : ℝ)) + 1)) *
                    ((volume B).toReal ^ (1 / (2 : ℝ)) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = r / 3 := by
                field_simp [(by linarith : (volume B).toReal ^ (1 / (2 : ℝ)) + 1 ≠ 0)])
    have hspl : (fun x : E ↦ v (x - y) - v x) =
        ((fun x : E ↦ v (x - y) - g (x - y)) + (fun x : E ↦ g (x - y) - g x)) + (g - v) :=
      funext fun x ↦ by simp
    have hgv : eLpNorm (g - v) 2 volume = eLpNorm (v - g) 2 volume := by
      rw [show g - v = -(v - g) by ext x; simp, eLpNorm_neg]
    rw [hspl]
    calc eLpNorm _ 2 volume
        ≤ (eLpNorm (fun x ↦ v (x - y) - g (x - y)) 2 volume +
            eLpNorm (fun x ↦ g (x - y) - g x) 2 volume) + eLpNorm (g - v) 2 volume :=
          (eLpNorm_add_le (by norm_num)).trans
            (add_le_add (eLpNorm_add_le (by norm_num)) le_rfl)
      _ ≤ (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) + ENNReal.ofReal (r / 3) := by
          rw [htr_eq, hgv]
          exact add_le_add (add_le_add hg_bd hg_tr) hg_bd
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  obtain ⟨δ, hδ, htr⟩ := htrans
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun k hk ↦ ?_⟩
  set rad : ℝ := ((k : ℝ) + 1)⁻¹
  have hrad_pos : 0 < rad := by positivity
  have hrad_lt : rad < δ := by
    rw [show rad = ((k : ℝ) + 1)⁻¹ from rfl, inv_lt_comm₀ (by positivity) hδ]
    linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  set φ := chyMollifier (E := E) rad hrad_pos
  have hsub_eq : ∀ x : E, chyMollify rad hrad_pos v x - v x =
      ∫ y : E, φ.normed volume y • (v (x - y) - v x) := fun x ↦ by
    unfold chyMollify
    have hch := MeasureTheory.integral_sub_left_eq_self
      (fun y : E ↦ φ.normed volume (x - y) • v y) volume x
    rw [show ∫ y : E, φ.normed volume (x - y) • v y =
        ∫ y : E, φ.normed volume y • v (x - y) by simpa only [sub_sub_cancel] using hch.symm]
    have hi1 : Integrable (fun y : E ↦ φ.normed volume y • v (x - y)) volume := by
      have hloc := hv.locallyIntegrable (by norm_num)
      have hloc_x : LocallyIntegrable (fun y : E ↦ v (x - y)) volume := fun y ↦ by
        obtain ⟨s, hs, hi⟩ := hloc (x - y)
        refine ⟨(fun t ↦ x - t) ⁻¹' s,
          (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
        exact ((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
          (Homeomorph.subLeft x).measurableEmbedding).mpr hi
      exact hloc_x.integrable_smul_left_of_hasCompactSupport
        φ.continuous_normed φ.hasCompactSupport_normed
    have hi2 : Integrable (fun y : E ↦ φ.normed volume y • v x) volume :=
      φ.integrable_normed.smul_const (v x)
    have hv_eq : ∫ y : E, φ.normed volume y • v x = v x := by
      rw [integral_smul_const, φ.integral_normed, one_smul]
    conv_lhs => rw [← hv_eq]
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
  have hpt : ∀ x : E, ‖chyMollify rad hrad_pos v x - v x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    rw [hsub_eq x]
    have hnorm : ‖∫ y : E, φ.normed volume y • (v (x - y) - v x)‖ₑ ≤
        ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun _ ↦ enorm_smul _ _)
    have hfac : ∀ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ =
        ‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) *
          (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y) - v x‖ₑ) := fun y ↦ by
      by_cases h0 : ‖φ.normed volume y‖ₑ = 0
      · simp [h0]
      · rw [← mul_assoc, ← ENNReal.rpow_add _ _ h0 enorm_ne_top,
          show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hcs := calc ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ
        = ∫⁻ y : E, ‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) *
            (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y) - v x‖ₑ) := lintegral_congr hfac
      _ ≤ (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ)) * ‖v (x - y) - v x‖ₑ) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
            (φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _)
            ((φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _).mul
              ((hv.aestronglyMeasurable.comp_measurePreserving
                (volume.measurePreserving_sub_left x)).sub aestronglyMeasurable_const).enorm)
      _ = (∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          have h1 : (∫⁻ y : E, (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) = 1 := by
            have : (fun y : E ↦ (‖φ.normed volume y‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) =
                fun y : E ↦ ‖φ.normed volume y‖ₑ := funext fun y ↦ by
              rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
            rw [this, lintegral_enorm_chyMollifier_normed, ENNReal.one_rpow]
          rw [h1, one_mul]
          congr 1; refine lintegral_congr fun y ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hpow := ENNReal.rpow_le_rpow (hnorm.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
  have hsub_meas : Measurable (fun q : E × E ↦ q.1 - q.2) := measurable_fst.sub measurable_snd
  have hqmp : Measure.QuasiMeasurePreserving (fun q : E × E ↦ q.1 - q.2)
      (volume.prod volume) volume := by
    refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
    have hz : ∀ x : E, volume (Prod.mk x ⁻¹' ((fun q : E × E ↦ q.1 - q.2) ⁻¹' s)) = 0 :=
      fun x ↦ by
        change volume ((fun y : E ↦ x - y) ⁻¹' s) = 0
        rw [(volume.measurePreserving_sub_left x).measure_preimage hs.nullMeasurableSet]
        exact hs0
    simp [hz]
  have hm_t : AEMeasurable
      (fun q : E × E ↦ ‖φ.normed volume q.2‖ₑ * ‖v (q.1 - q.2) - v q.1‖ₑ ^ (2 : ℝ))
      (volume.prod volume) :=
    (φ.integrable_normed.aestronglyMeasurable.enorm.comp_snd (μ := (volume : Measure E))).mul
      (((hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
        (hv.aestronglyMeasurable.comp_fst (ν := (volume : Measure E)))).enorm.pow_const (2 : ℝ))
  have hton : ∫⁻ x : E, ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (r ^ 2) := by
    rw [lintegral_lintegral_swap hm_t]
    have hinner : ∀ y : E, ∫⁻ x : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ (2 : ℝ) ≤
        ‖φ.normed volume y‖ₑ * ENNReal.ofReal (r ^ 2) := fun y ↦ by
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      by_cases hy : ‖y‖ < rad
      · have hbd := htr y (lt_trans hy hrad_lt)
        have hmp : MeasurePreserving (fun x : E ↦ x - y) volume volume := by
          simpa only [sub_eq_add_neg] using
            MeasureTheory.measurePreserving_add_right (volume : Measure E) (-y)
        change eLpNorm ((v ∘ fun x : E ↦ x - y) - v) 2 volume ≤ _ at hbd
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          ((hv.aestronglyMeasurable.comp_measurePreserving hmp).sub hv.aestronglyMeasurable),
          ENNReal.toReal_ofNat] at hbd
        have hpow := ENNReal.rpow_le_rpow hbd (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hr_pos.le (by norm_num), Real.rpow_two] at hpow
        exact mul_le_mul' le_rfl hpow
      · have h0 : φ.normed volume y = 0 := by
          rw [ContDiffBump.normed_def,
            φ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hy), zero_div]
        simp [h0]
    calc ∫⁻ y : E, ∫⁻ x : E, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ y : E, ‖φ.normed volume y‖ₑ * ENNReal.ofReal (r ^ 2) := lintegral_mono hinner
      _ = (∫⁻ y : E, ‖φ.normed volume y‖ₑ) * ENNReal.ofReal (r ^ 2) :=
          lintegral_mul_const'' _ φ.integrable_normed.aestronglyMeasurable.enorm
      _ = ENNReal.ofReal (r ^ 2) := by rw [lintegral_enorm_chyMollifier_normed, one_mul]
  have hsub_m : AEStronglyMeasurable
      (fun x : E ↦ chyMollify rad hrad_pos v x - v x) volume :=
    (chyMollify_contDiff_top hrad_pos (hv.locallyIntegrable (by norm_num))).continuous
      |>.aestronglyMeasurable.sub hv.aestronglyMeasurable
  rw [show eLpNorm (fun x : E ↦ chyMollify rad hrad_pos v x - v x) 2 volume =
      (∫⁻ x : E, ‖chyMollify rad hrad_pos v x - v x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hsub_m]; norm_num]
  calc (∫⁻ x : E, ‖chyMollify rad hrad_pos v x - v x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (r ^ 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans hton) (by norm_num)
    _ = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num),
          ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
          Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    _ ≤ ε := hr_le

/-- Differentiation under the convolution integral for `ψ ∈ C_c^∞(E, ℝ)` and `v ∈ L¹_loc(E, ℂ)`. -/
private lemma fderiv_chyConv_left {ψ : E → ℝ} (hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ) {v : E → ℂ} (hv : LocallyIntegrable v volume) (x w : E) :
    fderiv ℝ (fun z : E ↦ ∫ y : E, ψ (z - y) • v y) x w =
      ∫ y : E, fderiv ℝ ψ (x - y) w • v y := by
  obtain ⟨R, hR⟩ := hψ_cs.isBounded.subset_closedBall (0 : E)
  set K_y : Set E := Metric.closedBall x (max R 0 + 1)
  have hψ1_c : Continuous (fun z : E ↦ fderiv ℝ ψ z) :=
    (hψ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_bound_of_continuousOn
    hψ1_c.continuousOn
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self (le_max_right _ _)))
  have hψ1_bd : ∀ z : E, ‖fderiv ℝ ψ z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : E) (max R 0)
    · exact hM z hz
    · have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have hmem : z ∈ (Metric.closedBall (0 : E) R)ᶜ := fun hm ↦
          hz (Metric.closedBall_subset_closedBall (le_max_left R 0) hm)
        filter_upwards [(Metric.isClosed_closedBall (x := (0 : E)) (ε := R)
          ).isOpen_compl.mem_nhds hmem] with t ht
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hR hm)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hM_nn
  let bound : E → ℝ := K_y.indicator fun y ↦ M * ‖v y‖
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hv.integrableOn_isCompact (isCompact_closedBall _ _)).norm.const_mul M)
  have hF_fd : ∀ z ∈ Metric.ball x 1, ∀ y : E,
      HasFDerivAt (fun t : E ↦ ψ (t - y) • v y) ((fderiv ℝ ψ (z - y)).smulRight (v y)) z :=
    fun z _ y ↦
      (((hψ_c.differentiable (by simp) (z - y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by ext u; simp)).smul_const (v y)
  have hF_bd : ∀ y : E, ∀ z ∈ Metric.ball x 1,
      ‖(fderiv ℝ ψ (z - y)).smulRight (v y)‖ ≤ bound y := fun y z hz ↦ by
    by_cases hy : y ∈ K_y
    · simp only [bound, Set.indicator_of_mem hy]
      exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
        (mul_le_mul_of_nonneg_right (hψ1_bd _) (norm_nonneg _))
    · simp only [bound, Set.indicator_of_notMem hy]
      have hev : ψ =ᶠ[𝓝 (z - y)] fun _ ↦ (0 : ℝ) := by
        have hmem : z - y ∈ (Metric.closedBall (0 : E) R)ᶜ := fun hm ↦ by
          apply hy
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : ‖z - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hm
          have h2 : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          calc ‖y - x‖ = ‖(z - x) - (z - y)‖ := by congr 1; abel
            _ ≤ ‖z - x‖ + ‖z - y‖ := norm_sub_le _ _
            _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
        filter_upwards [(Metric.isClosed_closedBall (x := (0 : E)) (ε := R)
          ).isOpen_compl.mem_nhds hmem] with t ht
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hR hm)
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hF'_m : AEStronglyMeasurable (fun y : E ↦ (fderiv ℝ ψ (x - y)).smulRight (v y)) volume :=
    (ContinuousLinearMap.smulRightL ℝ E ℂ).aestronglyMeasurable_comp₂
      (hψ1_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      hv.aestronglyMeasurable
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball x 1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Eventually.of_forall fun z ↦
      (hv.integrable_smul_left_of_hasCompactSupport
        (hψ_c.continuous.comp (continuous_const.sub continuous_id))
        (hψ_cs.comp_homeomorph (Homeomorph.subLeft z))).aestronglyMeasurable)
    (hv.integrable_smul_left_of_hasCompactSupport
      (hψ_c.continuous.comp (continuous_const.sub continuous_id))
      (hψ_cs.comp_homeomorph (Homeomorph.subLeft x)))
    hF'_m
    (Eventually.of_forall hF_bd)
    hbound_int
    (Eventually.of_forall fun y z hz ↦ hF_fd z hz y)
  change HasFDerivAt (fun z : E ↦ ∫ y : E, ψ (z - y) • v y)
    (∫ y : E, (fderiv ℝ ψ (x - y)).smulRight (v y)) x at hres
  rw [hres.fderiv, ContinuousLinearMap.integral_apply
    (Integrable.mono' hbound_int hF'_m
      (Eventually.of_forall fun y ↦ hF_bd y x (Metric.mem_ball_self zero_lt_one)))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)

/-- Exact commutation of weak directional derivative with mollification:
`∂_v (η_ε * f) = η_ε * (∂_v f)`. -/
lemma dirDeriv_chyMollify_eq {v : E} {ε : ℝ} (hε : 0 < ε) {f g : E → ℂ}
    (hfg : HasWeakDirDeriv v f g) (x : E) :
    fderiv ℝ (chyMollify ε hε f) x v = chyMollify ε hε g x := by
  set ψ := (chyMollifier (E := E) ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (chyMollifier (E := E) ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (chyMollifier (E := E) ε hε).hasCompactSupport_normed
  change fderiv ℝ (fun z : E ↦ ∫ y : E, ψ (z - y) • f y) x v = ∫ y : E, ψ (x - y) • g y
  rw [fderiv_chyConv_left hψ_c hψ_cs hfg.1 x v]
  let φ_x : E → ℝ := fun y ↦ ψ (x - y)
  have hφx_c : ContDiff ℝ (⊤ : ℕ∞) φ_x := hψ_c.comp (contDiff_const.sub contDiff_id)
  have hφx_cs : HasCompactSupport φ_x := hψ_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hfd : ∀ y : E, fderiv ℝ φ_x y v = -fderiv ℝ ψ (x - y) v := fun y ↦ by
    have ha : HasFDerivAt φ_x (-(fderiv ℝ ψ (x - y))) y :=
      ((hψ_c.differentiable (by simp) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).congr_fderiv (by ext t; simp)
    rw [ha.fderiv]; simp
  rw [hfg.2.2 φ_x hφx_c hφx_cs, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [hfd y, neg_smul, neg_neg])

/-- Smooth cutoff `χ(R⁻¹ • x)` equal to `1` on `closedBall 0 R` and `0` outside `closedBall 0 (2R)`
(for `R > 0`). -/
noncomputable def chyCutoff (R : ℝ) (x : E) : ℝ :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)) (R⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chyCutoff (E := E) R) :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).contDiff.comp
    (contDiff_id.const_smul R⁻¹)

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (chyCutoff (E := E) R) :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_nonneg (R : ℝ) (x : E) : 0 ≤ chyCutoff R x :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).nonneg

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_le_one (R : ℝ) (x : E) : chyCutoff R x ≤ 1 :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).le_one

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : chyCutoff R x = 1 :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hR).mpr (by dsimp only; linarith))

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R < ‖x‖) : chyCutoff R x = 0 :=
  (⟨1, 2, zero_lt_one, by norm_num⟩ : ContDiffBump (0 : E)).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (le_inv_mul_iff₀ hR).mpr (by dsimp only; linarith))

omit [MeasurableSpace E] [BorelSpace E] in
lemma chyCutoff_fderiv_bound (v : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {R : ℝ}, 0 < R → ∀ x : E, |fderiv ℝ (chyCutoff R) x v| ≤ R⁻¹ * M := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hχ_c : ContDiff ℝ (⊤ : ℕ∞) (χ : E → ℝ) := χ.contDiff (n := (⊤ : ℕ∞))
  have hc : Continuous (fun z : E ↦ fderiv ℝ χ z v) :=
    (hχ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun {R} hR x ↦ ?_⟩
  have h1 : HasFDerivAt (chyCutoff R)
      ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    (hχ_c.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hx : ‖R⁻¹ • x‖ ≤ 2
  · have hb := hB (R⁻¹ • x) (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  · push Not at hx
    have hev : (χ : E → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
    rw [hev.fderiv_eq, fderiv_const_apply]; simp

private lemma locallyIntegrable_smul_cont {α : E → ℝ} {v : E → ℂ}
    (hα : Continuous α) (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ α x • v x) volume := fun x ↦ by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hα.continuousOn
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hi := hv.integrableOn_isCompact (isCompact_closedBall x 1)
  refine (hi.norm.const_mul (max C 0)).mono'
    (hα.aestronglyMeasurable.smul hv.aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _)

/-- Leibniz rule for weak directional derivative multiplied by a smooth cutoff `χ ∈ C_c^∞(E, ℝ)`. -/
lemma hasWeakDirDeriv_smul_cutoff {v : E} {f g : E → ℂ} (hfg : HasWeakDirDeriv v f g)
    {χ : E → ℝ} (hχ_c : ContDiff ℝ (⊤ : ℕ∞) χ) (_hχ_cs : HasCompactSupport χ) :
    HasWeakDirDeriv v (fun x ↦ χ x • f x)
      (fun x ↦ χ x • g x + fderiv ℝ χ x v • f x) := by
  have hχ1_c : Continuous (fun x : E ↦ fderiv ℝ χ x v) :=
    (hχ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  refine ⟨locallyIntegrable_smul_cont hχ_c.continuous hfg.1,
    (locallyIntegrable_smul_cont hχ_c.continuous hfg.2.1).add
      (locallyIntegrable_smul_cont hχ1_c hfg.1), fun φ hφ_c hφ_cs ↦ ?_⟩
  have hφχ_c : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ x * χ x) := hφ_c.mul hχ_c
  have hφχ_cs : HasCompactSupport (fun x ↦ φ x * χ x) := hφ_cs.mul_right
  have hibp := hfg.2.2 (fun x ↦ φ x * χ x) hφχ_c hφχ_cs
  have hprod : ∀ x : E, fderiv ℝ (fun y ↦ φ y * χ y) x v =
      fderiv ℝ φ x v * χ x + φ x * fderiv ℝ χ x v := fun x ↦ by
    have ha := (hφ_c.differentiable (by simp) x).hasFDerivAt.mul
      (hχ_c.differentiable (by simp) x).hasFDerivAt
    have hf : fderiv ℝ (fun y ↦ φ y * χ y) x = φ x • fderiv ℝ χ x + χ x • fderiv ℝ φ x :=
      ha.fderiv
    rw [hf, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hi1 : Integrable (fun x : E ↦ (φ x * χ x) • g x) volume :=
    hfg.2.1.integrable_smul_left_of_hasCompactSupport hφχ_c.continuous hφχ_cs
  have hi2 : Integrable (fun x : E ↦ (φ x * fderiv ℝ χ x v) • f x) volume :=
    hfg.1.integrable_smul_left_of_hasCompactSupport (hφ_c.continuous.mul hχ1_c) hφ_cs.mul_right
  have hφ1_c : Continuous (fun x : E ↦ fderiv ℝ φ x v) :=
    (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have hφ1_cs : HasCompactSupport (fun x : E ↦ fderiv ℝ φ x v) :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
  have hi3 : Integrable (fun x : E ↦ (fderiv ℝ φ x v * χ x) • f x) volume :=
    hfg.1.integrable_smul_left_of_hasCompactSupport (hφ1_c.mul hχ_c.continuous) hφ1_cs.mul_right
  have hL : ∫ x : E, φ x • (χ x • g x + fderiv ℝ χ x v • f x) =
      (∫ x : E, (φ x * χ x) • g x) + ∫ x : E, (φ x * fderiv ℝ χ x v) • f x := by
    calc ∫ x : E, φ x • (χ x • g x + fderiv ℝ χ x v • f x)
        = ∫ x : E, ((φ x * χ x) • g x + (φ x * fderiv ℝ χ x v) • f x) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_add, mul_smul])
      _ = (∫ x : E, (φ x * χ x) • g x) + ∫ x : E, (φ x * fderiv ℝ χ x v) • f x :=
          integral_add hi1 hi2
  rw [hL, hibp]
  have hsplit : ∫ x : E, fderiv ℝ (fun y ↦ φ y * χ y) x v • f x =
      (∫ x : E, (fderiv ℝ φ x v * χ x) • f x) + ∫ x : E, (φ x * fderiv ℝ χ x v) • f x := by
    calc ∫ x : E, fderiv ℝ (fun y ↦ φ y * χ y) x v • f x
        = ∫ x : E, ((fderiv ℝ φ x v * χ x) • f x + (φ x * fderiv ℝ χ x v) • f x) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [hprod x, add_smul])
      _ = (∫ x : E, (fderiv ℝ φ x v * χ x) • f x) + ∫ x : E, (φ x * fderiv ℝ χ x v) • f x :=
          integral_add hi3 hi2
  rw [hsplit]
  have hR : ∫ x : E, fderiv ℝ φ x v • (χ x • f x) =
      ∫ x : E, (fderiv ℝ φ x v * χ x) • f x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_smul])
  rw [hR]; abel

/-- **Exact `L²` Fourier Differentiation Identity** for ANY `f, g ∈ L²(E, ℂ)` with
`HasWeakDirDeriv v f g`: `𝓕 g =ᵐ 2π i ⟪ξ, v⟫ 𝓕 f`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (L^2 Fourier differentiation formula)"]
theorem fourierLp_weakDirDeriv {v : E} {f g : E → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hfg : HasWeakDirDeriv v f g) :
    ((𝓕 (hg.toLp g) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫ : ℂ)) *
        (𝓕 (hf.toLp f) : Lp ℂ 2 volume) ξ := by
  set Ff : Lp ℂ 2 volume := 𝓕 (hf.toLp f)
  set Fg : Lp ℂ 2 volume := 𝓕 (hg.toLp g)
  set rhs : E → ℂ := fun ξ : E ↦ (2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫ : ℂ)) * Ff ξ
  have hloc1 : LocallyIntegrable (fun ξ : E ↦ conj (Fg ξ)) volume :=
    ((Lp.memLp Fg).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Fg))
      (Eventually.of_forall fun _ ↦ by simp)).locallyIntegrable (by norm_num)
  have hloc2 : LocallyIntegrable (fun ξ : E ↦ conj (rhs ξ)) volume := fun ξ₀ ↦ by
    refine ⟨Metric.closedBall ξ₀ 1, Metric.closedBall_mem_nhds ξ₀ zero_lt_one, ?_⟩
    have hF_on : IntegrableOn (fun ξ : E ↦ ‖Ff ξ‖) (Metric.closedBall ξ₀ 1) volume :=
      (((Lp.memLp Ff).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall _ _)).norm
    refine (hF_on.const_mul (2 * Real.pi * ‖v‖ * (‖ξ₀‖ + 1))).mono' ?_ ?_
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((innerSL ℝ).flip v).continuous)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable Ff))).restrict
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      dsimp only [rhs]
      rw [RCLike.norm_conj, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hξ_bd : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
        have h1 : ‖ξ - ξ₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
        calc ‖ξ‖ = ‖(ξ - ξ₀) + ξ₀‖ := by congr 1; abel
          _ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
          _ ≤ ‖ξ₀‖ + 1 := by linarith
      have hin : |⟪ξ, v⟫| ≤ ‖v‖ * (‖ξ₀‖ + 1) := by
        calc |⟪ξ, v⟫| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
          _ ≤ (‖ξ₀‖ + 1) * ‖v‖ := mul_le_mul_of_nonneg_right hξ_bd (norm_nonneg v)
          _ = ‖v‖ * (‖ξ₀‖ + 1) := mul_comm _ _
      have h2pi : 0 ≤ 2 * Real.pi := mul_nonneg two_pos.le Real.pi_pos.le
      calc 2 * Real.pi * |⟪ξ, v⟫| * ‖Ff ξ‖
          ≤ 2 * Real.pi * (‖v‖ * (‖ξ₀‖ + 1)) * ‖Ff ξ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin h2pi) (norm_nonneg _)
        _ = 2 * Real.pi * ‖v‖ * (‖ξ₀‖ + 1) * ‖Ff ξ‖ := by ring
  have hconj : (fun ξ : E ↦ conj (Fg ξ)) =ᵐ[volume] fun ξ : E ↦ conj (rhs ξ) :=
    ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun φ hφ_c hφ_cs ↦ by
      let φS : 𝓢(E, ℂ) :=
        (hφ_cs.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hφ_c)
      set ψ : 𝓢(E, ℂ) := 𝓕⁻ φS
      have htg : (fun ξ : E ↦ ⟪ξ, v⟫).HasTemperateGrowth :=
        ((innerSL ℝ).flip v).hasTemperateGrowth
      -- Weak IBP against any Schwartz function `ψ` (proved by cutoff `χ_n` + DCT)
      have hibp_schwartz : ∫ x : E, conj (g x) * ψ x =
          -∫ x : E, conj (f x) * LineDeriv.lineDerivOp v ψ x := by
        have hcomp_ibp : ∀ (w : E → ℂ) (χ : E → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            ∫ x : E, χ x • (conj (g x) * ψ x) =
              -∫ x : E, (fderiv ℝ χ x v • (conj (f x) * ψ x) +
                χ x • (conj (f x) * LineDeriv.lineDerivOp v ψ x)) := by
          intro _ χ hχ_c hχ_cs
          have hre_c : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ χ x * (ψ x).re) :=
            hχ_c.mul (Complex.reCLM.contDiff.comp (ψ.smooth ⊤))
          have him_c : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ χ x * (ψ x).im) :=
            hχ_c.mul (Complex.imCLM.contDiff.comp (ψ.smooth ⊤))
          have hre_cs : HasCompactSupport (fun x : E ↦ χ x * (ψ x).re) := hχ_cs.mul_right
          have him_cs : HasCompactSupport (fun x : E ↦ χ x * (ψ x).im) := hχ_cs.mul_right
          have hre := congrArg (fun z : ℂ ↦ conj z) (hfg.2.2 (fun x ↦ χ x * (ψ x).re) hre_c hre_cs)
          have him := congrArg (fun z : ℂ ↦ conj z) (hfg.2.2 (fun x ↦ χ x * (ψ x).im) him_c him_cs)
          have h1 : ∫ x : E, χ x • (conj (g x) * ψ x) =
              conj (∫ x : E, (χ x * (ψ x).re) • g x) +
                Complex.I * conj (∫ x : E, (χ x * (ψ x).im) • g x) := by
            have hi_re : Integrable (fun x : E ↦ conj ((χ x * (ψ x).re) • g x)) volume := by
              have h := hfg.2.1.integrable_smul_left_of_hasCompactSupport hre_c.continuous hre_cs
              exact h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
                h.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by simp)
            have hi_im : Integrable (fun x : E ↦ Complex.I * conj ((χ x * (ψ x).im) • g x))
                volume := by
              have h := hfg.2.1.integrable_smul_left_of_hasCompactSupport him_c.continuous him_cs
              exact (h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
                h.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by simp)).const_mul Complex.I
            rw [show conj (∫ x : E, (χ x * (ψ x).re) • g x) =
                  ∫ x : E, conj ((χ x * (ψ x).re) • g x) from (integral_conj).symm,
                show conj (∫ x : E, (χ x * (ψ x).im) • g x) =
                  ∫ x : E, conj ((χ x * (ψ x).im) • g x) from (integral_conj).symm,
                ← integral_const_mul, ← integral_add hi_re hi_im]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
            have hdecomp : ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) := by
              simpa [mul_comm] using (Complex.re_add_im (ψ x)).symm
            conv_lhs => rw [hdecomp]
            ring
          have hfd_eq : ∀ (x : E),
              fderiv ℝ (fun y : E ↦ χ y * (ψ y).re) x v =
                fderiv ℝ χ x v * (ψ x).re + χ x * (LineDeriv.lineDerivOp v ψ x).re ∧
              fderiv ℝ (fun y : E ↦ χ y * (ψ y).im) x v =
                fderiv ℝ χ x v * (ψ x).im + χ x * (LineDeriv.lineDerivOp v ψ x).im := fun x ↦ by
            have hψd : HasFDerivAt (ψ : E → ℂ) (fderiv ℝ ψ x) x :=
              ((ψ.smooth 1).differentiable (by norm_num) x).hasFDerivAt
            have hred : HasFDerivAt (fun y : E ↦ (ψ y).re)
                (Complex.reCLM.comp (fderiv ℝ ψ x)) x :=
              Complex.reCLM.hasFDerivAt.comp x hψd
            have himd : HasFDerivAt (fun y : E ↦ (ψ y).im)
                (Complex.imCLM.comp (fderiv ℝ ψ x)) x :=
              Complex.imCLM.hasFDerivAt.comp x hψd
            have h1 := (hχ_c.differentiable (by simp) x).hasFDerivAt.mul hred
            have h2 := (hχ_c.differentiable (by simp) x).hasFDerivAt.mul himd
            constructor
            · have hf1 : fderiv ℝ (fun y : E ↦ χ y * (ψ y).re) x =
                  χ x • (Complex.reCLM.comp (fderiv ℝ ψ x)) + (ψ x).re • fderiv ℝ χ x := h1.fderiv
              rw [hf1, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
                smul_eq_mul, smul_eq_mul]
              change χ x * (fderiv ℝ ψ x v).re + (ψ x).re * fderiv ℝ χ x v = _
              have : LineDeriv.lineDerivOp v ψ x = fderiv ℝ ψ x v := rfl
              rw [this]; ring
            · have hf2 : fderiv ℝ (fun y : E ↦ χ y * (ψ y).im) x =
                  χ x • (Complex.imCLM.comp (fderiv ℝ ψ x)) + (ψ x).im • fderiv ℝ χ x := h2.fderiv
              rw [hf2, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
                smul_eq_mul, smul_eq_mul]
              change χ x * (fderiv ℝ ψ x v).im + (ψ x).im * fderiv ℝ χ x v = _
              have : LineDeriv.lineDerivOp v ψ x = fderiv ℝ ψ x v := rfl
              rw [this]; ring
          have h2 : ∫ x : E, (fderiv ℝ χ x v • (conj (f x) * ψ x) +
                χ x • (conj (f x) * LineDeriv.lineDerivOp v ψ x)) =
              conj (∫ x : E, fderiv ℝ (fun y ↦ χ y * (ψ y).re) x v • f x) +
                Complex.I * conj (∫ x : E, fderiv ℝ (fun y ↦ χ y * (ψ y).im) x v • f x) := by
            have hre1_c : Continuous (fun y : E ↦ fderiv ℝ (fun z ↦ χ z * (ψ z).re) y v) :=
              (hre_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
            have him1_c : Continuous (fun y : E ↦ fderiv ℝ (fun z ↦ χ z * (ψ z).im) y v) :=
              (him_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
            have hre1_cs : HasCompactSupport (fun y : E ↦ fderiv ℝ (fun z ↦ χ z * (ψ z).re) y v) :=
              HasCompactSupport.of_support_subset_isCompact hre_cs.isCompact fun y hy ↦ by
                by_contra hnot
                have hev : (fun z ↦ χ z * (ψ z).re) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
                  Filter.eventually_of_mem (hre_cs.isClosed.isOpen_compl.mem_nhds hnot)
                    fun z hz ↦ image_eq_zero_of_notMem_tsupport (f := fun w ↦ χ w * (ψ w).re) hz
                exact hy (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
            have him1_cs : HasCompactSupport (fun y : E ↦ fderiv ℝ (fun z ↦ χ z * (ψ z).im) y v) :=
              HasCompactSupport.of_support_subset_isCompact him_cs.isCompact fun y hy ↦ by
                by_contra hnot
                have hev : (fun z ↦ χ z * (ψ z).im) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
                  Filter.eventually_of_mem (him_cs.isClosed.isOpen_compl.mem_nhds hnot)
                    fun z hz ↦ image_eq_zero_of_notMem_tsupport (f := fun w ↦ χ w * (ψ w).im) hz
                exact hy (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
            have hi_re1 : Integrable (fun x : E ↦
                conj (fderiv ℝ (fun y ↦ χ y * (ψ y).re) x v • f x)) volume := by
              have h := hfg.1.integrable_smul_left_of_hasCompactSupport hre1_c hre1_cs
              exact h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
                h.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by simp)
            have hi_im1 : Integrable (fun x : E ↦
                Complex.I * conj (fderiv ℝ (fun y ↦ χ y * (ψ y).im) x v • f x)) volume := by
              have h := hfg.1.integrable_smul_left_of_hasCompactSupport him1_c him1_cs
              exact (h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
                h.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by simp)).const_mul Complex.I
            rw [show conj (∫ x : E, fderiv ℝ (fun y ↦ χ y * (ψ y).re) x v • f x) =
                  ∫ x : E, conj (fderiv ℝ (fun y ↦ χ y * (ψ y).re) x v • f x) from
                  (integral_conj).symm,
                show conj (∫ x : E, fderiv ℝ (fun y ↦ χ y * (ψ y).im) x v • f x) =
                  ∫ x : E, conj (fderiv ℝ (fun y ↦ χ y * (ψ y).im) x v • f x) from
                  (integral_conj).symm,
                ← integral_const_mul, ← integral_add hi_re1 hi_im1]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
            rw [(hfd_eq x).1, (hfd_eq x).2]
            have hdecomp1 : ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) := by
              simpa [mul_comm] using (Complex.re_add_im (ψ x)).symm
            have hdecomp2 : LineDeriv.lineDerivOp v ψ x =
                ((LineDeriv.lineDerivOp v ψ x).re : ℂ) +
                  Complex.I * ((LineDeriv.lineDerivOp v ψ x).im : ℂ) := by
              simpa [mul_comm] using (Complex.re_add_im (LineDeriv.lineDerivOp v ψ x)).symm
            conv_lhs => rw [hdecomp1, hdecomp2]
            push_cast; ring
          rw [h1, h2, hre, him, map_neg, map_neg]; ring
        obtain ⟨M, hM_nn, hM⟩ := chyCutoff_fderiv_bound (E := E) v
        have hLHS_t : Tendsto (fun n : ℕ ↦
            ∫ x : E, chyCutoff ((n : ℝ) + 1) x • (conj (g x) * ψ x))
            atTop (𝓝 (∫ x : E, conj (g x) * ψ x)) := by
          refine tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖g x‖ * ‖ψ x‖)
            (fun n ↦ (chyCutoff_contDiff ((n : ℝ) + 1)).continuous.aestronglyMeasurable.smul
              ((Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
                ψ.continuous.aestronglyMeasurable))
            (hg.norm.integrable_mul (ψ.memLp 2).norm)
            (fun n ↦ Eventually.of_forall fun x ↦ by
              rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg _ _), norm_mul, RCLike.norm_conj]
              exact mul_le_of_le_one_left (by positivity) (chyCutoff_le_one _ _))
            (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
              obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
              filter_upwards [eventually_ge_atTop N] with n hn
              have h1 := chyCutoff_eq_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
                (by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
              simp [h1]))
        have hRHS_t : Tendsto (fun n : ℕ ↦
            -∫ x : E, (fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x v • (conj (f x) * ψ x) +
              chyCutoff ((n : ℝ) + 1) x • (conj (f x) * LineDeriv.lineDerivOp v ψ x)))
            atTop (𝓝 (-∫ x : E, conj (f x) * LineDeriv.lineDerivOp v ψ x)) := by
          refine Tendsto.neg (tendsto_integral_of_dominated_convergence
            (fun x : E ↦ M * (‖f x‖ * ‖ψ x‖) + ‖f x‖ * ‖LineDeriv.lineDerivOp v ψ x‖)
            (fun n ↦ (((chyCutoff_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞))
              (by simp)).continuous.clm_apply continuous_const |>.aestronglyMeasurable.smul
              ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
                ψ.continuous.aestronglyMeasurable)).add
              ((chyCutoff_contDiff ((n : ℝ) + 1)).continuous.aestronglyMeasurable.smul
                ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
                  (LineDeriv.lineDerivOp v ψ).continuous.aestronglyMeasurable)))
            (((hf.norm.integrable_mul (ψ.memLp 2).norm).const_mul M).add
              (hf.norm.integrable_mul ((LineDeriv.lineDerivOp v ψ).memLp 2).norm))
            (fun n ↦ Eventually.of_forall fun x ↦ by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_eq_abs, norm_mul, RCLike.norm_conj]
                have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
                  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
                exact mul_le_mul_of_nonneg_right
                  ((hM (by positivity) x).trans (mul_le_of_le_one_left hM_nn hinv)) (by positivity)
              · rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg _ _),
                  norm_mul, RCLike.norm_conj]
                exact mul_le_of_le_one_left (by positivity) (chyCutoff_le_one _ _))
            (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
              obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
              filter_upwards [eventually_ge_atTop N] with n hn
              have hlt : ‖x‖ < (n : ℝ) + 1 := by
                linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
              have h1 : chyCutoff ((n : ℝ) + 1) x = 1 :=
                chyCutoff_eq_one (by positivity) hlt.le
              have hev : chyCutoff ((n : ℝ) + 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
                filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
                exact chyCutoff_eq_one (by positivity) hy.le
              simp [h1, hev.fderiv_eq, fderiv_const_apply])))
        exact tendsto_nhds_unique hLHS_t
          (hRHS_t.congr fun n ↦ (hcomp_ibp (fun _ ↦ 0) (chyCutoff ((n : ℝ) + 1))
            (chyCutoff_contDiff _) (chyCutoff_hasCompactSupport (by positivity))).symm)
      have hL : ∫ ξ : E, φ ξ • conj (Fg ξ) = inner ℂ Fg (φS.toLp 2 volume) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [φS.coeFn_toLp 2 volume] with ξ hξ
        rw [RCLike.inner_apply, hξ]
        change φ ξ • conj (Fg ξ) = (φ ξ : ℂ) * conj (Fg ξ)
        rw [Complex.real_smul]
      have hR : ∫ ξ : E, φ ξ • conj (rhs ξ) =
          inner ℂ ((2 * (Real.pi : ℂ) * Complex.I) • Ff)
            ((smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I) Ff,
          (smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).coeFn_toLp 2 volume] with ξ hsm hψξ
        rw [RCLike.inner_apply, hsm, Pi.smul_apply, smul_eq_mul, hψξ,
          smulLeftCLM_apply_apply htg]
        dsimp only [rhs]
        have hφS_eq : φS ξ = (φ ξ : ℂ) := rfl
        rw [hφS_eq]
        simp only [Complex.real_smul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      calc ∫ ξ : E, φ ξ • conj (Fg ξ)
          = inner ℂ Fg (φS.toLp 2 volume) := hL
        _ = inner ℂ (hg.toLp g) (ψ.toLp 2 volume) := by
            have := Lp.inner_fourier_eq (hg.toLp g) (ψ.toLp 2 volume)
            rw [← SchwartzMap.toLp_fourierInv_eq] at *
            simpa [ψ, Fg] using this
        _ = ∫ x : E, conj (g x) * ψ x := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hg.coeFn_toLp, ψ.coeFn_toLp 2 volume] with x hx hpx
            rw [RCLike.inner_apply, hx, hpx, mul_comm]
        _ = -∫ x : E, conj (f x) * LineDeriv.lineDerivOp v ψ x := hibp_schwartz
        _ = -inner ℂ (hf.toLp f) ((LineDeriv.lineDerivOp v ψ).toLp 2 volume) := by
            congr 1; rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hf.coeFn_toLp, (LineDeriv.lineDerivOp v ψ).coeFn_toLp 2 volume]
              with x hx hpx
            rw [RCLike.inner_apply, hx, hpx, mul_comm]
        _ = -inner ℂ Ff
              (((2 * (Real.pi : ℂ) * Complex.I) •
                smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume) := by
            congr 1
            rw [show LineDeriv.lineDerivOp v ψ =
                𝓕⁻ ((2 * (Real.pi : ℂ) * Complex.I) •
                  smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS) from
              SchwartzMap.lineDerivOp_fourierInv_eq φS v,
              ← SchwartzMap.toLp_fourierInv_eq]
            have := Lp.inner_fourier_eq (hf.toLp f)
              (𝓕⁻ (((2 * (Real.pi : ℂ) * Complex.I) •
                smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume))
            rw [fourier_fourierInv_eq] at this
            exact this.symm
        _ = inner ℂ ((2 * (Real.pi : ℂ) * Complex.I) • Ff)
              ((smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume) := by
            have hsm : ((2 * (Real.pi : ℂ) * Complex.I) •
                smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume =
                (2 * (Real.pi : ℂ) * Complex.I) •
                  (smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, v⟫) φS).toLp 2 volume :=
              (schwartzToLpLinear 2).map_smul _ _
            rw [hsm, inner_smul_right, inner_smul_left]
            simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
            ring
        _ = ∫ ξ : E, φ ξ • conj (rhs ξ) := hR.symm
  filter_upwards [hconj] with ξ hξ
  simpa using congrArg conj hξ

/-- **Exact Plancherel Gradient Identity for Weak Derivatives**: for ALL `f, g ∈ L²(E, ℂ)` with
`HasWeakDirDeriv v f g`, `⟪ξ, v⟫ 𝓕 f ∈ L²(E, ℂ)` and
`∫ x, ‖g x‖² = (2π)² ∫ ξ, ⟪ξ, v⟫² ‖𝓕 f ξ‖²`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity for weak derivatives)"]
theorem integral_norm_sq_weakDirDeriv_eq_freq {v : E} {f g : E → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hfg : HasWeakDirDeriv v f g) :
    ∫ x : E, ‖g x‖ ^ 2 =
      (2 * Real.pi) ^ 2 *
        ∫ ξ : E, ⟪ξ, v⟫ ^ 2 * ‖(𝓕 (hf.toLp f) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  have hae := fourierLp_weakDirDeriv hf hg hfg
  have hnorm_sq : ∀ w : Lp ℂ 2 (volume : Measure E), ‖w‖ ^ 2 = ∫ x : E, ‖w x‖ ^ 2 := fun w ↦ by
    have h1 : ENNReal.ofReal (‖w‖ ^ 2) = ENNReal.ofReal (∫ x : E, ‖w x‖ ^ 2) := by
      have hi := (Lp.memLp w).integrable_norm_pow (by norm_num)
      have heq_n : ∫ x : E, ‖w x‖ ^ 2 = ∫ x : E, ‖‖w x‖ ^ 2‖ :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          (Real.norm_of_nonneg (sq_nonneg _)).symm)
      rw [heq_n, ofReal_integral_norm_eq_lintegral_enorm hi]
      have h2 := Lp.norm_def w
      rw [h2, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top w).ne,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable w),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg ‖(w : E → ℂ) x‖),
        ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.rpow_two _
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
  have hL : ∫ x : E, ‖g x‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
    rw [hnorm_sq]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL, ← Lp.norm_fourier_eq (hg.toLp g), hnorm_sq, ← integral_const_mul]
  refine integral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

/-- **Full `H¹(E, ℂ) ∩ {f | ‖x‖ f ∈ L²(E, ℂ)}` Heisenberg–Pauli–Weyl Uncertainty Principle
(position-space form)**: for ANY `f ∈ L²(E, ℂ)` with `‖x‖ • f ∈ L²(E, ℂ)` and weak directional
derivatives `g_i ∈ L²(E, ℂ)` along `stdOrthonormalBasis ℝ E` (NO Schwartz, NO `ContDiff`,
NO compact support assumptions!),
`(d / 2) * ∫ ‖f‖² ≤ √(∫ ‖x‖² ‖f‖²) * √(∑_i ∫ ‖g_i‖²)`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Heisenberg–Pauli–Weyl uncertainty principle on H^1)"]
theorem heisenberg_uncertainty_H1_position {f : E → ℂ}
    {g : Fin (Module.finrank ℝ E) → E → ℂ}
    (hf : MemLp f 2 volume)
    (hx_f : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hfg : ∀ i, HasWeakDirDeriv (stdOrthonormalBasis ℝ E i) f (g i)) :
    (Module.finrank ℝ E : ℝ) / 2 * ∫ x : E, ‖f x‖ ^ 2 ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖g i x‖ ^ 2) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  -- Helper: position-space Heisenberg inequality for any `φ : 𝓢(E, ℂ)`.
  have hschwartz : ∀ φ : 𝓢(E, ℂ),
      (d : ℝ) / 2 * ∫ x : E, ‖φ x‖ ^ 2 ≤
        Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖φ x‖ ^ 2) *
          Real.sqrt (∑ i : Fin d, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2) := fun φ ↦ by
    have h1 := heisenberg_uncertainty_innerProduct φ
    have hparseval : ∀ ξ : E, ‖ξ‖ ^ 2 = ∑ i : Fin d, ⟪ξ, b i⟫ ^ 2 := fun ξ ↦ by
      simpa [real_inner_comm] using (b.sum_sq_inner_right ξ).symm
    have hfreq_int : ∀ i : Fin d,
        Integrable (fun ξ : E ↦ ⟪ξ, b i⟫ ^ 2 * ‖𝓕 (φ : E → ℂ) ξ‖ ^ 2) volume := fun i ↦ by
      have htg : (fun ξ : E ↦ ⟪ξ, b i⟫).HasTemperateGrowth :=
        ((innerSL ℝ).flip (b i)).hasTemperateGrowth
      have hi := ((smulLeftCLM ℂ (fun ξ : E ↦ ⟪ξ, b i⟫) (𝓕 φ)).memLp 2).integrable_norm_pow
        (by norm_num)
      refine hi.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smulLeftCLM_apply_apply htg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [SchwartzMap.fourier_coe]
    have hplanch : ∀ i : Fin d, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 * ‖𝓕 (φ : E → ℂ) ξ‖ ^ 2 := fun i ↦ by
      change ∫ x : E, ‖LineDeriv.lineDerivOp (b i) φ x‖ ^ 2 = _
      rw [← SchwartzMap.integral_norm_sq_fourier (LineDeriv.lineDerivOp (b i) φ),
        SchwartzMap.fourier_lineDerivOp_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have htg : (fun x : E ↦ ⟪x, b i⟫).HasTemperateGrowth :=
        ((innerSL ℝ).flip (b i)).hasTemperateGrowth
      change ‖(2 * (Real.pi : ℂ) * Complex.I) •
        smulLeftCLM ℂ (fun x : E ↦ ⟪x, b i⟫) (𝓕 φ) ξ‖ ^ 2 = _
      rw [smulLeftCLM_apply_apply htg, norm_smul, norm_smul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
      simp only [SchwartzMap.fourier_coe]
    have hsum_eq : ∑ i : Fin d, ∫ x : E, ‖fderiv ℝ φ x (b i)‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (φ : E → ℂ) ξ‖ ^ 2 := by
      simp_rw [hplanch, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hfreq_int i]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [← Finset.sum_mul, ← hparseval ξ])
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2pi := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (d : ℝ) / 2 * ∫ x : E, ‖φ x‖ ^ 2
        = (2 * Real.pi) * ((d : ℝ) / (4 * Real.pi) * ∫ x : E, ‖φ x‖ ^ 2) := by
          field_simp [hpi]; ring
      _ ≤ (2 * Real.pi) * (Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖φ x‖ ^ 2) *
            Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (φ : E → ℂ) ξ‖ ^ 2)) := h2pi
      _ = Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖φ x‖ ^ 2) *
            (2 * Real.pi * Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖𝓕 (φ : E → ℂ) ξ‖ ^ 2)) := by ring
  -- Step 1: For fixed cutoff radius `R = n + 1`, prove inequality for `u_n = χ_R • f`.
  have hcutoff : ∀ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let u_n : E → ℂ := fun x ↦ chyCutoff R x • f x
      let g_n : Fin (Module.finrank ℝ E) → E → ℂ :=
        fun i x ↦ chyCutoff R x • g i x + fderiv ℝ (chyCutoff R) x (b i) • f x
      (d : ℝ) / 2 * ∫ x : E, ‖u_n x‖ ^ 2 ≤
        Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖u_n x‖ ^ 2) *
          Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖g_n i x‖ ^ 2) := fun n ↦ by
    intro R u_n g_n
    have hR : 0 < R := by positivity
    have hχ_c : ContDiff ℝ (⊤ : ℕ∞) (chyCutoff (E := E) R) := chyCutoff_contDiff R
    have hχ_cs : HasCompactSupport (chyCutoff (E := E) R) := chyCutoff_hasCompactSupport hR
    have hu_p : MemLp u_n 2 volume :=
      hf.mono (hχ_c.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          dsimp only [u_n]; rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg R x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (chyCutoff_le_one R x))
    have hg_p : ∀ i : Fin (Module.finrank ℝ E), MemLp (g_n i) 2 volume := fun i ↦ by
      obtain ⟨Mi, hMi_nn, hMi⟩ := chyCutoff_fderiv_bound (E := E) (b i)
      have h1 : MemLp (fun x : E ↦ chyCutoff R x • g i x) 2 volume :=
        (hg i).mono (hχ_c.continuous.aestronglyMeasurable.smul (hg i).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg R x)]
            exact mul_le_of_le_one_left (norm_nonneg _) (chyCutoff_le_one R x))
      have h2 : MemLp (fun x : E ↦ fderiv ℝ (chyCutoff R) x (b i) • f x) 2 volume :=
        (hf.const_mul (R⁻¹ * Mi)).mono
          (((hχ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
            |>.aestronglyMeasurable).smul hf.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_eq_abs, norm_mul,
              show ‖((R⁻¹ : ℝ) : ℂ) * (Mi : ℂ)‖ = R⁻¹ * Mi by
                rw [← Complex.ofReal_mul, Complex.norm_real,
                  Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hR.le) hMi_nn)]]
            exact mul_le_mul_of_nonneg_right (hMi hR x) (norm_nonneg _))
      exact h1.add h2
    have hwk : ∀ i : Fin (Module.finrank ℝ E), HasWeakDirDeriv (b i) u_n (g_n i) := fun i ↦
      hasWeakDirDeriv_smul_cutoff (hfg i) hχ_c hχ_cs
    have hu_supp : ∀ x : E, 2 * R < ‖x‖ → u_n x = 0 := fun x hx ↦ by
      simp [u_n, chyCutoff_eq_zero hR hx]
    let φ_seq : ℕ → 𝓢(E, ℂ) := fun k ↦
      (chyMollify_hasCompactSupport (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹) hu_supp
        ).toSchwartzMap (chyMollify_contDiff_top (by positivity)
          (hu_p.locallyIntegrable (by norm_num)))
    have hL2_sq_tendsto : ∀ {v : E → ℂ} {vs : ℕ → E → ℂ},
        MemLp v 2 volume → (∀ k, MemLp (vs k) 2 volume) →
        Tendsto (fun k : ℕ ↦ eLpNorm (fun x : E ↦ vs k x - v x) 2 volume) atTop (𝓝 0) →
        Tendsto (fun k : ℕ ↦ ∫ x : E, ‖vs k x‖ ^ 2) atTop (𝓝 (∫ x : E, ‖v x‖ ^ 2)) :=
      fun {v vs} hv hvs ht ↦ by
        have ht_lp : Tendsto (fun k : ℕ ↦ (hvs k).toLp (vs k)) atTop (𝓝 (hv.toLp v)) := by
          rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ v hv]
          refine ht.congr fun k ↦ eLpNorm_congr_ae ?_
          filter_upwards [(hvs k).coeFn_toLp] with x hx; rw [Pi.sub_apply, hx]
        have hn : ∀ w : Lp ℂ 2 (volume : Measure E), ‖w‖ ^ 2 = ∫ x : E, ‖w x‖ ^ 2 := fun w ↦ by
          have hi := (Lp.memLp w).integrable_norm_pow (by norm_num)
          have heq_n : ∫ x : E, ‖w x‖ ^ 2 = ∫ x : E, ‖‖w x‖ ^ 2‖ :=
            integral_congr_ae (Eventually.of_forall fun x ↦
              (Real.norm_of_nonneg (sq_nonneg _)).symm)
          have h1 : ENNReal.ofReal (‖w‖ ^ 2) = ENNReal.ofReal (∫ x : E, ‖w x‖ ^ 2) := by
            rw [heq_n, ofReal_integral_norm_eq_lintegral_enorm hi, Lp.norm_def,
              ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top w).ne,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
                (Lp.aestronglyMeasurable w),
              ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
              show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
            refine lintegral_congr fun x ↦ ?_
            rw [← ofReal_norm, ← ofReal_norm,
              Real.norm_of_nonneg (sq_nonneg ‖(w : E → ℂ) x‖),
              ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.rpow_two _
          exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
            (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
        have hlim : Tendsto (fun k : ℕ ↦ ‖(hvs k).toLp (vs k)‖ ^ 2) atTop (𝓝 (‖hv.toLp v‖ ^ 2)) :=
          ((continuous_norm.pow 2).tendsto _).comp ht_lp
        have hlim_eq : ‖hv.toLp v‖ ^ 2 = ∫ x : E, ‖v x‖ ^ 2 := by
          rw [hn]
          exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ congrArg (fun z ↦ ‖z‖ ^ 2) hx)
        rw [hlim_eq] at hlim
        refine hlim.congr fun k ↦ ?_
        rw [hn]
        exact integral_congr_ae ((hvs k).coeFn_toLp.mono fun x hx ↦ congrArg (fun z ↦ ‖z‖ ^ 2) hx)
    have hu_sq : Tendsto (fun k : ℕ ↦ ∫ x : E, ‖φ_seq k x‖ ^ 2)
        atTop (𝓝 (∫ x : E, ‖u_n x‖ ^ 2)) :=
      hL2_sq_tendsto hu_p (fun k ↦ (φ_seq k).memLp 2) (tendsto_eLpNorm_two_chyMollify_sub hu_p)
    have hg_sq : ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun k : ℕ ↦ ∫ x : E, ‖fderiv ℝ (φ_seq k) x (b i)‖ ^ 2)
          atTop (𝓝 (∫ x : E, ‖g_n i x‖ ^ 2)) := fun i ↦ by
      have heq : (fun k : ℕ ↦ ∫ x : E, ‖fderiv ℝ (φ_seq k) x (b i)‖ ^ 2) =
          fun k : ℕ ↦ ∫ x : E, ‖chyMollify ((k : ℝ) + 1)⁻¹ (by positivity) (g_n i) x‖ ^ 2 :=
        funext fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
          change ‖fderiv ℝ (chyMollify ((k : ℝ) + 1)⁻¹ (by positivity) u_n) x (b i)‖ ^ 2 = _
          rw [dirDeriv_chyMollify_eq (by positivity) (hwk i) x])
      rw [heq]
      exact hL2_sq_tendsto (hg_p i)
        (fun k ↦ lt_of_le_of_lt (eLpNorm_two_chyMollify_le (by positivity) (hg_p i))
          (hg_p i).eLpNorm_lt_top)
        (tendsto_eLpNorm_two_chyMollify_sub (hg_p i))
    have hpos_sq : Tendsto (fun k : ℕ ↦ ∫ x : E, ‖x‖ ^ 2 * ‖φ_seq k x‖ ^ 2)
        atTop (𝓝 (∫ x : E, ‖x‖ ^ 2 * ‖u_n x‖ ^ 2)) := by
      have hx_mem : MemLp (fun x : E ↦ ‖x‖ • u_n x) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm (f := fun x : E ↦ ‖x‖ • u_n x)
          (continuous_norm.aestronglyMeasurable.smul hu_p.aestronglyMeasurable)).mpr ?_
        have h1 : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖u_n x‖ ^ 2) volume :=
          hx_f.mono'
            ((continuous_norm.pow 2).aestronglyMeasurable.mul
              (hu_p.aestronglyMeasurable.norm.pow 2))
            (Eventually.of_forall fun x ↦ by
              dsimp only [u_n]
              rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
                norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg R x), mul_pow]
              refine mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_left (sq_nonneg _) ?_) (sq_nonneg _)
              nlinarith [chyCutoff_nonneg R x, chyCutoff_le_one R x])
        exact h1.congr (Eventually.of_forall fun x ↦ by
          dsimp only [u_n]
          rw [norm_smul (‖x‖), norm_smul (chyCutoff R x),
            Real.norm_of_nonneg (norm_nonneg x), mul_pow]
          ring)
      have hφ_supp : ∀ (k : ℕ) (x : E), 2 * R + 1 < ‖x‖ → φ_seq k x = 0 := fun k x hx ↦ by
        change chyMollify ((k : ℝ) + 1)⁻¹ (by positivity) u_n x = 0
        unfold chyMollify
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : 2 * R < ‖y‖
        · simp [hu_supp y hy]
        · push Not at hy
          have hε1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hdist : ((k : ℝ) + 1)⁻¹ ≤ dist (x - y) 0 := by
            rw [dist_zero_right]
            have ht := norm_add_le (x - y) y; rw [sub_add_cancel] at ht; linarith
          change ((chyMollifier (E := E) ((k : ℝ) + 1)⁻¹ (by positivity)).normed volume (x - y))
            • u_n y = 0
          rw [ContDiffBump.normed_def,
            (chyMollifier (E := E) ((k : ℝ) + 1)⁻¹ (by positivity)).zero_of_le_dist hdist,
            zero_div, zero_smul]
      have hxs_mem : ∀ k : ℕ, MemLp (fun x : E ↦ ‖x‖ • φ_seq k x) 2 volume := fun k ↦
        (((φ_seq k).memLp 2).const_mul (2 * R + 1)).mono
          (continuous_norm.aestronglyMeasurable.smul (φ_seq k).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            change ‖‖x‖ • φ_seq k x‖ ≤ ‖(2 * R + 1 : ℂ) * φ_seq k x‖
            by_cases hx : 2 * R + 1 < ‖x‖
            · simp [hφ_supp k x hx]
            · push Not at hx
              rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
                show ‖(2 * (R : ℂ) + 1)‖ = 2 * R + 1 by
                  rw [show (2 * (R : ℂ) + 1) = ((2 * R + 1 : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
              exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      have hconv : Tendsto (fun k : ℕ ↦
          eLpNorm (fun x : E ↦ ‖x‖ • φ_seq k x - ‖x‖ • u_n x) 2 volume) atTop (𝓝 0) := by
        have hbd : ∀ k : ℕ,
            eLpNorm (fun x : E ↦ ‖x‖ • φ_seq k x - ‖x‖ • u_n x) 2 volume ≤
              ENNReal.ofReal (2 * R + 1) *
                eLpNorm (fun x : E ↦ φ_seq k x - u_n x) 2 volume := fun k ↦ by
          have h1 : eLpNorm (fun x : E ↦ ‖x‖ • φ_seq k x - ‖x‖ • u_n x) 2 volume ≤
              eLpNorm (fun x : E ↦ (2 * R + 1) • (φ_seq k x - u_n x)) 2 volume :=
            eLpNorm_mono_enorm_ae
              ((hxs_mem k).aestronglyMeasurable.sub hx_mem.aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by
                rw [← smul_sub, enorm_smul, enorm_smul]
                by_cases hx : 2 * R + 1 < ‖x‖
                · simp [hu_supp x (by linarith), hφ_supp k x hx]
                · push Not at hx
                  exact mul_le_mul' (by
                    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
                      Real.norm_of_nonneg (by positivity)]
                    exact ENNReal.ofReal_le_ofReal hx) le_rfl)
          refine h1.trans_eq ?_
          change eLpNorm ((2 * R + 1) • fun x : E ↦ φ_seq k x - u_n x) 2 volume = _
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
        have hlim : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal (2 * R + 1) * eLpNorm (fun x : E ↦ φ_seq k x - u_n x) 2 volume)
            atTop (𝓝 0) := by
          have hsub0 : Tendsto (fun k : ℕ ↦ eLpNorm (fun x : E ↦ φ_seq k x - u_n x) 2 volume)
              atTop (𝓝 0) := tendsto_eLpNorm_two_chyMollify_sub hu_p
          simpa [mul_zero] using
            ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * R + 1))
              hsub0 (Or.inr ENNReal.ofReal_ne_top)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ ↦ zero_le) hbd
      have ht := hL2_sq_tendsto hx_mem hxs_mem hconv
      have h_eq : ∫ x : E, ‖‖x‖ • u_n x‖ ^ 2 = ∫ x : E, ‖x‖ ^ 2 * ‖u_n x‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow])
      rw [h_eq] at ht
      exact ht.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow])
    have hL_lim := hu_sq.const_mul ((d : ℝ) / 2)
    have hR_lim := (Real.continuous_sqrt.continuousAt.tendsto.comp hpos_sq).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_finsetSum Finset.univ fun i _ ↦ hg_sq i))
    exact le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall fun k ↦ hschwartz (φ_seq k))
  -- Step 2: Take `n → ∞`.
  have hLHS_n : Tendsto (fun n : ℕ ↦ (d : ℝ) / 2 * ∫ x : E, ‖chyCutoff ((n : ℝ) + 1) x • f x‖ ^ 2)
      atTop (𝓝 ((d : ℝ) / 2 * ∫ x : E, ‖f x‖ ^ 2)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖f x‖ ^ 2)
      (fun n ↦ ((chyCutoff_contDiff ((n : ℝ) + 1)).continuous.aestronglyMeasurable.smul
        hf.aestronglyMeasurable).norm.pow 2)
      (hf.integrable_norm_pow (by norm_num))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
          Real.norm_of_nonneg (chyCutoff_nonneg _ _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [chyCutoff_nonneg ((n : ℝ) + 1) x, chyCutoff_le_one ((n : ℝ) + 1) x]))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [chyCutoff_eq_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          (by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])])))
  have hRHS_g : ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n : ℕ ↦
        ∫ x : E, ‖chyCutoff ((n : ℝ) + 1) x • g i x +
          fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i) • f x‖ ^ 2)
        atTop (𝓝 (∫ x : E, ‖g i x‖ ^ 2)) := fun i ↦ by
    obtain ⟨Mi, hMi_nn, hMi⟩ := chyCutoff_fderiv_bound (E := E) (b i)
    refine tendsto_integral_of_dominated_convergence
      (fun x : E ↦ 2 * ‖g i x‖ ^ 2 + 2 * Mi ^ 2 * ‖f x‖ ^ 2)
      (fun n ↦ (((chyCutoff_contDiff ((n : ℝ) + 1)).continuous.aestronglyMeasurable.smul
        (hg i).aestronglyMeasurable).add
        (((chyCutoff_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          ).continuous.clm_apply continuous_const |>.aestronglyMeasurable.smul
          hf.aestronglyMeasurable)).norm.pow 2)
      ((((hg i).integrable_norm_pow (by norm_num)).const_mul 2).add
        ((hf.integrable_norm_pow (by norm_num)).const_mul (2 * Mi ^ 2)))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_add_le (chyCutoff ((n : ℝ) + 1) x • g i x)
          (fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i) • f x)
        rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg _ _),
          norm_smul, Real.norm_eq_abs] at htri
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h1 : chyCutoff ((n : ℝ) + 1) x * ‖g i x‖ ≤ ‖g i x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (chyCutoff_le_one _ _)
        have h2 : |fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i)| * ‖f x‖ ≤ Mi * ‖f x‖ :=
          mul_le_mul_of_nonneg_right
            ((hMi (by positivity) x).trans (mul_le_of_le_one_left hMi_nn hinv)) (norm_nonneg _)
        have hsq : ‖chyCutoff ((n : ℝ) + 1) x • g i x +
            fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i) • f x‖ ≤ ‖g i x‖ + Mi * ‖f x‖ := by linarith
        nlinarith [norm_nonneg (chyCutoff ((n : ℝ) + 1) x • g i x +
          fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i) • f x),
          sq_nonneg (‖g i x‖ - Mi * ‖f x‖)])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : ‖x‖ < (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        have hev : chyCutoff ((n : ℝ) + 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
          exact chyCutoff_eq_one (by positivity) hy.le
        simp [chyCutoff_eq_one (by positivity) hlt.le, hev.fderiv_eq, fderiv_const_apply]))
  have hRHS_pos : ∀ n : ℕ,
      ∫ x : E, ‖x‖ ^ 2 * ‖chyCutoff ((n : ℝ) + 1) x • f x‖ ^ 2 ≤
        ∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2 := fun n ↦
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hx_f
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (chyCutoff_nonneg _ _), mul_pow]
        refine mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg _) ?_) (sq_nonneg _)
        nlinarith [chyCutoff_nonneg ((n : ℝ) + 1) x, chyCutoff_le_one ((n : ℝ) + 1) x])
  have hRHS_n : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖chyCutoff ((n : ℝ) + 1) x • g i x +
          fderiv ℝ (chyCutoff ((n : ℝ) + 1)) x (b i) • f x‖ ^ 2))
      atTop (𝓝 (Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖g i x‖ ^ 2))) :=
    Tendsto.const_mul _ (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum Finset.univ fun i _ ↦ hRHS_g i))
  refine le_of_tendsto_of_tendsto hLHS_n hRHS_n (Eventually.of_forall fun n ↦ ?_)
  exact (hcutoff n).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hRHS_pos n))
    (Real.sqrt_nonneg _))

/-- **Full `H¹(E, ℂ) ∩ {f | ‖x‖ f ∈ L²(E, ℂ)}` Heisenberg–Pauli–Weyl Uncertainty Principle**
(Fourier-space form): for ANY `f ∈ L²(E, ℂ)` with `‖x‖ • f ∈ L²(E, ℂ)` and weak directional
derivatives `g_i ∈ L²(E, ℂ)` along `stdOrthonormalBasis ℝ E` (NO Schwartz assumption!),
`(d / (4 * π)) * ∫ ‖f‖² ≤ √(∫ ‖x‖² ‖f‖²) * √(∫ ‖ξ‖² ‖𝓕 f ξ‖²)`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Heisenberg–Pauli–Weyl uncertainty principle on H^1)"]
theorem heisenberg_uncertainty_H1 {f : E → ℂ}
    {g : Fin (Module.finrank ℝ E) → E → ℂ}
    (hf : MemLp f 2 volume)
    (hx_f : Integrable (fun x : E ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hfg : ∀ i, HasWeakDirDeriv (stdOrthonormalBasis ℝ E i) f (g i)) :
    (Module.finrank ℝ E : ℝ) / (4 * Real.pi) * ∫ x : E, ‖f x‖ ^ 2 ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖(𝓕 (hf.toLp f) : Lp ℂ 2 volume) ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  set Ff : Lp ℂ 2 volume := 𝓕 (hf.toLp f)
  have hfreq_int : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun ξ : E ↦ ⟪ξ, b i⟫ ^ 2 * ‖Ff ξ‖ ^ 2) volume := fun i ↦ by
    have hae := fourierLp_weakDirDeriv hf (hg i) (hfg i)
    have hi := ((Lp.memLp (𝓕 ((hg i).toLp (g i)))).integrable_norm_pow
      (by norm_num)).const_mul ((2 * Real.pi)⁻¹ ^ 2)
    refine hi.congr (hae.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    field_simp [Real.pi_pos.ne']
    ring
  have hsum : ∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖g i x‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∫ ξ : E, ‖ξ‖ ^ 2 * ‖Ff ξ‖ ^ 2 := by
    have h1 : ∑ i : Fin (Module.finrank ℝ E), ∫ x : E, ‖g i x‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ∑ i : Fin (Module.finrank ℝ E),
          ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 * ‖Ff ξ‖ ^ 2 := by
      simp_rw [fun i ↦ integral_norm_sq_weakDirDeriv_eq_freq hf (hg i) (hfg i)]
      rw [← Finset.mul_sum]
    rw [h1, ← integral_finsetSum _ fun i _ ↦ hfreq_int i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [← Finset.sum_mul]
    congr 1
    rw [← b.sum_sq_inner_right ξ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  have hmain := heisenberg_uncertainty_H1_position hf hx_f hg hfg
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hmain
  calc (Module.finrank ℝ E : ℝ) / (4 * Real.pi) * ∫ x : E, ‖f x‖ ^ 2
      = (2 * Real.pi)⁻¹ * ((Module.finrank ℝ E : ℝ) / 2 * ∫ x : E, ‖f x‖ ^ 2) := by
        field_simp [Real.pi_pos.ne']; ring
    _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
          (2 * Real.pi * Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖Ff ξ‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = Real.sqrt (∫ x : E, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ ξ : E, ‖ξ‖ ^ 2 * ‖Ff ξ‖ ^ 2) := by
        field_simp [Real.pi_pos.ne']

end ExtendedHausdorffYoungAndHeisenberg

end OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung
