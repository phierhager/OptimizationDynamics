/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.ContinuousHausdorffYoung
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OptimizationDynamics.Meta.Provenance

/-! # Calderón–Zygmund `L^p` elliptic regularity and Riesz transforms on `ℝ^d`

Establishes the full Calderón–Zygmund `L^p` theory of Riesz transforms and the elliptic Hessian
estimate `‖∂_i ∂_j u‖_{L^p} ≤ C(d, p) ‖Δu‖_{L^p}` (Gilbarg–Trudinger Theorem 9.9 / Corollary 9.10;
Stein Chapter III) for ALL dimensions `d ≥ 1` and ALL exponents `1 < p < ∞`:

1. **Riesz transforms on `𝓢(ℝ^d, ℂ)` and exact `L²` identities**:
   defines `rieszTransform j f := 𝓕⁻ (fun ξ ↦ rieszSymbol j ξ * 𝓕 f ξ)` with symbol
   `-i ξ_j / ‖ξ‖`, proves the exact Hessian–Laplacian Fourier identity
   `𝓕(∂_i ∂_j u)(ξ) = -(rieszSymbol i ξ * rieszSymbol j ξ) * 𝓕(Δu)(ξ)`, exact Plancherel `L²`
   equality `∑_j ‖R_j f‖₂² = ‖f‖₂²`, and the Miranda–Talenti identity
   `∑_{i,j} ‖∂_i ∂_j u‖₂² = ‖Δu‖₂²`.
2. **Schwinger-regularized Riesz kernels and uniform Hörmander bounds**:
   introduces the smooth integrable odd kernels
   `K_j^δ(z) = π^{-(d+1)/2} ∫_{δ²}^{δ⁻²} t^{(d-1)/2} z_j e^{-t ‖z‖²} dt`, proves their exact Fourier
   transform `𝓕 K_j^δ(ξ) = (-i ξ_j / ‖ξ‖) · m_δ(‖ξ‖)` via Gaussian differentiation and Schwinger
   change of variables, uniform Lipschitz and Hörmander bounds independent of `δ ∈ (0, 1)` via
   `CalderonZygmundOperator.hormander_of_lip_kernel`, and pointwise convergence to the exact Riesz
   kernel `c_d z_j / ‖z‖^{d+1}` with `c_d = Γ((d+1)/2) / π^{(d+1)/2}`.
3. **Strong `L^p` boundedness (`1 < p < ∞`) and Calderón–Zygmund Hessian estimate**:
   combines `calderon_zygmund_weak_one_one` with `L²` Plancherel boundedness, Marcinkiewicz
   interpolation (`1 < p < 2`), skew-adjoint duality (`2 < p < ∞`), and Fatou's lemma as `δ → 0⁺`
   to prove `‖R_j f‖_{L^p} ≤ C(d, p) ‖f‖_{L^p}`, the off-support Riesz kernel representation for
   compactly supported Schwartz functions, and `‖∂_i ∂_j u‖_{L^p} ≤ C(d, p)² ‖Δu‖_{L^p}` for all
   `u ∈ 𝓢(ℝ^d)` (both complex- and real-valued).
4. **Sharpness at `p = ∞`**:
   explicit smooth compactly supported family `u_ε(x) = -½ x₀ x₁ log(‖x‖² + ε²) χ(x)` on `ℝ²`
   with uniformly bounded `‖Δ u_ε‖_{L^∞}` and `|∂_0 ∂_1 u_ε(0)| = -log ε → ∞`, showing `1 < p < ∞`
   cannot be extended to `p = ∞`.
5. **Full `L^p(ℝ^d)`, `L¹(ℝ^d)` weak-`(1,1)`, and `W^{2,p}(ℝ^d)` extensions**:
   extends `rieszTransform j` continuously by density from `𝓢(ℝ^d, ℂ)` to bounded linear operators
   `rieszTransformLp : L^p(ℝ^d, ℂ) →L[ℂ] L^p(ℝ^d, ℂ)` (`1 < p < ∞`), extends the exact Riesz
   transform to `L¹(ℝ^d, ℂ)` with weak-`(1,1)` bound `λ · |{|R_j f| > λ}| ≤ C(d) ‖f‖_{L¹}` and
   off-support kernel representation, builds mollification/cutoff approximation in `L^p`, proves the
   full Calderón–Zygmund `W^{2,p}(ℝ^d)` and weak-Laplacian `L^p(ℝ^d)` Hessian estimates (both
   complex- and real-valued) together with the `W^{2,2}(ℝ^d)` Miranda–Talenti identity.

## References

* [evans2010]
* [brezis2011]
-/

set_option linter.style.longFile 8200

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal NNReal BigOperators FourierTransform SchwartzMap
open OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator
open OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung
open OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz

namespace OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp

section Helpers

lemma abs_ofLp_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x.ofLp j| ≤ ‖x‖ := by
  have hsq : |x.ofLp j| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    have hle := Finset.single_le_sum (f := fun k : Fin d ↦ ‖x.ofLp k‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs, sq_abs] using hle
  nlinarith [abs_nonneg (x.ofLp j), norm_nonneg x]

lemma norm_cexp_neg_real_mul_sq {d : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)‖ = Real.exp (-t * ‖z‖ ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(t : ℂ) * (‖z‖ : ℂ) ^ 2) = ((-t * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.ofReal_re]

lemma integrable_cexp_neg_mul_sq_norm' {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)) volume := by
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (t : ℂ)) (by simp [ht]) 0 0

lemma integrable_rexp_neg_mul_sq_norm' {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * ‖z‖ ^ 2)) volume := by
  have h := (integrable_cexp_neg_mul_sq_norm' (d := d) ht).norm
  exact h.congr (Eventually.of_forall fun z ↦ norm_cexp_neg_real_mul_sq t z)

/-- For `h ∈ L²(α, μ)`, `eLpNorm h 2 μ ^ 2 = ENNReal.ofReal (∫ ‖h x‖² dμ)`. -/
lemma eLpNorm_two_rpow_eq_ofReal_integral_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {h : α → E} (hh : MemLp h 2 μ) :
    eLpNorm h 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂μ) := by
  have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
    hh.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat] at h1
  rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [ofReal_integral_eq_lintegral_ofReal hh.norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]

/-- For `h ∈ L²(α, μ)`, `eLpNorm h 2 μ = ENNReal.ofReal (√(∫ ‖h x‖² dμ))`. -/
lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {h : α → E} (hh : MemLp h 2 μ) :
    eLpNorm h 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ)) := by
  have h1 := eLpNorm_two_rpow_eq_ofReal_integral_sq hh
  calc eLpNorm h 2 μ
      = (eLpNorm h 2 μ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by rw [h1]
    _ = ENNReal.ofReal ((∫ x, ‖h x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) :=
        (ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 1 / 2))
    _ = ENNReal.ofReal (Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ)) := by rw [← Real.sqrt_eq_rpow]

/-- Integral Plancherel equality `∫ ‖𝓕 f ξ‖² = ∫ ‖f x‖²` for `f ∈ L¹ ∩ L²`. -/
lemma fourier_integral_norm_sq_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hp := fourier_plancherel_eq hf₁ hf₂
  have hFm : MemLp (𝓕 f) 2 volume := by rw [memLp_iff, hp]; exact hf₂
  have hEq : ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
    rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq hFm,
      ← eLpNorm_two_rpow_eq_ofReal_integral_sq hf₂, hp]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hEq

/-- Standard `L²` norm equality `eLpNorm (𝓕⁻ g) 2 = eLpNorm g 2` for `g ∈ L¹ ∩ L²`. -/
lemma fourierInv_eLpNorm_two_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := by
  have hinv_eq : (𝓕⁻ g) = (𝓕 g) ∘ Neg.neg := funext fun x ↦ by
    rw [Real.fourierInv_eq_fourier_neg]; rfl
  have hcont : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg₁
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := Measure.measurePreserving_neg volume
  rw [hinv_eq, eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable hmp]
  exact fourier_plancherel_eq hg₁ hg₂

end Helpers

section RieszSymbolAndL2

/-- Standard orthonormal basis vector `e_j` in `EuclideanSpace ℝ (Fin d)`. -/
def stdBasis (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single j (1 : ℝ)

lemma inner_stdBasis {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inner ℝ x (stdBasis d j) = x.ofLp j := by
  simp [stdBasis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.single_apply]

/-- Fourier multiplier symbol `-i ξ_j / ‖ξ‖` of the `j`-th Riesz transform on `ℝ^d`. -/
def rieszSymbol {d : ℕ} (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ξ = 0 then 0 else -Complex.I * ((ξ.ofLp j : ℝ) / ‖ξ‖)

lemma rieszSymbol_zero {d : ℕ} (j : Fin d) : rieszSymbol j (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  ite_eq_left rfl

lemma rieszSymbol_of_ne_zero {d : ℕ} (j : Fin d) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    rieszSymbol j ξ = -Complex.I * ((ξ.ofLp j : ℝ) / ‖ξ‖) :=
  ite_eq_right hξ

lemma norm_rieszSymbol {d : ℕ} (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖rieszSymbol j ξ‖ = if ξ = 0 then 0 else |ξ.ofLp j| / ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · simp [rieszSymbol, hξ]
  · rw [ite_eq_right hξ, rieszSymbol_of_ne_zero j hξ, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg ξ)]

lemma norm_rieszSymbol_le_one {d : ℕ} (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖rieszSymbol j ξ‖ ≤ 1 := by
  rw [norm_rieszSymbol]
  split_ifs with hξ
  · exact zero_le_one
  · exact (div_le_one (norm_pos_iff.mpr hξ)).mpr (abs_ofLp_le_norm ξ j)

lemma measurable_rieszSymbol {d : ℕ} (j : Fin d) : Measurable (rieszSymbol (d := d) j) := by
  unfold rieszSymbol
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hc : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ.ofLp j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (EuclideanSpace.proj j).continuous.measurable
  have hn : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  exact measurable_const.mul (hc.div hn)

lemma sum_norm_sq_rieszSymbol {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ‖rieszSymbol j ξ‖ ^ 2 = if ξ = 0 then 0 else 1 := by
  by_cases hξ : ξ = 0
  · simp [rieszSymbol, hξ]
  · rw [ite_eq_right hξ]
    have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    simp_rw [norm_rieszSymbol, ite_eq_right hξ, div_pow, sq_abs, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hpos.ne']
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq ξ).symm

/-- `j`-th Riesz transform `R_j f = 𝓕⁻ ((-i ξ_j / ‖ξ‖) · 𝓕 f)` on Schwartz functions. -/
def rieszTransform {d : ℕ} (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 f ξ) x

/-- Partial derivative `∂_j` on complex-valued Schwartz functions. -/
def schwartzPartial {d : ℕ} (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  LineDeriv.lineDerivOp (stdBasis d j) f

/-- Laplacian `Δ = ∑_k ∂_k²` on complex-valued Schwartz functions. -/
def schwartzLaplacian {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ k : Fin d, schwartzPartial k (schwartzPartial k f)

/-- Partial derivative `∂_j` on real-valued Schwartz functions. -/
def schwartzPartialReal {d : ℕ} (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  LineDeriv.lineDerivOp (stdBasis d j) f

/-- Laplacian `Δ = ∑_k ∂_k²` on real-valued Schwartz functions. -/
def schwartzLaplacianReal {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  ∑ k : Fin d, schwartzPartialReal k (schwartzPartialReal k f)

lemma fourier_schwartzPartial {d : ℕ} (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzPartial j f) ξ =
      (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) * 𝓕 f ξ := by
  have h := SchwartzMap.fourier_lineDerivOp_eq f (stdBasis d j)
  have happ := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ g ξ) h
  have htg : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x (stdBasis d j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (stdBasis d j)).hasTemperateGrowth
  have hsmul : (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦
      inner ℝ x (stdBasis d j)) (𝓕 f)) ξ = (ξ.ofLp j : ℂ) * 𝓕 f ξ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, inner_stdBasis, Complex.real_smul]
  simp only [smul_apply, smul_eq_mul] at happ
  rw [hsmul] at happ
  change (𝓕 (LineDeriv.lineDerivOp (stdBasis d j) f)) ξ = _
  rw [happ]; ring

lemma fourier_schwartzPartial_two {d : ℕ} (i j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzPartial i (schwartzPartial j f)) ξ =
      (-4 * (Real.pi : ℂ) ^ 2 * (ξ.ofLp i : ℂ) * (ξ.ofLp j : ℂ)) * 𝓕 f ξ := by
  rw [fourier_schwartzPartial i (schwartzPartial j f) ξ, fourier_schwartzPartial j f ξ]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hI]; ring

lemma schwartz_sum_apply {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → 𝓢(EuclideanSpace ℝ (Fin d), E)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

lemma fourier_schwartzLaplacian {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzLaplacian f) ξ = (-4 * (Real.pi : ℂ) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 f ξ := by
  have hsum : (𝓕 (schwartzLaplacian f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
      ∑ k : Fin d, 𝓕 (schwartzPartial k (schwartzPartial k f)) := by
    unfold schwartzLaplacian
    exact map_sum (SchwartzMap.fourierTransformCLM ℂ) _ _
  have happ : 𝓕 (schwartzLaplacian f) ξ =
      ∑ k : Fin d, 𝓕 (schwartzPartial k (schwartzPartial k f)) ξ := by
    rw [congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ g ξ) hsum, schwartz_sum_apply]
  rw [happ]
  simp_rw [fourier_schwartzPartial_two, ← Finset.sum_mul]
  congr 1
  have hns : (‖ξ‖ ^ 2 : ℝ) = ∑ k : Fin d, (ξ.ofLp k) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
  rw [hns]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact **Hessian–Laplacian Fourier identity** on `𝓢(ℝ^d, ℂ)`:
`𝓕(∂_i ∂_j u)(ξ) = -(rieszSymbol i ξ * rieszSymbol j ξ) * 𝓕(Δu)(ξ)`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result,
  cite stein1970 "Section 5.8 (Fourier transform characterization)" (relation := adapted)]
theorem hessian_laplacian_fourier_eq {d : ℕ} (i j : Fin d)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzPartial i (schwartzPartial j u)) ξ =
      -(rieszSymbol i ξ * rieszSymbol j ξ) * 𝓕 (schwartzLaplacian u) ξ := by
  rw [fourier_schwartzPartial_two, fourier_schwartzLaplacian]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [rieszSymbol_of_ne_zero i hξ, rieszSymbol_of_ne_zero j hξ]
    have hns : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hξ).ne'
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hns]
    ring_nf; rw [hI]; ring

lemma integrable_rieszSymbol_mul_fourier {d : ℕ} (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 f ξ) volume := by
  refine Integrable.mono' (𝓕 f).integrable.norm
    ((measurable_rieszSymbol j).aestronglyMeasurable.mul (𝓕 f).integrable.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszSymbol_le_one j ξ)

lemma memLp_two_rieszSymbol_mul_fourier {d : ℕ} (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 f ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 f ξ)
      volume :=
    (measurable_rieszSymbol j).aestronglyMeasurable.mul (𝓕 f).integrable.aestronglyMeasurable
  exact MemLp.mono ((𝓕 f).memLp 2 volume) hm (Eventually.of_forall fun ξ ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszSymbol_le_one j ξ))

lemma memLp_two_rieszTransform {d : ℕ} (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (rieszTransform j f) 2 volume := by
  rw [memLp_iff]
  change eLpNorm (𝓕⁻ _) 2 volume < ⊤
  rw [fourierInv_eLpNorm_two_eq (integrable_rieszSymbol_mul_fourier j f)
    (memLp_two_rieszSymbol_mul_fourier j f)]
  exact memLp_two_rieszSymbol_mul_fourier j f

lemma rieszTransform_plancherel_sq {d : ℕ} (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, ‖rieszTransform j f x‖ ^ 2 = ∫ ξ, ‖rieszSymbol j ξ * 𝓕 f ξ‖ ^ 2 := by
  have hg₁ := integrable_rieszSymbol_mul_fourier j f
  have hg₂ := memLp_two_rieszSymbol_mul_fourier j f
  have he : eLpNorm (rieszTransform j f) 2 volume =
      eLpNorm (fun ξ ↦ rieszSymbol j ξ * 𝓕 f ξ) 2 volume :=
    fourierInv_eLpNorm_two_eq hg₁ hg₂
  have hsq : ENNReal.ofReal (∫ x, ‖rieszTransform j f x‖ ^ 2) =
      ENNReal.ofReal (∫ ξ, ‖rieszSymbol j ξ * 𝓕 f ξ‖ ^ 2) := by
    rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq (memLp_two_rieszTransform j f),
      ← eLpNorm_two_rpow_eq_ofReal_integral_sq hg₂, he]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hsq

/-- Exact Plancherel `L²` norm inequality `‖R_j f‖₂ ≤ ‖f‖₂` on `𝓢(ℝ^d, ℂ)`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
theorem rieszTransform_l2_le {d : ℕ} (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (rieszTransform j f) 2 volume ≤ eLpNorm f 2 volume := by
  have hsq : ∫ x, ‖rieszTransform j f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
    rw [rieszTransform_plancherel_sq, ← fourier_integral_norm_sq_eq f.integrable (f.memLp 2 volume)]
    refine integral_mono (memLp_two_rieszSymbol_mul_fourier j f).norm.integrable_sq
      ((𝓕 f).memLp 2 volume).norm.integrable_sq fun ξ ↦ ?_
    rw [norm_mul, mul_pow]
    have hle : ‖rieszSymbol j ξ‖ ^ 2 ≤ 1 := by
      nlinarith [norm_rieszSymbol_le_one j ξ, norm_nonneg (rieszSymbol j ξ)]
    exact mul_le_of_le_one_left (sq_nonneg _) hle
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_two_rieszTransform j f),
    eLpNorm_two_eq_ofReal_sqrt_integral_sq (f.memLp 2 volume)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsq)

/-- **Beurling–Stein exact `L²` Riesz transform identity**:
`∑_j ‖R_j f‖₂² = ‖f‖₂²` for all `d ≥ 1` and all `f ∈ 𝓢(ℝ^d, ℂ)`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
theorem rieszTransform_l2_sum_eq {d : ℕ} (hd : 0 < d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑ j : Fin d, ∫ x, ‖rieszTransform j f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  simp_rw [rieszTransform_plancherel_sq]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    (memLp_two_rieszSymbol_mul_fourier j f).norm.integrable_sq]
  have hpt : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ‖rieszSymbol j ξ * 𝓕 f ξ‖ ^ 2) =ᵐ[volume] fun ξ ↦ ‖𝓕 f ξ‖ ^ 2 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨0, stdBasis d ⟨0, hd⟩, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
        simp [stdBasis] at this⟩
    have h0 : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton 0
    filter_upwards [h0] with ξ hξ
    have hne : ξ ≠ 0 := hξ
    simp_rw [norm_mul, mul_pow, ← Finset.sum_mul, sum_norm_sq_rieszSymbol, ite_eq_right hne,
      one_mul]
  rw [integral_congr_ae hpt]
  exact fourier_integral_norm_sq_eq f.integrable (f.memLp 2 volume)

/-- Exact **Miranda–Talenti / Bernstein `L²` identity**:
`∑_{i,j} ‖∂_i ∂_j u‖₂² = ‖Δu‖₂²` for all `d` and all `u ∈ 𝓢(ℝ^d, ℂ)`.
Adapted from [calderonzygmund1952]; differs from the cited statement in formalization scope. -/
@[main_result, cite calderonzygmund1952 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem miranda_talenti_l2_eq {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x, ‖schwartzPartial i (schwartzPartial j u) x‖ ^ 2 =
      ∫ x, ‖schwartzLaplacian u x‖ ^ 2 := by
  have hplan : ∀ (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ∫ x, ‖h x‖ ^ 2 = ∫ ξ, ‖𝓕 h ξ‖ ^ 2 := fun h ↦
    (fourier_integral_norm_sq_eq h.integrable (h.memLp 2 volume)).symm
  have hL : ∀ i j : Fin d, ∫ x, ‖schwartzPartial i (schwartzPartial j u) x‖ ^ 2 =
      ∫ ξ, ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖ ^ 2 :=
    fun i j ↦ hplan (schwartzPartial i (schwartzPartial j u))
  simp_rw [hL]
  rw [hplan (schwartzLaplacian u)]
  have hinner : ∀ i : Fin d,
      ∑ j : Fin d, ∫ ξ, ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖ ^ 2 =
        ∫ ξ, ∑ j : Fin d, ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖ ^ 2 := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦
      ((𝓕 (schwartzPartial i (schwartzPartial j u))).memLp 2 volume).norm.integrable_sq).symm
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((𝓕 (schwartzPartial i (schwartzPartial j u))).memLp 2 volume).norm.integrable_sq]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · simp [hξ, fourier_schwartzPartial_two, fourier_schwartzLaplacian]
  · have hterm : ∀ i j : Fin d,
        ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖ ^ 2 =
          (‖rieszSymbol i ξ‖ ^ 2 * ‖rieszSymbol j ξ‖ ^ 2) *
            ‖𝓕 (schwartzLaplacian u) ξ‖ ^ 2 := fun i j ↦ by
      rw [hessian_laplacian_fourier_eq, norm_mul, norm_neg, norm_mul, mul_pow, mul_pow]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_norm_sq_rieszSymbol, ite_eq_right hξ]
    simp only [mul_one]
    rw [sum_norm_sq_rieszSymbol, ite_eq_right hξ, one_mul]

/-- Lift a real-valued Schwartz function to a complex-valued Schwartz function. -/
def schwartzOfReal {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM u

lemma schwartzOfReal_apply {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    schwartzOfReal u x = (u x : ℂ) := rfl

lemma schwartzPartial_ofReal {d : ℕ} (j : Fin d) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    schwartzPartial j (schwartzOfReal u) = schwartzOfReal (schwartzPartialReal j u) := by
  ext x
  have hhd : HasFDerivAt (fun y ↦ Complex.ofRealCLM (u y))
      (Complex.ofRealCLM.comp (fderiv ℝ u x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (u.differentiableAt (x := x)).hasFDerivAt
  change fderiv ℝ (fun y ↦ Complex.ofRealCLM (u y)) x (stdBasis d j) =
    Complex.ofRealCLM (fderiv ℝ u x (stdBasis d j))
  rw [hhd.fderiv, ContinuousLinearMap.comp_apply]

lemma schwartzLaplacian_ofReal {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    schwartzLaplacian (schwartzOfReal u) = schwartzOfReal (schwartzLaplacianReal u) := by
  ext x
  unfold schwartzLaplacian schwartzLaplacianReal
  rw [schwartz_sum_apply, schwartzOfReal_apply, schwartz_sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [schwartzPartial_ofReal, schwartzPartial_ofReal, schwartzOfReal_apply]

/-- Exact **Miranda–Talenti `L²` identity** for real-valued Schwartz functions `u ∈ 𝓢(ℝ^d, ℝ)`.
Adapted from [calderonzygmund1952]; differs from the cited statement in formalization scope. -/
@[main_result, cite calderonzygmund1952 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem miranda_talenti_l2_eq_real {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x, (schwartzPartialReal i (schwartzPartialReal j u) x) ^ 2 =
      ∫ x, (schwartzLaplacianReal u x) ^ 2 := by
  have h := miranda_talenti_l2_eq (schwartzOfReal u)
  simp_rw [schwartzPartial_ofReal, schwartzLaplacian_ofReal, schwartzOfReal_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

end RieszSymbolAndL2

section SchwingerRieszKernel

/-- Normalization constant `c_d = Γ((d + 1) / 2) / π^{(d + 1) / 2}` of the `d`-dimensional
Riesz kernel `K_j(z) = c_d · z_j / ‖z‖^{d + 1}`. -/
def rieszKernelConst (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)

lemma rieszKernelConst_pos (d : ℕ) : 0 < rieszKernelConst d := by
  unfold rieszKernelConst
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- Exact singular Riesz kernel `K_j(z) = c_d · z_j / ‖z‖^{d + 1}` on `ℝ^d`. -/
def rieszKernel {d : ℕ} (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rieszKernelConst d * (z.ofLp j / ‖z‖ ^ (d + 1))

/-- Schwinger-regularized smooth integrable odd Riesz kernel for `δ ∈ (0, 1)`:
`K_j^δ(z) = π^{-(d+1)/2} ∫_{δ²}^{δ⁻²} t^{(d-1)/2} z_j e^{-t ‖z‖²} dt`. -/
def rieszKernelReg {d : ℕ} (j : Fin d) (δ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
    ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
      t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)

/-- Frequency cutoff factor `m_δ(r) = π^{-1/2} ∫_{π² r² δ²}^{π² r² δ⁻²} s^{-1/2} e^{-s} ds`. -/
def rieszTruncWeight (δ r : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ *
    ∫ s in (Real.pi ^ 2 * r ^ 2 * δ ^ 2)..(Real.pi ^ 2 * r ^ 2 * δ⁻¹ ^ 2),
      s ^ (-(1 / 2 : ℝ)) * Real.exp (-s)

lemma sq_le_inv_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : δ ^ 2 ≤ δ⁻¹ ^ 2 := by
  have hinv : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).mpr hδ1
  exact pow_le_pow_left₀ hδ0.le (hδ1.le.trans hinv.le) 2

lemma integrableOn_gamma_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-s)) (Ioi 0) volume := by
  refine (Real.GammaIntegral_convergent ha).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  rw [mul_comm]

lemma integral_gamma_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s) = Real.Gamma a := by
  rw [Real.Gamma_eq_integral ha]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [mul_comm]

lemma rieszTruncWeight_nonneg {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ rieszTruncWeight δ r := by
  unfold rieszTruncWeight
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg
    (mul_le_mul_of_nonneg_left (sq_le_inv_sq hδ0 hδ1) (by positivity)) fun s hs ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hs.1) _) (Real.exp_pos _).le

lemma rieszTruncWeight_le_one {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    rieszTruncWeight δ r ≤ 1 := by
  unfold rieszTruncWeight
  set a : ℝ := Real.pi ^ 2 * r ^ 2 * δ ^ 2
  set b : ℝ := Real.pi ^ 2 * r ^ 2 * δ⁻¹ ^ 2
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (sq_le_inv_sq hδ0 hδ1) (by positivity)
  have ha_nn : 0 ≤ a := by positivity
  rw [intervalIntegral.integral_of_le hab]
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_le_of_lt ha_nn hs.1
  have hint := integrableOn_gamma_Ioi (a := 1 / 2) (by norm_num)
  have hle : ∫ s in Ioc a b, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s) ≤
      ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 - 1 : ℝ) * Real.exp (-s) := by
    have heq : (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-s)) =
        fun s : ℝ ↦ s ^ (1 / 2 - 1 : ℝ) * Real.exp (-s) := by norm_num
    rw [heq]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
      (LE.le.eventuallySubset hsub)
  have hg : ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 - 1 : ℝ) * Real.exp (-s) = Real.sqrt Real.pi := by
    rw [integral_gamma_Ioi (by norm_num), Real.Gamma_one_half_eq]
  rw [hg] at hle
  calc (Real.sqrt Real.pi)⁻¹ * ∫ s in Ioc a b, s ^ (-(1 / 2 : ℝ)) * Real.exp (-s)
      ≤ (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- `m_δ(r) → 1` as `δ = (k + 2)⁻¹ → 0⁺` for every `r > 0`. -/
lemma tendsto_rieszTruncWeight {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ rieszTruncWeight (((k : ℝ) + 2)⁻¹) r) atTop (𝓝 1) := by
  have hint := integrableOn_gamma_Ioi (a := 1 / 2) (by norm_num)
  let g : ℝ → ℝ := fun s ↦ s ^ (1 / 2 - 1 : ℝ) * Real.exp (-s)
  have heq : (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-s)) = g := by dsimp [g]; norm_num
  have hconv : Tendsto (fun k : ℕ ↦
      ∫ s in Ioi (0 : ℝ),
        (Ioc (Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2)
          (Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2)).indicator g s)
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), g s)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun k ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint ?_ ?_
    · intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hgnn : 0 ≤ g s := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
      by_cases hm : s ∈ Ioc (Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2)
          (Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2)
      · rw [indicator_of_mem hm g, Real.norm_of_nonneg hgnn]
      · rw [indicator_of_notMem hm g, norm_zero]; exact hgnn
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hlo : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h0.pow 2).const_mul (Real.pi ^ 2 * r ^ 2)
      have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hhi : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2)
          atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hbase)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlo.eventually (gt_mem_nhds hs), hhi.eventually_ge_atTop s]
        with k hk1 hk2
      exact (indicator_of_mem (s := Ioc _ _) ⟨hk1, hk2⟩ g).symm
  have hfn : ∀ k : ℕ, rieszTruncWeight (((k : ℝ) + 2)⁻¹) r =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          (Ioc (Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2)
            (Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2)).indicator g s := fun k ↦ by
    unfold rieszTruncWeight
    congr 1
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hab : Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2 ≤
        Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (sq_le_inv_sq hδ0 hδ1)
        (by positivity : 0 ≤ Real.pi ^ 2 * r ^ 2)
      rwa [inv_inv] at h
    have hsub : Ioc (Real.pi ^ 2 * r ^ 2 * (((k : ℝ) + 2)⁻¹) ^ 2)
        (Real.pi ^ 2 * r ^ 2 * ((k : ℝ) + 2) ^ 2) ⊆ Ioi (0 : ℝ) :=
      fun s hs ↦ lt_of_le_of_lt (by positivity) hs.1
    rw [inv_inv, intervalIntegral.integral_of_le hab, heq,
      setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub]
  simp_rw [hfn]
  have hg : ∫ s in Ioi (0 : ℝ), g s = Real.sqrt Real.pi := by
    dsimp [g]; rw [integral_gamma_Ioi (by norm_num), Real.Gamma_one_half_eq]
  rw [hg] at hconv
  have h1 := hconv.const_mul (Real.sqrt Real.pi)⁻¹
  rwa [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1

lemma rieszKernelReg_neg {d : ℕ} (j : Fin d) (δ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rieszKernelReg j δ (-z) = -rieszKernelReg j δ z := by
  unfold rieszKernelReg
  have heq : (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2) * (-z).ofLp j * Real.exp (-t * ‖-z‖ ^ 2)) =
      fun t : ℝ ↦ -(t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) :=
    funext fun t ↦ by simp [norm_neg]
  rw [heq, intervalIntegral.integral_neg, mul_neg]

lemma norm_mul_exp_neg_sq_le {t r : ℝ} (ht : 0 < t) :
    r * Real.exp (-t * r ^ 2) ≤ (Real.sqrt t)⁻¹ * Real.exp (-(t / 2) * r ^ 2) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.sqrt t * r ≤ Real.exp (t / 2 * r ^ 2) := by
    have hsq : (Real.sqrt t * r) ^ 2 = t * r ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
    have hpoly : Real.sqrt t * r ≤ 1 + t / 2 * r ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt t * r - 1)]
    exact hpoly.trans (by linarith [Real.add_one_le_exp (t / 2 * r ^ 2)])
  have h2 : r ≤ (Real.sqrt t)⁻¹ * Real.exp (t / 2 * r ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hst).le
    rwa [← mul_assoc, inv_mul_cancel₀ hst.ne', one_mul] at this
  have he : Real.exp (-t * r ^ 2) =
      Real.exp (-(t / 2) * r ^ 2) * (Real.exp (t / 2 * r ^ 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [he]
  calc r * (Real.exp (-(t / 2) * r ^ 2) * (Real.exp (t / 2 * r ^ 2))⁻¹)
      ≤ ((Real.sqrt t)⁻¹ * Real.exp (t / 2 * r ^ 2)) *
          (Real.exp (-(t / 2) * r ^ 2) * (Real.exp (t / 2 * r ^ 2))⁻¹) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (Real.sqrt t)⁻¹ * Real.exp (-(t / 2) * r ^ 2) := by
        field_simp [(Real.exp_pos (t / 2 * r ^ 2)).ne']

lemma rieszKernelReg_integrand_le {d : ℕ} (hd : 0 < d) (j : Fin d) {δ t : ℝ}
    (hδ0 : 0 < δ) (ht : t ∈ Ioc (δ ^ 2) (δ⁻¹ ^ 2)) (z : EuclideanSpace ℝ (Fin d)) :
    ‖t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)‖ ≤
      ((δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹) * Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2) := by
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht_pos : 0 < t := lt_trans (sq_pos_of_pos hδ0) ht.1
  have hzj : |z.ofLp j| ≤ ‖z‖ := abs_ofLp_le_norm z j
  have hpow : t ^ (((d : ℝ) - 1) / 2) ≤ (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow ht_pos.le ht.2 hd_nn
  have hst : (Real.sqrt t)⁻¹ ≤ δ⁻¹ := by
    have h1 : δ ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq hδ0.le]; exact Real.sqrt_le_sqrt ht.1.le
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr ht_pos) hδ0).mpr h1
  have hexp : Real.exp (-(t / 2) * ‖z‖ ^ 2) ≤ Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1, sq_nonneg ‖z‖])
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), abs_of_pos (Real.exp_pos _)]
  calc t ^ (((d : ℝ) - 1) / 2) * |z.ofLp j| * Real.exp (-t * ‖z‖ ^ 2)
      ≤ t ^ (((d : ℝ) - 1) / 2) * (‖z‖ * Real.exp (-t * ‖z‖ ^ 2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hzj (Real.exp_pos _).le) (Real.rpow_nonneg ht_pos.le _)
    _ ≤ t ^ (((d : ℝ) - 1) / 2) * ((Real.sqrt t)⁻¹ * Real.exp (-(t / 2) * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_mul_exp_neg_sq_le ht_pos) (Real.rpow_nonneg ht_pos.le _)
    _ = t ^ (((d : ℝ) - 1) / 2) * (Real.sqrt t)⁻¹ * Real.exp (-(t / 2) * ‖z‖ ^ 2) := by ring
    _ ≤ ((δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹) * Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2) :=
        mul_le_mul (mul_le_mul hpow hst (by positivity) (by positivity))
          hexp (Real.exp_pos _).le (by positivity)

lemma integrable_prod_rieszKernelReg {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 ^ (((d : ℝ) - 1) / 2) * p.2.ofLp j * Real.exp (-p.1 * ‖p.2‖ ^ 2))
      ((volume.restrict (Ioc (δ ^ 2) (δ⁻¹ ^ 2))).prod volume) := by
  have hg_base := integrable_rexp_neg_mul_sq_norm' (d := d) (t := δ ^ 2 / 2) (by positivity)
  set M : ℝ := (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 ^ (((d : ℝ) - 1) / 2) * p.2.ofLp j * Real.exp (-p.1 * ‖p.2‖ ^ 2))
      ((volume.restrict (Ioc (δ ^ 2) (δ⁻¹ ^ 2))).prod volume) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 ^ (((d : ℝ) - 1) / 2))
        (Ioc (δ ^ 2) (δ⁻¹ ^ 2) ×ˢ univ) :=
      continuousOn_fst.rpow_const fun p hp ↦
        Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) hp.1.1.le).ne'
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2.ofLp j)
        (Ioc (δ ^ 2) (δ⁻¹ ^ 2) ×ˢ univ) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-p.1 * ‖p.2‖ ^ 2))
        (Ioc (δ ^ 2) (δ⁻¹ ^ 2) ×ˢ univ) :=
      (Real.continuous_exp.comp ((continuous_fst.neg).mul (continuous_snd.norm.pow 2))).continuousOn
    have hct := ((h1.mul h2).mul h3).aestronglyMeasurable
      (μ := volume.prod volume) (measurableSet_Ioc.prod MeasurableSet.univ)
    have hme : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Ioc (δ ^ 2) (δ⁻¹ ^ 2) ×ˢ Set.univ) =
        (volume.restrict (Ioc (δ ^ 2) (δ⁻¹ ^ 2))).prod volume := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rwa [hme] at hct
  refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) :=
      ((EuclideanSpace.proj j).continuous.const_mul _).mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).const_mul (-t)))
    exact Integrable.mono' (hg_base.const_mul M) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ rieszKernelReg_integrand_le hd j hδ0 ht z)
  · have hconst_int : IntegrableOn (fun _ : ℝ ↦ M * ∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2)) (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    refine Integrable.mono' hconst_int hmeas.norm.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) :=
      ((EuclideanSpace.proj j).continuous.const_mul _).mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).const_mul (-t)))
    have hint_t : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) volume :=
      Integrable.mono' (hg_base.const_mul M) hcont.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ rieszKernelReg_integrand_le hd j hδ0 ht z)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
    exact integral_mono hint_t.norm (hg_base.const_mul M)
      fun z ↦ rieszKernelReg_integrand_le hd j hδ0 ht z

lemma integrable_rieszKernelReg {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Integrable (rieszKernelReg (d := d) j δ) volume := by
  have h := (integrable_prod_rieszKernelReg hd j hδ0).integral_prod_right
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) =
      fun z ↦ ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) :=
    funext fun z ↦ (intervalIntegral.integral_of_le (sq_le_inv_sq hδ0 hδ1)).symm
  rw [heq] at h
  exact h.const_mul _

lemma rieszKernelReg_bound {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : EuclideanSpace ℝ (Fin d)) :
    |rieszKernelReg j δ z| ≤
      (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
        ((δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹ * (δ⁻¹ ^ 2 - δ ^ 2)) := by
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  unfold rieszKernelReg
  rw [abs_mul, abs_of_pos (by positivity), intervalIntegral.integral_of_le hab]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbd : ∀ t ∈ Ioc (δ ^ 2) (δ⁻¹ ^ 2),
      ‖t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)‖ ≤
        (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹ := fun t ht ↦ by
    have h := rieszKernelReg_integrand_le hd j hδ0 ht z
    have he : Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ, sq_nonneg ‖z‖])
    exact h.trans (mul_le_of_le_one_right (by positivity) he)
  have hcont_t : IntegrableOn
      (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2))
      (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) volume :=
    (ContinuousOn.integrableOn_Icc (by
      have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2)) (Icc (δ ^ 2) (δ⁻¹ ^ 2)) :=
        continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1).ne'
      exact (h1.mul continuousOn_const).mul
        (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
      )).mono_set Ioc_subset_Icc_self
  calc |∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
          t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)|
      = ‖∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
          t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
          ‖t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (δ ^ 2) (δ⁻¹ ^ 2), (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹ :=
        setIntegral_mono_on hcont_t.norm
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioc hbd
    _ = (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹ * (δ⁻¹ ^ 2 - δ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

lemma continuous_rieszKernelReg {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Continuous (rieszKernelReg (d := d) j δ) := by
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  unfold rieszKernelReg
  refine continuous_const.mul ?_
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) =
      fun z ↦ ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
        t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) :=
    funext fun z ↦ intervalIntegral.integral_of_le hab
  rw [hfn]
  refine continuous_of_dominated
    (bound := fun _ ↦ (δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹) ?_ ?_ ?_ ?_
  · intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2)) (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1.le).ne'
    exact (h1.mul continuousOn_const).mul
      (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
  · intro z
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have he : Real.exp (-(δ ^ 2 / 2) * ‖z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ, sq_nonneg ‖z‖])
    exact (rieszKernelReg_integrand_le hd j hδ0 ht z).trans
      (mul_le_of_le_one_right (by positivity) he)
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ ?_
    exact ((EuclideanSpace.proj j).continuous.const_mul _).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).const_mul (-t)))

/-- Schwinger change-of-variables identity for the truncated kernel integral. -/
lemma rieszKernelReg_eq_gamma_trunc {d : ℕ} (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    rieszKernelReg j δ z =
      (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * (z.ofLp j / ‖z‖ ^ (d + 1)) *
        ∫ s in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
          s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzn
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  have hch := intervalIntegral.integral_comp_mul_right
    (fun s : ℝ ↦ s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s)) hz2.ne'
    (a := δ ^ 2) (b := δ⁻¹ ^ 2)
  rw [smul_eq_mul] at hch
  have heq : ∀ t ∈ uIcc (δ ^ 2) (δ⁻¹ ^ 2),
      t ^ (((d : ℝ) - 1) / 2) * Real.exp (-t * ‖z‖ ^ 2) =
        (‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
          ((t * ‖z‖ ^ 2) ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-(t * ‖z‖ ^ 2))) :=
    fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1
      have hexp : (((d : ℝ) + 1) / 2) - 1 = ((d : ℝ) - 1) / 2 := by ring
      rw [hexp, Real.mul_rpow ht_pos.le hz2.le]
      calc t ^ (((d : ℝ) - 1) / 2) * Real.exp (-t * ‖z‖ ^ 2)
          = t ^ (((d : ℝ) - 1) / 2) * (((‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
              (‖z‖ ^ 2) ^ (((d : ℝ) - 1) / 2)) * Real.exp (-(t * ‖z‖ ^ 2))) := by
            rw [← Real.rpow_add hz2, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
        _ = (‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
              (t ^ (((d : ℝ) - 1) / 2) * (‖z‖ ^ 2) ^ (((d : ℝ) - 1) / 2) *
                Real.exp (-(t * ‖z‖ ^ 2))) := by ring
  have hpow : (‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) * (‖z‖ ^ 2)⁻¹ = (‖z‖ ^ (d + 1))⁻¹ := by
    rw [← Real.rpow_neg_one (‖z‖ ^ 2), ← Real.rpow_add hz2,
      show -(((d : ℝ) - 1) / 2) + -1 = -(((d : ℝ) + 1) / 2) by ring,
      ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzn.le,
      show ((2 : ℕ) : ℝ) * -(((d : ℝ) + 1) / 2) = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hzn.le, Real.rpow_natCast]
  unfold rieszKernelReg
  have hfac : ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
      t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) =
      z.ofLp j * ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
        t ^ (((d : ℝ) - 1) / 2) * Real.exp (-t * ‖z‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hfac, intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hch]
  calc (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
        (z.ofLp j * ((‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) *
          ((‖z‖ ^ 2)⁻¹ * ∫ x in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
            x ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-x))))
      = (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
          (z.ofLp j * (((‖z‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) * (‖z‖ ^ 2)⁻¹) *
            ∫ x in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
              x ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-x))) := by ring
    _ = _ := by rw [hpow]; ring

/-- Exact pointwise bound `|K_j^δ(z)| ≤ |K_j(z)|` for every `z ≠ 0` and `δ ∈ (0, 1)`. -/
lemma abs_rieszKernelReg_le_abs_rieszKernel {d : ℕ} (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    |rieszKernelReg j δ z| ≤ |rieszKernel j z| := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzn
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  have hab' : δ ^ 2 * ‖z‖ ^ 2 ≤ δ⁻¹ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hab hz2.le
  rw [rieszKernelReg_eq_gamma_trunc j hδ0 hδ1 hz]
  unfold rieszKernel rieszKernelConst
  have hsub : Ioc (δ ^ 2 * ‖z‖ ^ 2) (δ⁻¹ ^ 2 * ‖z‖ ^ 2) ⊆ Ioi (0 : ℝ) :=
    fun s hs ↦ lt_of_le_of_lt (by positivity) hs.1
  have hnn : 0 ≤ ∫ s in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
      s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s) :=
    intervalIntegral.integral_nonneg hab' fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hs.1) _) (Real.exp_pos _).le
  have hle : ∫ s in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
      s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s) ≤ Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [intervalIntegral.integral_of_le hab', ← integral_gamma_Ioi (by positivity)]
    exact setIntegral_mono_set (integrableOn_gamma_Ioi (by positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
      (LE.le.eventuallySubset hsub)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hnn,
    abs_mul, abs_of_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.rpow_pos_of_pos Real.pi_pos _))]
  calc (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * |z.ofLp j / ‖z‖ ^ (d + 1)| *
        ∫ s in (δ ^ 2 * ‖z‖ ^ 2)..(δ⁻¹ ^ 2 * ‖z‖ ^ 2),
          s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s)
      ≤ (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * |z.ofLp j / ‖z‖ ^ (d + 1)| *
          Real.Gamma (((d : ℝ) + 1) / 2) := by gcongr
    _ = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          |z.ofLp j / ‖z‖ ^ (d + 1)| := by ring

/-- Pointwise convergence `K_j^δ(z) → K_j(z)` as `δ = (k + 2)⁻¹ → 0⁺` for every `z ≠ 0`. -/
lemma tendsto_rieszKernelReg {d : ℕ} (j : Fin d) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    Tendsto (fun k : ℕ ↦ rieszKernelReg j (((k : ℝ) + 2)⁻¹) z) atTop (𝓝 (rieszKernel j z)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzn
  have ha_pos : 0 < (((d : ℝ) + 1) / 2) := by positivity
  let g : ℝ → ℝ := fun s ↦ s ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-s)
  have hint : IntegrableOn g (Ioi 0) volume := integrableOn_gamma_Ioi ha_pos
  have hfn : ∀ k : ℕ, rieszKernelReg j (((k : ℝ) + 2)⁻¹) z =
      (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * (z.ofLp j / ‖z‖ ^ (d + 1)) *
        ∫ s in Ioi (0 : ℝ),
          (Ioc ((((k : ℝ) + 2)⁻¹) ^ 2 * ‖z‖ ^ 2) (((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2)).indicator g s :=
    fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hab : (((k : ℝ) + 2)⁻¹ : ℝ) ^ 2 * ‖z‖ ^ 2 ≤ ((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (sq_le_inv_sq hδ0 hδ1) hz2.le
        rwa [inv_inv] at h
      have hsub : Ioc ((((k : ℝ) + 2)⁻¹ : ℝ) ^ 2 * ‖z‖ ^ 2) (((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2) ⊆
          Ioi (0 : ℝ) := fun s hs ↦ lt_of_le_of_lt (by positivity) hs.1
      rw [rieszKernelReg_eq_gamma_trunc j hδ0 hδ1 hz, inv_inv,
        intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right hsub]
  have hconv : Tendsto (fun k : ℕ ↦
      ∫ s in Ioi (0 : ℝ),
        (Ioc ((((k : ℝ) + 2)⁻¹) ^ 2 * ‖z‖ ^ 2) (((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2)).indicator g s)
      atTop (𝓝 (Real.Gamma (((d : ℝ) + 1) / 2))) := by
    rw [show Real.Gamma (((d : ℝ) + 1) / 2) = ∫ s in Ioi (0 : ℝ), g s from
      (integral_gamma_Ioi ha_pos).symm]
    refine tendsto_integral_of_dominated_convergence g
      (fun k ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint ?_ ?_
    · intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hgnn : 0 ≤ g s := mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
      by_cases hm : s ∈ Ioc ((((k : ℝ) + 2)⁻¹) ^ 2 * ‖z‖ ^ 2) (((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2)
      · rw [indicator_of_mem hm g, Real.norm_of_nonneg hgnn]
      · rw [indicator_of_notMem hm g, norm_zero]; exact hgnn
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hlo : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) ^ 2 * ‖z‖ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h0.pow 2).mul_const (‖z‖ ^ 2)
      have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hhi : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 * ‖z‖ ^ 2) atTop atTop :=
        Filter.Tendsto.atTop_mul_const hz2
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hbase)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlo.eventually (gt_mem_nhds hs), hhi.eventually_ge_atTop s]
        with k hk1 hk2
      exact (indicator_of_mem (s := Ioc _ _) ⟨hk1, hk2⟩ g).symm
  simp_rw [hfn]
  have hlim := hconv.const_mul ((Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * (z.ofLp j / ‖z‖ ^ (d + 1)))
  convert hlim using 1
  unfold rieszKernel rieszKernelConst
  ring

/-- Exact Fourier transform of the weighted Gaussian `z ↦ z_j e^{-t ‖z‖²}` via
`Real.hasFDerivAt_fourier` and `fourier_gaussian_innerProductSpace`. -/
lemma fourier_coord_mul_gaussian {d : ℕ} (j : Fin d) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z.ofLp j : ℂ) * Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)) ξ =
      -Complex.I * (Real.pi : ℂ) * (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((ξ.ofLp j / t : ℝ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ))) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)
  have hg_int : Integrable g volume := integrable_cexp_neg_mul_sq_norm' (d := d) ht
  have hvg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ * ‖g z‖) volume := by
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt t)⁻¹ * Real.exp (-(t / 2) * ‖z‖ ^ 2)) volume :=
      (integrable_rexp_neg_mul_sq_norm' (d := d) (t := t / 2) (by positivity)).const_mul _
    refine Integrable.mono' hdom
      (continuous_norm.aestronglyMeasurable.mul hg_int.aestronglyMeasurable.norm) ?_
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg _)),
      norm_cexp_neg_real_mul_sq t z]
    exact norm_mul_exp_neg_sq_le ht
  have hd_lhs := Real.hasFDerivAt_fourier hg_int hvg_int ξ
  have hfeq : 𝓕 g = fun w : EuclideanSpace ℝ (Fin d) ↦
      (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (t : ℂ))) := funext fun w ↦ by
    have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
      (b := (t : ℂ)) (by simp [ht]) w
    rw [finrank_euclideanSpace_fin] at h
    have hc : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) =
        (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_natCast d, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
    simpa [g, hc, neg_div] using h
  have hd_rhs : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (t : ℂ))))
      ((((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
        (Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ))) •
          ((-2 * (Real.pi : ℂ) ^ 2 / (t : ℂ)) •
            (Complex.ofRealCLM.comp (innerSL ℝ ξ))))) ξ := by
    have hn2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ ξ) ξ := by
      refine ((hasFDerivAt_id ξ).norm_sq).congr_fderiv ?_
      ext v; simp
    have hcn2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ((‖w‖ ^ 2 : ℝ) : ℂ))
        ((2 : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) ξ :=
      (Complex.ofRealCLM.hasFDerivAt.comp ξ hn2).congr_fderiv (by ext v; simp [Complex.real_smul])
    have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
        -((Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (t : ℂ)))
        ((-2 * (Real.pi : ℂ) ^ 2 / (t : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) ξ :=
      ((hcn2.const_mul ((Real.pi : ℂ) ^ 2 / (t : ℂ))).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by dsimp only [Pi.neg_apply]; push_cast; ring)).congr_fderiv
        (by ext v; simp; ring)
    simpa [smul_eq_mul] using harg.cexp.const_mul (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  rw [hfeq] at hd_lhs
  have hfd_eq := congrArg (fun L ↦ L (stdBasis d j)) (hd_lhs.unique hd_rhs)
  have hlhs_eval : (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) g) ξ) (stdBasis d j) =
      (-2 * (Real.pi : ℂ) * Complex.I) *
        𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp j : ℂ) * g z) ξ := by
    have hsmul : VectorFourier.fourierSMulRight (innerSL ℝ) g =
        fun z ↦ (-2 * (Real.pi : ℂ) * Complex.I) • ((innerSL ℝ z).smulRight (g z)) := by
      ext z v; simp only [VectorFourier.fourierSMulRight_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
      rw [innerSL_apply_apply ℝ z v]; ring
    have hsm_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) volume := by
      refine Integrable.mono' (hvg_int.const_mul (2 * Real.pi)) ?_ (Eventually.of_forall fun z ↦ ?_)
      · rw [hsmul]
        have hg_cont : Continuous g := by dsimp [g]; fun_prop
        have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            (innerSL ℝ z).smulRight (g z)) :=
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ
            ).continuous₂.comp₂ (innerSL ℝ).continuous hg_cont
        exact (continuous_const (y := (-2 * (Real.pi : ℂ) * Complex.I))
          |>.smul hc).aestronglyMeasurable
      · calc ‖VectorFourier.fourierSMulRight (innerSL ℝ) g z‖
            = ‖(-2 * (Real.pi : ℂ) * Complex.I)‖ * ‖(innerSL ℝ z).smulRight (g z)‖ := by
              rw [hsmul, norm_smul]
          _ = 2 * Real.pi * (‖innerSL ℝ z‖ * ‖g z‖) := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
                ContinuousLinearMap.norm_smulRight_apply]
          _ ≤ 2 * Real.pi * (‖z‖ * ‖g z‖) := by
              gcongr; exact (innerSL ℝ z).opNorm_le_bound (norm_nonneg z) fun v ↦ by
                simpa [innerSL_apply_apply] using abs_real_inner_le_norm z v
    rw [Real.fourier_continuousLinearMap_apply hsm_int, Real.fourier_eq, Real.fourier_eq]
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ z ξ) •
          VectorFourier.fourierSMulRight (innerSL ℝ) g z (stdBasis d j)) =
        fun z ↦ (-2 * (Real.pi : ℂ) * Complex.I) *
          (Real.fourierChar (-inner ℝ z ξ) • ((z.ofLp j : ℂ) * g z)) := funext fun z ↦ by
      simp only [VectorFourier.fourierSMulRight_apply, Complex.real_smul, Circle.smul_def,
        smul_eq_mul]
      rw [innerSL_apply_apply ℝ z (stdBasis d j), inner_stdBasis]
      push_cast; ring
    rw [hrew, integral_const_mul]
  rw [hlhs_eval] at hfd_eq
  have hrhs_eval : ((((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
      (Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ))) •
        ((-2 * (Real.pi : ℂ) ^ 2 / (t : ℂ)) •
          (Complex.ofRealCLM.comp (innerSL ℝ ξ))))) (stdBasis d j) =
      (-2 * (Real.pi : ℂ) * Complex.I) *
        (-Complex.I * (Real.pi : ℂ) * (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          ((ξ.ofLp j / t : ℝ) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ)))) := by
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, inner_stdBasis, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [(by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]
    ring_nf; rw [hI]; ring
  rw [hrhs_eval] at hfd_eq
  exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hfd_eq

/-- Exact Fourier transform of the Schwinger-regularized Riesz kernel `K_j^δ`:
`𝓕 (ofReal ∘ K_j^δ) ξ = rieszSymbol j ξ * rieszTruncWeight δ ‖ξ‖`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
theorem fourier_rieszKernelReg {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (rieszKernelReg j δ z : ℂ)) ξ =
      rieszSymbol j ξ * (rieszTruncWeight δ ‖ξ‖ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [rieszSymbol_zero, zero_mul, Real.fourier_eq]
    have hneg : ∫ z : EuclideanSpace ℝ (Fin d), (rieszKernelReg j δ z : ℂ) = 0 := by
      have h1 : ∫ z : EuclideanSpace ℝ (Fin d), (rieszKernelReg j δ (-z) : ℂ) =
          ∫ z, (rieszKernelReg j δ z : ℂ) :=
        MeasureTheory.integral_neg_eq_self (fun z ↦ (rieszKernelReg j δ z : ℂ)) volume
      have h2 : ∫ z : EuclideanSpace ℝ (Fin d), (rieszKernelReg j δ (-z) : ℂ) =
          -∫ z, (rieszKernelReg j δ z : ℂ) := by
        simp_rw [rieszKernelReg_neg, Complex.ofReal_neg, integral_neg]
      have h4 : (2 : ℂ) * ∫ z : EuclideanSpace ℝ (Fin d), (rieszKernelReg j δ z : ℂ) = 0 := by
        linear_combination h1.symm.trans h2
      exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
    simpa [inner_zero_right] using hneg
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  have hp := integrable_prod_rieszKernelReg hd j hδ0
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    Real.fourierChar (-inner ℝ p.2 ξ) •
      ((p.1 ^ (((d : ℝ) - 1) / 2) * p.2.ofLp j * Real.exp (-p.1 * ‖p.2‖ ^ 2) : ℝ) : ℂ)
  have hF_int : Integrable F ((volume.restrict (Ioc (δ ^ 2) (δ⁻¹ ^ 2))).prod volume) := by
    refine Integrable.mono' hp.norm ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const).neg
        ).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hp.aestronglyMeasurable)
    · dsimp only [F]; rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hrew : 𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (rieszKernelReg j δ z : ℂ)) ξ =
      (((Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ : ℝ) : ℂ) *
        ∫ z : EuclideanSpace ℝ (Fin d), ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2), F (t, z) := by
    rw [Real.fourier_eq]
    have h1 : (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ z ξ) • (rieszKernelReg j δ z : ℂ)) =
        fun z ↦ (((Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ : ℝ) : ℂ) *
          ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2), F (t, z) := funext fun z ↦ by
      unfold rieszKernelReg
      rw [intervalIntegral.integral_of_le hab, Complex.ofReal_mul, Circle.smul_def,
        smul_eq_mul, ← mul_assoc, mul_comm (Real.fourierChar _ : ℂ), mul_assoc]
      congr 1
      have hiz : IntegrableOn
          (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2) * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2))
          (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) volume :=
        (ContinuousOn.integrableOn_Icc (by
          have h1' : ContinuousOn (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2)) (Icc (δ ^ 2) (δ⁻¹ ^ 2)) :=
            continuousOn_id.rpow_const fun t ht ↦
              Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1).ne'
          exact (h1'.mul continuousOn_const).mul
            (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
          )).mono_set Ioc_subset_Icc_self
      rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hiz,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      simp [F, Circle.smul_def, smul_eq_mul]
    rw [h1, integral_const_mul]
  have hF_swap : Integrable (Function.uncurry fun z t ↦ F (t, z))
      (volume.prod (volume.restrict (Ioc (δ ^ 2) (δ⁻¹ ^ 2)))) :=
    hF_int.swap
  rw [hrew, integral_integral_swap hF_swap]
  have hinner : ∀ t ∈ Ioc (δ ^ 2) (δ⁻¹ ^ 2),
      ∫ z : EuclideanSpace ℝ (Fin d), F (t, z) =
        -Complex.I * ((Real.pi ^ (((d : ℝ) + 2) / 2) : ℝ) : ℂ) * (ξ.ofLp j : ℂ) *
          ((t ^ (-(3 / 2 : ℝ)) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans (sq_pos_of_pos hδ0) ht.1
    have hpull : (fun z : EuclideanSpace ℝ (Fin d) ↦ F (t, z)) =
        fun z ↦ ((t ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ z ξ) •
            ((z.ofLp j : ℂ) * Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2))) := funext fun z ↦ by
      simp [F, Circle.smul_def, smul_eq_mul, Complex.ofReal_exp]; ring
    rw [hpull, integral_const_mul, ← Real.fourier_eq,
      fourier_coord_mul_gaussian j ht_pos ξ]
    have hpi : ((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) * Real.pi * t ^ (((d : ℝ) - 1) / 2) * t⁻¹ =
        Real.pi ^ (((d : ℝ) + 2) / 2) * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow Real.pi_pos.le ht_pos.le,
        show (Real.pi : ℝ) ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) * Real.pi *
            t ^ (((d : ℝ) - 1) / 2) * t⁻¹ =
          (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (1 : ℝ)) *
            (t ^ (((d : ℝ) - 1) / 2) * t ^ (-((d : ℝ) / 2)) * t ^ (-1 : ℝ)) by
          rw [Real.rpow_one, Real.rpow_neg ht_pos.le, Real.rpow_neg_one]; ring,
        ← Real.rpow_add Real.pi_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 2 <;> ring
    have hexp_eq : Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ))) =
        ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    have hpi_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hpi
    push_cast at hpi_c ⊢
    rw [hexp_eq]
    have hrew_l : ((t ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (-Complex.I * (Real.pi : ℂ) * (((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          ((ξ.ofLp j : ℂ) / (t : ℂ)) *
          ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ)) =
        -Complex.I * (ξ.ofLp j : ℂ) *
          ((Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) : ℝ) : ℂ) *
          ((((Real.pi / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (Real.pi : ℂ) *
            ((t ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ) * (t : ℂ)⁻¹) := by ring
    rw [hrew_l, hpi_c]; ring
  set c : ℝ := Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hc_pos : 0 < c := by positivity
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / t)))
      (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) volume :=
    (ContinuousOn.integrableOn_Icc (by
      have h1' : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Icc (δ ^ 2) (δ⁻¹ ^ 2)) :=
        continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1).ne'
      have h2' : ContinuousOn (fun t : ℝ ↦ Real.exp (-(c / t))) (Icc (δ ^ 2) (δ⁻¹ ^ 2)) :=
        Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.div continuousOn_id fun t ht ↦
            (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1).ne').neg)
      exact h1'.mul h2')).mono_set Ioc_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_const_mul]
  have hcast : ∫ a in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
      ((a ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / a)) : ℝ) : ℂ) =
      ((∫ a in Ioc (δ ^ 2) (δ⁻¹ ^ 2), a ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / a)) : ℝ) : ℂ) :=
    ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_t
  rw [hcast]
  have hcov : ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
      t ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / t)) =
      (Real.pi * ‖ξ‖)⁻¹ *
        ∫ s in (c * δ ^ 2)..(c * δ⁻¹ ^ 2), s ^ (-(1 / 2 : ℝ)) * Real.exp (-s) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ t ∈ uIcc (δ ^ 2) (δ⁻¹ ^ 2),
        HasDerivAt (fun t : ℝ ↦ c / t) (-c / t ^ 2) t := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht_pos.ne').const_mul c
    have hcont_g : ContinuousOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-s))
        ((fun t : ℝ ↦ c / t) '' uIcc (δ ^ 2) (δ⁻¹ ^ 2)) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1
      have hne : c / t ≠ 0 := (div_pos hc_pos ht_pos).ne'
      exact (((continuousAt_id.rpow_const (Or.inl hne)).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)).continuousWithinAt
    have hcont_f' : ContinuousOn (fun t : ℝ ↦ -c / t ^ 2) (uIcc (δ ^ 2) (δ⁻¹ ^ 2)) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
        (sq_pos_of_pos (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1)).ne'
    have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_f' hcont_g
    have hmatch : ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
        t ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / t)) =
        -(Real.pi * ‖ξ‖)⁻¹ *
          ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
            ((c / t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(c / t))) * (-c / t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1
      have hc_sqrt : Real.sqrt c = Real.pi * ‖ξ‖ := by
        dsimp [c]; rw [← mul_pow, Real.sqrt_sq (by positivity)]
      have hpow : (c / t) ^ (-(1 / 2 : ℝ)) * (c / t ^ 2) =
          (Real.pi * ‖ξ‖) * t ^ (-(3 / 2 : ℝ)) := by
        rw [Real.div_rpow hc_pos.le ht_pos.le, Real.rpow_neg hc_pos.le, Real.rpow_neg ht_pos.le,
          show c ^ (1 / 2 : ℝ) = Real.sqrt c from (Real.sqrt_eq_rpow c).symm, hc_sqrt]
        have h2 : c / (Real.pi * ‖ξ‖) = Real.pi * ‖ξ‖ := by
          dsimp [c]; field_simp [Real.pi_ne_zero, hξn.ne']
        calc ((Real.pi * ‖ξ‖)⁻¹ / (t ^ (1 / 2 : ℝ))⁻¹) * (c / t ^ 2)
            = (c / (Real.pi * ‖ξ‖)) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by
                rw [div_inv_eq_mul]; ring
          _ = (Real.pi * ‖ξ‖) * (t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ)) := by
              rw [h2, div_eq_mul_inv, Real.rpow_neg ht_pos.le,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ = (Real.pi * ‖ξ‖) * t ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_add ht_pos, show (1 / 2 : ℝ) + -2 = -(3 / 2 : ℝ) by norm_num]
      have hrew_r : -(Real.pi * ‖ξ‖)⁻¹ *
          ((c / t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(c / t)) * (-c / t ^ 2)) =
          (Real.pi * ‖ξ‖)⁻¹ * ((c / t) ^ (-(1 / 2 : ℝ)) * (c / t ^ 2)) * Real.exp (-(c / t)) := by
        ring
      rw [hrew_r, hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hsub' : ∫ t in (δ ^ 2)..(δ⁻¹ ^ 2),
        ((c / t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(c / t))) * (-c / t ^ 2) =
        ∫ s in (c / δ ^ 2)..(c / δ⁻¹ ^ 2), s ^ (-(1 / 2 : ℝ)) * Real.exp (-s) := hsub
    rw [hmatch, hsub', intervalIntegral.integral_symm, mul_neg, neg_mul, neg_neg,
      show c / δ⁻¹ ^ 2 = c * δ ^ 2 by rw [inv_pow, div_inv_eq_mul],
      show c / δ ^ 2 = c * δ⁻¹ ^ 2 by rw [inv_pow, div_eq_mul_inv]]
  change (((Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ : ℝ) : ℂ) *
      ((-Complex.I * ((Real.pi ^ (((d : ℝ) + 2) / 2) : ℝ) : ℂ) * (ξ.ofLp j : ℂ)) *
        ((∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
          t ^ (-(3 / 2 : ℝ)) * Real.exp (-(c / t)) : ℝ) : ℂ)) = _
  rw [hcov, rieszSymbol_of_ne_zero j hξ]
  unfold rieszTruncWeight
  have hpi_comb : (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * Real.pi ^ (((d : ℝ) + 2) / 2) *
      Real.pi⁻¹ = (Real.sqrt Real.pi)⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg_one Real.pi,
      ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos,
      Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]
    congr 1; ring
  have hpi_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hpi_comb
  push_cast at hpi_c ⊢
  linear_combination (-Complex.I * ((ξ.ofLp j : ℂ) / (‖ξ‖ : ℂ)) *
    ((∫ s in (c * δ ^ 2)..(c * δ⁻¹ ^ 2), s ^ (-(1 / 2 : ℝ)) * Real.exp (-s) : ℝ) : ℂ)) * hpi_c

/-- Uniform Lipschitz regularity constant `C_K(d)` of `K_j^δ` (independent of `δ ∈ (0, 1)`). -/
def rieszLipConst (d : ℕ) : ℝ :=
  (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
    ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
      Real.Gamma (((d : ℝ) + 1) / 2)) *
    Real.sqrt d

lemma rieszLipConst_nonneg (d : ℕ) : 0 ≤ rieszLipConst d := by
  unfold rieszLipConst
  exact mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)) (Real.sqrt_nonneg _)

/-- Uniform Hörmander constant `B(d)` of `K_j^δ` and `K_j` (independent of `δ ∈ (0, 1)`). -/
def rieszHormConst (d : ℕ) : ℝ :=
  rieszLipConst d * (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1)

lemma rieszHormConst_nonneg (d : ℕ) : 0 ≤ rieszHormConst d := by
  unfold rieszHormConst
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  exact mul_nonneg (mul_nonneg (rieszLipConst_nonneg d) (by positivity)) (by linarith)

/-- Elementary MVT bound for `z ↦ z_j e^{-t ‖z‖²}` along a segment contained in
`{r / 2 ≤ ‖z‖ ≤ (3 / 2) * √d * r}`. -/
lemma norm_sub_coord_mul_exp_le {d : ℕ} (j : Fin d) {t : ℝ} (ht : 0 < t)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      r / 2 ≤ ‖w₁ + s • (w₂ - w₁)‖ ∧ ‖w₁ + s • (w₂ - w₁)‖ ≤ (3 / 2 : ℝ) * Real.sqrt d * r) :
    |w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) - w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2)| ≤
      (1 + (9 / 2 : ℝ) * d * t * r ^ 2) * Real.exp (-(t * r ^ 2 / 4)) * ‖w₂ - w₁‖ := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)
  have hhd : ∀ z : EuclideanSpace ℝ (Fin d),
      HasFDerivAt φ
        (Real.exp (-t * ‖z‖ ^ 2) • innerSL ℝ (stdBasis d j) -
          (2 * t * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2)) • innerSL ℝ z) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp j)
        (innerSL ℝ (stdBasis d j)) z := by
      have h := (innerSL ℝ (stdBasis d j)).hasFDerivAt (x := z)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis])
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * ‖w‖ ^ 2))
        (Real.exp (-t * ‖z‖ ^ 2) • ((-2 * t) • innerSL ℝ z)) z := by
      have hn := ((hasFDerivAt_id z).norm_sq).const_mul (-t)
      refine hn.exp.congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]; ring
    refine (h1.mul h2).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  let g : ℝ → ℝ := fun s ↦ φ (w₁ + s • (w₂ - w₁))
  have hg_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ φ (w₁ + s • (w₂ - w₁))) (w₂ - w₁)) s := fun s _ ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ w₁ + u • (w₂ - w₁)) (w₂ - w₁) s := by
      simpa using ((hasDerivAt_id s).smul_const (w₂ - w₁)).const_add w₁
    have hc := (hhd (w₁ + s • (w₂ - w₁))).comp_hasDerivAt s hl
    rwa [(hhd (w₁ + s • (w₂ - w₁))).fderiv]
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ φ (w₁ + s • (w₂ - w₁))) (w₂ - w₁)‖ ≤
        (1 + (9 / 2 : ℝ) * d * t * r ^ 2) * Real.exp (-(t * r ^ 2 / 4)) * ‖w₂ - w₁‖ := fun s hs ↦ by
    set z := w₁ + s • (w₂ - w₁)
    rw [(hhd z).fderiv]
    have ⟨hlo, hhi⟩ := hseg s hs
    have hzj : |z.ofLp j| ≤ ‖z‖ := abs_ofLp_le_norm z j
    have hdv : |(w₂ - w₁).ofLp j| ≤ ‖w₂ - w₁‖ := abs_ofLp_le_norm (w₂ - w₁) j
    have hin : |inner ℝ z (w₂ - w₁)| ≤ ‖z‖ * ‖w₂ - w₁‖ := abs_real_inner_le_norm z (w₂ - w₁)
    have hsq_hi : ‖z‖ ^ 2 ≤ (9 / 4 : ℝ) * d * r ^ 2 := by
      calc ‖z‖ ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt d * r) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) hhi 2
        _ = (9 / 4 : ℝ) * (Real.sqrt d ^ 2) * r ^ 2 := by ring
        _ = (9 / 4 : ℝ) * d * r ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsq_lo : r ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    have hexp : Real.exp (-t * ‖z‖ ^ 2) ≤ Real.exp (-(t * r ^ 2 / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Real.norm_eq_abs]
    rw [real_inner_comm (w₂ - w₁) (stdBasis d j), inner_stdBasis]
    change |Real.exp (-t * ‖z‖ ^ 2) * (w₂ - w₁).ofLp j -
            2 * t * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) * inner ℝ z (w₂ - w₁)| ≤ _
    calc |Real.exp (-t * ‖z‖ ^ 2) * (w₂ - w₁).ofLp j -
            2 * t * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) * inner ℝ z (w₂ - w₁)|
        ≤ |Real.exp (-t * ‖z‖ ^ 2) * (w₂ - w₁).ofLp j| +
            |2 * t * z.ofLp j * Real.exp (-t * ‖z‖ ^ 2) * inner ℝ z (w₂ - w₁)| := abs_sub _ _
      _ = Real.exp (-t * ‖z‖ ^ 2) * |(w₂ - w₁).ofLp j| +
            2 * t * |z.ofLp j| * Real.exp (-t * ‖z‖ ^ 2) * |inner ℝ z (w₂ - w₁)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht,
            abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-t * ‖z‖ ^ 2) * ‖w₂ - w₁‖ +
            2 * t * ‖z‖ * Real.exp (-t * ‖z‖ ^ 2) * (‖z‖ * ‖w₂ - w₁‖) := by gcongr
      _ = (1 + 2 * t * ‖z‖ ^ 2) * Real.exp (-t * ‖z‖ ^ 2) * ‖w₂ - w₁‖ := by ring
      _ ≤ (1 + (9 / 2 : ℝ) * d * t * r ^ 2) * Real.exp (-(t * r ^ 2 / 4)) * ‖w₂ - w₁‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul (by nlinarith) hexp (Real.exp_pos _).le (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_d s hs).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g, φ, Real.norm_eq_abs] using hmvt

/-- Uniform Lipschitz estimate for `rieszKernelReg` in the sup-norm coordinates `Fin d → ℝ`,
with constant `rieszLipConst d` **independent of `δ ∈ (0, 1)`**. -/
lemma norm_rieszKernelReg_sub_le_lip {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {y y₀ x : Fin d → ℝ}
    (hfar : 2 * ‖y - y₀‖ ≤ ‖x - y₀‖) :
    |rieszKernelReg j δ (WithLp.toLp 2 (x - y)) - rieszKernelReg j δ (WithLp.toLp 2 (x - y₀))| ≤
      rieszLipConst d * ‖y - y₀‖ / ‖x - y₀‖ ^ (d + 1) := by
  by_cases hxy : x = y₀
  · have hy : y = y₀ := sub_eq_zero.mp (norm_le_zero_iff.mp (by
      have h0 : 2 * ‖y - y₀‖ ≤ 0 := by simpa [hxy] using hfar
      linarith [norm_nonneg (y - y₀)]))
    simp [hxy, hy]
  set r : ℝ := ‖x - y₀‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x - y₀)
  set w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x - y)
  have hpi_le_l2 : ∀ v : Fin d → ℝ, ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
      simpa [Real.norm_eq_abs] using abs_ofLp_le_norm (WithLp.toLp 2 v) k
  have hl2_le_pi : ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ ≤ Real.sqrt d * ‖v‖ := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ d * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖v k‖ ^ 2
          ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
        _ = d * ‖v‖ ^ 2 := by simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq (norm_nonneg _)] at h1
  have hdiff : w₂ - w₁ = WithLp.toLp 2 (y₀ - y) := by ext k; simp [w₁, w₂]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      r / 2 ≤ ‖w₁ + s • (w₂ - w₁)‖ ∧ ‖w₁ + s • (w₂ - w₁)‖ ≤ (3 / 2 : ℝ) * Real.sqrt d * r :=
    fun s hs ↦ by
      have hnorm_d : ‖y₀ - y‖ = ‖y - y₀‖ := norm_sub_rev y₀ y
      have hlo : r / 2 ≤ ‖w₁ + s • (w₂ - w₁)‖ := by
        have h1 : ‖(x - y₀) + s • (y₀ - y)‖ ≤ ‖w₁ + s • (w₂ - w₁)‖ := by
          rw [hdiff]; exact hpi_le_l2 ((x - y₀) + s • (y₀ - y))
        have htri : r - s * ‖y₀ - y‖ ≤ ‖(x - y₀) + s • (y₀ - y)‖ := by
          have := norm_sub_le ((x - y₀) + s • (y₀ - y)) (s • (y₀ - y))
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.1] at this
          linarith
        have hsb : s * ‖y₀ - y‖ ≤ ‖y - y₀‖ := by
          rw [hnorm_d]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2
        linarith
      have hhi : ‖w₁ + s • (w₂ - w₁)‖ ≤ (3 / 2 : ℝ) * Real.sqrt d * r := by
        have h1 : ‖w₁ + s • (w₂ - w₁)‖ ≤ ‖w₁‖ + s * ‖w₂ - w₁‖ := by
          calc ‖w₁ + s • (w₂ - w₁)‖ ≤ ‖w₁‖ + ‖s • (w₂ - w₁)‖ := norm_add_le _ _
            _ = ‖w₁‖ + s * ‖w₂ - w₁‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        have hw1 : ‖w₁‖ ≤ Real.sqrt d * r := hl2_le_pi (x - y₀)
        have hwd : ‖w₂ - w₁‖ ≤ Real.sqrt d * ‖y - y₀‖ := by
          rw [hdiff, ← hnorm_d]; exact hl2_le_pi (y₀ - y)
        have hsb : s * ‖w₂ - w₁‖ ≤ Real.sqrt d * (r / 2) := by
          calc s * ‖w₂ - w₁‖ ≤ 1 * (Real.sqrt d * ‖y - y₀‖) :=
                mul_le_mul hs.2 hwd (norm_nonneg _) zero_le_one
            _ ≤ Real.sqrt d * (r / 2) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        linarith
      exact ⟨hlo, hhi⟩
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  have hcont_t : ∀ w : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2) * w.ofLp j * Real.exp (-t * ‖w‖ ^ 2))
        (Ioc (δ ^ 2) (δ⁻¹ ^ 2)) volume := fun w ↦
    (ContinuousOn.integrableOn_Icc (by
      have h1' : ContinuousOn (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2)) (Icc (δ ^ 2) (δ⁻¹ ^ 2)) :=
        continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le (sq_pos_of_pos hδ0) ht.1).ne'
      exact (h1'.mul continuousOn_const).mul
        (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
      )).mono_set Ioc_subset_Icc_self
  unfold rieszKernelReg
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity),
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_sub (hcont_t w₂) (hcont_t w₁)]
  have hbd_int : |∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
      (t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
       t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2))| ≤
      ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
        Real.Gamma (((d : ℝ) + 1) / 2)) * (‖w₂ - w₁‖ / r ^ (d + 1)) := by
    have hpt : ∀ t ∈ Ioc (δ ^ 2) (δ⁻¹ ^ 2),
        ‖t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
         t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2)‖ ≤
          (t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
            Real.exp (-(t * r ^ 2 / 4))) * ‖w₂ - w₁‖ := fun t ht ↦ by
      have ht_pos : 0 < t := lt_trans (sq_pos_of_pos hδ0) ht.1
      rw [show t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
            t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2) =
          t ^ (((d : ℝ) - 1) / 2) *
            (w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) - w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2)) by ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      calc t ^ (((d : ℝ) - 1) / 2) *
            |w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) - w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2)|
          ≤ t ^ (((d : ℝ) - 1) / 2) *
              ((1 + (9 / 2 : ℝ) * d * t * r ^ 2) * Real.exp (-(t * r ^ 2 / 4)) * ‖w₂ - w₁‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_coord_mul_exp_le j ht_pos hr hseg)
              (Real.rpow_nonneg ht_pos.le _)
        _ = (t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
              Real.exp (-(t * r ^ 2 / 4))) * ‖w₂ - w₁‖ := by ring
    set α : ℝ := r ^ 2 / 4
    have hα_pos : 0 < α := by positivity
    have hG_int : ∀ a : ℝ, 0 < a →
        IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(α * t))) (Ioi 0) volume :=
      fun a ha ↦ by
        have h0 : Integrable ((Ioi (0 : ℝ)).indicator
            (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-s))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_gamma_Ioi ha)
        have h1 : IntegrableOn (fun t : ℝ ↦
            (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-s)) (α * t))
            (Ioi 0) volume :=
          (h0.comp_mul_left' hα_pos.ne').integrableOn
        refine (IntegrableOn.congr_fun (h1.const_mul (α ^ (-(a - 1)))) (fun t ht ↦ ?_)
          measurableSet_Ioi)
        have ht_pos : 0 < t := ht
        have hat : 0 < α * t := mul_pos hα_pos ht_pos
        rw [indicator_of_mem (s := Ioi 0) hat, Real.mul_rpow hα_pos.le ht_pos.le,
          ← mul_assoc, ← mul_assoc, ← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero,
          one_mul]
    have hI_val : ∀ a : ℝ, 0 < a →
        ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(α * t)) =
          α ^ (-a) * Real.Gamma a := fun a ha ↦ by
      rw [← integral_indicator measurableSet_Ioi,
        show (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(α * t))) =
          fun t ↦ α ^ (-(a - 1)) *
            (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-s)) (α * t) from
          funext fun t ↦ by
            by_cases ht : 0 < t
            · have hat : 0 < α * t := mul_pos hα_pos ht
              rw [indicator_of_mem (s := Ioi 0) ht, indicator_of_mem (s := Ioi 0) hat,
                Real.mul_rpow hα_pos.le ht.le, ← mul_assoc, ← mul_assoc,
                ← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero, one_mul]
            · have hat : ¬ (0 < α * t) := fun h ↦ ht (pos_of_mul_pos_right h hα_pos.le)
              rw [indicator_of_notMem (s := Ioi 0) ht, indicator_of_notMem (s := Ioi 0) hat,
                mul_zero],
        integral_const_mul,
        Measure.integral_comp_mul_left
          ((Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-s))) α,
        abs_of_pos (inv_pos.mpr hα_pos), smul_eq_mul, integral_indicator measurableSet_Ioi,
        integral_gamma_Ioi ha, ← mul_assoc,
        show α ^ (-(a - 1)) * α⁻¹ = α ^ (-a) by
          rw [← Real.rpow_neg_one α, ← Real.rpow_add hα_pos]; congr 1; ring]
    have hG1 := hG_int (((d : ℝ) + 1) / 2) (by positivity)
    have hG2 := hG_int (((d : ℝ) + 3) / 2) (by positivity)
    have hrew : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
          Real.exp (-(t * r ^ 2 / 4)) =
        t ^ ((((d : ℝ) + 1) / 2) - 1) * Real.exp (-(α * t)) +
          ((9 / 2 : ℝ) * d * r ^ 2) *
            (t ^ ((((d : ℝ) + 3) / 2) - 1) * Real.exp (-(α * t))) := fun t ht ↦ by
      have ht_pos : 0 < t := ht
      rw [show (((d : ℝ) + 1) / 2) - 1 = ((d : ℝ) - 1) / 2 by ring,
        show (((d : ℝ) + 3) / 2) - 1 = ((d : ℝ) - 1) / 2 + 1 by ring,
        Real.rpow_add ht_pos, Real.rpow_one, show α * t = t * r ^ 2 / 4 by dsimp [α]; ring]
      ring
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
          Real.exp (-(t * r ^ 2 / 4))) (Ioi 0) volume :=
      (hG1.add (hG2.const_mul ((9 / 2 : ℝ) * d * r ^ 2))).congr_fun
        (fun t ht ↦ (hrew t ht).symm) measurableSet_Ioi
    have hdom_val : ∫ t in Ioi (0 : ℝ),
        t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
          Real.exp (-(t * r ^ 2 / 4)) =
        ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
          Real.Gamma (((d : ℝ) + 1) / 2)) / r ^ (d + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hrew,
        integral_add hG1 (hG2.const_mul _), integral_const_mul,
        hI_val (((d : ℝ) + 1) / 2) (by positivity),
        hI_val (((d : ℝ) + 3) / 2) (by positivity),
        show ((d : ℝ) + 3) / 2 = ((d : ℝ) + 1) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity : (((d : ℝ) + 1) / 2) ≠ 0)]
      have hα_pow1 : α ^ (-(((d : ℝ) + 1) / 2)) = (4 : ℝ) ^ (((d : ℝ) + 1) / 2) / r ^ (d + 1) := by
        dsimp [α]
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
          inv_div, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          show ((2 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hα_pow2 : α ^ (-((((d : ℝ) + 1) / 2) + 1)) = α⁻¹ * α ^ (-(((d : ℝ) + 1) / 2)) := by
        rw [show -((((d : ℝ) + 1) / 2) + 1) = -1 + -(((d : ℝ) + 1) / 2) by ring,
          Real.rpow_add hα_pos, Real.rpow_neg_one]
      rw [hα_pow2, hα_pow1]
      dsimp [α]; field_simp [hr.ne']; ring
    have hsub_Ioi : Ioc (δ ^ 2) (δ⁻¹ ^ 2) ⊆ Ioi (0 : ℝ) :=
      fun t ht ↦ lt_of_le_of_lt (by positivity) ht.1
    calc |∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
            (t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
             t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2))|
        = ‖∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
            (t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
             t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
            ‖t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
             t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
            (t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
              Real.exp (-(t * r ^ 2 / 4))) * ‖w₂ - w₁‖ :=
          setIntegral_mono_on ((hcont_t w₂).sub (hcont_t w₁)).norm
            ((hdom_int.mono_set hsub_Ioi).mul_const _) measurableSet_Ioc hpt
      _ = (∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
            t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
              Real.exp (-(t * r ^ 2 / 4))) * ‖w₂ - w₁‖ := integral_mul_const _ _
      _ ≤ (∫ t in Ioi (0 : ℝ),
            t ^ (((d : ℝ) - 1) / 2) * (1 + (9 / 2 : ℝ) * d * t * r ^ 2) *
              Real.exp (-(t * r ^ 2 / 4))) * ‖w₂ - w₁‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact setIntegral_mono_set hdom_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
                (add_nonneg zero_le_one (by
                  have htp : 0 ≤ t := le_of_lt ht
                  positivity)))
                (Real.exp_pos _).le)
            (LE.le.eventuallySubset hsub_Ioi)
      _ = ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
            Real.Gamma (((d : ℝ) + 1) / 2)) * (‖w₂ - w₁‖ / r ^ (d + 1)) := by
          rw [hdom_val]; ring
  have hwd : ‖w₂ - w₁‖ ≤ Real.sqrt d * ‖y - y₀‖ := by
    rw [hdiff, ← norm_sub_rev y₀ y]; exact hl2_le_pi (y₀ - y)
  calc (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
        |∫ t in Ioc (δ ^ 2) (δ⁻¹ ^ 2),
          (t ^ (((d : ℝ) - 1) / 2) * w₂.ofLp j * Real.exp (-t * ‖w₂‖ ^ 2) -
           t ^ (((d : ℝ) - 1) / 2) * w₁.ofLp j * Real.exp (-t * ‖w₁‖ ^ 2))|
      ≤ (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
          (((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
            Real.Gamma (((d : ℝ) + 1) / 2)) * (‖w₂ - w₁‖ / r ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left hbd_int (by positivity)
    _ ≤ (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
          (((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (1 + 9 * (d : ℝ) * ((d : ℝ) + 1)) *
            Real.Gamma (((d : ℝ) + 1) / 2)) * (Real.sqrt d * ‖y - y₀‖ / r ^ (d + 1))) := by gcongr
    _ = rieszLipConst d * ‖y - y₀‖ / r ^ (d + 1) := by unfold rieszLipConst; ring

/-- **Uniform Hörmander integral condition** for the regularized Riesz kernel `K_j^δ`,
independent of `δ ∈ (0, 1)`, via `CalderonZygmundOperator.hormander_of_lip_kernel`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Section 1.5, Covering and decomposition" (relation := adapted)]
theorem rieszKernelReg_hormander {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (y y₀ : Fin d → ℝ) :
    ∫⁻ x in {x : Fin d → ℝ | 2 * ‖y - y₀‖ ≤ ‖x - y₀‖},
      ‖(rieszKernelReg j δ (WithLp.toLp 2 (x - y)) : ℂ) -
       (rieszKernelReg j δ (WithLp.toLp 2 (x - y₀)) : ℂ)‖ₑ ≤
      ENNReal.ofReal (rieszHormConst d) :=
  hormander_of_lip_kernel hd
    (K := fun x y ↦ (rieszKernelReg j δ (WithLp.toLp 2 (x - y)) : ℂ))
    (rieszLipConst_nonneg d)
    (fun _ _ _ hfar ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact norm_rieszKernelReg_sub_le_lip hd j hδ0 hδ1 hfar)
    y y₀

/-- **Hörmander integral condition** for the exact singular Riesz kernel
`K_j(z) = c_d · z_j / ‖z‖^{d + 1}` on `ℝ^d` (`∀ d ≥ 1`).
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Section 1.5, Covering and decomposition" (relation := adapted)]
theorem rieszKernel_hormander {d : ℕ} (hd : 0 < d) (j : Fin d) (y y₀ : Fin d → ℝ) :
    ∫⁻ x in {x : Fin d → ℝ | 2 * ‖y - y₀‖ ≤ ‖x - y₀‖},
      ‖(rieszKernel j (WithLp.toLp 2 (x - y)) : ℂ) -
       (rieszKernel j (WithLp.toLp 2 (x - y₀)) : ℂ)‖ₑ ≤
      ENNReal.ofReal (rieszHormConst d) :=
  hormander_of_lip_kernel hd
    (K := fun x y ↦ (rieszKernel j (WithLp.toLp 2 (x - y)) : ℂ))
    (rieszLipConst_nonneg d)
    (fun y' y₀' x hfar ↦ by
      by_cases hxy : x = y₀'
      · have hy : y' = y₀' := sub_eq_zero.mp (norm_le_zero_iff.mp (by
          have h0 : 2 * ‖y' - y₀'‖ ≤ 0 := by simpa [hxy] using hfar
          linarith [norm_nonneg (y' - y₀')]))
        simp [hxy, hy]
      have hne1 : WithLp.toLp 2 (x - y₀') ≠ 0 := fun h ↦ hxy (sub_eq_zero.mp (by
        ext k; exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) h))
      have hne2 : WithLp.toLp 2 (x - y') ≠ 0 := fun h ↦ by
        have hx' : x = y' := sub_eq_zero.mp (by
          ext k; exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) h)
        have h1 : ‖x - y₀'‖ = ‖y' - y₀'‖ := by rw [hx']
        have h0 : ‖y' - y₀'‖ = 0 := by linarith [norm_nonneg (y' - y₀')]
        exact hxy (sub_eq_zero.mp (norm_eq_zero.mp (h1.trans h0)))
      have hlim := ((tendsto_rieszKernelReg j hne2).sub (tendsto_rieszKernelReg j hne1)).abs
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      exact norm_rieszKernelReg_sub_le_lip hd j (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hfar)
    y y₀

end SchwingerRieszKernel

section StrongLpEstimates

/-- Convolution `(K_j^δ * f)(x) = ∫ y, K_j^δ(x - y) * f(y) dy` with the regularized Riesz kernel. -/
def rieszConv {d : ℕ} (j : Fin d) (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d), (rieszKernelReg j δ (x - y) : ℂ) * f y

/-- Uniform `L^∞` bound constant of `K_j^δ` for fixed `δ ∈ (0, 1)`. -/
def rieszKernelRegMax (d : ℕ) (δ : ℝ) : ℝ :=
  (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ *
    ((δ⁻¹ ^ 2) ^ (((d : ℝ) - 1) / 2) * δ⁻¹ * (δ⁻¹ ^ 2 - δ ^ 2))

lemma rieszKernelRegMax_nonneg {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ rieszKernelRegMax d δ := by
  unfold rieszKernelRegMax
  have hab : δ ^ 2 ≤ δ⁻¹ ^ 2 := sq_le_inv_sq hδ0 hδ1
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hab))

lemma rieszConv_norm_le {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖rieszConv j δ f x‖ ≤ rieszKernelRegMax d δ * ∫ y, ‖f y‖ := by
  unfold rieszConv
  calc ‖∫ y, (rieszKernelReg j δ (x - y) : ℂ) * f y‖
      ≤ ∫ y, ‖(rieszKernelReg j δ (x - y) : ℂ) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, rieszKernelRegMax d δ * ‖f y‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hf.norm.const_mul _) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 (x - y)) (norm_nonneg _)
    _ = rieszKernelRegMax d δ * ∫ y, ‖f y‖ := integral_const_mul _ _

lemma continuous_rieszConv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    Continuous (rieszConv j δ f) := by
  unfold rieszConv
  have hcK := continuous_rieszKernelReg hd j hδ0 hδ1
  refine continuous_of_dominated (bound := fun y ↦ rieszKernelRegMax d δ * ‖f y‖) ?_ ?_ ?_ ?_
  · intro x
    exact (Complex.continuous_ofReal.comp (hcK.comp (continuous_const.sub continuous_id))
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 (x - y)) (norm_nonneg _)
  · exact hf.norm.const_mul _
  · refine Eventually.of_forall fun y ↦ ?_
    exact (Complex.continuous_ofReal.comp (hcK.comp (continuous_id.sub continuous_const))
      ).mul continuous_const

lemma integrable_prod_rieszConv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (rieszKernelReg j δ (p.1 - p.2) : ℂ) * f p.2) (volume.prod volume) := by
  have hcK := continuous_rieszKernelReg hd j hδ0 hδ1
  have hKi := integrable_rieszKernelReg hd j hδ0 hδ1
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (rieszKernelReg j δ (p.1 - p.2) : ℂ) * f p.2) (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (hcK.comp (continuous_fst.sub continuous_snd))
      ).aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_snd)
  refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun y ↦ ?_
    exact (Complex.ofRealCLM.integrable_comp (hKi.comp_sub_right y)).mul_const (f y)
  · have hval : (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫ x, ‖(rieszKernelReg j δ (x - y) : ℂ) * f y‖) =
        fun y ↦ (∫ z, |rieszKernelReg j δ z|) * ‖f y‖ := funext fun y ↦ by
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, integral_mul_const]
      congr 1
      exact MeasureTheory.integral_sub_right_eq_self (fun z ↦ |rieszKernelReg j δ z|) y
    rw [hval]
    exact hf.norm.const_mul _

lemma integrable_rieszConv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    Integrable (rieszConv j δ f) volume :=
  (integrable_prod_rieszConv hd j hδ0 hδ1 hf).integral_prod_left

lemma memLp_two_rieszConv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    MemLp (rieszConv j δ f) 2 volume := by
  have hi := integrable_rieszConv hd j hδ0 hδ1 hf
  have hsq : Integrable (fun x ↦ ‖rieszConv j δ f x‖ ^ 2) volume := by
    refine Integrable.mono' (hi.norm.const_mul (rieszKernelRegMax d δ * ∫ y, ‖f y‖))
      (hi.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (rieszConv_norm_le hd j hδ0 hδ1 hf x) (norm_nonneg _)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hi.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hfin : ∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hEq : ∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖rieszConv j δ f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [hEq]; exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

/-- Convolution theorem for `rieszConv`:
`𝓕 (K_j^δ * f) ξ = 𝓕 (ofReal ∘ K_j^δ) ξ * 𝓕 f ξ`. -/
lemma fourier_rieszConv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (rieszConv j δ f) ξ =
      𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (rieszKernelReg j δ z : ℂ)) ξ * 𝓕 f ξ := by
  have hp := integrable_prod_rieszConv hd j hδ0 hδ1 hf
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    Real.fourierChar (-inner ℝ p.1 ξ) • ((rieszKernelReg j δ (p.1 - p.2) : ℂ) * f p.2)
  have hF_int : Integrable F (volume.prod volume) := by
    refine Integrable.mono' hp.norm ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const).neg
        ).aestronglyMeasurable.smul hp.aestronglyMeasurable
    · dsimp only [F]; rw [Circle.norm_smul]
  have hrew : 𝓕 (rieszConv j δ f) ξ = ∫ x, ∫ y, F (x, y) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    unfold rieszConv
    have hpull : ∀ y : EuclideanSpace ℝ (Fin d),
        F (x, y) = Real.fourierChar (-inner ℝ x ξ) •
          ((rieszKernelReg j δ (x - y) : ℂ) * f y) := fun _ ↦ rfl
    simp_rw [hpull]
    change (Real.fourierChar (-inner ℝ x ξ) : ℂ) *
      ∫ y, (rieszKernelReg j δ (x - y) : ℂ) * f y = _
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change (Real.fourierChar (-inner ℝ x ξ) : ℂ) * _ =
        (Real.fourierChar (-inner ℝ x ξ) : ℂ) * _
      rfl)
  rw [hrew, integral_integral_swap hF_int]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ x, F (x, y) =
        𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (rieszKernelReg j δ z : ℂ)) ξ *
          (Real.fourierChar (-inner ℝ y ξ) • f y) := fun y ↦ by
    have htr : ∫ x : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-inner ℝ (x - y) ξ) • (rieszKernelReg j δ (x - y) : ℂ) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          Real.fourierChar (-inner ℝ z ξ) • (rieszKernelReg j δ z : ℂ) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (-inner ℝ z ξ) • (rieszKernelReg j δ z : ℂ)) y (μ := volume)
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x, y)) =
        fun x ↦ (Real.fourierChar (-inner ℝ (x - y) ξ) • (rieszKernelReg j δ (x - y) : ℂ)) *
          (Real.fourierChar (-inner ℝ y ξ) • f y) := funext fun x ↦ by
      dsimp only [F]
      have hch : Real.fourierChar (-inner ℝ x ξ) =
          Real.fourierChar (-inner ℝ (x - y) ξ) * Real.fourierChar (-inner ℝ y ξ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1
        rw [inner_sub_left]; ring
      rw [hch]
      change (Real.fourierChar (-inner ℝ (x - y) ξ) *
          Real.fourierChar (-inner ℝ y ξ) : Circle) • _ =
        ((Real.fourierChar (-inner ℝ (x - y) ξ) : ℂ) * (rieszKernelReg j δ (x - y) : ℂ)) *
        ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y)
      rw [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
      ring
    rw [hsplit, integral_mul_const, htr, ← Real.fourier_eq]
  simp_rw [hinner, integral_const_mul, ← Real.fourier_eq]

/-- Uniform `L²` contraction `‖K_j^δ * f‖₂ ≤ ‖f‖₂` for ALL `f ∈ L¹`, ALL `0 < δ < 1`. -/
lemma rieszConv_l2_le {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    ∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
  by_cases hf2 : MemLp f 2 volume
  · have hconv_int := integrable_rieszConv hd j hδ0 hδ1 hf
    have hconv_l2 := memLp_two_rieszConv hd j hδ0 hδ1 hf
    have hL : ∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖rieszConv j δ f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hconv_l2.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    have hR : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf2.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [hL, hR]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← fourier_integral_norm_sq_eq hconv_int hconv_l2, ← fourier_integral_norm_sq_eq hf hf2]
    have hF_l2 : MemLp (𝓕 f) 2 volume := by
      rw [memLp_iff, fourier_plancherel_eq hf hf2]; exact hf2
    have hFc_l2 : MemLp (𝓕 (rieszConv j δ f)) 2 volume := by
      rw [memLp_iff, fourier_plancherel_eq hconv_int hconv_l2]; exact hconv_l2
    refine integral_mono hFc_l2.norm.integrable_sq hF_l2.norm.integrable_sq fun ξ ↦ ?_
    rw [fourier_rieszConv hd j hδ0 hδ1 hf ξ, fourier_rieszKernelReg hd j hδ0 hδ1 ξ,
      norm_mul, norm_mul, mul_pow, mul_pow]
    have hs1 : ‖rieszSymbol j ξ‖ ≤ 1 := norm_rieszSymbol_le_one j ξ
    have hw0 : 0 ≤ rieszTruncWeight δ ‖ξ‖ := rieszTruncWeight_nonneg hδ0 hδ1
    have hw1 : rieszTruncWeight δ ‖ξ‖ ≤ 1 := rieszTruncWeight_le_one hδ0 hδ1
    have hbd : ‖rieszSymbol j ξ‖ ^ 2 * ‖(rieszTruncWeight δ ‖ξ‖ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0]
      have ha : ‖rieszSymbol j ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (rieszSymbol j ξ)]
      have hb : rieszTruncWeight δ ‖ξ‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖rieszSymbol j ξ‖, sq_nonneg (rieszTruncWeight δ ‖ξ‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) hbd
  · have htop : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = ⊤ := by
      by_contra hne
      apply hf2
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne
    rw [htop]; exact le_top

/-- Uniform weak-`(1, 1)` Calderón–Zygmund constant `czWeakConst d 2 1 (rieszHormConst d)`. -/
def rieszWeakConst (d : ℕ) : ℝ :=
  czWeakConst d 2 1 (rieszHormConst d)

lemma rieszWeakConst_nonneg (d : ℕ) : 0 ≤ rieszWeakConst d :=
  czWeakConst_nonneg d (by norm_num) (rieszHormConst_nonneg d)

/-- **Uniform weak-`(1, 1)` estimate** for `rieszConv j δ` (`0 < δ < 1`, ALL `d ≥ 1`,
ALL `f ∈ L¹`), proved directly from `calderon_zygmund_decomp`, `rieszConv_l2_le`, and
`rieszKernelReg_hormander` with constant `rieszWeakConst d` independent of `δ`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem rieszConv_weak_one_one {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < ‖rieszConv j δ f x‖ₑ} ≤
      ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖f x‖ₑ := by
  let mp := PiLp.volume_preserving_toLp (Fin d)
  let emb := (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.measurableEmbedding
  let T : ((Fin d → ℝ) → ℂ) → ((Fin d → ℝ) → ℂ) :=
    fun g x ↦ rieszConv j δ (fun y ↦ g y.ofLp) (WithLp.toLp 2 x)
  let K : (Fin d → ℝ) → (Fin d → ℝ) → ℂ :=
    fun x y ↦ (rieszKernelReg j δ (WithLp.toLp 2 (x - y)) : ℂ)
  have hpi_int : ∀ {g : (Fin d → ℝ) → ℂ}, Integrable g volume →
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ g y.ofLp) volume := fun {g} hg ↦
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding |>.mpr hg
  have hK_meas : Measurable (Function.uncurry K) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_rieszKernelReg hd j hδ0 hδ1).measurable.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (continuous_fst.sub continuous_snd).measurable))
  have hK_bd : ∀ x y : Fin d → ℝ, ‖K x y‖ ≤ rieszKernelRegMax d δ := fun x y ↦ by
    dsimp only [K]; rw [Complex.norm_real, Real.norm_eq_abs]
    exact rieszKernelReg_bound hd j hδ0 hδ1 _
  have hM_nn : 0 ≤ rieszKernelRegMax d δ := rieszKernelRegMax_nonneg hδ0 hδ1
  let fpi : (Fin d → ℝ) → ℂ := fun x ↦ f (WithLp.toLp 2 x)
  have hfpi : Integrable fpi volume := mp.integrable_comp_emb emb |>.mpr hf
  obtain ⟨S, g, b, hS_cnt, hdisj, _, _, hdecomp, hg_int, hg_ae_bdd, _, hg_l2, hvol_Ω, hb_p,
    hb_l1⟩ := calderon_zygmund_decomp hd hfpi hlam
  have : Countable S := hS_cnt.to_subtype
  have hconv_eq : ∀ h : (Fin d → ℝ) → ℂ, ∀ x : Fin d → ℝ,
      T h x = ∫ y : Fin d → ℝ, K x y * h y := fun h x ↦ by
    dsimp only [T, rieszConv, K]
    exact (mp.integral_comp emb (fun y : EuclideanSpace ℝ (Fin d) ↦
      (rieszKernelReg j δ (WithLp.toLp 2 x - y) : ℂ) * h y.ofLp)).symm
  let Ωs : Set (Fin d → ℝ) := ⋃ p : S, czDilate 2 p.1.1 p.1.2
  have hΩs_m : MeasurableSet Ωs := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  let badEst : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦
    ∑' p : S, ∫⁻ y in czCube p.1.1 p.1.2, ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ * ‖b p y‖ₑ
  have hsplit : ∀ x : Fin d → ℝ, ‖T fpi x‖ₑ ≤ ‖T g x‖ₑ + badEst x := fun x ↦ by
    rw [hconv_eq fpi x, hconv_eq g x]
    have hKb_int : ∀ p : S, Integrable (fun y ↦ K x y * b p y) volume := fun p ↦
      Integrable.mono' ((hb_p p).1.norm.const_mul (rieszKernelRegMax d δ))
        ((hK_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable.mul (hb_p p).1.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_bd x y) (norm_nonneg _))
    have hts_fin : ∑' p : S, ∫⁻ y, ‖K x y * b p y‖ₑ ≠ ⊤ := by
      have hIf_ne : ∫⁻ y, ‖fpi y‖ₑ ≠ ⊤ := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm hfpi]; exact ENNReal.ofReal_ne_top
      have hle1 : ∑' p : S, ∫⁻ y, ‖K x y * b p y‖ₑ ≤
          ENNReal.ofReal (rieszKernelRegMax d δ) * ∑' p : S, ∫⁻ y, ‖b p y‖ₑ := by
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [enorm_mul]
        exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hK_bd x y)) le_rfl
      have hle2 := hle1.trans (mul_le_mul' le_rfl hb_l1)
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle2
    have hpt_tsum : ∀ y : Fin d → ℝ,
        K x y * ∑' p : S, b p y = ∑' p : S, (K x y * b p y) := fun y ↦ by
      by_cases hex : ∃ p : S, y ∈ czCube p.1.1 p.1.2
      · obtain ⟨p₀, hp₀⟩ := hex
        have hzero : ∀ p : S, p ≠ p₀ → b p y = 0 := fun p hne ↦
          (hb_p p).2.1 y fun hmem ↦ (Set.disjoint_left.mp (hdisj p p₀ hne) hmem hp₀)
        rw [tsum_eq_single p₀ hzero,
          tsum_eq_single p₀ (fun p hne ↦ by rw [hzero p hne, mul_zero])]
      · push Not at hex
        have hzero : ∀ p : S, b p y = 0 := fun p ↦ (hb_p p).2.1 y (hex p)
        simp [hzero]
    have hKb_tsum_int : Integrable (fun y ↦ K x y * ∑' p : S, b p y) volume := by
      refine ⟨(AEStronglyMeasurable.tsum fun p ↦ (hKb_int p).aestronglyMeasurable).congr
        (Eventually.of_forall fun y ↦ (hpt_tsum y).symm), ?_⟩
      change ∫⁻ y, ‖K x y * ∑' p : S, b p y‖ₑ < ⊤
      calc ∫⁻ y, ‖K x y * ∑' p : S, b p y‖ₑ
          = ∫⁻ y, ‖∑' p : S, K x y * b p y‖ₑ := lintegral_congr fun y ↦ by rw [hpt_tsum y]
        _ ≤ ∫⁻ y, ∑' p : S, ‖K x y * b p y‖ₑ := lintegral_mono fun y ↦ enorm_tsum_le_tsum_enorm
        _ = ∑' p : S, ∫⁻ y, ‖K x y * b p y‖ₑ :=
            lintegral_tsum fun p ↦ (hKb_int p).aestronglyMeasurable.enorm
        _ < ⊤ := lt_top_iff_ne_top.mpr hts_fin
    have hKg_int : Integrable (fun y ↦ K x y * g y) volume :=
      Integrable.mono' (hg_int.norm.const_mul (rieszKernelRegMax d δ))
        ((hK_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_bd x y) (norm_nonneg _))
    have hswap : ∫ y, K x y * ∑' p : S, b p y = ∑' p : S, ∫ y, K x y * b p y := by
      calc ∫ y, K x y * ∑' p : S, b p y
          = ∫ y, ∑' p : S, K x y * b p y := integral_congr_ae (Eventually.of_forall hpt_tsum)
        _ = ∑' p : S, ∫ y, K x y * b p y :=
            integral_tsum (fun p ↦ (hKb_int p).aestronglyMeasurable) hts_fin
    have hcancel : ∀ p : S, ∫ y, K x y * b p y =
        ∫ y in czCube p.1.1 p.1.2, (K x y - K x (czCenter p.1.1 p.1.2)) * b p y := fun p ↦ by
      have hset : ∫ y, K x y * b p y = ∫ y in czCube p.1.1 p.1.2, K x y * b p y := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          simp [(hb_p p).2.1 y hy]
      rw [hset]
      have h0 : ∫ y in czCube p.1.1 p.1.2, K x (czCenter p.1.1 p.1.2) * b p y = 0 := by
        rw [integral_const_mul, (hb_p p).2.2, mul_zero]
      have hsub : (fun y ↦ (K x y - K x (czCenter p.1.1 p.1.2)) * b p y) =
          fun y ↦ K x y * b p y - K x (czCenter p.1.1 p.1.2) * b p y :=
        funext fun y ↦ sub_mul _ _ _
      rw [hsub, integral_sub (hKb_int p).integrableOn ((hb_p p).1.const_mul _).integrableOn,
        h0, sub_zero]
    have hsum_eq : ∫ y, K x y * fpi y =
        (∫ y, K x y * g y) + ∑' p : S, ∫ y, K x y * b p y := by
      have hr : (fun y ↦ K x y * fpi y) = fun y ↦ K x y * g y + K x y * ∑' p : S, b p y :=
        funext fun y ↦ by rw [hdecomp y, mul_add]
      rw [hr, integral_add hKg_int hKb_tsum_int, hswap]
    rw [hsum_eq]
    calc ‖(∫ y, K x y * g y) + ∑' p : S, ∫ y, K x y * b p y‖ₑ
        ≤ ‖∫ y, K x y * g y‖ₑ + ‖∑' p : S, ∫ y, K x y * b p y‖ₑ := enorm_add_le _ _
      _ ≤ ‖∫ y, K x y * g y‖ₑ + ∑' p : S, ‖∫ y, K x y * b p y‖ₑ :=
          add_le_add le_rfl enorm_tsum_le_tsum_enorm
      _ ≤ ‖∫ y, K x y * g y‖ₑ + badEst x := by
          refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun p ↦ ?_)
          rw [hcancel p]
          calc ‖∫ y in czCube p.1.1 p.1.2, (K x y - K x (czCenter p.1.1 p.1.2)) * b p y‖ₑ
              ≤ ∫⁻ y in czCube p.1.1 p.1.2, ‖(K x y - K x (czCenter p.1.1 p.1.2)) * b p y‖ₑ :=
                enorm_integral_le_lintegral_enorm _
            _ = ∫⁻ y in czCube p.1.1 p.1.2, ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ * ‖b p y‖ₑ :=
                lintegral_congr fun y ↦ enorm_mul _ _
  have hcover : volume {x : Fin d → ℝ | ENNReal.ofReal lam < ‖T fpi x‖ₑ} ≤
      volume Ωs +
      volume {x : Fin d → ℝ | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
      volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} := by
    calc volume {x : Fin d → ℝ | ENNReal.ofReal lam < ‖T fpi x‖ₑ}
        ≤ volume (Ωs ∪ ({x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ∪
            {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x})) := measure_mono fun x hx ↦ by
          by_cases hΩx : x ∈ Ωs
          · exact Or.inl hΩx
          · refine Or.inr ?_
            by_contra hnot
            simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
              not_or, not_and, not_lt] at hnot
            have hsum : ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam :=
              by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
            exact not_lt_of_ge
              ((hsplit x).trans ((add_le_add hnot.1 (hnot.2 hΩx)).trans_eq hsum)) hx
      _ ≤ volume Ωs + volume ({x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ∪
            {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}) := measure_union_le _ _
      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl (measure_union_le _ _)
  have hI_f : ENNReal.ofReal (∫ x, ‖fpi x‖) = ∫⁻ x, ‖fpi x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfpi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun x ↦ ofReal_norm _
  have h1_Ωs : ENNReal.ofReal lam * volume Ωs ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ x, ‖fpi x‖ₑ := by
    have hvol_s : volume Ωs ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
        volume (⋃ p : S, czCube p.1.1 p.1.2) := by
      rw [measure_iUnion hdisj (fun p ↦ measurableSet_czCube p.1.1 p.1.2)]
      calc volume (⋃ p : S, czDilate 2 p.1.1 p.1.2)
          ≤ ∑' p : S, volume (czDilate 2 p.1.1 p.1.2) := measure_iUnion_le _
        _ = ∑' p : S, ENNReal.ofReal ((2 : ℝ) ^ d) * volume (czCube p.1.1 p.1.2) := by
            congr 1; funext p; exact volume_czDilate (by norm_num) p.1.1 p.1.2
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * ∑' p : S, volume (czCube p.1.1 p.1.2) :=
            ENNReal.tsum_mul_left
    calc ENNReal.ofReal lam * volume Ωs
        ≤ ENNReal.ofReal lam *
            (ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal ((∫ x, ‖fpi x‖) / lam)) :=
          mul_le_mul' le_rfl (hvol_s.trans (mul_le_mul' le_rfl hvol_Ω))
      _ = ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (lam * ((∫ x, ‖fpi x‖) / lam)) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc, ← ENNReal.ofReal_mul hlam.le]
      _ = ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ x, ‖fpi x‖ₑ := by
          rw [mul_div_cancel₀ _ hlam.ne', hI_f]
  have h2_g : ENNReal.ofReal lam * volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ≤
      ENNReal.ofReal (4 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ d) * ∫⁻ x, ‖fpi x‖ₑ := by
    have hTgm : AEMeasurable (fun x ↦ ‖T g x‖ₑ) volume :=
      ((continuous_rieszConv hd j hδ0 hδ1 (hpi_int hg_int)).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable.enorm.aemeasurable
    have hcheb : (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) *
        volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ≤ ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := by
      have hm : Measurable (fun x ↦ ‖T g x‖ₑ) :=
        ((continuous_rieszConv hd j hδ0 hδ1 (hpi_int hg_int)).comp
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable.enorm
      calc (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) *
            volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ}
          = ∫⁻ _ in {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ},
              (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ}, ‖T g x‖ₑ ^ (2 : ℝ) :=
            setLIntegral_mono' (measurableSet_lt measurable_const hm)
              fun _ hx ↦ ENNReal.rpow_le_rpow hx.le (by norm_num)
        _ ≤ ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
    have hl2_g : ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
      calc ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ)
          = ∫⁻ y, ‖rieszConv j δ (fun z ↦ g z.ofLp) y‖ₑ ^ (2 : ℝ) :=
            mp.lintegral_comp_emb emb (fun y : EuclideanSpace ℝ (Fin d) ↦
              ‖rieszConv j δ (fun z ↦ g z.ofLp) y‖ₑ ^ (2 : ℝ))
        _ ≤ ∫⁻ y, ‖g (WithLp.ofLp y)‖ₑ ^ (2 : ℝ) := rieszConv_l2_le hd j hδ0 hδ1 (hpi_int hg_int)
        _ = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) :=
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
              ).lintegral_comp_emb (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
              (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))
    have hg_sq_eq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
      have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
        Integrable.mono' (hg_int.norm.const_mul ((2 : ℝ) ^ d * lam))
          (hg_int.aestronglyMeasurable.norm.pow 2)
          (hg_ae_bdd.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      rw [ofReal_integral_eq_lintegral_ofReal hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        have h1 := ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g x)) (by norm_num : (0 : ℝ) ≤ 2)
        rw [Real.rpow_two, ofReal_norm] at h1; exact h1
    have hsq : ENNReal.ofReal ((lam / 2) ^ 2) = (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ lam / 2) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two]
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (4 / lam))) (hcheb.trans hl2_g)
    have hL : ENNReal.ofReal (4 / lam) * (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) =
        ENNReal.ofReal lam := by
      rw [← hsq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hlam.ne']; norm_num
    rw [← mul_assoc, hL, hg_sq_eq] at hmul
    calc ENNReal.ofReal lam * volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ}
        ≤ ENNReal.ofReal (4 / lam) * ENNReal.ofReal ((2 : ℝ) ^ d * lam * ∫ x, ‖fpi x‖) :=
          hmul.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hg_l2))
      _ = ENNReal.ofReal (4 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ d) * ∫⁻ x, ‖fpi x‖ₑ := by
          rw [← hI_f, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hlam.ne']
  have h3_b : ENNReal.ofReal lam * volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} ≤
      ENNReal.ofReal (4 * rieszHormConst d) * ∫⁻ x, ‖fpi x‖ₑ := by
    let F_p : S → (Fin d → ℝ) → ℝ≥0∞ := fun p x ↦
      ∫⁻ y in czCube p.1.1 p.1.2,
        ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
          ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y
    have hFp_m : ∀ p : S, Measurable (F_p p) := fun p ↦
      (((hK_meas.sub (hK_meas.comp (measurable_fst.prodMk measurable_const))).enorm).mul
        ((hb_p p).1.aestronglyMeasurable.enorm.measurable_mk.comp measurable_snd)
        ).lintegral_prod_right'
    have hbm_meas : Measurable badEst := by
      have heq : badEst = fun x ↦ ∑' p : S, F_p p x := funext fun x ↦ tsum_congr fun p ↦
        lintegral_congr_ae
          ((ae_restrict_of_ae (hb_p p).1.aestronglyMeasurable.enorm.ae_eq_mk).mono
            fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
      rw [heq]; exact Measurable.tsum hFp_m
    have hmk : ENNReal.ofReal (lam / 2) *
        volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} ≤ ∫⁻ x in Ωsᶜ, badEst x := by
      calc ENNReal.ofReal (lam / 2) * volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}
          = ∫⁻ _ in {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}, ENNReal.ofReal (lam / 2) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}, badEst x :=
            setLIntegral_mono' (hΩs_m.compl.inter (measurableSet_lt measurable_const hbm_meas))
              fun _ hx ↦ hx.2.le
        _ ≤ ∫⁻ x in Ωsᶜ, badEst x := lintegral_mono_set fun _ hx ↦ hx.1
    have hton : ∫⁻ x in Ωsᶜ, badEst x ≤
        ENNReal.ofReal (rieszHormConst d) * ∑' p : S, ∫⁻ y, ‖b p y‖ₑ := by
      have heq : badEst = fun x ↦ ∑' p : S, F_p p x := funext fun x ↦ tsum_congr fun p ↦
        lintegral_congr_ae
          ((ae_restrict_of_ae (hb_p p).1.aestronglyMeasurable.enorm.ae_eq_mk).mono
            fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
      rw [heq, lintegral_tsum (fun p ↦ (hFp_m p).aemeasurable)]
      calc ∑' p : S, ∫⁻ x in Ωsᶜ, F_p p x
          ≤ ∑' p : S, ENNReal.ofReal (rieszHormConst d) * ∫⁻ y, ‖b p y‖ₑ := by
            refine ENNReal.tsum_le_tsum fun p ↦ ?_
            have hpm : Measurable (Function.uncurry fun x y ↦
                ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                  ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y) :=
              ((hK_meas.sub (hK_meas.comp (measurable_fst.prodMk measurable_const))).enorm).mul
                ((hb_p p).1.aestronglyMeasurable.enorm.measurable_mk.comp measurable_snd)
            rw [show (∫⁻ x in Ωsᶜ, F_p p x) =
                ∫⁻ x in Ωsᶜ, ∫⁻ y in czCube p.1.1 p.1.2,
                  ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                    ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y from rfl,
              lintegral_lintegral_swap hpm.aemeasurable]
            calc ∫⁻ y in czCube p.1.1 p.1.2, ∫⁻ x in Ωsᶜ,
                    ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                      ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y
                ≤ ∫⁻ y in czCube p.1.1 p.1.2, ENNReal.ofReal (rieszHormConst d) *
                    ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y := by
                  refine setLIntegral_mono' (measurableSet_czCube p.1.1 p.1.2) fun y hy ↦ ?_
                  have hkm : Measurable (fun x ↦ ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ) :=
                    ((hK_meas.comp (measurable_id.prodMk measurable_const)).sub
                      (hK_meas.comp (measurable_id.prodMk measurable_const))).enorm
                  rw [lintegral_mul_const _ hkm]
                  refine mul_le_mul' ?_ le_rfl
                  have hsub : Ωsᶜ ⊆
                      {x | 2 * ‖y - czCenter p.1.1 p.1.2‖ ≤ ‖x - czCenter p.1.1 p.1.2‖} :=
                    fun x hx ↦ by
                      have hnot : x ∉ czDilate 2 p.1.1 p.1.2 :=
                        fun hm ↦ hx (mem_iUnion.mpr ⟨p, hm⟩)
                      rw [czDilate, Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
                      have hrad : ‖y - czCenter p.1.1 p.1.2‖ ≤ (2 : ℝ) ^ p.1.1 / 2 :=
                        norm_sub_czCenter_le hy
                      have hgt : (2 : ℝ) ^ p.1.1 < ‖x - czCenter p.1.1 p.1.2‖ := by
                        simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hnot
                      calc 2 * ‖y - czCenter p.1.1 p.1.2‖
                          ≤ 2 * ((2 : ℝ) ^ p.1.1 / 2) := by gcongr
                        _ = (2 : ℝ) ^ p.1.1 := by ring
                        _ ≤ ‖x - czCenter p.1.1 p.1.2‖ := hgt.le
                  exact (lintegral_mono_set hsub).trans
                    (rieszKernelReg_hormander hd j hδ0 hδ1 y (czCenter p.1.1 p.1.2))
              _ = ENNReal.ofReal (rieszHormConst d) * ∫⁻ y in czCube p.1.1 p.1.2, ‖b p y‖ₑ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  exact lintegral_congr_ae (ae_restrict_of_ae
                    (hb_p p).1.aestronglyMeasurable.enorm.ae_eq_mk.symm)
              _ ≤ ENNReal.ofReal (rieszHormConst d) * ∫⁻ y, ‖b p y‖ₑ :=
                  mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
        _ = ENNReal.ofReal (rieszHormConst d) * ∑' p : S, ∫⁻ y, ‖b p y‖ₑ := ENNReal.tsum_mul_left
    have hmul := mul_le_mul' (le_refl (2 : ℝ≥0∞))
      (hmk.trans (hton.trans (mul_le_mul' le_rfl hb_l1)))
    have h2l : (2 : ℝ≥0∞) * ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [← mul_assoc, h2l] at hmul
    refine hmul.trans_eq ?_
    have h2B_nn : 0 ≤ 2 * rieszHormConst d := mul_nonneg (by norm_num) (rieszHormConst_nonneg d)
    rw [← hI_f, ← mul_assoc, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul h2B_nn,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hvol_eq : volume {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal lam < ‖rieszConv j δ f x‖ₑ} =
      volume {x : Fin d → ℝ | ENNReal.ofReal lam < ‖T fpi x‖ₑ} :=
    (mp.measure_preimage
      (s := {y : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal lam < ‖rieszConv j δ f y‖ₑ})
      (measurableSet_lt measurable_const
        (continuous_rieszConv hd j hδ0 hδ1 hf).measurable.enorm).nullMeasurableSet).symm
  have hI_eq : ∫⁻ x : Fin d → ℝ, ‖fpi x‖ₑ = ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖f y‖ₑ :=
    mp.lintegral_comp_emb emb (fun y ↦ ‖f y‖ₑ)
  rw [hvol_eq, ← hI_eq]
  calc ENNReal.ofReal lam * volume {x : Fin d → ℝ | ENNReal.ofReal lam < ‖T fpi x‖ₑ}
      ≤ ENNReal.ofReal lam * (volume Ωs +
          volume {x : Fin d → ℝ | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
          volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}) :=
        mul_le_mul' le_rfl hcover
    _ = ENNReal.ofReal lam * volume Ωs +
          ENNReal.ofReal lam * volume {x : Fin d → ℝ | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
          ENNReal.ofReal lam * volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} := by
        rw [mul_add, mul_add]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * (∫⁻ x, ‖fpi x‖ₑ) +
          ENNReal.ofReal (4 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ d) * (∫⁻ x, ‖fpi x‖ₑ) +
          ENNReal.ofReal (4 * rieszHormConst d) * (∫⁻ x, ‖fpi x‖ₑ) :=
        add_le_add (add_le_add h1_Ωs h2_g) h3_b
    _ = ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖fpi x‖ₑ := by
        rw [← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (rieszHormConst_nonneg d))]
        congr 2; unfold rieszWeakConst czWeakConst; ring

/-- Explicit strong-`(p, p)` constant for `1 < p < 2` from Marcinkiewicz interpolation. -/
def rieszLpConstLtTwo (d : ℕ) (p : ℝ) : ℝ :=
  4 * (p / (p - 1) + p / (2 - p)) ^ (1 / p) * (rieszWeakConst d) ^ ((2 - p) / p)

lemma rieszLpConstLtTwo_nonneg (d : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 ≤ rieszLpConstLtTwo d p := by
  unfold rieszLpConstLtTwo
  exact mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (add_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))) _))
    (Real.rpow_nonneg (rieszWeakConst_nonneg d) _)

/-- **Uniform strong-`(p, p)` bound for `1 < p < 2`** on `L¹(ℝ^d) ∩ L²(ℝ^d)`, proved via
layer-cake Marcinkiewicz interpolation (`lintegral_rpow_eq_lintegral_meas_lt`). -/
lemma rieszConv_strong_lp_lt_two {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p) (hp2 : p < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    eLpNorm (rieszConv j δ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rieszLpConstLtTwo d p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hC₁_pos : 0 < rieszWeakConst d := by
    unfold rieszWeakConst czWeakConst
    have : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    linarith [rieszHormConst_nonneg d]
  have hconv_m : AEStronglyMeasurable (rieszConv j δ f) volume :=
    (continuous_rieszConv hd j hδ0 hδ1 hf).aestronglyMeasurable
  set c : ℝ := rieszWeakConst d
  have hdist : ∀ t : ℝ, 0 < t →
      volume {x | ENNReal.ofReal t < ‖rieszConv j δ f x‖ₑ} ≤
        (ENNReal.ofReal (2 * c / t) * ∫⁻ x in {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}, ‖f x‖ₑ) +
        (ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := fun t ht ↦ by
    let S_hi : Set (EuclideanSpace ℝ (Fin d)) := {x | ENNReal.ofReal (c * t) < ‖f x‖ₑ}
    let fm := hf.aestronglyMeasurable.mk f
    let S_hi' : Set (EuclideanSpace ℝ (Fin d)) := {x | ENNReal.ofReal (c * t) < ‖fm x‖ₑ}
    have hS_m : MeasurableSet S_hi' :=
      measurableSet_lt measurable_const
        hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.enorm
    have hS_ae : S_hi =ᵐ[volume] S_hi' :=
      hf.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ propext (by simp [S_hi, S_hi', fm, hx])
    let f₀ := S_hi'.indicator f
    let f₁ := S_hi'ᶜ.indicator f
    have hf₀ : Integrable f₀ volume := hf.indicator hS_m
    have hf₁ : Integrable f₁ volume := hf.indicator hS_m.compl
    have hadd : ∀ x, rieszConv j δ f x = rieszConv j δ f₀ x + rieszConv j δ f₁ x := fun x ↦ by
      unfold rieszConv
      have h0i : Integrable (fun y ↦ (rieszKernelReg j δ (x - y) : ℂ) * f₀ y) volume :=
        Integrable.mono' (hf₀.norm.const_mul (rieszKernelRegMax d δ))
          ((Complex.continuous_ofReal.comp ((continuous_rieszKernelReg hd j hδ0 hδ1).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            hf₀.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 _)
              (norm_nonneg _))
      have h1i : Integrable (fun y ↦ (rieszKernelReg j δ (x - y) : ℂ) * f₁ y) volume :=
        Integrable.mono' (hf₁.norm.const_mul (rieszKernelRegMax d δ))
          ((Complex.continuous_ofReal.comp ((continuous_rieszKernelReg hd j hδ0 hδ1).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            hf₁.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 _)
              (norm_nonneg _))
      rw [← integral_add h0i h1i]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ S_hi'
      · simp [f₀, f₁, hy]
      · simp [f₀, f₁, hy]
    have hcov : {x | ENNReal.ofReal t < ‖rieszConv j δ f x‖ₑ} ⊆
        {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₀ x‖ₑ} ∪
        {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ} := fun x hx ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hsum : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      have hle : ‖rieszConv j δ f x‖ₑ ≤ ENNReal.ofReal t := by
        rw [hadd x]
        exact (enorm_add_le _ _).trans ((add_le_add hnot.1 hnot.2).trans_eq hsum)
      exact not_lt_of_ge hle hx
    have h0 : volume {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₀ x‖ₑ} ≤
        ENNReal.ofReal (2 * c / t) * ∫⁻ x in S_hi, ‖f x‖ₑ := by
      have hw := rieszConv_weak_one_one hd j hδ0 hδ1 hf₀ (by linarith : 0 < t / 2)
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (2 / t))) hw
      have hL : ENNReal.ofReal (2 / t) * ENNReal.ofReal (t / 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), show (2 / t) * (t / 2) = 1 by field_simp,
          ENNReal.ofReal_one]
      have hR : ENNReal.ofReal (2 / t) * ENNReal.ofReal c = ENNReal.ofReal (2 * c / t) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [← mul_assoc, hL, one_mul, ← mul_assoc, hR] at hmul
      refine hmul.trans_eq ?_
      congr 1
      rw [show (∫⁻ x, ‖f₀ x‖ₑ) = ∫⁻ x in S_hi', ‖f x‖ₑ from by
        rw [← lintegral_indicator hS_m]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S_hi' <;> simp [f₀, hx]]
      exact setLIntegral_congr hS_ae.symm
    have h1 : volume {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ} ≤
        ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
      have hm1 := (continuous_rieszConv hd j hδ0 hδ1 hf₁).measurable.enorm
      have hcheb : (ENNReal.ofReal (t / 2)) ^ (2 : ℝ) *
          volume {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ} ≤
          ∫⁻ x, ‖rieszConv j δ f₁ x‖ₑ ^ (2 : ℝ) := by
        calc (ENNReal.ofReal (t / 2)) ^ (2 : ℝ) *
              volume {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ}
            = ∫⁻ _ in {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ},
                (ENNReal.ofReal (t / 2)) ^ (2 : ℝ) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in {x | ENNReal.ofReal (t / 2) < ‖rieszConv j δ f₁ x‖ₑ},
                ‖rieszConv j δ f₁ x‖ₑ ^ (2 : ℝ) :=
              setLIntegral_mono' (measurableSet_lt measurable_const hm1)
                fun _ hx ↦ ENNReal.rpow_le_rpow hx.le (by norm_num)
          _ ≤ ∫⁻ x, ‖rieszConv j δ f₁ x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (4 / t ^ 2)))
        (hcheb.trans (rieszConv_l2_le hd j hδ0 hδ1 hf₁))
      have hL : ENNReal.ofReal (4 / t ^ 2) * (ENNReal.ofReal (t / 2)) ^ (2 : ℝ) = 1 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ t / 2) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, ← ENNReal.ofReal_mul (by positivity),
          show (4 / t ^ 2) * (t / 2) ^ 2 = 1 by field_simp; ring, ENNReal.ofReal_one]
      rw [← mul_assoc, hL, one_mul] at hmul
      refine hmul.trans_eq ?_
      congr 1
      rw [show (∫⁻ x, ‖f₁ x‖ₑ ^ (2 : ℝ)) = ∫⁻ x in S_hi'ᶜ, ‖f x‖ₑ ^ (2 : ℝ) from by
        rw [← lintegral_indicator hS_m.compl]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S_hi'ᶜ <;> simp [f₁, hx]]
      have hSc_ae : S_hi'ᶜ =ᵐ[volume] {x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)} := by
        filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
        exact propext (by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_hi', fm, not_lt, ← hx])
      exact setLIntegral_congr hSc_ae
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add h0 h1))
  have hlc := lintegral_rpow_eq_lintegral_meas_lt volume hconv_m.enorm hp_pos
  have hfm_aem : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume := hf.aestronglyMeasurable.enorm
  let fm : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := hfm_aem.mk _
  have hfm_m : Measurable fm := hfm_aem.measurable_mk
  have hfm_ae : fm =ᵐ[volume] fun x ↦ ‖f x‖ₑ := hfm_aem.ae_eq_mk.symm
  have hfm_lt_top : ∀ᵐ x ∂volume, fm x ≠ ⊤ := by
    have hfin : ∫⁻ x, fm x ≠ ⊤ := by
      rw [lintegral_congr_ae hfm_ae, ← ofReal_integral_norm_eq_lintegral_enorm hf]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top hfm_m hfin] with x hx using hx.ne
  have hm1_t : Measurable (fun t : ℝ ↦
      ∫⁻ x, if ENNReal.ofReal (c * t) < fm x then
        ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) :=
    (Measurable.ite
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst))
        (hfm_m.comp measurable_snd))
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
        (hfm_m.comp measurable_snd))
      measurable_const).lintegral_prod_right'
  have hm2_t : Measurable (fun t : ℝ ↦
      ∫⁻ x, if fm x ≤ ENNReal.ofReal (c * t) then
        ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) :=
    (Measurable.ite
      (measurableSet_le (hfm_m.comp measurable_snd)
        (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)))
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
        ((hfm_m.comp measurable_snd).pow_const _))
      measurable_const).lintegral_prod_right'
  have hI1 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
      (if ENNReal.ofReal (c * t) < fm x then
        ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) =
      ENNReal.ofReal (2 * c ^ (2 - p) * (p / (p - 1))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
    have hpm : Measurable (Function.uncurry fun t x ↦
        if ENNReal.ofReal (c * t) < fm x then
          ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) :=
      Measurable.ite
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst))
          (hfm_m.comp measurable_snd))
        ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
          (hfm_m.comp measurable_snd))
        measurable_const
    rw [lintegral_lintegral_swap hpm.aemeasurable]
    have hinner : ∀ᵐ x ∂volume, ∫⁻ t in Ioi (0 : ℝ),
        (if ENNReal.ofReal (c * t) < fm x then
          ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) =
        ENNReal.ofReal (2 * c ^ (2 - p) * (p / (p - 1))) * fm x ^ p := by
      filter_upwards [hfm_lt_top] with x hxt
      by_cases hx0 : fm x = 0
      · simp [hx0, ENNReal.zero_rpow_of_pos hp_pos]
      set r : ℝ := (fm x).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hx0 hxt
      have hfm_eq : fm x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hxt).symm
      have hcond : ∀ t : ℝ, (ENNReal.ofReal (c * t) < fm x) ↔ t < r / c := fun t ↦ by
        rw [hfm_eq, ENNReal.ofReal_lt_ofReal_iff hr_pos, lt_div_iff₀' hC₁_pos]
      have hset_eq : ∫⁻ t in Ioi (0 : ℝ),
          (if ENNReal.ofReal (c * t) < fm x then
            ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) =
          ∫⁻ t in Ioo (0 : ℝ) (r / c), ENNReal.ofReal (2 * c * p * r * t ^ (p - 2)) := by
        have hsub : ∫⁻ t in Ioi (0 : ℝ),
            (if ENNReal.ofReal (c * t) < fm x then
              ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) =
            ∫⁻ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (r / c)).indicator
              (fun t ↦ ENNReal.ofReal (2 * c * p * r * t ^ (p - 2))) t := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := ht
          by_cases hlt : t < r / c
          · rw [ite_eq_left ((hcond t).mpr hlt),
              indicator_of_mem (s := Ioo 0 (r / c)) ⟨ht_pos, hlt⟩,
              hfm_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          · rw [ite_eq_right (mt (hcond t).mp hlt),
              indicator_of_notMem (s := Ioo 0 (r / c)) (fun h ↦ hlt h.2)]
        have hsub_ioo : Ioo (0 : ℝ) (r / c) ⊆ Ioi (0 : ℝ) := fun t ht ↦ ht.1
        rw [hsub, setLIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_left hsub_ioo]
      rw [hset_eq, setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := r / c))]
      have hpull : ∫⁻ t in Ioc (0 : ℝ) (r / c), ENNReal.ofReal (2 * c * p * r * t ^ (p - 2)) =
          ENNReal.ofReal (2 * c * p * r) * ∫⁻ t in Ioc (0 : ℝ) (r / c),
            ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t ↦ ENNReal.ofReal_mul (by positivity)
      have hint_p : ∫ t in Ioc (0 : ℝ) (r / c), t ^ (p - 2) = (r / c) ^ (p - 1) / (p - 1) := by
        rw [← intervalIntegral.integral_of_le (by positivity),
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2)),
          show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
      have hl_eq : ∫⁻ t in Ioc (0 : ℝ) (r / c), ENNReal.ofReal (t ^ (p - 2)) =
          ENNReal.ofReal ((r / c) ^ (p - 1) / (p - 1)) := by
        rw [← hint_p, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            Real.rpow_nonneg ht.1.le _)]
      rw [hpull, hl_eq, hfm_eq, ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow hr_pos.le hC₁_pos.le]
      have hcp : c / c ^ (p - 1) = c ^ (2 - p) := by
        calc c / c ^ (p - 1) = c ^ (1 : ℝ) / c ^ (p - 1) := by rw [Real.rpow_one]
          _ = c ^ ((1 : ℝ) - (p - 1)) := (Real.rpow_sub hC₁_pos 1 (p - 1)).symm
          _ = c ^ (2 - p) := by congr 1; ring
      have hrp : r * r ^ (p - 1) = r ^ p := by
        calc r * r ^ (p - 1) = r ^ (1 : ℝ) * r ^ (p - 1) := by rw [Real.rpow_one]
          _ = r ^ ((1 : ℝ) + (p - 1)) := (Real.rpow_add hr_pos 1 (p - 1)).symm
          _ = r ^ p := by congr 1; ring
      calc 2 * c * p * r * (r ^ (p - 1) / c ^ (p - 1) / (p - 1))
          = 2 * (c / c ^ (p - 1)) * (p / (p - 1)) * (r * r ^ (p - 1)) := by ring
        _ = 2 * c ^ (2 - p) * (p / (p - 1)) * r ^ p := by rw [hcp, hrp]
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_congr_ae (hfm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hI2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
      (if fm x ≤ ENNReal.ofReal (c * t) then
        ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) =
      ENNReal.ofReal (4 * c ^ (2 - p) * (p / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
    have hpm : Measurable (Function.uncurry fun t x ↦
        if fm x ≤ ENNReal.ofReal (c * t) then
          ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) :=
      Measurable.ite
        (measurableSet_le (hfm_m.comp measurable_snd)
          (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)))
        ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
          ((hfm_m.comp measurable_snd).pow_const _))
        measurable_const
    rw [lintegral_lintegral_swap hpm.aemeasurable]
    have hinner : ∀ᵐ x ∂volume, ∫⁻ t in Ioi (0 : ℝ),
        (if fm x ≤ ENNReal.ofReal (c * t) then
          ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) =
        ENNReal.ofReal (4 * c ^ (2 - p) * (p / (2 - p))) * fm x ^ p := by
      filter_upwards [hfm_lt_top] with x hxt
      by_cases hx0 : fm x = 0
      · simp [hx0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.zero_rpow_of_pos hp_pos]
      set r : ℝ := (fm x).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hx0 hxt
      have hfm_eq : fm x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hxt).symm
      have hcond : ∀ t : ℝ, 0 < t → ((fm x ≤ ENNReal.ofReal (c * t)) ↔ r / c ≤ t) := fun t ht ↦ by
        rw [hfm_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁_pos.le ht.le),
          div_le_iff₀' hC₁_pos]
      have hset_eq : ∫⁻ t in Ioi (0 : ℝ),
          (if fm x ≤ ENNReal.ofReal (c * t) then
            ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) =
          ∫⁻ t in Ici (r / c), ENNReal.ofReal (4 * p * r ^ 2 * t ^ (p - 3)) := by
        have hsub : ∫⁻ t in Ioi (0 : ℝ),
            (if fm x ≤ ENNReal.ofReal (c * t) then
              ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) =
            ∫⁻ t in Ioi (0 : ℝ), (Ici (r / c)).indicator
              (fun t ↦ ENNReal.ofReal (4 * p * r ^ 2 * t ^ (p - 3))) t := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := ht
          by_cases hle : r / c ≤ t
          · rw [ite_eq_left ((hcond t ht_pos).mpr hle), indicator_of_mem (s := Ici (r / c)) hle,
              hfm_eq, ENNReal.ofReal_rpow_of_nonneg hr_pos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · rw [ite_eq_right (mt (hcond t ht_pos).mp hle),
              indicator_of_notMem (s := Ici (r / c)) hle]
        have hsub_ici : Ici (r / c) ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le (by positivity) ht
        rw [hsub, setLIntegral_indicator measurableSet_Ici,
          inter_eq_self_of_subset_left hsub_ici]
      rw [hset_eq, setLIntegral_congr (Ioi_ae_eq_Ici (a := r / c)).symm]
      have hpull : ∫⁻ t in Ioi (r / c), ENNReal.ofReal (4 * p * r ^ 2 * t ^ (p - 3)) =
          ENNReal.ofReal (4 * p * r ^ 2) * ∫⁻ t in Ioi (r / c), ENNReal.ofReal (t ^ (p - 3)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t ↦ ENNReal.ofReal_mul (by positivity)
      have hint_q : ∫ t in Ioi (r / c), t ^ (p - 3) = (r / c) ^ (p - 2) / (2 - p) := by
        have h := integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) (by positivity : 0 < r / c)
        rw [show p - 3 + 1 = p - 2 by ring] at h
        rw [h]
        have hne1 : p - 2 ≠ 0 := by linarith
        have hne2 : 2 - p ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      have hl_eq : ∫⁻ t in Ioi (r / c), ENNReal.ofReal (t ^ (p - 3)) =
          ENNReal.ofReal ((r / c) ^ (p - 2) / (2 - p)) := by
        rw [← hint_q, ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) (by positivity : 0 < r / c))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            Real.rpow_nonneg (le_trans (by positivity) (le_of_lt ht)) _)]
      rw [hpull, hl_eq, hfm_eq, ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow hr_pos.le hC₁_pos.le]
      have hcp : (c ^ (p - 2))⁻¹ = c ^ (2 - p) := by
        rw [← Real.rpow_neg hC₁_pos.le]; congr 1; ring
      have hrp : r ^ 2 * r ^ (p - 2) = r ^ p := by
        calc r ^ 2 * r ^ (p - 2) = r ^ ((2 : ℕ) : ℝ) * r ^ (p - 2) := by rw [Real.rpow_natCast]
          _ = r ^ (((2 : ℕ) : ℝ) + (p - 2)) := (Real.rpow_add hr_pos _ _).symm
          _ = r ^ p := by congr 1; push_cast; ring
      calc 4 * p * r ^ 2 * (r ^ (p - 2) / c ^ (p - 2) / (2 - p))
          = 4 * (c ^ (p - 2))⁻¹ * (p / (2 - p)) * (r ^ 2 * r ^ (p - 2)) := by ring
        _ = 4 * c ^ (2 - p) * (p / (2 - p)) * r ^ p := by rw [hcp, hrp]
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_congr_ae (hfm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsum : ∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ p ≤
      ENNReal.ofReal (4 * c ^ (2 - p) * (p / (p - 1) + p / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
    rw [hlc]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * volume {x | ENNReal.ofReal t < ‖rieszConv j δ f x‖ₑ} ≤
          (∫⁻ x, if ENNReal.ofReal (c * t) < fm x then
            ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) +
          (∫⁻ x, if fm x ≤ ENNReal.ofReal (c * t) then
            ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) := fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have h1 := (mul_le_mul' (le_refl (ENNReal.ofReal (p * t ^ (p - 1))))
        (hdist t ht)).trans_eq (mul_add _ _ _)
      refine h1.trans_eq ?_
      congr 1
      · have hs1 : ({x | ENNReal.ofReal (c * t) < ‖f x‖ₑ} : Set _) =ᵐ[volume]
            {x | ENNReal.ofReal (c * t) < fm x} :=
          hfm_ae.mono fun x hx ↦ propext (by simp [hx])
        rw [setLIntegral_congr hs1,
          show (∫⁻ x in {x | ENNReal.ofReal (c * t) < fm x}, ‖f x‖ₑ) =
              ∫⁻ x in {x | ENNReal.ofReal (c * t) < fm x}, fm x from
            lintegral_congr_ae (ae_restrict_of_ae hfm_ae.symm),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show p * t ^ (p - 1) * (2 * c / t) = 2 * c * p * t ^ (p - 2) by
            rw [show p - 2 = (p - 1) + (-1) by ring, Real.rpow_add ht_pos, Real.rpow_neg_one]
            ring,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator (measurableSet_lt measurable_const hfm_m)]
        exact lintegral_congr fun x ↦ by
          by_cases hx : ENNReal.ofReal (c * t) < fm x <;> simp [hx]
      · have hs2 : ({x | ‖f x‖ₑ ≤ ENNReal.ofReal (c * t)} : Set _) =ᵐ[volume]
            {x | fm x ≤ ENNReal.ofReal (c * t)} :=
          hfm_ae.mono fun x hx ↦ propext (by simp [hx])
        rw [setLIntegral_congr hs2,
          show (∫⁻ x in {x | fm x ≤ ENNReal.ofReal (c * t)}, ‖f x‖ₑ ^ (2 : ℝ)) =
              ∫⁻ x in {x | fm x ≤ ENNReal.ofReal (c * t)}, fm x ^ (2 : ℝ) from
            lintegral_congr_ae (ae_restrict_of_ae (hfm_ae.symm.mono fun x hx ↦ by
              dsimp only at hx ⊢; rw [hx])),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show p * t ^ (p - 1) * (4 / t ^ 2) = 4 * p * t ^ (p - 3) by
            rw [show p - 3 = (p - 1) + (-2) by ring, Real.rpow_add ht_pos,
              Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator (measurableSet_le hfm_m measurable_const)]
        exact lintegral_congr fun x ↦ by
          by_cases hx : fm x ≤ ENNReal.ofReal (c * t) <;> simp [hx]
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
            volume {x | ENNReal.ofReal t < ‖rieszConv j δ f x‖ₑ}
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            ((∫⁻ x, if ENNReal.ofReal (c * t) < fm x then
                ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) +
             (∫⁻ x, if fm x ≤ ENNReal.ofReal (c * t) then
                ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0)) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
              if ENNReal.ofReal (c * t) < fm x then
                ENNReal.ofReal (2 * c * p * t ^ (p - 2)) * fm x else 0) +
          (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
              if fm x ≤ ENNReal.ofReal (c * t) then
                ENNReal.ofReal (4 * p * t ^ (p - 3)) * fm x ^ (2 : ℝ) else 0) :=
          lintegral_add_left hm1_t _
      _ = ENNReal.ofReal (2 * c ^ (2 - p) * (p / (p - 1)) + 4 * c ^ (2 - p) * (p / (2 - p))) *
            ∫⁻ x, ‖f x‖ₑ ^ p := by
          rw [hI1, hI2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (4 * c ^ (2 - p) * (p / (p - 1) + p / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have : 0 ≤ c ^ (2 - p) * (p / (p - 1)) :=
            mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (div_nonneg hp_pos.le (by linarith))
          linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hconv_m,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ x, ‖rieszConv j δ f x‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (4 * c ^ (2 - p) * (p / (p - 1) + p / (2 - p))) *
          ∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = ENNReal.ofReal ((4 * c ^ (2 - p) * (p / (p - 1) + p / (2 - p))) ^ (1 / p)) *
          (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (rieszLpConstLtTwo d p) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        unfold rieszLpConstLtTwo
        have h4c_nn : 0 ≤ 4 * c ^ (2 - p) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg hC₁_pos.le _)
        have hpq_nn : 0 ≤ p / (p - 1) + p / (2 - p) :=
          add_nonneg (div_nonneg hp_pos.le (by linarith)) (div_nonneg hp_pos.le (by linarith))
        rw [Real.mul_rpow h4c_nn hpq_nn,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hC₁_pos.le _),
          ← Real.rpow_mul hC₁_pos.le,
          show (2 - p) * (1 / p) = (2 - p) / p by ring]
        have h4 : (4 : ℝ) ^ (1 / p) ≤ 4 := by
          calc (4 : ℝ) ^ (1 / p) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  rw [div_le_one hp_pos]; linarith)
            _ = 4 := Real.rpow_one 4
        have hpos1 : 0 ≤ c ^ ((2 - p) / p) := Real.rpow_nonneg hC₁_pos.le _
        have hpos2 : 0 ≤ (p / (p - 1) + p / (2 - p)) ^ (1 / p) :=
          Real.rpow_nonneg (add_nonneg (div_nonneg hp_pos.le (by linarith))
            (div_nonneg hp_pos.le (by linarith))) _
        have hmul_le : (4 : ℝ) ^ (1 / p) *
            (c ^ ((2 - p) / p) * (p / (p - 1) + p / (2 - p)) ^ (1 / p)) ≤
            4 * (c ^ ((2 - p) / p) * (p / (p - 1) + p / (2 - p)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hpos1 hpos2)
        linarith

/-- Skew-adjointness of `rieszConv j δ`: `∫ (K_j^δ * f) g = -∫ f (K_j^δ * g)`. -/
lemma rieszConv_skew_adjoint {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x, rieszConv j δ f x * g x = -∫ y, f y * rieszConv j δ g y := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    (rieszKernelReg j δ (p.1 - p.2) : ℂ) * f p.2 * g p.1
  have hF_int : Integrable F (volume.prod volume) := by
    have hfg : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g p.1 * f p.2) (volume.prod volume) := hg.mul_prod hf
    have hbd := hfg.norm.const_mul (rieszKernelRegMax d δ)
    refine Integrable.mono' hbd ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_rieszKernelReg hd j hδ0 hδ1).comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_snd.mul hg.aestronglyMeasurable.comp_fst)
        |>.congr (Eventually.of_forall fun p ↦ by dsimp [F]; ring)
    · dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      calc |rieszKernelReg j δ (p.1 - p.2)| * ‖f p.2‖ * ‖g p.1‖
          ≤ rieszKernelRegMax d δ * ‖f p.2‖ * ‖g p.1‖ := by
            gcongr; exact rieszKernelReg_bound hd j hδ0 hδ1 _
        _ = rieszKernelRegMax d δ * (‖g p.1‖ * ‖f p.2‖) := by ring
  have hL : ∫ x, rieszConv j δ f x * g x = ∫ x, ∫ y, F (x, y) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [rieszConv, F]; rw [← integral_mul_const])
  have hR : ∫ x, ∫ y, F (x, y) = ∫ y, ∫ x, F (x, y) := integral_integral_swap hF_int
  rw [hL, hR, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [rieszConv]
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [F]
  rw [show x - y = -(y - x) by abel, rieszKernelReg_neg, Complex.ofReal_neg]; ring

/-- **Uniform strong-`(p, p)` bound for `2 < p < ∞`** on `L¹(ℝ^d)` by skew-adjoint duality
against the explicit extremal dual function `g(x) = star(h x) · ‖h x‖^{p - 2}`. -/
lemma rieszConv_strong_lp_gt_two {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp2 : 2 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    eLpNorm (rieszConv j δ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rieszLpConstLtTwo d (p / (p - 1))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (by linarith)).mpr (by linarith)
  have hq2 : q < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by
      dsimp [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
  set h := rieszConv j δ f
  have hh_int : Integrable h volume := integrable_rieszConv hd j hδ0 hδ1 hf
  have hh_m : AEStronglyMeasurable h volume := hh_int.aestronglyMeasurable
  set M_h : ℝ := rieszKernelRegMax d δ * ∫ y, ‖f y‖
  have hMh_nn : 0 ≤ M_h := mul_nonneg (rieszKernelRegMax_nonneg hδ0 hδ1)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hh_bd : ∀ x, ‖h x‖ ≤ M_h := rieszConv_norm_le hd j hδ0 hδ1 hf
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ star (h x) * ((‖h x‖ ^ (p - 2) : ℝ) : ℂ)
  have hg_norm : ∀ x, ‖g x‖ = ‖h x‖ ^ (p - 1) := fun x ↦ by
    dsimp only [g]
    rw [norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : ‖h x‖ = 0
    · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hpos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      calc ‖h x‖ * ‖h x‖ ^ (p - 2)
          = ‖h x‖ ^ (1 : ℝ) * ‖h x‖ ^ (p - 2) := by rw [Real.rpow_one]
        _ = ‖h x‖ ^ ((1 : ℝ) + (p - 2)) := (Real.rpow_add hpos 1 (p - 2)).symm
        _ = ‖h x‖ ^ (p - 1) := by congr 1; ring
  have hg_int : Integrable g volume := by
    refine Integrable.mono' (hh_int.norm.const_mul (M_h ^ (p - 2))) ?_
      (Eventually.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable hh_m).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hh_m.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable))
    · rw [hg_norm]
      by_cases hx : ‖h x‖ = 0
      · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · have hpos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
        have h1 : ‖h x‖ ^ (p - 1) = ‖h x‖ ^ (p - 2) * ‖h x‖ := by
          calc ‖h x‖ ^ (p - 1) = ‖h x‖ ^ ((p - 2) + (1 : ℝ)) := by congr 1; ring
            _ = ‖h x‖ ^ (p - 2) * ‖h x‖ ^ (1 : ℝ) := Real.rpow_add hpos (p - 2) 1
            _ = ‖h x‖ ^ (p - 2) * ‖h x‖ := by rw [Real.rpow_one]
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le (hh_bd x) (by linarith)) hpos.le
  have hh_lp_int : Integrable (fun x ↦ ‖h x‖ ^ p) volume := by
    refine Integrable.mono' (hh_int.norm.const_mul (M_h ^ (p - 1)))
      (hh_m.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : ‖h x‖ = 0
    · simp [hx, Real.zero_rpow hp_pos.ne']
    · have hpos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      have h1 : ‖h x‖ ^ p = ‖h x‖ ^ (p - 1) * ‖h x‖ := by
        calc ‖h x‖ ^ p = ‖h x‖ ^ ((p - 1) + (1 : ℝ)) := by congr 1; ring
          _ = ‖h x‖ ^ (p - 1) * ‖h x‖ ^ (1 : ℝ) := Real.rpow_add hpos (p - 1) 1
          _ = ‖h x‖ ^ (p - 1) * ‖h x‖ := by rw [Real.rpow_one]
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hpos.le (hh_bd x) (by linarith)) hpos.le
  have hhg_eq : ∀ x, h x * g x = ((‖h x‖ ^ p : ℝ) : ℂ) := fun x ↦ by
    dsimp only [g]
    rw [← mul_assoc]
    change h x * (starRingEnd ℂ) (h x) * ((‖h x‖ ^ (p - 2) : ℝ) : ℂ) = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    by_cases hx : ‖h x‖ = 0
    · simp [hx, Real.zero_rpow hp_pos.ne']
    · have hpos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      calc ‖h x‖ ^ 2 * ‖h x‖ ^ (p - 2)
          = ‖h x‖ ^ ((2 : ℕ) : ℝ) * ‖h x‖ ^ (p - 2) := by rw [Real.rpow_natCast]
        _ = ‖h x‖ ^ (((2 : ℕ) : ℝ) + (p - 2)) := (Real.rpow_add hpos _ _).symm
        _ = ‖h x‖ ^ p := by congr 1; push_cast; ring
  have hLp_int_eq : ENNReal.ofReal (∫ x, ‖h x‖ ^ p) = ∫⁻ x, ‖h x‖ₑ ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_lp_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hg_lq_eq : eLpNorm g (ENNReal.ofReal q) volume =
      (ENNReal.ofReal (∫ x, ‖h x‖ ^ p)) ^ (1 / q) := by
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 ENNReal.ofReal_ne_top
          hg_int.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith), hLp_int_eq]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, hg_norm x, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← ENNReal.rpow_mul, ofReal_norm, show (p - 1) * q = p by
        dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hh_lp_eq : eLpNorm h (ENNReal.ofReal p) volume =
      (ENNReal.ofReal (∫ x, ‖h x‖ ^ p)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hh_m,
      ENNReal.toReal_ofReal hp_pos.le, hLp_int_eq]
  have hmain : ENNReal.ofReal (∫ x, ‖h x‖ ^ p) ≤
      (ENNReal.ofReal (rieszLpConstLtTwo d q) * eLpNorm f (ENNReal.ofReal p) volume) *
        (ENNReal.ofReal (∫ x, ‖h x‖ ^ p)) ^ (1 / q) := by
    have hint_eq : ∫ x, h x * g x = ((∫ x, ‖h x‖ ^ p : ℝ) : ℂ) := by
      simp_rw [hhg_eq]; exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hh_lp_int
    have hnorm_eq : ENNReal.ofReal (∫ x, ‖h x‖ ^ p) = ‖∫ x, h x * g x‖ₑ := by
      rw [hint_eq, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hskew := rieszConv_skew_adjoint hd j hδ0 hδ1 hf hg_int
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    calc ENNReal.ofReal (∫ x, ‖h x‖ ^ p)
        = ‖∫ x, h x * g x‖ₑ := hnorm_eq
      _ = ‖-∫ y, f y * rieszConv j δ g y‖ₑ := by rw [hskew]
      _ = ‖∫ y, f y * rieszConv j δ g y‖ₑ := enorm_neg _
      _ ≤ ∫⁻ y, ‖f y * rieszConv j δ g y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖f y‖ₑ * ‖rieszConv j δ g y‖ₑ := lintegral_congr fun y ↦ enorm_mul _ _
      _ ≤ (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) * (∫⁻ y, ‖rieszConv j δ g y‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.aestronglyMeasurable.enorm
            (continuous_rieszConv hd j hδ0 hδ1 hg_int).aestronglyMeasurable.enorm
      _ = eLpNorm f (ENNReal.ofReal p) volume *
            eLpNorm (rieszConv j δ g) (ENNReal.ofReal q) volume := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                hf.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le,
            eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 ENNReal.ofReal_ne_top
                (continuous_rieszConv hd j hδ0 hδ1 hg_int).aestronglyMeasurable,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
            (ENNReal.ofReal (rieszLpConstLtTwo d q) * eLpNorm g (ENNReal.ofReal q) volume) :=
          mul_le_mul' le_rfl (rieszConv_strong_lp_lt_two hd j hδ0 hδ1 hq1 hq2 hg_int)
      _ = (ENNReal.ofReal (rieszLpConstLtTwo d q) * eLpNorm f (ENNReal.ofReal p) volume) *
            (ENNReal.ofReal (∫ x, ‖h x‖ ^ p)) ^ (1 / q) := by
          rw [hg_lq_eq]; ring
  set I : ℝ≥0∞ := ENNReal.ofReal (∫ x, ‖h x‖ ^ p)
  rw [hh_lp_eq]
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)]; exact zero_le
  have hI_ne_top : I ≠ ⊤ := ENNReal.ofReal_ne_top
  have hIq_ne0 : I ^ (1 / q) ≠ 0 := by
    rw [ne_eq, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h0, _⟩ | ⟨_, hn⟩)
    · exact hI0 h0
    · linarith [show (0 : ℝ) < 1 / q by dsimp [q]; positivity]
  have hIq_ne_top : I ^ (1 / q) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by dsimp [q]; positivity) hI_ne_top).ne
  have hfac : I = I ^ (1 / p) * I ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hI0 hI_ne_top,
      show 1 / p + 1 / q = 1 by dsimp [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring,
      ENNReal.rpow_one]
  conv_lhs at hmain => rw [hfac, mul_comm]
  conv_rhs at hmain => rw [mul_comm]
  exact (ENNReal.mul_le_mul_iff_right hIq_ne0 hIq_ne_top).mp hmain

/-- Unified strong-`(p, p)` constant `C(d, p)` for the `d`-dimensional Riesz transforms
across ALL `1 < p < ∞`. -/
def rieszLpConst (d : ℕ) (p : ℝ) : ℝ :=
  if p < 2 then rieszLpConstLtTwo d p
  else if p = 2 then 1
  else rieszLpConstLtTwo d (p / (p - 1))

lemma rieszLpConst_nonneg (d : ℕ) {p : ℝ} (hp1 : 1 < p) : 0 ≤ rieszLpConst d p := by
  unfold rieszLpConst
  split_ifs with hlt heq
  · exact rieszLpConstLtTwo_nonneg d hp1 hlt
  · exact zero_le_one
  · push Not at hlt
    have hp2 : 2 < p := lt_of_le_of_ne hlt (Ne.symm heq)
    exact rieszLpConstLtTwo_nonneg d ((one_lt_div (by linarith)).mpr (by linarith))
      ((div_lt_iff₀ (by linarith)).mpr (by linarith))

/-- **Unified uniform strong-`(p, p)` bound** for `rieszConv j δ` for ALL `d ≥ 1`,
ALL `1 < p < ∞`, ALL `0 < δ < 1`, and ALL `f ∈ L¹(ℝ^d, ℂ)`. -/
theorem rieszConv_strong_lp {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    eLpNorm (rieszConv j δ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rieszLpConst d p) * eLpNorm f (ENNReal.ofReal p) volume := by
  unfold rieszLpConst
  split_ifs with hlt heq
  · exact rieszConv_strong_lp_lt_two hd j hδ0 hδ1 hp1 hlt hf
  · subst heq
    simp only [ENNReal.ofReal_one, one_mul]
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (continuous_rieszConv hd j hδ0 hδ1 hf).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow (rieszConv_l2_le hd j hδ0 hδ1 hf) (by norm_num)
  · push Not at hlt
    exact rieszConv_strong_lp_gt_two hd j hδ0 hδ1 (lt_of_le_of_ne hlt (Ne.symm heq)) hf

/-- Pointwise Fourier-inversion formula for `rieszConv j δ f` on Schwartz functions. -/
lemma rieszConv_eq_fourierInv {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    rieszConv j δ f x =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        rieszSymbol j ξ * (rieszTruncWeight δ ‖ξ‖ : ℂ) * 𝓕 f ξ) x := by
  have hFi : Integrable (𝓕 (rieszConv j δ f)) volume := by
    have hfun : 𝓕 (rieszConv j δ f) = fun ξ ↦
        rieszSymbol j ξ * (rieszTruncWeight δ ‖ξ‖ : ℂ) * 𝓕 f ξ := funext fun ξ ↦ by
      rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
        fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]
    rw [hfun]
    refine Integrable.mono' (𝓕 f).integrable.norm ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_rieszConv hd j hδ0 hδ1 f.integrable)
        ).aestronglyMeasurable.congr (Eventually.of_forall fun ξ ↦ by
          change 𝓕 (rieszConv j δ f) ξ = _
          rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
            fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe])
    · rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
      calc ‖rieszSymbol j ξ‖ * rieszTruncWeight δ ‖ξ‖ * ‖𝓕 f ξ‖
          ≤ 1 * 1 * ‖𝓕 f ξ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (norm_rieszSymbol_le_one j ξ) (rieszTruncWeight_le_one hδ0 hδ1)
                (rieszTruncWeight_nonneg hδ0 hδ1) zero_le_one)
              (norm_nonneg _)
        _ = ‖𝓕 f ξ‖ := by ring
  have hinv := (continuous_rieszConv hd j hδ0 hδ1 f.integrable).fourierInv_fourier_eq
    (integrable_rieszConv hd j hδ0 hδ1 f.integrable) hFi
  have hx := congrFun hinv.symm x
  rw [hx]
  have heq : 𝓕 (rieszConv j δ f) = fun ξ ↦
      rieszSymbol j ξ * (rieszTruncWeight δ ‖ξ‖ : ℂ) * 𝓕 f ξ := funext fun ξ ↦ by
    rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
      fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]
  change 𝓕⁻ (𝓕 (rieszConv j δ f)) x = _
  rw [heq]

/-- Pointwise convergence `rieszConv j (k + 2)⁻¹ f x → rieszTransform j f x` for `f ∈ 𝓢(ℝ^d, ℂ)`. -/
lemma tendsto_rieszConv_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x) atTop (𝓝 (rieszTransform j f x)) := by
  have hfn : ∀ k : ℕ, rieszConv j (((k : ℝ) + 2)⁻¹) f x =
      ∫ ξ, Real.fourierChar (inner ℝ x ξ) •
        (rieszSymbol j ξ * (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) * 𝓕 f ξ) := fun k ↦ by
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [rieszConv_eq_fourierInv hd j hδ0 hδ1 f x, Real.fourierInv_eq]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [real_inner_comm ξ x])
  simp_rw [hfn]
  unfold rieszTransform
  rw [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖) ?_ (𝓕 f).integrable.norm ?_ ?_
  · intro k
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (inner ℝ x ξ) •
          (rieszSymbol j ξ * (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) * 𝓕 f ξ)) =
        fun ξ ↦ Real.fourierChar (inner ℝ x ξ) •
          𝓕 (rieszConv j (((k : ℝ) + 2)⁻¹) f) ξ := funext fun ξ ↦ by
      rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
        fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]
    rw [heq]
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)
      ).aestronglyMeasurable.smul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_rieszConv hd j hδ0 hδ1 f.integrable)
        ).aestronglyMeasurable
  · intro k
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Circle.norm_smul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
    calc ‖rieszSymbol j ξ‖ * rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ * ‖𝓕 f ξ‖
        ≤ 1 * 1 * ‖𝓕 f ξ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_rieszSymbol_le_one j ξ) (rieszTruncWeight_le_one hδ0 hδ1)
              (rieszTruncWeight_nonneg hδ0 hδ1) zero_le_one)
            (norm_nonneg _)
      _ = ‖𝓕 f ξ‖ := by ring
  · refine Eventually.of_forall fun ξ ↦ ?_
    by_cases hξ : ξ = 0
    · simp [hξ, rieszSymbol_zero]
    · have hw := tendsto_rieszTruncWeight (norm_pos_iff.mpr hξ)
      have hc : Tendsto (fun k : ℕ ↦ (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hw
      have h1 := ((hc.const_mul (rieszSymbol j ξ)).mul_const (𝓕 f ξ)).const_smul
        (Real.fourierChar (inner ℝ x ξ))
      have h1' : Tendsto (fun k : ℕ ↦
          Real.fourierChar (inner ℝ x ξ) •
            (rieszSymbol j ξ * (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) * 𝓕 f ξ))
          atTop (𝓝 (Real.fourierChar (inner ℝ x ξ) • (rieszSymbol j ξ * 𝓕 f ξ))) := by
        simpa only [mul_one] using h1
      simpa only [real_inner_comm x ξ] using h1'

/-- **Strong `L^p` boundedness of the Riesz transforms** (ALL `d ≥ 1`, ALL `1 < p < ∞`,
ALL `f ∈ 𝓢(ℝ^d, ℂ)`):
`eLpNorm (rieszTransform j f) (ENNReal.ofReal p) volume ≤ C(d, p) * ‖f‖_{L^p}`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem rieszTransform_strong_lp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (rieszTransform j f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rieszLpConst d p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hRm : AEStronglyMeasurable (rieszTransform j f) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (-(innerSL ℝ)).continuous₂ (integrable_rieszSymbol_mul_fourier j f)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hRm,
    ENNReal.toReal_ofReal hp_pos.le]
  have hfatou : ∫⁻ x, ‖rieszTransform j f x‖ₑ ^ p ≤
      ENNReal.ofReal (rieszLpConst d p ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
    have hlim : ∀ x, ‖rieszTransform j f x‖ₑ ^ p =
        liminf (fun k : ℕ ↦ ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x‖ₑ ^ p) atTop := fun x ↦ by
      have ht := (tendsto_rieszConv_schwartz hd j f x).enorm
      have hp_t : Tendsto (fun k : ℕ ↦ ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x‖ₑ ^ p)
          atTop (𝓝 (‖rieszTransform j f x‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp ht
      exact hp_t.liminf_eq.symm
    simp_rw [hlim]
    calc ∫⁻ x, liminf (fun k : ℕ ↦ ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x‖ₑ ^ p) atTop
        ≤ liminf (fun k : ℕ ↦ ∫⁻ x, ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x‖ₑ ^ p) atTop :=
          lintegral_liminf_le fun k ↦
            (continuous_rieszConv hd j (by positivity)
              (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
              f.integrable).measurable.enorm.pow_const p
      _ ≤ ENNReal.ofReal (rieszLpConst d p ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
          have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
          have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
            inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hbd := rieszConv_strong_lp hd j hδ0 hδ1 hp1 f.integrable
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                (continuous_rieszConv hd j hδ0 hδ1 f.integrable).aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                f.integrable.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le] at hbd
          have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (rieszLpConst_nonneg d hp1) hp_pos.le] at hpow
          exact hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        f.integrable.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ x, ‖rieszTransform j f x‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (rieszLpConst d p ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = ENNReal.ofReal (rieszLpConst d p) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (rieszLpConst_nonneg d hp1) _)
            (by positivity),
          ← Real.rpow_mul (rieszLpConst_nonneg d hp1),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Off-support Riesz singular-integral representation** for compactly supported Schwartz
functions: for every `x ∉ tsupport f`,
`rieszTransform j f x = ∫ y, (c_d * (x_j - y_j) / ‖x - y‖^{d+1}) * f y`.
Adapted from [stein1970]; differs from the cited statement in formalization scope. -/
@[main_result, cite stein1970 "Section 1.5, Covering and decomposition" (relation := adapted)]
theorem rieszTransform_eq_kernel_off_support {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf_cs : HasCompactSupport f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport f) :
    rieszTransform j f x = ∫ y, (rieszKernel j (x - y) : ℂ) * f y := by
  have hdist : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ tsupport f, r ≤ ‖x - y‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf_cs.isClosed.isOpen_compl x hx
    exact ⟨r, hr, fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt) hy⟩
  obtain ⟨r, hr, hsep⟩ := hdist
  have hdom_bd : ∀ y, ‖(rieszKernel j (x - y) : ℂ) * f y‖ ≤
      (rieszKernelConst d / r ^ d) * ‖f y‖ := fun y ↦ by
    by_cases hy : y ∈ tsupport f
    · have hxy : r ≤ ‖x - y‖ := hsep y hy
      have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hxy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      unfold rieszKernel
      rw [abs_mul, abs_of_pos (rieszKernelConst_pos d), abs_div,
        abs_of_pos (pow_pos hxy_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc rieszKernelConst d * (|(x - y).ofLp j| / ‖x - y‖ ^ (d + 1))
          ≤ rieszKernelConst d * (‖x - y‖ / ‖x - y‖ ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_ofLp_le_norm (x - y) j)
              (pow_pos hxy_pos _).le) (rieszKernelConst_pos d).le
        _ = rieszKernelConst d / ‖x - y‖ ^ d := by
            rw [pow_succ']; field_simp [hxy_pos.ne']
        _ ≤ rieszKernelConst d / r ^ d :=
            div_le_div_of_nonneg_left (rieszKernelConst_pos d).le (pow_pos hr d)
              (pow_le_pow_left₀ hr.le hxy d)
    · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [h0]
  have hlim_conv : Tendsto (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x)
      atTop (𝓝 (∫ y, (rieszKernel j (x - y) : ℂ) * f y)) := by
    unfold rieszConv
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (rieszKernelConst d / r ^ d) * ‖f y‖) ?_ (f.integrable.norm.const_mul _) ?_ ?_
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (Complex.continuous_ofReal.comp ((continuous_rieszKernelReg hd j hδ0 hδ1).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        f.integrable.aestronglyMeasurable
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hne : x - y ≠ 0 := fun h ↦ by
          have : 0 < ‖x - y‖ := lt_of_lt_of_le hr (hsep y hy)
          simp [h] at this
        calc ‖(rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y) : ℂ) * f y‖
            = |rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y)| * ‖f y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |rieszKernel j (x - y)| * ‖f y‖ :=
              mul_le_mul_of_nonneg_right (abs_rieszKernelReg_le_abs_rieszKernel j hδ0 hδ1 hne)
                (norm_nonneg _)
          _ = ‖(rieszKernel j (x - y) : ℂ) * f y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (rieszKernelConst d / r ^ d) * ‖f y‖ := hdom_bd y
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hne : x - y ≠ 0 := fun h ↦ hx ((sub_eq_zero.mp h) ▸ hy)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_rieszKernelReg j hne)).mul_const (f y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
  exact tendsto_nhds_unique (tendsto_rieszConv_schwartz hd j f x) hlim_conv

end StrongLpEstimates

section CalderonZygmundHessianLp

/-- **Calderón–Zygmund `L^p` Hessian Estimate (Gilbarg–Trudinger Theorem 9.9 / Corollary 9.10)**
for ALL `d ≥ 1`, ALL `1 < p < ∞`, ALL `i j : Fin d`, and ALL `u ∈ 𝓢(ℝ^d, ℂ)`:
`‖∂_i ∂_j u‖_{L^p} ≤ C(d, p)² ‖Δu‖_{L^p}` (zero proxy hypotheses!).
Adapted from [calderonzygmund1952]; differs from the cited statement in formalization scope. -/
@[main_result, cite calderonzygmund1952 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem calderon_zygmund_hessian_Lp {d : ℕ} (hd : 0 < d) (i j : Fin d) {p : ℝ} (hp1 : 1 < p)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (schwartzPartial i (schwartzPartial j u)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((rieszLpConst d p) ^ 2) *
        eLpNorm (schwartzLaplacian u) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  set g := schwartzLaplacian u
  have hconv_lim : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k : ℕ ↦
        rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x)
        atTop (𝓝 (-schwartzPartial i (schwartzPartial j u) x)) := fun x ↦ by
    have hstep : ∀ k : ℕ,
        rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x =
          ∫ ξ, Real.fourierChar (inner ℝ x ξ) •
            (-((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ) := fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hg1 : Integrable (rieszConv j (((k : ℝ) + 2)⁻¹) g) volume :=
        integrable_rieszConv hd j hδ0 hδ1 g.integrable
      have hF_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
          𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g)) ξ =
            -((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ := fun ξ ↦ by
        rw [fourier_rieszConv hd i hδ0 hδ1 hg1 ξ,
          fourier_rieszConv hd j hδ0 hδ1 g.integrable ξ,
          fourier_rieszKernelReg hd i hδ0 hδ1 ξ,
          fourier_rieszKernelReg hd j hδ0 hδ1 ξ]
        have hh := hessian_laplacian_fourier_eq i j u ξ
        rw [show 𝓕 (⇑g) ξ = (𝓕 (schwartzLaplacian u)) ξ from
          (congrFun (SchwartzMap.fourier_coe (schwartzLaplacian u)) ξ).symm, hh]
        ring
      have hFi : Integrable
          (𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g))) volume := by
        refine Integrable.mono' (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable.norm
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_rieszConv hd i hδ0 hδ1 hg1)
            ).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [hF_eq ξ, norm_mul, norm_neg, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
        have hw := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
        have hsq : rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ ^ 2 ≤ 1 := by
          nlinarith [rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1]
        exact mul_le_of_le_one_left (norm_nonneg _) hsq
      have hinv := (continuous_rieszConv hd i hδ0 hδ1 hg1).fourierInv_fourier_eq
        (integrable_rieszConv hd i hδ0 hδ1 hg1) hFi
      rw [← congrFun hinv x, Real.fourierInv_eq]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [real_inner_comm ξ x, hF_eq ξ])
    simp_rw [hstep]
    have htarget : -schwartzPartial i (schwartzPartial j u) x =
        ∫ ξ, Real.fourierChar (inner ℝ x ξ) •
          (-𝓕 (schwartzPartial i (schwartzPartial j u)) ξ) := by
      have hinv := (schwartzPartial i (schwartzPartial j u)).continuous.fourierInv_fourier_eq
        (schwartzPartial i (schwartzPartial j u)).integrable
        (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable
      rw [← congrFun hinv x, Real.fourierInv_eq, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        simp [SchwartzMap.fourier_coe, real_inner_comm ξ x, Circle.smul_def])
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖) ?_
      (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable.norm ?_ ?_
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hg1 : Integrable (rieszConv j (((k : ℝ) + 2)⁻¹) g) volume :=
        integrable_rieszConv hd j hδ0 hδ1 g.integrable
      have hF_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (inner ℝ x ξ) •
            (-((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ)) =
          fun ξ ↦ Real.fourierChar (inner ℝ x ξ) •
            𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g)) ξ :=
        funext fun ξ ↦ by
          rw [fourier_rieszConv hd i hδ0 hδ1 hg1 ξ,
            fourier_rieszConv hd j hδ0 hδ1 g.integrable ξ,
            fourier_rieszKernelReg hd i hδ0 hδ1 ξ,
            fourier_rieszKernelReg hd j hδ0 hδ1 ξ]
          have hh := hessian_laplacian_fourier_eq i j u ξ
          rw [show 𝓕 (⇑g) ξ = (𝓕 (schwartzLaplacian u)) ξ from
            (congrFun (SchwartzMap.fourier_coe (schwartzLaplacian u)) ξ).symm, hh]
          congr 1; ring
      rw [hF_eq]
      exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)
        ).aestronglyMeasurable.smul
        (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (integrable_rieszConv hd i hδ0 hδ1 hg1)).aestronglyMeasurable
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun ξ ↦ ?_
      rw [Circle.norm_smul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
      have hw := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
      have hsq : rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ ^ 2 ≤ 1 := by
        nlinarith [rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1]
      exact mul_le_of_le_one_left (norm_nonneg _) hsq
    · refine Eventually.of_forall fun ξ ↦ ?_
      by_cases hξ : ξ = 0
      · simp [hξ, fourier_schwartzPartial_two]
      · have hw := tendsto_rieszTruncWeight (norm_pos_iff.mpr hξ)
        have hc : Tendsto (fun k : ℕ ↦ -((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2))
            atTop (𝓝 (-1)) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).pow 2).neg
        have h1 := (hc.mul_const (𝓕 (schwartzPartial i (schwartzPartial j u)) ξ)).const_smul
          (Real.fourierChar (inner ℝ x ξ))
        simpa only [neg_one_mul] using h1
  have hfatou : ∫⁻ x, ‖schwartzPartial i (schwartzPartial j u) x‖ₑ ^ p ≤
      ENNReal.ofReal ((rieszLpConst d p ^ 2) ^ p) * ∫⁻ x, ‖g x‖ₑ ^ p := by
    have hlim : ∀ x, ‖schwartzPartial i (schwartzPartial j u) x‖ₑ ^ p =
        liminf (fun k : ℕ ↦
          ‖rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x‖ₑ ^ p) atTop :=
      fun x ↦ by
        have ht := (hconv_lim x).enorm
        rw [enorm_neg] at ht
        exact ((ENNReal.continuous_rpow_const.tendsto _).comp ht).liminf_eq.symm
    simp_rw [hlim]
    calc ∫⁻ x, liminf (fun k : ℕ ↦
            ‖rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x‖ₑ ^ p) atTop
        ≤ liminf (fun k : ℕ ↦ ∫⁻ x,
            ‖rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x‖ₑ ^ p) atTop :=
          lintegral_liminf_le fun k ↦ by
            have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
            have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
              inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
            exact (continuous_rieszConv hd i hδ0 hδ1
              (integrable_rieszConv hd j hδ0 hδ1 g.integrable)).measurable.enorm.pow_const p
      _ ≤ ENNReal.ofReal ((rieszLpConst d p ^ 2) ^ p) * ∫⁻ x, ‖g x‖ₑ ^ p := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
          have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
          have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
            inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hg1 := integrable_rieszConv hd j hδ0 hδ1 g.integrable
          have hbd : eLpNorm (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g))
              (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (rieszLpConst d p ^ 2) * eLpNorm g (ENNReal.ofReal p) volume := by
            calc eLpNorm (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g))
                    (ENNReal.ofReal p) volume
                ≤ ENNReal.ofReal (rieszLpConst d p) *
                    eLpNorm (rieszConv j (((k : ℝ) + 2)⁻¹) g) (ENNReal.ofReal p) volume :=
                  rieszConv_strong_lp hd i hδ0 hδ1 hp1 hg1
              _ ≤ ENNReal.ofReal (rieszLpConst d p) *
                    (ENNReal.ofReal (rieszLpConst d p) * eLpNorm g (ENNReal.ofReal p) volume) :=
                  mul_le_mul' le_rfl (rieszConv_strong_lp hd j hδ0 hδ1 hp1 g.integrable)
              _ = ENNReal.ofReal (rieszLpConst d p ^ 2) * eLpNorm g (ENNReal.ofReal p) volume := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (rieszLpConst_nonneg d hp1), ← sq]
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                (continuous_rieszConv hd i hδ0 hδ1 hg1).aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                g.integrable.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le] at hbd
          have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp_pos.le] at hpow
          exact hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (schwartzPartial i (schwartzPartial j u)).integrable.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        g.integrable.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ x, ‖schwartzPartial i (schwartzPartial j u) x‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal ((rieszLpConst d p ^ 2) ^ p) * ∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = ENNReal.ofReal (rieszLpConst d p ^ 2) * (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (by positivity),
          ← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Real-valued **Calderón–Zygmund `L^p` Hessian Estimate** on `𝓢(ℝ^d, ℝ)` (`∀ d ≥ 1`,
`∀ 1 < p < ∞`).
Adapted from [calderonzygmund1952]; differs from the cited statement in formalization scope. -/
@[main_result, cite calderonzygmund1952 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem calderon_zygmund_hessian_Lp_real {d : ℕ} (hd : 0 < d) (i j : Fin d) {p : ℝ} (hp1 : 1 < p)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    eLpNorm (schwartzPartialReal i (schwartzPartialReal j u)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((rieszLpConst d p) ^ 2) *
        eLpNorm (schwartzLaplacianReal u) (ENNReal.ofReal p) volume := by
  have h := calderon_zygmund_hessian_Lp hd i j hp1 (schwartzOfReal u)
  rw [schwartzPartial_ofReal, schwartzPartial_ofReal, schwartzLaplacian_ofReal] at h
  have he : ∀ v : 𝓢(EuclideanSpace ℝ (Fin d), ℝ),
      eLpNorm (schwartzOfReal v) (ENNReal.ofReal p) volume =
        eLpNorm v (ENNReal.ofReal p) volume := fun v ↦ by
    have hp_pos : 0 < p := by linarith
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (schwartzOfReal v).integrable.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          v.integrable.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_
    congr 1; rw [← ofReal_norm, ← ofReal_norm, schwartzOfReal_apply, Complex.norm_real]
  rwa [he, he] at h

/-- **Sharpness at `p = ∞`**: no constant `C : ℝ` can satisfy
`‖∂₀ ∂₁ u‖_{L^∞} ≤ C ‖Δu‖_{L^∞}` for all `u ∈ 𝓢(ℝ², ℝ)`, witnessed by
`u_ε(x) = -½ x₀ x₁ log(‖x‖² + ε²) χ(x)` with a smooth bump `χ ≡ 1` on `B(0, 1)` and `0` outside
`B(0, 2)` (uniformly bounded `‖Δ u_ε‖_{L^∞}`, while `|∂₀ ∂₁ u_ε(0)| = -log ε → ∞`).
Adapted from [calderonzygmund1952]; differs from the cited statement in formalization scope. -/
@[main_result, cite calderonzygmund1952 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem calderon_zygmund_hessian_Linfty_fails :
    ∀ C : ℝ, ∃ u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      eLpNorm (schwartzLaplacianReal u) ⊤ volume < ⊤ ∧
      ENNReal.ofReal C * eLpNorm (schwartzLaplacianReal u) ⊤ volume <
        eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume := by
  let E := EuclideanSpace ℝ (Fin 2)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hχ_c : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  have hχ_cs : HasCompactSupport χ := χ.hasCompactSupport
  let χS : 𝓢(E, ℝ) := hχ_cs.toSchwartzMap hχ_c
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    χS.continuous.continuousOn
  obtain ⟨B10, hB10⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (schwartzPartialReal 0 χS).continuous.continuousOn
  obtain ⟨B11, hB11⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (schwartzPartialReal 1 χS).continuous.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (schwartzLaplacianReal χS).continuous.continuousOn
  set M_χ : ℝ := max (max (max B0 1) (max B2 0)) (max (max B10 0) (max B11 0))
  have hMχ_ge1 : 1 ≤ M_χ := le_trans (le_max_right B0 1)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMχ_nn : 0 ≤ M_χ := le_trans zero_le_one hMχ_ge1
  have hχ_bd : ∀ x : E, |χS x| ≤ M_χ := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 2
    · have hb : |χS x| ≤ B0 := by
        simpa [Real.norm_eq_abs] using hB0 x (by rwa [Metric.mem_closedBall, dist_zero_right])
      exact hb.trans (le_trans (le_max_left B0 1) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · push Not at hx
      have h0 : χS x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
      rw [h0, abs_zero]; exact hMχ_nn
  have hχ1_bd : ∀ k : Fin 2, ∀ x : E, |schwartzPartialReal k χS x| ≤ M_χ := fun k x ↦ by
    by_cases hx : ‖x‖ ≤ 2
    · fin_cases k
      · have hb : |schwartzPartialReal 0 χS x| ≤ B10 := by
          simpa [Real.norm_eq_abs] using hB10 x (by rwa [Metric.mem_closedBall, dist_zero_right])
        exact hb.trans (le_trans (le_max_left B10 0)
          (le_trans (le_max_left _ _) (le_max_right _ _)))
      · have hb : |schwartzPartialReal 1 χS x| ≤ B11 := by
          simpa [Real.norm_eq_abs] using hB11 x (by rwa [Metric.mem_closedBall, dist_zero_right])
        exact hb.trans (le_trans (le_max_left B11 0)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
    · push Not at hx
      have hχ_ev : (χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
      have h0 : schwartzPartialReal k χS x = 0 := by
        change fderiv ℝ (χS : E → ℝ) x (stdBasis 2 k) = 0
        rw [hχ_ev.fderiv_eq, fderiv_const_apply]; simp
      rw [h0, abs_zero]; exact hMχ_nn
  have hχ2_bd : ∀ x : E, |schwartzLaplacianReal χS x| ≤ M_χ := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 2
    · have hb : |schwartzLaplacianReal χS x| ≤ B2 := by
        simpa [Real.norm_eq_abs] using hB2 x (by rwa [Metric.mem_closedBall, dist_zero_right])
      exact hb.trans (le_trans (le_max_left B2 0) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · push Not at hx
      have hχ_ev : (χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
      have h0 : schwartzLaplacianReal χS x = 0 := by
        unfold schwartzLaplacianReal; rw [schwartz_sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hpk_ev : (schwartzPartialReal k χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hχ_ev] with y hy
          change fderiv ℝ (χS : E → ℝ) y (stdBasis 2 k) = 0
          rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
        change fderiv ℝ (schwartzPartialReal k χS : E → ℝ) x (stdBasis 2 k) = 0
        rw [hpk_ev.fderiv_eq, fderiv_const_apply]; simp
      rw [h0, abs_zero]; exact hMχ_nn
  set M : ℝ := (3 + 4 * (Real.log 5 + 8) + 2 * Real.log 5) * M_χ
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith) hMχ_nn
  intro C
  set ε : ℝ := Real.exp (-(max C 0 * M + 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_max_right C 0])
  let f : E → ℝ := fun x ↦ -(1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1 * Real.log (‖x‖ ^ 2 + ε ^ 2)
  have hcoord_fd : ∀ (k : Fin 2) (x : E),
      HasFDerivAt (fun y : E ↦ y.ofLp k) (innerSL ℝ (stdBasis 2 k)) x := fun k x ↦
    ((innerSL ℝ (stdBasis 2 k)).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis])
  have hden_pos : ∀ x : E, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x ↦ by positivity
  have hlog_fd : ∀ x : E,
      HasFDerivAt (fun y : E ↦ Real.log (‖y‖ ^ 2 + ε ^ 2))
        ((2 / (‖x‖ ^ 2 + ε ^ 2)) • innerSL ℝ x) x := fun x ↦ by
    have hns : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      refine (((hasFDerivAt_id x).norm_sq).add_const (ε ^ 2)).congr_fderiv ?_
      ext v; simp
    refine (hns.log (hden_pos x).ne').congr_fderiv ?_
    ext v; simp [smul_apply, innerSL_apply_apply]; ring
  have hf_diff : ∀ x : E, DifferentiableAt ℝ f x := fun x ↦
    ((((hcoord_fd 0 x).const_mul (-(1 / 2 : ℝ))).mul (hcoord_fd 1 x)).mul
      (hlog_fd x)).differentiableAt
  have hf_p0 : ∀ x : E, fderiv ℝ f x (stdBasis 2 0) =
      -(1 / 2 : ℝ) * x.ofLp 1 * Real.log (‖x‖ ^ 2 + ε ^ 2) -
        x.ofLp 0 ^ 2 * x.ofLp 1 / (‖x‖ ^ 2 + ε ^ 2) := fun x ↦ by
    have h : HasFDerivAt f _ x :=
      ((((hcoord_fd 0 x).const_mul (-(1 / 2 : ℝ))).mul (hcoord_fd 1 x)).mul (hlog_fd x)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.fderiv]
    have hi00 : inner ℝ (stdBasis 2 0) (stdBasis 2 0) = 1 := by rw [inner_stdBasis]; simp [stdBasis]
    have hi10 : inner ℝ (stdBasis 2 1) (stdBasis 2 0) = 0 := by rw [inner_stdBasis]; simp [stdBasis]
    have hix0 : inner ℝ x (stdBasis 2 0) = x.ofLp 0 := inner_stdBasis x 0
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hi00, hi10, hix0,
      Pi.mul_apply]
    field_simp [(hden_pos x).ne']; ring
  have hf_p1 : ∀ x : E, fderiv ℝ f x (stdBasis 2 1) =
      -(1 / 2 : ℝ) * x.ofLp 0 * Real.log (‖x‖ ^ 2 + ε ^ 2) -
        x.ofLp 0 * x.ofLp 1 ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := fun x ↦ by
    have h : HasFDerivAt f _ x :=
      ((((hcoord_fd 0 x).const_mul (-(1 / 2 : ℝ))).mul (hcoord_fd 1 x)).mul (hlog_fd x)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.fderiv]
    have hi01 : inner ℝ (stdBasis 2 0) (stdBasis 2 1) = 0 := by rw [inner_stdBasis]; simp [stdBasis]
    have hi11 : inner ℝ (stdBasis 2 1) (stdBasis 2 1) = 1 := by rw [inner_stdBasis]; simp [stdBasis]
    have hix1 : inner ℝ x (stdBasis 2 1) = x.ofLp 1 := inner_stdBasis x 1
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hi01, hi11, hix1,
      Pi.mul_apply]
    field_simp [(hden_pos x).ne']; ring
  have hf_p00 : ∀ x : E, fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 0)) x (stdBasis 2 0) =
      -(3 * x.ofLp 0 * x.ofLp 1 * (‖x‖ ^ 2 + ε ^ 2) - 2 * x.ofLp 0 ^ 3 * x.ofLp 1) /
        (‖x‖ ^ 2 + ε ^ 2) ^ 2 := fun x ↦ by
    have heq : (fun y : E ↦ fderiv ℝ f y (stdBasis 2 0)) =
        fun y ↦ -(1 / 2 : ℝ) * y.ofLp 1 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 ^ 2 * y.ofLp 1 / (‖y‖ ^ 2 + ε ^ 2) := funext hf_p0
    rw [heq]
    have hns : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      refine (((hasFDerivAt_id x).norm_sq).add_const (ε ^ 2)).congr_fderiv ?_
      ext v; simp
    have ht1 := ((hcoord_fd 1 x).const_mul (-(1 / 2 : ℝ))).mul (hlog_fd x)
    have hnum := ((hcoord_fd 0 x).pow 2).mul (hcoord_fd 1 x)
    have ht2 := (hnum.mul ((hasDerivAt_inv (hden_pos x).ne').comp_hasFDerivAt x hns)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
    have hsub_fd : HasFDerivAt
        (fun y : E ↦ -(1 / 2 : ℝ) * y.ofLp 1 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 ^ 2 * y.ofLp 1 / (‖y‖ ^ 2 + ε ^ 2)) _ x :=
      (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hsub_fd.fderiv]
    have hi00 : inner ℝ (stdBasis 2 0) (stdBasis 2 0) = 1 := by rw [inner_stdBasis]; simp [stdBasis]
    have hi10 : inner ℝ (stdBasis 2 1) (stdBasis 2 0) = 0 := by rw [inner_stdBasis]; simp [stdBasis]
    have hix0 : inner ℝ x (stdBasis 2 0) = x.ofLp 0 := inner_stdBasis x 0
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      hi00, hi10, hix0, Function.comp_apply, Pi.mul_apply]
    field_simp [(hden_pos x).ne']; ring
  have hf_p11 : ∀ x : E, fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 1)) x (stdBasis 2 1) =
      -(3 * x.ofLp 0 * x.ofLp 1 * (‖x‖ ^ 2 + ε ^ 2) - 2 * x.ofLp 0 * x.ofLp 1 ^ 3) /
        (‖x‖ ^ 2 + ε ^ 2) ^ 2 := fun x ↦ by
    have heq : (fun y : E ↦ fderiv ℝ f y (stdBasis 2 1)) =
        fun y ↦ -(1 / 2 : ℝ) * y.ofLp 0 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 * y.ofLp 1 ^ 2 / (‖y‖ ^ 2 + ε ^ 2) := funext hf_p1
    rw [heq]
    have hns : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      refine (((hasFDerivAt_id x).norm_sq).add_const (ε ^ 2)).congr_fderiv ?_
      ext v; simp
    have ht1 := ((hcoord_fd 0 x).const_mul (-(1 / 2 : ℝ))).mul (hlog_fd x)
    have hnum := (hcoord_fd 0 x).mul ((hcoord_fd 1 x).pow 2)
    have ht2 := (hnum.mul ((hasDerivAt_inv (hden_pos x).ne').comp_hasFDerivAt x hns)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
    have hsub_fd : HasFDerivAt
        (fun y : E ↦ -(1 / 2 : ℝ) * y.ofLp 0 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 * y.ofLp 1 ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) _ x :=
      (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hsub_fd.fderiv]
    have hi01 : inner ℝ (stdBasis 2 0) (stdBasis 2 1) = 0 := by rw [inner_stdBasis]; simp [stdBasis]
    have hi11 : inner ℝ (stdBasis 2 1) (stdBasis 2 1) = 1 := by rw [inner_stdBasis]; simp [stdBasis]
    have hix1 : inner ℝ x (stdBasis 2 1) = x.ofLp 1 := inner_stdBasis x 1
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      hi01, hi11, hix1, Function.comp_apply, Pi.mul_apply]
    field_simp [(hden_pos x).ne']; ring
  have hf_Δ_bd : ∀ x : E,
      |fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 0)) x (stdBasis 2 0) +
       fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 1)) x (stdBasis 2 1)| ≤ 3 := fun x ↦ by
    rw [hf_p00 x, hf_p11 x]
    have hns : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hsum : -(3 * x.ofLp 0 * x.ofLp 1 * (‖x‖ ^ 2 + ε ^ 2) - 2 * x.ofLp 0 ^ 3 * x.ofLp 1) /
          (‖x‖ ^ 2 + ε ^ 2) ^ 2 +
        -(3 * x.ofLp 0 * x.ofLp 1 * (‖x‖ ^ 2 + ε ^ 2) - 2 * x.ofLp 0 * x.ofLp 1 ^ 3) /
          (‖x‖ ^ 2 + ε ^ 2) ^ 2 =
        -(4 * x.ofLp 0 * x.ofLp 1 * ‖x‖ ^ 2 + 6 * x.ofLp 0 * x.ofLp 1 * ε ^ 2) /
          (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
      rw [hns]; field_simp [(hden_pos x).ne']; ring
    rw [hsum, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (hden_pos x)),
      div_le_iff₀ (sq_pos_of_pos (hden_pos x))]
    have hxy : 2 * |x.ofLp 0 * x.ofLp 1| ≤ ‖x‖ ^ 2 := by
      rw [hns, abs_mul]; nlinarith [sq_nonneg (|x.ofLp 0| - |x.ofLp 1|),
        sq_abs (x.ofLp 0), sq_abs (x.ofLp 1)]
    calc |4 * x.ofLp 0 * x.ofLp 1 * ‖x‖ ^ 2 + 6 * x.ofLp 0 * x.ofLp 1 * ε ^ 2|
        ≤ |4 * x.ofLp 0 * x.ofLp 1 * ‖x‖ ^ 2| + |6 * x.ofLp 0 * x.ofLp 1 * ε ^ 2| := abs_add_le _ _
      _ = 2 * (2 * |x.ofLp 0 * x.ofLp 1|) * ‖x‖ ^ 2 +
            3 * (2 * |x.ofLp 0 * x.ofLp 1|) * ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_nonneg (sq_nonneg ‖x‖), abs_of_pos (sq_pos_of_pos hε_pos)]
          ring
      _ ≤ 2 * ‖x‖ ^ 2 * ‖x‖ ^ 2 + 3 * ‖x‖ ^ 2 * ε ^ 2 := by
          nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
      _ ≤ 3 * (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
          nlinarith [sq_nonneg ‖x‖, sq_nonneg ε, sq_nonneg (‖x‖ ^ 2), sq_nonneg (ε ^ 2)]
  have hf_c : ContDiff ℝ (⊤ : ℕ∞) f := by
    have heq : f = fun x : E ↦ -(1 / 2 : ℝ) * innerSL ℝ (stdBasis 2 0) x *
        innerSL ℝ (stdBasis 2 1) x * Real.log (‖x‖ ^ 2 + ε ^ 2) := funext fun x ↦ by
      simp [f, innerSL_apply_apply, real_inner_comm, inner_stdBasis]
    rw [heq]
    refine ((contDiff_const.mul (innerSL ℝ (stdBasis 2 0)).contDiff).mul
      (innerSL ℝ (stdBasis 2 1)).contDiff).mul ?_
    exact ((contDiff_norm_sq ℝ).add contDiff_const).log fun x ↦ (hden_pos x).ne'
  let u_fn : E → ℝ := fun x ↦ f x * χ x
  have hu_cs : HasCompactSupport u_fn := hχ_cs.mul_left
  have hu_c : ContDiff ℝ (⊤ : ℕ∞) u_fn := hf_c.mul hχ_c
  let u : 𝓢(E, ℝ) := hu_cs.toSchwartzMap hu_c
  have hu_prod_Δ : ∀ x : E, schwartzLaplacianReal u x =
      (fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 0)) x (stdBasis 2 0) +
       fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 1)) x (stdBasis 2 1)) * χS x +
      2 * (fderiv ℝ f x (stdBasis 2 0) * schwartzPartialReal 0 χS x +
           fderiv ℝ f x (stdBasis 2 1) * schwartzPartialReal 1 χS x) +
      f x * schwartzLaplacianReal χS x := fun x ↦ by
    have hfp : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 k)) x := fun k ↦ by
      have hfd1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ fderiv ℝ f y (stdBasis 2 k)) :=
        ((hf_c.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const)
      exact hfd1.differentiable (by simp) x
    have hup : ∀ (k : Fin 2) (y : E), schwartzPartialReal k u y =
        fderiv ℝ f y (stdBasis 2 k) * χS y + f y * schwartzPartialReal k χS y := fun k y ↦ by
      change fderiv ℝ (fun z ↦ f z * χS z) y (stdBasis 2 k) = _
      have h : HasFDerivAt (fun z : E ↦ f z * χS z) _ y :=
        ((hf_diff y).hasFDerivAt.mul (χS.differentiableAt (x := y)).hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [h.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change f y * schwartzPartialReal k χS y + χS y * fderiv ℝ f y (stdBasis 2 k) = _
      ring
    have hupp : ∀ k : Fin 2, schwartzPartialReal k (schwartzPartialReal k u) x =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 k)) x (stdBasis 2 k) * χS x +
        2 * (fderiv ℝ f x (stdBasis 2 k) * schwartzPartialReal k χS x) +
        f x * schwartzPartialReal k (schwartzPartialReal k χS) x := fun k ↦ by
      change fderiv ℝ (schwartzPartialReal k u : E → ℝ) x (stdBasis 2 k) = _
      rw [show (schwartzPartialReal k u : E → ℝ) = fun y ↦
        fderiv ℝ f y (stdBasis 2 k) * χS y + f y * schwartzPartialReal k χS y from funext (hup k)]
      have h1 := (hfp k).hasFDerivAt.mul (χS.differentiableAt (x := x)).hasFDerivAt
      have h2 := (hf_diff x).hasFDerivAt.mul
        ((schwartzPartialReal k χS).differentiableAt (x := x)).hasFDerivAt
      have hadd_fd : HasFDerivAt (fun y : E ↦
          fderiv ℝ f y (stdBasis 2 k) * χS y + f y * schwartzPartialReal k χS y) _ x :=
        (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hadd_fd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change fderiv ℝ f x (stdBasis 2 k) * schwartzPartialReal k χS x +
        χS x * fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 k)) x (stdBasis 2 k) +
        (f x * schwartzPartialReal k (schwartzPartialReal k χS) x +
         schwartzPartialReal k χS x * fderiv ℝ f x (stdBasis 2 k)) = _
      ring
    unfold schwartzLaplacianReal
    rw [schwartz_sum_apply, Fin.sum_univ_two, hupp 0, hupp 1,
      show (∑ k : Fin 2, schwartzPartialReal k (schwartzPartialReal k χS)) x =
        schwartzPartialReal 0 (schwartzPartialReal 0 χS) x +
        schwartzPartialReal 1 (schwartzPartialReal 1 χS) x by
          rw [schwartz_sum_apply, Fin.sum_univ_two]]
    ring
  have hΔ_bd_pt : ∀ x : E, |schwartzLaplacianReal u x| ≤ M := fun x ↦ by
    by_cases h1 : ‖x‖ < 1
    · have hχ_ev : (χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        have hxb : x ∈ Metric.ball (0 : E) 1 := by rwa [Metric.mem_ball, dist_zero_right]
        filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
        exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hχ1x : χS x = 1 := hχ_ev.eq_of_nhds
      have hχp : ∀ k : Fin 2, schwartzPartialReal k χS x = 0 := fun k ↦ by
        change fderiv ℝ (χS : E → ℝ) x (stdBasis 2 k) = 0
        rw [hχ_ev.fderiv_eq, fderiv_const_apply]; simp
      have hχΔ : schwartzLaplacianReal χS x = 0 := by
        unfold schwartzLaplacianReal; rw [schwartz_sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hpk_ev : (schwartzPartialReal k χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hχ_ev] with y hy
          change fderiv ℝ (χS : E → ℝ) y (stdBasis 2 k) = 0
          rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
        change fderiv ℝ (schwartzPartialReal k χS : E → ℝ) x (stdBasis 2 k) = 0
        rw [hpk_ev.fderiv_eq, fderiv_const_apply]; simp
      rw [hu_prod_Δ x, hχ1x, hχp 0, hχp 1, hχΔ]
      simp only [mul_one, mul_zero, add_zero]
      exact (hf_Δ_bd x).trans (by nlinarith)
    · by_cases h2 : 2 < ‖x‖
      · have hχ_ev : (χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with y hy
          exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
        have hχ0x : χS x = 0 := hχ_ev.eq_of_nhds
        have hχp : ∀ k : Fin 2, schwartzPartialReal k χS x = 0 := fun k ↦ by
          change fderiv ℝ (χS : E → ℝ) x (stdBasis 2 k) = 0
          rw [hχ_ev.fderiv_eq, fderiv_const_apply]; simp
        have hχΔ : schwartzLaplacianReal χS x = 0 := by
          unfold schwartzLaplacianReal; rw [schwartz_sum_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hpk_ev : (schwartzPartialReal k χS : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [eventually_eventually_nhds.mpr hχ_ev] with y hy
            change fderiv ℝ (χS : E → ℝ) y (stdBasis 2 k) = 0
            rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
          change fderiv ℝ (schwartzPartialReal k χS : E → ℝ) x (stdBasis 2 k) = 0
          rw [hpk_ev.fderiv_eq, fderiv_const_apply]; simp
        rw [hu_prod_Δ x, hχ0x, hχp 0, hχp 1, hχΔ]
        simp only [mul_zero, add_zero, abs_zero]; exact hM_nn
      · push Not at h1 h2
        have hx0 : |x.ofLp 0| ≤ 2 := (abs_ofLp_le_norm x 0).trans h2
        have hx1 : |x.ofLp 1| ≤ 2 := (abs_ofLp_le_norm x 1).trans h2
        have hden_lo : 1 ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
        have hden_hi : ‖x‖ ^ 2 + ε ^ 2 ≤ 5 := by nlinarith [sq_nonneg ε]
        have hlog_bd : |Real.log (‖x‖ ^ 2 + ε ^ 2)| ≤ Real.log 5 := by
          rw [abs_of_nonneg (Real.log_nonneg hden_lo)]
          exact Real.log_le_log (by linarith) hden_hi
        have hf_bd : |f x| ≤ 2 * Real.log 5 := by
          dsimp only [f]
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          calc 1 / 2 * |x.ofLp 0| * |x.ofLp 1| * |Real.log (‖x‖ ^ 2 + ε ^ 2)|
              ≤ 1 / 2 * 2 * 2 * Real.log 5 := by gcongr
            _ = 2 * Real.log 5 := by ring
        have hfp0_bd : |fderiv ℝ f x (stdBasis 2 0)| ≤ Real.log 5 + 8 := by
          rw [hf_p0 x]
          calc |-(1 / 2 : ℝ) * x.ofLp 1 * Real.log (‖x‖ ^ 2 + ε ^ 2) -
                  x.ofLp 0 ^ 2 * x.ofLp 1 / (‖x‖ ^ 2 + ε ^ 2)|
              ≤ |-(1 / 2 : ℝ) * x.ofLp 1 * Real.log (‖x‖ ^ 2 + ε ^ 2)| +
                  |x.ofLp 0 ^ 2 * x.ofLp 1 / (‖x‖ ^ 2 + ε ^ 2)| := abs_sub _ _
            _ = 1 / 2 * |x.ofLp 1| * |Real.log (‖x‖ ^ 2 + ε ^ 2)| +
                  |x.ofLp 0| ^ 2 * |x.ofLp 1| / (‖x‖ ^ 2 + ε ^ 2) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                  abs_div, abs_mul, abs_pow, abs_of_pos (hden_pos x)]
            _ ≤ 1 / 2 * 2 * Real.log 5 + 2 ^ 2 * 2 / 1 := by
                gcongr
            _ = Real.log 5 + 8 := by norm_num
        have hfp1_bd : |fderiv ℝ f x (stdBasis 2 1)| ≤ Real.log 5 + 8 := by
          rw [hf_p1 x]
          calc |-(1 / 2 : ℝ) * x.ofLp 0 * Real.log (‖x‖ ^ 2 + ε ^ 2) -
                  x.ofLp 0 * x.ofLp 1 ^ 2 / (‖x‖ ^ 2 + ε ^ 2)|
              ≤ |-(1 / 2 : ℝ) * x.ofLp 0 * Real.log (‖x‖ ^ 2 + ε ^ 2)| +
                  |x.ofLp 0 * x.ofLp 1 ^ 2 / (‖x‖ ^ 2 + ε ^ 2)| := abs_sub _ _
            _ = 1 / 2 * |x.ofLp 0| * |Real.log (‖x‖ ^ 2 + ε ^ 2)| +
                  |x.ofLp 0| * |x.ofLp 1| ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                  abs_div, abs_mul, abs_pow, abs_of_pos (hden_pos x)]
            _ ≤ 1 / 2 * 2 * Real.log 5 + 2 * 2 ^ 2 / 1 := by
                gcongr
            _ = Real.log 5 + 8 := by norm_num
        rw [hu_prod_Δ x]
        calc |(fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 0)) x (stdBasis 2 0) +
                fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 1)) x (stdBasis 2 1)) * χS x +
              2 * (fderiv ℝ f x (stdBasis 2 0) * schwartzPartialReal 0 χS x +
                   fderiv ℝ f x (stdBasis 2 1) * schwartzPartialReal 1 χS x) +
              f x * schwartzLaplacianReal χS x|
            ≤ |(fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 0)) x (stdBasis 2 0) +
                fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis 2 1)) x (stdBasis 2 1)) * χS x| +
              |2 * (fderiv ℝ f x (stdBasis 2 0) * schwartzPartialReal 0 χS x +
                    fderiv ℝ f x (stdBasis 2 1) * schwartzPartialReal 1 χS x)| +
              |f x * schwartzLaplacianReal χS x| := by
                exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 3 * M_χ + 2 * ((Real.log 5 + 8) * M_χ + (Real.log 5 + 8) * M_χ) +
                2 * Real.log 5 * M_χ := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · rw [abs_mul]; exact mul_le_mul (hf_Δ_bd x) (hχ_bd x) (abs_nonneg _) (by norm_num)
              · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
                  (by norm_num)
                · rw [abs_mul]; exact mul_le_mul hfp0_bd (hχ1_bd 0 x) (abs_nonneg _) (by linarith)
                · rw [abs_mul]; exact mul_le_mul hfp1_bd (hχ1_bd 1 x) (abs_nonneg _) (by linarith)
              · rw [abs_mul]; exact mul_le_mul hf_bd (hχ2_bd x) (abs_nonneg _) (by linarith)
          _ = M := by dsimp [M]; ring
  have hΔ_bd : eLpNorm (schwartzLaplacianReal u) ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (schwartzLaplacianReal u).continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hΔ_bd_pt x)
  refine ⟨u, lt_of_le_of_lt hΔ_bd ENNReal.ofReal_lt_top, ?_⟩
  have hval : schwartzPartialReal 0 (schwartzPartialReal 1 u) 0 = -Real.log ε := by
    have hχ_ev : ∀ᶠ y : E in 𝓝 0, χ y = 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (x := (0 : E)) zero_lt_one)] with y hy
      exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hu_ev : (u : E → ℝ) =ᶠ[𝓝 0] f := by
      filter_upwards [hχ_ev] with y hy; change f y * χ y = f y; rw [hy, mul_one]
    have hp1_ev : (schwartzPartialReal 1 u : E → ℝ) =ᶠ[𝓝 0]
        fun y ↦ -(1 / 2 : ℝ) * y.ofLp 0 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 * y.ofLp 1 ^ 2 / (‖y‖ ^ 2 + ε ^ 2) := by
      filter_upwards [eventually_eventually_nhds.mpr hu_ev] with y hy
      change fderiv ℝ (u : E → ℝ) y (stdBasis 2 1) = _
      rw [Filter.EventuallyEq.fderiv_eq hy, hf_p1 y]
    change fderiv ℝ (schwartzPartialReal 1 u : E → ℝ) 0 (stdBasis 2 0) = -Real.log ε
    rw [hp1_ev.fderiv_eq]
    have hns0 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ (0 : E)) 0 := by
      refine (((hasFDerivAt_id (0 : E)).norm_sq).add_const (ε ^ 2)).congr_fderiv ?_
      ext v; simp
    have ht1 := ((hcoord_fd 0 0).const_mul (-(1 / 2 : ℝ))).mul (hlog_fd 0)
    have hnum := (hcoord_fd 0 0).mul ((hcoord_fd 1 0).pow 2)
    have ht2 := (hnum.mul ((hasDerivAt_inv (hden_pos 0).ne').comp_hasFDerivAt 0 hns0)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
    have hsub_fd : HasFDerivAt
        (fun y : E ↦ -(1 / 2 : ℝ) * y.ofLp 0 * Real.log (‖y‖ ^ 2 + ε ^ 2) -
          y.ofLp 0 * y.ofLp 1 ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) _ 0 :=
      (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hsub_fd.fderiv]
    have hi00 : inner ℝ (stdBasis 2 0) (stdBasis 2 0) = 1 := by rw [inner_stdBasis]; simp [stdBasis]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      hi00, norm_zero, sq, mul_zero, zero_add, inner_zero_left, PiLp.zero_apply, Pi.mul_apply]
    rw [show ε * ε = ε ^ 2 by ring, Real.log_pow]; norm_num; ring
  have hlt : C * M < -Real.log ε := by
    dsimp [ε]; rw [Real.log_exp]; nlinarith [le_max_left C 0, le_max_right C 0]
  have hge : ENNReal.ofReal (-Real.log ε) ≤
      eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume := by
    have hpos_val : 0 < -Real.log ε := by
      dsimp [ε]; rw [Real.log_exp]; nlinarith [le_max_right C 0]
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have hηr : 0 < (η : ℝ) := by exact_mod_cast hη
    set a : ℝ := max (-Real.log ε - (η : ℝ) / 2) 0
    have hle_a : ENNReal.ofReal a ≤
        eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume := by
      have ha_lt : a < |-Real.log ε| := by
        rw [abs_of_pos hpos_val]
        dsimp only [a]
        by_cases hcase : 0 ≤ -Real.log ε - (η : ℝ) / 2
        · rw [max_eq_left hcase]; linarith
        · push Not at hcase; rw [max_eq_right hcase.le]; exact hpos_val
      have hopen : IsOpen {x : E | ENNReal.ofReal a <
          ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ} :=
        isOpen_lt continuous_const
          (schwartzPartialReal 0 (schwartzPartialReal 1 u)).continuous.enorm
      have hmem : (0 : E) ∈ {x : E | ENNReal.ofReal a <
          ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ} := by
        simp only [mem_ofPred_eq, hval, ← ofReal_norm, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hpos_val.ne')).mpr ha_lt
      have hvol_pos : 0 < volume {x : E | ENNReal.ofReal a <
          ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ} :=
        hopen.measure_pos volume ⟨0, hmem⟩
      by_contra hlt_e
      push Not at hlt_e
      have hae : ∀ᵐ x ∂volume, ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ ≤
          ENNReal.ofReal a := by
        have := ae_le_eLpNormEssSup
          (f := (schwartzPartialReal 0 (schwartzPartialReal 1 u) : E → ℝ)) (μ := volume)
        filter_upwards [this] with x hx
        exact hx.trans (by
          rw [eLpNorm_exponent_top
            (schwartzPartialReal 0 (schwartzPartialReal 1 u)).continuous.aestronglyMeasurable]
            at hlt_e
          exact hlt_e.le)
      have hnull : volume {x : E | ENNReal.ofReal a <
          ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ} = 0 := by
        rw [show {x : E | ENNReal.ofReal a <
            ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ} =
            {x : E | ¬ ‖schwartzPartialReal 0 (schwartzPartialReal 1 u) x‖ₑ ≤ ENNReal.ofReal a} by
          ext x; simp [not_le]]
        exact ae_iff.mp hae
      exact hvol_pos.ne' hnull
    calc ENNReal.ofReal (-Real.log ε)
        ≤ ENNReal.ofReal (a + (η : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (-Real.log ε - (η : ℝ) / 2) 0])
      _ = ENNReal.ofReal a + (η : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (le_max_right _ _) hηr.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume + (η : ℝ≥0∞) :=
          add_le_add hle_a le_rfl
  calc ENNReal.ofReal C * eLpNorm (schwartzLaplacianReal u) ⊤ volume
      ≤ ENNReal.ofReal C * ENNReal.ofReal M := mul_le_mul' le_rfl hΔ_bd
    _ = ENNReal.ofReal (C * M) := by
        by_cases hC : 0 ≤ C
        · exact (ENNReal.ofReal_mul hC).symm
        · push Not at hC; rw [ENNReal.ofReal_of_nonpos hC.le, zero_mul,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC.le hM_nn)]
    _ < ENNReal.ofReal (-Real.log ε) :=
        ENNReal.ofReal_lt_ofReal_iff (by dsimp [ε]; rw [Real.log_exp]; nlinarith [le_max_right C 0])
          |>.mpr hlt
    _ ≤ eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume := hge

end CalderonZygmundHessianLp

section RieszTransformLp

lemma fact_one_le_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

lemma fact_one_le_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) :
    Fact (1 ≤ ENNReal.ofReal p) :=
  fact_one_le_ofReal_of_one_le hp.le

/-- `ℂ`-linear inclusion of Schwartz functions into `L^p(ℝ^d, ℂ)`. -/
def schwartzToLpLin {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (SchwartzMap.toLpCLM ℂ ℂ p volume).toLinearMap

lemma denseRange_schwartzToLpLin {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    DenseRange (schwartzToLpLin (d := d) p) := by
  exact SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (μ := volume) hp

lemma rieszTransform_add {d : ℕ} (j : Fin d)
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    rieszTransform j (f + g) x = rieszTransform j f x + rieszTransform j g x := by
  unfold rieszTransform
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 (f + g) ξ) =
      fun ξ ↦ rieszSymbol j ξ * 𝓕 f ξ + rieszSymbol j ξ * 𝓕 g ξ := funext fun ξ ↦ by
    have hf : (𝓕 (f + g) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) = 𝓕 f + 𝓕 g :=
      map_add (SchwartzMap.fourierTransformCLM ℂ) f g
    rw [congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ h ξ) hf, add_apply, mul_add]
  rw [hfun, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hi1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (inner ℝ ξ x) • (rieszSymbol j ξ * 𝓕 f ξ)) volume :=
    Integrable.mono' (integrable_rieszSymbol_mul_fourier j f).norm
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
        ).aestronglyMeasurable.smul
        (integrable_rieszSymbol_mul_fourier j f).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by rw [Circle.norm_smul])
  have hi2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (inner ℝ ξ x) • (rieszSymbol j ξ * 𝓕 g ξ)) volume :=
    Integrable.mono' (integrable_rieszSymbol_mul_fourier j g).norm
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
        ).aestronglyMeasurable.smul
        (integrable_rieszSymbol_mul_fourier j g).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by rw [Circle.norm_smul])
  simp_rw [smul_add]
  exact integral_add hi1 hi2

lemma rieszTransform_smul {d : ℕ} (j : Fin d) (c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    rieszTransform j (c • f) x = c * rieszTransform j f x := by
  unfold rieszTransform
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ rieszSymbol j ξ * 𝓕 (c • f) ξ) =
      fun ξ ↦ c • (rieszSymbol j ξ * 𝓕 f ξ) := funext fun ξ ↦ by
    have hf : (𝓕 (c • f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) = c • 𝓕 f :=
      map_smul (SchwartzMap.fourierTransformCLM ℂ) c f
    rw [congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ h ξ) hf, smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hfun, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    simp only [Circle.smul_def, smul_eq_mul]; ring)

lemma rieszConv_add {d : ℕ} (hd : 0 < d) (j : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    rieszConv j δ (f + g) x = rieszConv j δ f x + rieszConv j δ g x := by
  unfold rieszConv
  have hcK := continuous_rieszKernelReg hd j hδ0 hδ1
  have h1 : Integrable (fun y ↦ (rieszKernelReg j δ (x - y) : ℂ) * f y) volume :=
    Integrable.mono' (hf.norm.const_mul (rieszKernelRegMax d δ))
      ((Complex.continuous_ofReal.comp (hcK.comp (continuous_const.sub continuous_id))
        ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 _) (norm_nonneg _))
  have h2 : Integrable (fun y ↦ (rieszKernelReg j δ (x - y) : ℂ) * g y) volume :=
    Integrable.mono' (hg.norm.const_mul (rieszKernelRegMax d δ))
      ((Complex.continuous_ofReal.comp (hcK.comp (continuous_const.sub continuous_id))
        ).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (rieszKernelReg_bound hd j hδ0 hδ1 _) (norm_nonneg _))
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add h1 h2

lemma rieszConv_smul {d : ℕ} (j : Fin d) (δ : ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    rieszConv j δ (c • f) x = c * rieszConv j δ f x := by
  unfold rieszConv
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma memLp_rieszTransform_lp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (rieszTransform j f) (ENNReal.ofReal p) volume :=
  lt_of_le_of_lt (rieszTransform_strong_lp hd j hp1 f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top)

lemma memLp_rieszConv_lp {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp1 : 1 < p) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (rieszConv j δ f) (ENNReal.ofReal p) volume :=
  lt_of_le_of_lt (rieszConv_strong_lp hd j hδ0 hδ1 hp1 hf)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top)

/-- `ℂ`-linear map sending `f ∈ 𝓢(ℝ^d, ℂ)` to `R_j f ∈ L^p(ℝ^d, ℂ)`. -/
@[nolint unusedArguments]
def rieszTransformToLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun f := (memLp_rieszTransform_lp hd j hp1 f).toLp (rieszTransform j f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_rieszTransform_lp hd j hp1 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_rieszTransform_lp hd j hp1 f).toLp _)
        ((memLp_rieszTransform_lp hd j hp1 g).toLp _),
      (memLp_rieszTransform_lp hd j hp1 f).coeFn_toLp,
      (memLp_rieszTransform_lp hd j hp1 g).coeFn_toLp] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, rieszTransform_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_rieszTransform_lp hd j hp1 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_rieszTransform_lp hd j hp1 f).toLp _),
      (memLp_rieszTransform_lp hd j hp1 f).coeFn_toLp] with x hcf hsm hf
    simp only [RingHom.id_apply] at hcf ⊢
    rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, rieszTransform_smul]

lemma norm_rieszTransformToLp_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖rieszTransformToLp hd j hp1 f‖ ≤
      rieszLpConst d p * ‖schwartzToLpLin (ENNReal.ofReal p) f‖ := by
  change ‖(memLp_rieszTransform_lp hd j hp1 f).toLp (rieszTransform j f)‖ ≤
    rieszLpConst d p * ‖f.toLp (ENNReal.ofReal p) volume‖
  rw [Lp.norm_toLp, SchwartzMap.norm_toLp]
  have hbd := rieszTransform_strong_lp hd j hp1 f
  have hC := rieszLpConst_nonneg d hp1
  have hfin : eLpNorm f (ENNReal.ofReal p) volume ≠ ⊤ :=
    (f.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
  calc (eLpNorm (rieszTransform j f) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal (rieszLpConst d p) * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbd
    _ = rieszLpConst d p * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- **Continuous linear extension of the `j`-th Riesz transform to all of `L^p(ℝ^d, ℂ)`**
for all `d ≥ 1` and all `1 < p < ∞`, constructed by density from `𝓢(ℝ^d, ℂ)`. -/
def rieszTransformLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (rieszTransformToLp hd j hp1).extendOfNorm (schwartzToLpLin (ENNReal.ofReal p))

lemma rieszTransformLp_toLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    rieszTransformLp hd j hp1 (f.toLp (ENNReal.ofReal p) volume) =
      (memLp_rieszTransform_lp hd j hp1 f).toLp (rieszTransform j f) :=
  LinearMap.extendOfNorm_eq (denseRange_schwartzToLpLin ENNReal.ofReal_ne_top)
    ⟨rieszLpConst d p, norm_rieszTransformToLp_le hd j hp1⟩ f

lemma rieszTransformLp_ae_eq_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (rieszTransformLp hd j hp1 (f.toLp (ENNReal.ofReal p) volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] rieszTransform j f := by
  rw [rieszTransformLp_toLp]
  exact (memLp_rieszTransform_lp hd j hp1 f).coeFn_toLp

/-- **Operator norm bound** for the `L^p` Riesz transform (`1 < p < ∞`, `d ≥ 1`, [stein1970]):
`‖R_j‖_{L^p → L^p} ≤ C(d, p)`. This differs from the textbook statement by exposing the explicit
constant `rieszLpConst d p` for the continuous linear extension on `L^p(ℝ^d, ℂ)`. -/
@[main_result, cite stein1970 "Chapter III, Section 1 (Riesz transforms on L^p)"
  (relation := adapted)]
theorem rieszTransformLp_opNorm_le {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖rieszTransformLp hd j hp1‖ ≤ rieszLpConst d p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (rieszLpConst_nonneg d hp1) fun f ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_schwartzToLpLin ENNReal.ofReal_ne_top)
    (rieszLpConst d p) (norm_rieszTransformToLp_le hd j hp1) f

/-- **Strong `L^p` boundedness of the Riesz transform on all of `L^p(ℝ^d, ℂ)`** (`d ≥ 1`,
`1 < p < ∞`, [stein1970]): `eLpNorm (R_j f) p ≤ C(d, p) * eLpNorm f p`. This differs from the
textbook statement by exposing the explicit constant `rieszLpConst d p` in `eLpNorm` form. -/
@[main_result, cite stein1970 "Chapter III, Section 1 (Riesz transforms on L^p)"
  (relation := adapted)]
theorem rieszTransformLp_strong_lp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm (rieszTransformLp hd j hp1 f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (rieszLpConst d p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hnorm : ‖rieszTransformLp hd j hp1 f‖ ≤ rieszLpConst d p * ‖f‖ :=
    (rieszTransformLp hd j hp1).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (rieszTransformLp_opNorm_le hd j hp1) (norm_nonneg f))
  have h1 := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_mul (rieszLpConst_nonneg d hp1),
    Lp.norm_def, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp (rieszTransformLp hd j hp1 f)).eLpNorm_ne_top,
    ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top] at h1
  exact h1

/-- Uniqueness of the continuous linear extension `rieszTransformLp`: any bounded `ℂ`-linear
operator on `L^p(ℝ^d, ℂ)` agreeing a.e. with `rieszTransform j` on `𝓢(ℝ^d, ℂ)` equals
`rieszTransformLp hd j hp1`. -/
theorem rieszTransformLp_unique {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hT : ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (T (f.toLp (ENNReal.ofReal p) volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        rieszTransform j f) :
    T = rieszTransformLp hd j hp1 := by
  refine (LinearMap.extendOfNorm_unique (denseRange_schwartzToLpLin ENNReal.ofReal_ne_top)
    (rieszLpConst d p) (norm_rieszTransformToLp_le hd j hp1) T ?_).symm
  ext1 f
  apply Lp.ext
  filter_upwards [hT f, (memLp_rieszTransform_lp hd j hp1 f).coeFn_toLp] with x hx1 hx2
  change (T (f.toLp (ENNReal.ofReal p) volume) : EuclideanSpace ℝ (Fin d) → ℂ) x =
    ((memLp_rieszTransform_lp hd j hp1 f).toLp (rieszTransform j f) : _ → ℂ) x
  rw [hx1, hx2]

/-- `ℂ`-linear map sending `f ∈ 𝓢(ℝ^d, ℂ)` to `K_j^δ * f ∈ L^p(ℝ^d, ℂ)`. -/
@[nolint unusedArguments]
def rieszConvToLp {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun f := (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
    (f.memLp (ENNReal.ofReal p) volume)).toLp (rieszConv j δ f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 (f + g).integrable
        ((f + g).memLp (ENNReal.ofReal p) volume)).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
          (f.memLp (ENNReal.ofReal p) volume)).toLp _)
        ((memLp_rieszConv_lp hd j hδ0 hδ1 hp1 g.integrable
          (g.memLp (ENNReal.ofReal p) volume)).toLp _),
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
        (f.memLp (ENNReal.ofReal p) volume)).coeFn_toLp,
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 g.integrable
        (g.memLp (ENNReal.ofReal p) volume)).coeFn_toLp] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact rieszConv_add hd j hδ0 hδ1 f.integrable g.integrable x
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 (c • f).integrable
        ((c • f).memLp (ENNReal.ofReal p) volume)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
        (f.memLp (ENNReal.ofReal p) volume)).toLp _),
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
        (f.memLp (ENNReal.ofReal p) volume)).coeFn_toLp] with x hcf hsm hf
    simp only [RingHom.id_apply] at hcf ⊢
    rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf]
    exact rieszConv_smul j δ c f x

lemma norm_rieszConvToLp_le {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖rieszConvToLp hd j hδ0 hδ1 hp1 f‖ ≤
      rieszLpConst d p * ‖schwartzToLpLin (ENNReal.ofReal p) f‖ := by
  change ‖(memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
      (f.memLp (ENNReal.ofReal p) volume)).toLp (rieszConv j δ f)‖ ≤
    rieszLpConst d p * ‖f.toLp (ENNReal.ofReal p) volume‖
  rw [Lp.norm_toLp, SchwartzMap.norm_toLp]
  have hbd := rieszConv_strong_lp hd j hδ0 hδ1 hp1 f.integrable
  have hfin : eLpNorm f (ENNReal.ofReal p) volume ≠ ⊤ :=
    (f.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
  calc (eLpNorm (rieszConv j δ f) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal (rieszLpConst d p) * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbd
    _ = rieszLpConst d p * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (rieszLpConst_nonneg d hp1)]

/-- Continuous linear extension of the regularized Riesz convolution `rieszConv j δ` to
`L^p(ℝ^d, ℂ)` (`1 < p < ∞`), with operator norm uniformly bounded by `rieszLpConst d p`. -/
def rieszConvLp {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (rieszConvToLp hd j hδ0 hδ1 hp1).extendOfNorm (schwartzToLpLin (ENNReal.ofReal p))

lemma rieszConvLp_toLp {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    rieszConvLp hd j hδ0 hδ1 hp1 (f.toLp (ENNReal.ofReal p) volume) =
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 f.integrable
        (f.memLp (ENNReal.ofReal p) volume)).toLp (rieszConv j δ f) :=
  LinearMap.extendOfNorm_eq (denseRange_schwartzToLpLin ENNReal.ofReal_ne_top)
    ⟨rieszLpConst d p, norm_rieszConvToLp_le hd j hδ0 hδ1 hp1⟩ f

lemma rieszConvLp_opNorm_le {d : ℕ} (hd : 0 < d) (j : Fin d) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖rieszConvLp hd j hδ0 hδ1 hp1‖ ≤ rieszLpConst d p := by
  refine ContinuousLinearMap.opNorm_le_bound _ (rieszLpConst_nonneg d hp1) fun f ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_schwartzToLpLin ENNReal.ofReal_ne_top)
    (rieszLpConst d p) (norm_rieszConvToLp_le hd j hδ0 hδ1 hp1) f

/-- Log-convexity / Hölder interpolation for `eLpNorm`: if `0 < p, q, r`, `0 < θ < 1`, and
`1 / p = θ / q + (1 - θ) / r`, then
`eLpNorm h (ofReal p) ≤ (eLpNorm h (ofReal q)) ^ θ * (eLpNorm h (ofReal r)) ^ (1 - θ)`. -/
lemma eLpNorm_interp_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {h : α → E} (hm : AEStronglyMeasurable h μ)
    {p q r θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinv : 1 / p = θ / q + (1 - θ) / r) :
    eLpNorm h (ENNReal.ofReal p) μ ≤
      (eLpNorm h (ENNReal.ofReal q) μ) ^ θ * (eLpNorm h (ENNReal.ofReal r) μ) ^ (1 - θ) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  set a : ℝ := q / (p * θ)
  set b : ℝ := r / (p * (1 - θ))
  have ha_gt : 1 < a := by
    have hpos : 0 < p * θ := by positivity
    rw [one_lt_div hpos]
    have hmul : 1 = p * (θ / q) + p * ((1 - θ) / r) := by
      have := congrArg (fun t ↦ p * t) hinv
      field_simp [hp.ne'] at this ⊢; linarith
    have ht_pos : 0 < p * ((1 - θ) / r) := by positivity
    have hlt1 : p * (θ / q) < 1 := by linarith
    have h2 : p * θ < q := by
      calc p * θ = p * (θ / q) * q := by field_simp [hq.ne']
        _ < 1 * q := by gcongr
        _ = q := one_mul q
    exact h2
  have hab : a.HolderConjugate b :=
    Real.holderConjugate_iff.mpr ⟨ha_gt, by
      dsimp only [a, b]
      have h1θ : 0 < 1 - θ := by linarith
      field_simp [hp.ne', hq.ne', hr.ne', hθ0.ne', h1θ.ne']
      have := congrArg (fun t ↦ p * q * r * t) hinv
      field_simp [hp.ne', hq.ne', hr.ne'] at this
      linarith⟩
  have hpt : ∀ x, ‖h x‖ₑ ^ p = ‖h x‖ₑ ^ (p * θ) * ‖h x‖ₑ ^ (p * (1 - θ)) := fun x ↦ by
    by_cases hx0 : ‖h x‖ₑ = 0
    · rw [hx0, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
    · have hxn : ‖h x‖ₑ ≠ ⊤ := enorm_ne_top
      rw [← ENNReal.rpow_add _ _ hx0 hxn]; congr 1; ring
  have hle : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ ≤
      (∫⁻ x, ‖h x‖ₑ ^ q ∂μ) ^ (p * θ / q) *
        (∫⁻ x, ‖h x‖ₑ ^ r ∂μ) ^ (p * (1 - θ) / r) := by
    calc ∫⁻ x, ‖h x‖ₑ ^ p ∂μ
        = ∫⁻ x, ‖h x‖ₑ ^ (p * θ) * ‖h x‖ₑ ^ (p * (1 - θ)) ∂μ := lintegral_congr hpt
      _ ≤ (∫⁻ x, (‖h x‖ₑ ^ (p * θ)) ^ a ∂μ) ^ (1 / a) *
            (∫⁻ x, (‖h x‖ₑ ^ (p * (1 - θ))) ^ b ∂μ) ^ (1 / b) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hab
            (hm.enorm.pow_const _) (hm.enorm.pow_const _)
      _ = (∫⁻ x, ‖h x‖ₑ ^ q ∂μ) ^ (p * θ / q) *
            (∫⁻ x, ‖h x‖ₑ ^ r ∂μ) ^ (p * (1 - θ) / r) := by
          congr 1
          · congr 1
            · refine lintegral_congr fun x ↦ ?_
              rw [← ENNReal.rpow_mul, show p * θ * a = q by
                dsimp only [a]; field_simp [hp.ne', hθ0.ne']]
            · dsimp only [a]; field_simp [hp.ne', hq.ne', hθ0.ne']
          · congr 1
            · refine lintegral_congr fun x ↦ ?_
              rw [← ENNReal.rpow_mul, show p * (1 - θ) * b = r by
                dsimp only [b]; field_simp [hp.ne', (by linarith : 1 - θ ≠ 0)]]
            · dsimp only [b]; field_simp [hp.ne', hr.ne', (by linarith : 1 - θ ≠ 0)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hr.le]
  calc (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ ((∫⁻ x, ‖h x‖ₑ ^ q ∂μ) ^ (p * θ / q) *
          (∫⁻ x, ‖h x‖ₑ ^ r ∂μ) ^ (p * (1 - θ) / r)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ((∫⁻ x, ‖h x‖ₑ ^ q ∂μ) ^ (1 / q)) ^ θ *
          ((∫⁻ x, ‖h x‖ₑ ^ r ∂μ) ^ (1 / r)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> field_simp [hp.ne', hq.ne', hr.ne']

/-- `L²` convergence `rieszConv j (k + 2)⁻¹ f → rieszTransform j f` for `f ∈ 𝓢(ℝ^d, ℂ)`. -/
lemma tendsto_rieszConv_l2_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x) 2 volume)
      atTop (𝓝 0) := by
  have hsq_lim : Tendsto (fun k : ℕ ↦
      ∫ x, ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x‖ ^ 2) atTop (𝓝 0) := by
    have hpt_eq : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
        rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x =
          𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            rieszSymbol j ξ * ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1) * 𝓕 f ξ) x :=
      fun k x ↦ by
        have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
        have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [rieszConv_eq_fourierInv hd j hδ0 hδ1 f x]
        unfold rieszTransform
        rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
        have hF1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            Real.fourierChar (inner ℝ ξ x) •
              (rieszSymbol j ξ * (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) * 𝓕 f ξ))
            volume := by
          refine Integrable.mono' (𝓕 f).integrable.norm ?_ (Eventually.of_forall fun ξ ↦ ?_)
          · have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
                Real.fourierChar (inner ℝ ξ x) •
                  (rieszSymbol j ξ * (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) * 𝓕 f ξ)) =
                fun ξ ↦ Real.fourierChar (inner ℝ ξ x) •
                  𝓕 (rieszConv j (((k : ℝ) + 2)⁻¹) f) ξ := funext fun ξ ↦ by
              rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
                fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]
            rw [heq]
            exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
              ).aestronglyMeasurable.smul
              (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                (innerSL ℝ).continuous₂
                (integrable_rieszConv hd j hδ0 hδ1 f.integrable)).aestronglyMeasurable
          · rw [Circle.norm_smul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
            calc ‖rieszSymbol j ξ‖ * rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ * ‖𝓕 f ξ‖
                ≤ 1 * 1 * ‖𝓕 f ξ‖ := mul_le_mul_of_nonneg_right
                  (mul_le_mul (norm_rieszSymbol_le_one j ξ) (rieszTruncWeight_le_one hδ0 hδ1)
                    (rieszTruncWeight_nonneg hδ0 hδ1) zero_le_one) (norm_nonneg _)
              _ = ‖𝓕 f ξ‖ := by ring
        have hF2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            Real.fourierChar (inner ℝ ξ x) • (rieszSymbol j ξ * 𝓕 f ξ)) volume :=
          Integrable.mono' (integrable_rieszSymbol_mul_fourier j f).norm
            ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
              ).aestronglyMeasurable.smul
              (integrable_rieszSymbol_mul_fourier j f).aestronglyMeasurable)
            (Eventually.of_forall fun ξ ↦ by rw [Circle.norm_smul])
        rw [← integral_sub hF1 hF2]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          simp only [Circle.smul_def, smul_eq_mul]; ring)
    have hrew2 : ∀ k : ℕ,
        ∫ x, ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x‖ ^ 2 =
          ∫ ξ, ‖rieszSymbol j ξ *
            ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1) * 𝓕 f ξ‖ ^ 2 := fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      set g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
        rieszSymbol j ξ * ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1) * 𝓕 f ξ
      have hg_eq : g = fun ξ ↦
          𝓕 (rieszConv j (((k : ℝ) + 2)⁻¹) f) ξ - rieszSymbol j ξ * 𝓕 f ξ := funext fun ξ ↦ by
        dsimp only [g]
        rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
          fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]; ring
      have hg_m : AEStronglyMeasurable g volume := by
        rw [hg_eq]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂
          (integrable_rieszConv hd j hδ0 hδ1 f.integrable)).aestronglyMeasurable.sub
          (integrable_rieszSymbol_mul_fourier j f).aestronglyMeasurable
      have hg_bd : ∀ ξ, ‖g ξ‖ ≤ ‖𝓕 f ξ‖ := fun ξ ↦ by
        dsimp only [g]; rw [norm_mul, norm_mul]
        have hw0 := rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1
        have hw1 := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
        have hd1 : ‖(rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1‖ ≤ 1 := by
          rw [show (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1 =
              ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        calc ‖rieszSymbol j ξ‖ * ‖(rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1‖ * ‖𝓕 f ξ‖
            ≤ 1 * 1 * ‖𝓕 f ξ‖ := by
              gcongr; exact norm_rieszSymbol_le_one j ξ
          _ = ‖𝓕 f ξ‖ := by ring
      have hg1 : Integrable g volume :=
        Integrable.mono' (𝓕 f).integrable.norm hg_m (Eventually.of_forall hg_bd)
      have hg2 : MemLp g 2 volume :=
        MemLp.mono ((𝓕 f).memLp 2 volume) hg_m (Eventually.of_forall hg_bd)
      have hfn : ∀ x, rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x = 𝓕⁻ g x :=
        hpt_eq k
      simp_rw [hfn]
      have he : eLpNorm (𝓕⁻ g) 2 volume = eLpNorm g 2 volume := fourierInv_eLpNorm_two_eq hg1 hg2
      have hfinv2 : MemLp (𝓕⁻ g) 2 volume := by rw [memLp_iff, he]; exact hg2
      have hEq : ENNReal.ofReal (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ENNReal.ofReal (∫ ξ, ‖g ξ‖ ^ 2) := by
        rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq hfinv2,
          ← eLpNorm_two_rpow_eq_ofReal_integral_sq hg2, he]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)).mp hEq
    simp_rw [hrew2]
    have hzero : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2) ?_
      ((𝓕 f).memLp 2 volume).norm.integrable_sq ?_ ?_
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hg_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
          rieszSymbol j ξ * ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1) * 𝓕 f ξ =
            𝓕 (rieszConv j (((k : ℝ) + 2)⁻¹) f) ξ - rieszSymbol j ξ * 𝓕 f ξ := fun ξ ↦ by
        rw [fourier_rieszConv hd j hδ0 hδ1 f.integrable ξ,
          fourier_rieszKernelReg hd j hδ0 hδ1 ξ, SchwartzMap.fourier_coe]; ring
      simp_rw [hg_eq]
      exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        (integrable_rieszConv hd j hδ0 hδ1 f.integrable)).aestronglyMeasurable.sub
        (integrable_rieszSymbol_mul_fourier j f).aestronglyMeasurable).norm.pow 2
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul]
      have hw0 := rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1
      have hw1 := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
      have hd1 : ‖(rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1‖ ≤ 1 := by
        rw [show (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1 =
            ((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hle : ‖rieszSymbol j ξ‖ * ‖(rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1‖ * ‖𝓕 f ξ‖
          ≤ ‖𝓕 f ξ‖ := by
        calc ‖rieszSymbol j ξ‖ * ‖(rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1‖ * ‖𝓕 f ξ‖
            ≤ 1 * 1 * ‖𝓕 f ξ‖ := by gcongr; exact norm_rieszSymbol_le_one j ξ
          _ = ‖𝓕 f ξ‖ := by ring
      exact pow_le_pow_left₀ (by positivity) hle 2
    · refine Eventually.of_forall fun ξ ↦ ?_
      by_cases hξ : ξ = 0
      · simp [hξ, rieszSymbol_zero]
      · have hw := tendsto_rieszTruncWeight (norm_pos_iff.mpr hξ)
        have hc : Tendsto (fun k : ℕ ↦ (rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) - 1)
            atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hw).sub_const 1
        have h1 := ((hc.const_mul (rieszSymbol j ξ)).mul_const (𝓕 f ξ)).norm.pow 2
        simpa using h1
  have hfn : ∀ k : ℕ,
      eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x) 2 volume =
        ENNReal.ofReal (Real.sqrt
          (∫ x, ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x‖ ^ 2)) := fun k ↦ by
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact eLpNorm_two_eq_ofReal_sqrt_integral_sq
      ((memLp_two_rieszConv hd j hδ0 hδ1 f.integrable).sub (memLp_two_rieszTransform j f))
  simp_rw [hfn]
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt
      (∫ x, ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt

/-- `L^p` convergence `rieszConv j (k + 2)⁻¹ f → rieszTransform j f` for all `f ∈ 𝓢(ℝ^d, ℂ)`
and all `1 < p < ∞`, by Hölder interpolation between `L²` convergence and uniform `L^q` bounds. -/
lemma tendsto_rieszConv_lp_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
        (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
    exact tendsto_rieszConv_l2_schwartz hd j f
  · have hex : ∃ q θ : ℝ, 1 < q ∧ 0 < θ ∧ θ < 1 ∧ 1 / p = θ / q + (1 - θ) / 2 := by
      rcases lt_or_gt_of_ne hp2 with hlt | hgt
      · refine ⟨(1 + p) / 2, (2 / p - 1) / (2 / ((1 + p) / 2) - 1), ?_, ?_, ?_, ?_⟩
        · linarith
        · apply div_pos
          · rw [sub_pos, one_lt_div (by linarith)]; exact hlt
          · rw [sub_pos, one_lt_div (by linarith)]; linarith
        · rw [div_lt_one (by rw [sub_pos, one_lt_div (by linarith)]; linarith)]
          have : 2 / p < 2 / ((1 + p) / 2) :=
            div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
          linarith
        · have hq_pos : (0 : ℝ) < (1 + p) / 2 := by linarith
          have hp0 : p ≠ 0 := by linarith
          have hden : (2 / ((1 + p) / 2) - 1 : ℝ) ≠ 0 := by
            have : (1 : ℝ) < 2 / ((1 + p) / 2) := (one_lt_div hq_pos).mpr (by linarith)
            linarith
          have hrew : (2 / p - 1) / (2 / ((1 + p) / 2) - 1) / ((1 + p) / 2) +
              (1 - (2 / p - 1) / (2 / ((1 + p) / 2) - 1)) / 2 =
              1 / 2 + (2 / p - 1) / (2 / ((1 + p) / 2) - 1) *
                (1 / ((1 + p) / 2) - 1 / 2) := by ring
          rw [hrew, show 1 / ((1 + p) / 2) - 1 / 2 = (2 / ((1 + p) / 2) - 1) / 2 by ring,
            div_mul_div_cancel₀ hden]
          field_simp [hp0]; ring
      · refine ⟨p + 1, (1 - 2 / p) / (1 - 2 / (p + 1)), ?_, ?_, ?_, ?_⟩
        · linarith
        · apply div_pos
          · rw [sub_pos, div_lt_one (by linarith)]; exact hgt
          · rw [sub_pos, div_lt_one (by linarith)]; linarith
        · rw [div_lt_one (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
          have : 2 / (p + 1) < 2 / p :=
            div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
          linarith
        · have hp0 : p ≠ 0 := by linarith
          have hden : (1 - 2 / (p + 1) : ℝ) ≠ 0 := by
            have : (2 / (p + 1) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            linarith
          have hrew : (1 - 2 / p) / (1 - 2 / (p + 1)) / (p + 1) +
              (1 - (1 - 2 / p) / (1 - 2 / (p + 1))) / 2 =
              1 / 2 - (1 - 2 / p) / (1 - 2 / (p + 1)) *
                (1 / 2 - 1 / (p + 1)) := by ring
          rw [hrew, show 1 / 2 - 1 / (p + 1) = (1 - 2 / (p + 1)) / 2 by ring,
            div_mul_div_cancel₀ hden]
          field_simp [hp0]; ring
    obtain ⟨q, θ, hq1, hθ0, hθ1, hinv⟩ := hex
    set M : ℝ≥0∞ := 2 * ENNReal.ofReal (rieszLpConst d q) *
      eLpNorm f (ENNReal.ofReal q) volume
    have hM_ne_top : M ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (f.memLp (ENNReal.ofReal q) volume).eLpNorm_ne_top
    have hbd : ∀ k : ℕ,
        eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
          (ENNReal.ofReal p) volume ≤
          M ^ θ * (eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
            2 volume) ^ (1 - θ) := fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hm := (continuous_rieszConv hd j hδ0 hδ1 f.integrable).aestronglyMeasurable.sub
        (memLp_two_rieszTransform j f).aestronglyMeasurable
      have hint := eLpNorm_interp_le hm (by linarith) (by linarith) (by norm_num) hθ0 hθ1 hinv
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at hint
      have hq_le : eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
          (ENNReal.ofReal q) volume ≤ M := by
        have hq_one : 1 ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
        calc eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
                (ENNReal.ofReal q) volume
            ≤ eLpNorm (rieszConv j (((k : ℝ) + 2)⁻¹) f) (ENNReal.ofReal q) volume +
              eLpNorm (rieszTransform j f) (ENNReal.ofReal q) volume := eLpNorm_sub_le hq_one
          _ ≤ ENNReal.ofReal (rieszLpConst d q) * eLpNorm f (ENNReal.ofReal q) volume +
              ENNReal.ofReal (rieszLpConst d q) * eLpNorm f (ENNReal.ofReal q) volume :=
              add_le_add (rieszConv_strong_lp hd j hδ0 hδ1 hq1 f.integrable)
                (rieszTransform_strong_lp hd j hq1 f)
          _ = M := by dsimp only [M]; ring
      exact hint.trans (mul_le_mul' (ENNReal.rpow_le_rpow hq_le hθ0.le) le_rfl)
    have hlim : Tendsto (fun k : ℕ ↦
        M ^ θ * (eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransform j f x)
          2 volume) ^ (1 - θ)) atTop (𝓝 0) := by
      have h2 := (ENNReal.continuous_rpow_const (y := 1 - θ) |>.tendsto (0 : ℝ≥0∞)).comp
        (tendsto_rieszConv_l2_schwartz hd j f)
      rw [ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 - θ)] at h2
      have hMθ_ne_top : M ^ θ ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hθ0.le hM_ne_top).ne
      simpa [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr hMθ_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hbd

/-- Strong operator convergence `rieszConvLp j (k + 2)⁻¹ f → rieszTransformLp j f` in
`L^p(ℝ^d, ℂ)` for ALL `f : L^p(ℝ^d, ℂ)` and ALL `1 < p < ∞`. -/
theorem tendsto_rieszConvLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun k : ℕ ↦
      rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1 f)
      atTop (𝓝 (rieszTransformLp hd j hp1 f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := rieszLpConst d p
  have hC_nn : 0 ≤ C := rieszLpConst_nonneg d hp1
  have hδ_pos : 0 < ε / (3 * (C + 1)) := by positivity
  obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_schwartzToLpLin (d := d) ENNReal.ofReal_ne_top f) _ hδ_pos
  have hφ_lim : Tendsto (fun k : ℕ ↦
      dist (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
          (schwartzToLpLin (ENNReal.ofReal p) φ))
        (rieszTransformLp hd j hp1 (schwartzToLpLin (ENNReal.ofReal p) φ)))
      atTop (𝓝 0) := by
    have heq : ∀ k : ℕ,
        dist (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
            (schwartzToLpLin (ENNReal.ofReal p) φ))
          (rieszTransformLp hd j hp1 (schwartzToLpLin (ENNReal.ofReal p) φ)) =
        (eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x)
          (ENNReal.ofReal p) volume).toReal := fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      change ((rieszConvLp hd j hδ0 hδ1 hp1 (φ.toLp _ volume) -
          rieszTransformLp hd j hp1 (φ.toLp _ volume) : Lp ℂ _ volume) : _ → ℂ) =ᵐ[volume] _
      rw [rieszConvLp_toLp, rieszTransformLp_toLp]
      filter_upwards [Lp.coeFn_sub
        ((memLp_rieszConv_lp hd j hδ0 hδ1 hp1 φ.integrable (φ.memLp _ volume)).toLp _)
        ((memLp_rieszTransform_lp hd j hp1 φ).toLp _),
        (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 φ.integrable (φ.memLp _ volume)).coeFn_toLp,
        (memLp_rieszTransform_lp hd j hp1 φ).coeFn_toLp] with x hsub hc hr
      rw [hsub, Pi.sub_apply, hc, hr]
    simp_rw [heq]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_rieszConv_lp_schwartz hd j hp1 φ)
    simpa [Function.comp_def] using h0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
  have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  set Tk := rieszConvLp hd j hδ0 hδ1 hp1
  set R := rieszTransformLp hd j hp1
  set φL := schwartzToLpLin (ENNReal.ofReal p) φ
  have hd1 : dist (Tk f) (Tk φL) ≤ C * dist f φL := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (Tk.le_opNorm (f - φL)).trans
      (mul_le_mul_of_nonneg_right (rieszConvLp_opNorm_le hd j hδ0 hδ1 hp1) (norm_nonneg _))
  have hd3 : dist (R φL) (R f) ≤ C * dist f φL := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (R.le_opNorm (φL - f)).trans
      ((mul_le_mul_of_nonneg_right (rieszTransformLp_opNorm_le hd j hp1) (norm_nonneg _)).trans_eq
        (by rw [norm_sub_rev]))
  have hd2 : dist (Tk φL) (R φL) < ε / 3 := by
    have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
  have hC_bd : C * dist f φL < ε / 3 := by
    calc C * dist f φL
        ≤ (C + 1) * dist f φL := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (3 * (C + 1))) := mul_lt_mul_of_pos_left hφ_dist (by linarith)
      _ = ε / 3 := by field_simp [(by linarith : C + 1 ≠ 0)]
  calc dist (Tk f) (R f)
      ≤ dist (Tk f) (Tk φL) + dist (Tk φL) (R φL) + dist (R φL) (R f) := by
        linarith [dist_triangle (Tk f) (Tk φL) (R f), dist_triangle (Tk φL) (R φL) (R f)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

set_option maxHeartbeats 800000 in
-- Long L^p density proof involving simultaneous L^1 ∩ L^p Schwartz approximation.
/-- Exact Riesz-transform factorization of the Hessian on `𝓢(ℝ^d, ℂ)` in `L^p(ℝ^d, ℂ)`
for all `1 < p < ∞`: `-(∂_i ∂_j u) = R_i (R_j (Δu))`. -/
theorem rieszTransformLp_comp_eq_neg_hessian_schwartz {d : ℕ} (hd : 0 < d) (i j : Fin d)
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    -(schwartzPartial i (schwartzPartial j u)).toLp (ENNReal.ofReal p) volume =
      rieszTransformLp hd i hp1
        (rieszTransformLp hd j hp1 ((schwartzLaplacian u).toLp (ENNReal.ofReal p) volume)) := by
  set g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := schwartzLaplacian u
  have hL_lim : Tendsto (fun k : ℕ ↦
      rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
        (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
          (g.toLp (ENNReal.ofReal p) volume)))
      atTop (𝓝 (rieszTransformLp hd i hp1
        (rieszTransformLp hd j hp1 (g.toLp (ENNReal.ofReal p) volume)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := rieszLpConst d p
    have hC_nn : 0 ≤ C := rieszLpConst_nonneg d hp1
    have hj_lim := tendsto_rieszConvLp hd j hp1 (g.toLp (ENNReal.ofReal p) volume)
    have hi_lim := tendsto_rieszConvLp hd i hp1
      (rieszTransformLp hd j hp1 (g.toLp (ENNReal.ofReal p) volume))
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hj_lim) (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hi_lim) (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun k hk ↦ ?_⟩
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : N2 ≤ k := le_trans (le_max_right _ _) hk
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    set Ti := rieszConvLp hd i hδ0 hδ1 hp1
    set Tj := rieszConvLp hd j hδ0 hδ1 hp1
    set Rj := rieszTransformLp hd j hp1
    set gL := g.toLp (ENNReal.ofReal p) volume
    have h1 : dist (Ti (Tj gL)) (Ti (Rj gL)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖Ti (Tj gL - Rj gL)‖
          ≤ C * ‖Tj gL - Rj gL‖ := (Ti.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (rieszConvLp_opNorm_le hd i hδ0 hδ1 hp1) (norm_nonneg _))
        _ ≤ (C + 1) * dist (Tj gL) (Rj gL) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left (hN1 k hk1) (by linarith)
        _ = ε / 2 := by field_simp [(by linarith : C + 1 ≠ 0)]
    have h2 : dist (Ti (Rj gL)) (rieszTransformLp hd i hp1 (Rj gL)) < ε / 2 := hN2 k hk2
    linarith [dist_triangle (Ti (Tj gL)) (Ti (Rj gL)) (rieszTransformLp hd i hp1 (Rj gL))]
  -- Extract a.e. convergent subsequence along `L^p` convergence and compare with pointwise limit
  have hsub : TendstoInMeasure volume
      (fun k : ℕ ↦ (rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
          (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
            (g.toLp (ENNReal.ofReal p) volume)) :
          EuclideanSpace ℝ (Fin d) → ℂ))
      atTop
      (rieszTransformLp hd i hp1
        (rieszTransformLp hd j hp1 (g.toLp (ENNReal.ofReal p) volume))) :=
    tendstoInMeasure_of_tendsto_Lp hL_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := hsub.exists_seq_tendsto_ae
  -- Show each term equals `rieszConv i δ_k (rieszConv j δ_k g)` a.e.
  have hpt_lim : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k : ℕ ↦
        rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x)
        atTop (𝓝 (-schwartzPartial i (schwartzPartial j u) x)) := fun x ↦ by
    have hstep : ∀ k : ℕ,
        rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) x =
          ∫ ξ, Real.fourierChar (inner ℝ x ξ) •
            (-((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ) := fun k ↦ by
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hg1 : Integrable (rieszConv j (((k : ℝ) + 2)⁻¹) g) volume :=
        integrable_rieszConv hd j hδ0 hδ1 g.integrable
      have hF_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
          𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g)) ξ =
            -((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ := fun ξ ↦ by
        rw [fourier_rieszConv hd i hδ0 hδ1 hg1 ξ,
          fourier_rieszConv hd j hδ0 hδ1 g.integrable ξ,
          fourier_rieszKernelReg hd i hδ0 hδ1 ξ,
          fourier_rieszKernelReg hd j hδ0 hδ1 ξ]
        have hh := hessian_laplacian_fourier_eq i j u ξ
        rw [show 𝓕 (⇑g) ξ = (𝓕 (schwartzLaplacian u)) ξ from
          (congrFun (SchwartzMap.fourier_coe (schwartzLaplacian u)) ξ).symm, hh]
        ring
      have hFi : Integrable
          (𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g))) volume := by
        refine Integrable.mono' (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable.norm
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_rieszConv hd i hδ0 hδ1 hg1)
            ).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [hF_eq ξ, norm_mul, norm_neg, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
        have hw := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
        have hsq : rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ ^ 2 ≤ 1 := by
          nlinarith [rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1]
        exact mul_le_of_le_one_left (norm_nonneg _) hsq
      have hinv := (continuous_rieszConv hd i hδ0 hδ1 hg1).fourierInv_fourier_eq
        (integrable_rieszConv hd i hδ0 hδ1 hg1) hFi
      rw [← congrFun hinv x, Real.fourierInv_eq]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [real_inner_comm ξ x, hF_eq ξ])
    simp_rw [hstep]
    have htarget : -schwartzPartial i (schwartzPartial j u) x =
        ∫ ξ, Real.fourierChar (inner ℝ x ξ) •
          (-𝓕 (schwartzPartial i (schwartzPartial j u)) ξ) := by
      have hinv := (schwartzPartial i (schwartzPartial j u)).continuous.fourierInv_fourier_eq
        (schwartzPartial i (schwartzPartial j u)).integrable
        (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable
      rw [← congrFun hinv x, Real.fourierInv_eq, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        simp [SchwartzMap.fourier_coe, real_inner_comm ξ x, Circle.smul_def])
    rw [htarget]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖𝓕 (schwartzPartial i (schwartzPartial j u)) ξ‖) ?_
      (𝓕 (schwartzPartial i (schwartzPartial j u))).integrable.norm ?_ ?_
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hg1 : Integrable (rieszConv j (((k : ℝ) + 2)⁻¹) g) volume :=
        integrable_rieszConv hd j hδ0 hδ1 g.integrable
      have hF_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (inner ℝ x ξ) •
            (-((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2) *
              𝓕 (schwartzPartial i (schwartzPartial j u)) ξ)) =
          fun ξ ↦ Real.fourierChar (inner ℝ x ξ) •
            𝓕 (rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g)) ξ :=
        funext fun ξ ↦ by
          rw [fourier_rieszConv hd i hδ0 hδ1 hg1 ξ,
            fourier_rieszConv hd j hδ0 hδ1 g.integrable ξ,
            fourier_rieszKernelReg hd i hδ0 hδ1 ξ,
            fourier_rieszKernelReg hd j hδ0 hδ1 ξ]
          have hh := hessian_laplacian_fourier_eq i j u ξ
          rw [show 𝓕 (⇑g) ξ = (𝓕 (schwartzLaplacian u)) ξ from
            (congrFun (SchwartzMap.fourier_coe (schwartzLaplacian u)) ξ).symm, hh]
          congr 1; ring
      rw [hF_eq]
      exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)
        ).aestronglyMeasurable.smul
        (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (integrable_rieszConv hd i hδ0 hδ1 hg1)).aestronglyMeasurable
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun ξ ↦ ?_
      rw [Circle.norm_smul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
      have hw := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
      have hsq : rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ ^ 2 ≤ 1 := by
        nlinarith [rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1]
      exact mul_le_of_le_one_left (norm_nonneg _) hsq
    · refine Eventually.of_forall fun ξ ↦ ?_
      by_cases hξ : ξ = 0
      · simp [hξ, fourier_schwartzPartial_two]
      · have hw := tendsto_rieszTruncWeight (norm_pos_iff.mpr hξ)
        have hc : Tendsto (fun k : ℕ ↦ -((rieszTruncWeight (((k : ℝ) + 2)⁻¹) ‖ξ‖ : ℂ) ^ 2))
            atTop (𝓝 (-1)) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).pow 2).neg
        have h1 := (hc.mul_const (𝓕 (schwartzPartial i (schwartzPartial j u)) ξ)).const_smul
          (Real.fourierChar (inner ℝ x ξ))
        simpa only [neg_one_mul] using h1
  -- Show rieszConvLp agrees with rieszConv on `f ∈ L¹ ∩ L^p` via smooth compact-support density
  have hconv_lp_eq : ∀ (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℂ)
      (hh1 : Integrable h volume) (hhp : MemLp h (ENNReal.ofReal p) volume),
      (rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
          (hhp.toLp h) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        rieszConv i (((k : ℝ) + 2)⁻¹) h := by
    intro k h hh1 hhp
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hp_pos : 0 < p := by linarith
    -- Approximate `h` by smooth compactly supported functions in BOTH `L¹` and `L^p`:
    -- take `h_m = χ_m * (η_m * h)` where `η_m` is a bump mollifier and `χ_m` is a cutoff.
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, by norm_num⟩
    have hχ_c : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
    have hχ_cs : HasCompactSupport χ := χ.hasCompactSupport
    have hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ ⟨χ.nonneg, χ.le_one⟩
    have hφ_seq : ∀ m : ℕ, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        eLpNorm (fun x ↦ h x - φ x) 1 volume ≤ ENNReal.ofReal ((m : ℝ) + 1)⁻¹ ∧
        eLpNorm (fun x ↦ h x - φ x) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      set ε : ℝ := ((m : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      -- Choose radius `R > 0` so tail `∫_{‖x‖ > R} ‖h x‖` and `(∫_{‖x‖ > R} ‖h x‖^p)^{1/p}` ≤ ε/2
      have htail1 : Tendsto (fun R : ℕ ↦
          eLpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator h)
            1 volume) atTop (𝓝 0) := by
        have ht : Tendsto (fun R : ℕ ↦
            ∫⁻ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator
              (fun y ↦ ‖h y‖ₑ) x) atTop (𝓝 0) := by
          have hz : (0 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) := by simp
          rw [hz]
          refine tendsto_lintegral_of_dominated_convergence' (fun y ↦ ‖h y‖ₑ)
            (fun R ↦ hh1.aestronglyMeasurable.enorm.indicator measurableSet_closedBall.compl)
            (fun R ↦ Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ (Metric.closedBall 0 (R : ℝ))ᶜ <;> simp [hy])
            (by rw [← ofReal_integral_norm_eq_lintegral_enorm hh1]; exact ENNReal.ofReal_ne_top)
            (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (by
              obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖y‖
              filter_upwards [eventually_ge_atTop R₀] with R hR
              have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact hR₀.trans (by exact_mod_cast hR)
              simp [hmem]))
        refine ht.congr fun R ↦ ?_
        rw [eLpNorm_one_eq_lintegral_enorm
          (hh1.aestronglyMeasurable.indicator measurableSet_closedBall.compl)]
        exact lintegral_congr fun y ↦ by
          by_cases hy : y ∈ (Metric.closedBall 0 (R : ℝ))ᶜ <;> simp [hy]
      have htailp : Tendsto (fun R : ℕ ↦
          eLpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator h)
            (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
        have ht : Tendsto (fun R : ℕ ↦
            ∫⁻ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator
              (fun y ↦ ‖h y‖ₑ ^ p) x) atTop (𝓝 0) := by
          have hz : (0 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) := by simp
          rw [hz]
          have hfin_p : ∫⁻ y, ‖h y‖ₑ ^ p ≠ ⊤ := by
            have := hhp.eLpNorm_ne_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
              ENNReal.ofReal_ne_top hhp.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le] at this
            intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at this; exact this rfl
          refine tendsto_lintegral_of_dominated_convergence' (fun y ↦ ‖h y‖ₑ ^ p)
            (fun R ↦ (hhp.aestronglyMeasurable.enorm.pow_const p).indicator
              measurableSet_closedBall.compl)
            (fun R ↦ Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ (Metric.closedBall 0 (R : ℝ))ᶜ <;> simp [hy])
            hfin_p
            (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' (by
              obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖y‖
              filter_upwards [eventually_ge_atTop R₀] with R hR
              have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact hR₀.trans (by exact_mod_cast hR)
              simp [hmem]))
        have ht' := (ENNReal.continuous_rpow_const (y := 1 / p) |>.tendsto (0 : ℝ≥0∞)).comp ht
        rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)] at ht'
        refine ht'.congr fun R ↦ ?_
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top (hhp.aestronglyMeasurable.indicator measurableSet_closedBall.compl),
          ENNReal.toReal_ofReal hp_pos.le]
        have hlc : ∫⁻ y, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator
              (fun y ↦ ‖h y‖ₑ ^ p) y =
            ∫⁻ y, ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ.indicator
              h y‖ₑ ^ p := lintegral_congr fun y ↦ by
          by_cases hy : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, enorm_zero,
              ENNReal.zero_rpow_of_pos hp_pos]
        exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / p)) hlc
      obtain ⟨R1, hR1⟩ := (htail1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith :
        0 < ε / 2)))).exists
      obtain ⟨R2, hR2⟩ := (htailp.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith :
        0 < ε / 2)))).exists
      set R : ℝ := ((max R1 R2 : ℕ) : ℝ)
      let hR := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator h
      have hsub_tail : ∀ x, h x - hR x = (Metric.closedBall 0 R)ᶜ.indicator h x := fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;> simp [hR, hx]
      have htail1_le : eLpNorm (fun x ↦ h x - hR x) 1 volume ≤ ENNReal.ofReal (ε / 2) := by
        simp_rw [hsub_tail]
        have hmono : ∀ x, ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator h x‖ₑ ≤
            ‖(Metric.closedBall 0 (R1 : ℝ))ᶜ.indicator h x‖ₑ := fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · simp [hx]
          · have hx1 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R1 : ℝ) := fun hm ↦
              hx (Metric.closedBall_subset_closedBall
                (show (R1 : ℝ) ≤ R by dsimp only [R]; exact_mod_cast le_max_left R1 R2) hm)
            simp [hx, hx1]
        exact (eLpNorm_mono_enorm_ae
          (hh1.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
          (Eventually.of_forall hmono)).trans hR1.le
      have htailp_le : eLpNorm (fun x ↦ h x - hR x) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (ε / 2) := by
        simp_rw [hsub_tail]
        have hmono : ∀ x, ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator h x‖ₑ ≤
            ‖(Metric.closedBall 0 (R2 : ℝ))ᶜ.indicator h x‖ₑ := fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · simp [hx]
          · have hx2 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R2 : ℝ) := fun hm ↦
              hx (Metric.closedBall_subset_closedBall
                (show (R2 : ℝ) ≤ R by dsimp only [R]; exact_mod_cast le_max_right R1 R2) hm)
            simp [hx, hx2]
        exact (eLpNorm_mono_enorm_ae
          (hhp.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
          (Eventually.of_forall hmono)).trans hR2.le
      set volB : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))).toReal
      have hvolB_pos : 0 < volB := ENNReal.toReal_pos
        (Metric.measure_closedBall_pos volume 0 (by positivity)).ne'
        measure_closedBall_lt_top.ne
      set η : ℝ := min (ε / 2) (ε / (2 * (volB ^ (1 - 1 / p) + 1)))
      have hη_pos : 0 < η := by positivity
      have hhR_p : MemLp hR (ENNReal.ofReal p) volume :=
        hhp.indicator measurableSet_closedBall
      obtain ⟨g₀, hg₀_cs, hg₀_c, hg₀_bd⟩ := MemLp.exist_eLpNorm_sub_le
        ENNReal.ofReal_ne_top (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
        hhR_p hη_pos
      let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
        ⟨R + 1 / 2, R + 1, by positivity, by linarith⟩
      let φ_fn : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (ψ x : ℝ) • g₀ x
      have hφ_cs : HasCompactSupport φ_fn := ψ.hasCompactSupport.smul_right
      have hφ_c : ContDiff ℝ (⊤ : ℕ∞) φ_fn := ψ.contDiff.smul hg₀_c
      refine ⟨hφ_cs.toSchwartzMap hφ_c, ?_, ?_⟩
      · have hdiff_le : ∀ x, ‖hR x - φ_fn x‖ₑ ≤ ‖hR x - g₀ x‖ₑ := fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · have hψ1 : ψ x = 1 := ψ.one_of_mem_closedBall
              (Metric.closedBall_subset_closedBall (by dsimp only [ψ]; linarith) hx)
            simp [φ_fn, hψ1]
          · have hhR0 : hR x = 0 := Set.indicator_of_notMem hx h
            simp only [hhR0, zero_sub, enorm_neg, φ_fn]
            rw [show ‖(ψ x : ℝ) • g₀ x‖ₑ = ‖ψ x‖ₑ * ‖g₀ x‖ₑ from enorm_smul _ _]
            exact mul_le_of_le_one_left zero_le (by
              rw [← ofReal_norm, Real.norm_of_nonneg ψ.nonneg, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal ψ.le_one)
        have hsupp : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
            hR x - φ_fn x = 0 := fun x hx ↦ by
          have hxR : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun hm ↦
            hx (Metric.closedBall_subset_closedBall (by linarith) hm)
          have hψ0 : ψ x = 0 := ψ.zero_of_le_dist (by
            rw [dist_zero_right]; exact le_of_not_ge (by simpa [Metric.mem_closedBall,
              dist_zero_right] using hx))
          simp [hR, φ_fn, hxR, hψ0]
        have hLp_L1 : eLpNorm (fun x ↦ hR x - φ_fn x) 1 volume ≤
            eLpNorm (fun x ↦ hR x - φ_fn x) (ENNReal.ofReal p) volume *
              (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))) ^
                (1 - 1 / p) := by
          have hrew : (fun x ↦ hR x - φ_fn x) =
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).indicator
                (hR - φ_fn) :=
            funext fun x ↦ by
              by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
              · simp [hx]
              · simp [hx, hsupp x hx]
          conv_lhs => rw [hrew]
          rw [eLpNorm_one_eq_lintegral_enorm
            ((hhR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable).indicator
              measurableSet_closedBall)]
          have hpq : p.HolderConjugate (p / (p - 1)) :=
            Real.holderConjugate_iff.mpr ⟨hp1, by
              field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
          have h1 : ∫⁻ x, ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).indicator
              (hR - φ_fn) x‖ₑ =
              ∫⁻ x, ‖hR x - φ_fn x‖ₑ *
                (Metric.closedBall 0 (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
            lintegral_congr fun x ↦ by
              by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) <;>
                simp [hx]
          rw [h1]
          calc ∫⁻ x, ‖hR x - φ_fn x‖ₑ *
                  (Metric.closedBall 0 (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
              ≤ (∫⁻ x, ‖hR x - φ_fn x‖ₑ ^ p) ^ (1 / p) *
                (∫⁻ x, ((Metric.closedBall 0 (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^
                  (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
                ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
                  (hhR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable).enorm
                  (measurable_const.indicator measurableSet_closedBall).aemeasurable
            _ = eLpNorm (fun x ↦ hR x - φ_fn x) (ENNReal.ofReal p) volume *
                  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))) ^
                    (1 - 1 / p) := by
                congr 1
                · change (∫⁻ x, ‖(hR - φ_fn) x‖ₑ ^ p) ^ (1 / p) =
                    eLpNorm (hR - φ_fn) (ENNReal.ofReal p) volume
                  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
                    ENNReal.ofReal_ne_top
                    (hhR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable),
                    ENNReal.toReal_ofReal hp_pos.le]
                · have hind : (fun x : EuclideanSpace ℝ (Fin d) ↦
                      ((Metric.closedBall 0 (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^
                        (p / (p - 1))) =
                      (Metric.closedBall 0 (R + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
                    funext fun x ↦ by
                      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
                      · simp [hx]
                      · rw [Set.indicator_of_notMem hx,
                          ENNReal.zero_rpow_of_pos (div_pos hp_pos (by linarith))]
                  rw [hind, lintegral_indicator measurableSet_closedBall, setLIntegral_one,
                    show 1 / (p / (p - 1)) = 1 - 1 / p by
                      field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]]
        have hvol_eq : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))) ^
            (1 - 1 / p) = ENNReal.ofReal (volB ^ (1 - 1 / p)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg)
            (sub_nonneg.mpr ((div_le_one hp_pos).mpr hp1.le)),
            ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
        have hpart2 : eLpNorm (fun x ↦ hR x - φ_fn x) 1 volume ≤ ENNReal.ofReal (ε / 2) := by
          calc eLpNorm (fun x ↦ hR x - φ_fn x) 1 volume
              ≤ eLpNorm (fun x ↦ hR x - g₀ x) (ENNReal.ofReal p) volume *
                  ENNReal.ofReal (volB ^ (1 - 1 / p)) := by
                rw [← hvol_eq]
                exact hLp_L1.trans (mul_le_mul' (eLpNorm_mono_enorm_ae
                  (hhR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable)
                  (Eventually.of_forall hdiff_le)) le_rfl)
            _ ≤ ENNReal.ofReal η * ENNReal.ofReal (volB ^ (1 - 1 / p)) :=
                mul_le_mul' hg₀_bd le_rfl
            _ = ENNReal.ofReal (η * volB ^ (1 - 1 / p)) :=
                (ENNReal.ofReal_mul hη_pos.le).symm
            _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by
                have hη2 : η ≤ ε / (2 * (volB ^ (1 - 1 / p) + 1)) := min_le_right _ _
                have hv_nn : 0 ≤ volB ^ (1 - 1 / p) := Real.rpow_nonneg hvolB_pos.le _
                calc η * volB ^ (1 - 1 / p)
                    ≤ ε / (2 * (volB ^ (1 - 1 / p) + 1)) * (volB ^ (1 - 1 / p) + 1) :=
                      mul_le_mul hη2 (by linarith) hv_nn (by positivity)
                  _ = ε / 2 := by field_simp [(by linarith : volB ^ (1 - 1 / p) + 1 ≠ 0)])
        have hspl : (fun x ↦ h x - φ_fn x) = (fun x ↦ h x - hR x) + (fun x ↦ hR x - φ_fn x) :=
          funext fun x ↦ by simp
        change eLpNorm (fun x ↦ h x - φ_fn x) 1 volume ≤ ENNReal.ofReal ε
        rw [hspl]
        calc eLpNorm ((fun x ↦ h x - hR x) + (fun x ↦ hR x - φ_fn x)) 1 volume
            ≤ eLpNorm (fun x ↦ h x - hR x) 1 volume + eLpNorm (fun x ↦ hR x - φ_fn x) 1 volume :=
              eLpNorm_add_le le_rfl
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add htail1_le hpart2
          _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      · have hdiff_le : ∀ x, ‖hR x - φ_fn x‖ₑ ≤ ‖hR x - g₀ x‖ₑ := fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · simp [φ_fn, ψ.one_of_mem_closedBall
              (Metric.closedBall_subset_closedBall (by dsimp only [ψ]; linarith) hx)]
          · have hhR0 : hR x = 0 := Set.indicator_of_notMem hx h
            simp only [hhR0, zero_sub, enorm_neg, φ_fn]
            rw [show ‖(ψ x : ℝ) • g₀ x‖ₑ = ‖ψ x‖ₑ * ‖g₀ x‖ₑ from enorm_smul _ _]
            exact mul_le_of_le_one_left zero_le (by
              rw [← ofReal_norm, Real.norm_of_nonneg ψ.nonneg, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal ψ.le_one)
        have hspl : (fun x ↦ h x - φ_fn x) = (fun x ↦ h x - hR x) + (fun x ↦ hR x - φ_fn x) :=
          funext fun x ↦ by simp
        change eLpNorm (fun x ↦ h x - φ_fn x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε
        rw [hspl]
        have hp_one : 1 ≤ ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
        calc eLpNorm ((fun x ↦ h x - hR x) + (fun x ↦ hR x - φ_fn x)) (ENNReal.ofReal p) volume
            ≤ eLpNorm (fun x ↦ h x - hR x) (ENNReal.ofReal p) volume +
              eLpNorm (fun x ↦ hR x - φ_fn x) (ENNReal.ofReal p) volume := eLpNorm_add_le hp_one
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal η :=
              add_le_add htailp_le ((eLpNorm_mono_enorm_ae
                (hhR_p.aestronglyMeasurable.sub hφ_c.continuous.aestronglyMeasurable)
                (Eventually.of_forall hdiff_le)).trans hg₀_bd)
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _))
          _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    choose φ hφ1 hφp using hφ_seq
    -- `φ m → h` in `L^p`, so `rieszConvLp (φ m) → rieszConvLp h` in `L^p`
    have hφ_to_h : Tendsto (fun m : ℕ ↦ (φ m).toLp (ENNReal.ofReal p) volume)
        atTop (𝓝 (hhp.toLp h)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have hcongr : eLpNorm ((φ m).toLp (ENNReal.ofReal p) volume - hhp.toLp h)
          (ENNReal.ofReal p) volume = eLpNorm (fun x ↦ h x - φ m x) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_congr_ae (by
          filter_upwards [Lp.coeFn_sub ((φ m).toLp _ volume) (hhp.toLp h),
            (φ m).coeFn_toLp _ volume, hhp.coeFn_toLp] with x hs h1 h2
          rw [hs, Pi.sub_apply, h1, h2])]
        exact eLpNorm_sub_comm (⇑(φ m)) h (ENNReal.ofReal p) volume
      rw [hcongr]
      calc (eLpNorm (fun x ↦ h x - φ m x) (ENNReal.ofReal p) volume).toReal
          ≤ (ENNReal.ofReal ((m : ℝ) + 1)⁻¹).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hφp m)
        _ = ((m : ℝ) + 1)⁻¹ := ENNReal.toReal_ofReal (by positivity)
        _ < ε := by
            rw [inv_lt_comm₀ (by positivity) hε]
            linarith [show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
    have hconv_lp_lim : Tendsto (fun m : ℕ ↦
        rieszConvLp hd i hδ0 hδ1 hp1 ((φ m).toLp (ENNReal.ofReal p) volume))
        atTop (𝓝 (rieszConvLp hd i hδ0 hδ1 hp1 (hhp.toLp h))) :=
      (rieszConvLp hd i hδ0 hδ1 hp1).continuous.continuousAt.tendsto.comp hφ_to_h
    -- Also `rieszConv i δ (φ m) x → rieszConv i δ h x` uniformly since `K_i^δ ∈ L^∞` and `φ m → h`
    -- in `L¹`!
    have hconv_pt : ∀ x : EuclideanSpace ℝ (Fin d),
        Tendsto (fun m : ℕ ↦ rieszConv i (((k : ℝ) + 2)⁻¹) (φ m) x)
          atTop (𝓝 (rieszConv i (((k : ℝ) + 2)⁻¹) h x)) := fun x ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set M := rieszKernelRegMax d (((k : ℝ) + 2)⁻¹)
      have hM_nn : 0 ≤ M := rieszKernelRegMax_nonneg hδ0 hδ1
      obtain ⟨N, hN⟩ := exists_nat_gt ((M + 1) / ε)
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm]
      have hdiff_eq : rieszConv i (((k : ℝ) + 2)⁻¹) (φ m) x -
          rieszConv i (((k : ℝ) + 2)⁻¹) h x =
          -rieszConv i (((k : ℝ) + 2)⁻¹) (fun y ↦ h y - φ m y) x := by
        have hi := rieszConv_add hd i hδ0 hδ1 (φ m).integrable (hh1.sub (φ m).integrable) x
        have heq : (⇑(φ m) + (h - ⇑(φ m))) = h := funext fun y ↦ by simp
        rw [heq] at hi
        change rieszConv i _ (φ m) x - rieszConv i _ h x =
          -rieszConv i _ (h - ⇑(φ m)) x
        rw [show rieszConv i (((k : ℝ) + 2)⁻¹) (h - ⇑(φ m)) x =
            rieszConv i (((k : ℝ) + 2)⁻¹) h x - rieszConv i (((k : ℝ) + 2)⁻¹) (φ m) x by
          simpa using congrArg (fun z ↦ z - rieszConv i (((k : ℝ) + 2)⁻¹) (φ m) x) hi.symm]
        ring
      rw [hdiff_eq, norm_neg]
      have hbd := rieszConv_norm_le hd i hδ0 hδ1 (hh1.sub (φ m).integrable) x
      have hint_le : ∫ y, ‖h y - φ m y‖ ≤ ((m : ℝ) + 1)⁻¹ := by
        have h1 := hφ1 m
        change eLpNorm (h - ⇑(φ m)) 1 volume ≤ _ at h1
        rw [eLpNorm_one_eq_lintegral_enorm (hh1.sub (φ m).integrable).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm (hh1.sub (φ m).integrable)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      calc ‖rieszConv i (((k : ℝ) + 2)⁻¹) (fun y ↦ h y - φ m y) x‖
          ≤ M * ∫ y, ‖h y - φ m y‖ := hbd
        _ ≤ (M + 1) * ((m : ℝ) + 1)⁻¹ :=
            mul_le_mul (by linarith) hint_le (integral_nonneg fun _ ↦ norm_nonneg _) (by linarith)
        _ < ε := by
            have hm_gt : (M + 1) / ε < (m : ℝ) + 1 := by
              linarith [show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
            calc (M + 1) * ((m : ℝ) + 1)⁻¹ = (M + 1) / ((m : ℝ) + 1) := div_eq_mul_inv _ _ |>.symm
              _ < ε := (div_lt_iff₀ (by positivity)).mpr (by
                  have := (div_lt_iff₀ hε).mp hm_gt; linarith)
    obtain ⟨ms, hms_mono, hms_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hconv_lp_lim).exists_seq_tendsto_ae
    have hms_eq : ∀ s : ℕ,
        (rieszConvLp hd i hδ0 hδ1 hp1 ((φ (ms s)).toLp (ENNReal.ofReal p) volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] rieszConv i (((k : ℝ) + 2)⁻¹) (φ (ms s)) :=
      fun s ↦ by
        rw [rieszConvLp_toLp]
        exact (memLp_rieszConv_lp hd i hδ0 hδ1 hp1 (φ (ms s)).integrable
          ((φ (ms s)).memLp _ volume)).coeFn_toLp
    filter_upwards [hms_ae, ae_all_iff.mpr hms_eq] with x hx_lim hx_eq
    have hlim' : Tendsto (fun s ↦ rieszConv i (((k : ℝ) + 2)⁻¹) (φ (ms s)) x) atTop
        (𝓝 (rieszConvLp hd i hδ0 hδ1 hp1 (hhp.toLp h) x)) :=
      hx_lim.congr fun s ↦ hx_eq s
    exact tendsto_nhds_unique hlim' ((hconv_pt x).comp hms_mono.tendsto_atTop)
  have hterm_eq : ∀ k : ℕ,
      (rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
          (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
            (g.toLp (ENNReal.ofReal p) volume)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        rieszConv i (((k : ℝ) + 2)⁻¹) (rieszConv j (((k : ℝ) + 2)⁻¹) g) := fun k ↦ by
    have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [rieszConvLp_toLp]
    exact hconv_lp_eq k (rieszConv j (((k : ℝ) + 2)⁻¹) g)
      (integrable_rieszConv hd j hδ0 hδ1 g.integrable)
      (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 g.integrable (g.memLp _ volume))
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg ((schwartzPartial i (schwartzPartial j u)).toLp _ volume),
    (schwartzPartial i (schwartzPartial j u)).coeFn_toLp _ volume,
    hns_ae, ae_all_iff.mpr hterm_eq] with x hneg hsch hlim heq
  rw [hneg, Pi.neg_apply, hsch]
  have hlim' : Tendsto (fun s ↦
      rieszConv i (((ns s : ℝ) + 2)⁻¹) (rieszConv j (((ns s : ℝ) + 2)⁻¹) g) x) atTop
      (𝓝 (rieszTransformLp hd i hp1
        (rieszTransformLp hd j hp1 (g.toLp (ENNReal.ofReal p) volume)) x)) :=
    hlim.congr fun s ↦ heq (ns s)
  exact tendsto_nhds_unique ((hpt_lim x).comp hns_mono.tendsto_atTop) hlim'

end RieszTransformLp

section MollificationAndSobolev

/-- Standard radial smooth bump mollifier supported in `ball 0 ε`. -/
def stdMollifier (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

/-- Mollification `(η_ε * v)(x) = ∫ y, η_ε(x - y) • v(y) dy` for any real/complex-valued function
`v : ℝ^d → F`. -/
def mollifyFn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  ∫ y : EuclideanSpace ℝ (Fin d), (stdMollifier d ε hε).normed volume (x - y) • v y

lemma mollifyFn_eq_conv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollifyFn ε hε v x =
      ∫ y : EuclideanSpace ℝ (Fin d), (stdMollifier d ε hε).normed volume y • v (x - y) := by
  unfold mollifyFn
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (stdMollifier d ε hε).normed volume (x - y) • v y)
    volume x
  simpa only [sub_sub_cancel] using h.symm

/-- **Young's convolution inequality** in `L^p(ℝ^d, F)` (`1 ≤ p < ∞`):
`eLpNorm (K ⋆ v) p ≤ (∫⁻ y, ‖K y‖ₑ) * eLpNorm v p` for `K ∈ L¹(ℝ^d, ℝ)` and `v ∈ L^p(ℝ^d, F)`. -/
lemma eLpNorm_conv_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp1 : 1 ≤ p)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K volume)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, K y • v (x - y))
      (ENNReal.ofReal p) volume ≤
      (∫⁻ y, ‖K y‖ₑ) * eLpNorm v (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hsub_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2) :=
    measurable_fst.sub measurable_snd
  have hqmp : Measure.QuasiMeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2)
      (volume.prod volume) volume := by
    refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
    have hzero : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Prod.mk x ⁻¹'
          ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2) ⁻¹' s)) = 0 :=
      fun x ↦ by
        change volume ((fun y ↦ x - y) ⁻¹' s) = 0
        rw [(volume.measurePreserving_sub_left x).measure_preimage hs.nullMeasurableSet]
        exact hs0
    simp [hzero]
  have hm_prod : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K q.2 • v (q.1 - q.2))
      (volume.prod volume) :=
    (hK.aestronglyMeasurable.comp_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).smul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  have hconv_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, K y • v (x - y)) volume :=
    hm_prod.integral_prod_right'
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ‖∫ y, K y • v (x - y)‖ₑ ^ p ≤
      (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p := fun x ↦ by
    have hnorm : ‖∫ y, K y • v (x - y)‖ₑ ≤ ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y ↦ enorm_smul _ _)
    by_cases hp_eq : p = 1
    · subst hp_eq
      simp only [sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
      exact hnorm
    · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
      set q : ℝ := p / (p - 1)
      have hpq : q.HolderConjugate p :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div (by linarith)).mpr (by linarith), by
          dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
      have hfac : ∀ y : EuclideanSpace ℝ (Fin d), ‖K y‖ₑ * ‖v (x - y)‖ₑ =
          ‖K y‖ₑ ^ (1 / q) * (‖K y‖ₑ ^ (1 / p) * ‖v (x - y)‖ₑ) := fun y ↦ by
        by_cases hKy : ‖K y‖ₑ = 0
        · rw [hKy, zero_mul, ENNReal.zero_rpow_of_pos (by dsimp [q]; positivity), zero_mul]
        · rw [← mul_assoc, ← ENNReal.rpow_add _ _ hKy enorm_ne_top,
            show 1 / q + 1 / p = 1 by
              dsimp [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring,
            ENNReal.rpow_one]
      have hle_h : ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ≤
          (∫⁻ y, ‖K y‖ₑ) ^ (1 / q) * (∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p) ^ (1 / p) := by
        calc ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ
            = ∫⁻ y, ‖K y‖ₑ ^ (1 / q) * (‖K y‖ₑ ^ (1 / p) * ‖v (x - y)‖ₑ) := lintegral_congr hfac
          _ ≤ (∫⁻ y, (‖K y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) *
                (∫⁻ y, (‖K y‖ₑ ^ (1 / p) * ‖v (x - y)‖ₑ) ^ p) ^ (1 / p) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
                (hK.aestronglyMeasurable.enorm.pow_const _)
                ((hK.aestronglyMeasurable.enorm.pow_const _).mul
                  ((hv.aestronglyMeasurable.comp_measurePreserving
                    (volume.measurePreserving_sub_left x)).enorm))
          _ = (∫⁻ y, ‖K y‖ₑ) ^ (1 / q) * (∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p) ^ (1 / p) := by
              congr 1
              · congr 1; refine lintegral_congr fun y ↦ ?_
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (by dsimp [q]; positivity),
                  ENNReal.rpow_one]
              · congr 1; refine lintegral_congr fun y ↦ ?_
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                  ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hpow := ENNReal.rpow_le_rpow (hnorm.trans hle_h) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        show 1 / q * p = p - 1 by dsimp [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]]
        at hpow
      exact hpow
  have hton : ∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p =
      (∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖v x‖ₑ ^ p := by
    have hK_aem := hK.aestronglyMeasurable.enorm
    have hm_t : AEMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖K q.2‖ₑ * ‖v (q.1 - q.2)‖ₑ ^ p)
        (volume.prod volume) :=
      (hK_aem.comp_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).mul
        ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).enorm.pow_const p)
    rw [lintegral_lintegral_swap hm_t]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ x, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p = ‖K y‖ₑ * ∫⁻ x, ‖v x‖ₑ ^ p := fun y ↦ by
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      congr 1
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume := by
        simpa only [sub_eq_add_neg] using
          MeasureTheory.measurePreserving_add_right
            (volume : Measure (EuclideanSpace ℝ (Fin d))) (-y)
      exact hmp.lintegral_comp_emb (Homeomorph.subRight y).measurableEmbedding
        (fun x ↦ ‖v x‖ₑ ^ p)
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ hK_aem]
  have hint_le : ∫⁻ x, ‖∫ y, K y • v (x - y)‖ₑ ^ p ≤
      (∫⁻ y, ‖K y‖ₑ) ^ p * ∫⁻ x, ‖v x‖ₑ ^ p := by
    calc ∫⁻ x, ‖∫ y, K y • v (x - y)‖ₑ ^ p
        ≤ ∫⁻ x, (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p :=
          lintegral_mono hpt
      _ = (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * ∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖v (x - y)‖ₑ ^ p := by
          have hK_fin : ∫⁻ y, ‖K y‖ₑ ≠ ⊤ := by
            rw [← ofReal_integral_norm_eq_lintegral_enorm hK]; exact ENNReal.ofReal_ne_top
          exact lintegral_const_mul' _ _
            (ENNReal.rpow_lt_top_of_nonneg (by linarith) hK_fin).ne
      _ = (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * ((∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖v x‖ₑ ^ p) := by rw [hton]
      _ = (∫⁻ y, ‖K y‖ₑ) ^ p * ∫⁻ x, ‖v x‖ₑ ^ p := by
          rw [← mul_assoc]
          congr 1
          by_cases hK0 : ∫⁻ y, ‖K y‖ₑ = 0
          · rw [hK0, mul_zero, ENNReal.zero_rpow_of_pos hp_pos]
          · have hK_fin : ∫⁻ y, ‖K y‖ₑ ≠ ⊤ := by
              rw [← ofReal_integral_norm_eq_lintegral_enorm hK]; exact ENNReal.ofReal_ne_top
            calc (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖K y‖ₑ
                = (∫⁻ y, ‖K y‖ₑ) ^ (p - 1) * (∫⁻ y, ‖K y‖ₑ) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
              _ = (∫⁻ y, ‖K y‖ₑ) ^ ((p - 1) + 1) := (ENNReal.rpow_add _ _ hK0 hK_fin).symm
              _ = (∫⁻ y, ‖K y‖ₑ) ^ p := by congr 1; ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hconv_m,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ x, ‖∫ y, K y • v (x - y)‖ₑ ^ p) ^ (1 / p)
      ≤ ((∫⁻ y, ‖K y‖ₑ) ^ p * ∫⁻ x, ‖v x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = (∫⁻ y, ‖K y‖ₑ) * (∫⁻ x, ‖v x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

lemma lintegral_enorm_stdMollifier_normed {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖(stdMollifier d ε hε).normed volume y‖ₑ = 1 := by
  set φ := stdMollifier d ε hε
  rw [← ofReal_integral_norm_eq_lintegral_enorm φ.integrable_normed]
  have h1 : ∫ y, ‖φ.normed volume y‖ = ∫ y, φ.normed volume y :=
    integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (φ.nonneg_normed y))
  rw [h1, φ.integral_normed, ENNReal.ofReal_one]

lemma eLpNorm_mollifyFn_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    eLpNorm (mollifyFn ε hε v) (ENNReal.ofReal p) volume ≤ eLpNorm v (ENNReal.ofReal p) volume := by
  have heq : mollifyFn ε hε v = fun x ↦
      ∫ y, (stdMollifier d ε hε).normed volume y • v (x - y) := funext (mollifyFn_eq_conv ε hε v)
  rw [heq]
  have h := eLpNorm_conv_le hp1 (stdMollifier d ε hε).integrable_normed hv
  rwa [lintegral_enorm_stdMollifier_normed, one_mul] at h

lemma memLp_mollifyFn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    MemLp (mollifyFn ε hε v) (ENNReal.ofReal p) volume :=
  lt_of_le_of_lt (eLpNorm_mollifyFn_le hp1 hε hv) hv.eLpNorm_lt_top

lemma mollifyFn_contDiff_top {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {v : EuclideanSpace ℝ (Fin d) → F} (hv : LocallyIntegrable v volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyFn ε hε v) := by
  have heq : mollifyFn ε hε v =
      MeasureTheory.convolution ((stdMollifier d ε hε).normed volume) v
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    funext (mollifyFn_eq_conv ε hε v)
  rw [heq]
  exact (stdMollifier d ε hε).hasCompactSupport_normed.contDiff_convolution_left _
    (stdMollifier d ε hε).contDiff_normed hv

/-- Strong continuity of translations in `L^p(ℝ^d, F)` (`1 ≤ p < ∞`). -/
lemma eLpNorm_translate_sub_lt {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp1 : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ →
      eLpNorm (fun x ↦ v (x - y) - v x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal η := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_one : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  obtain ⟨g, hg_cs, hg_c, hg_bd⟩ :=
    MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp_one hv (by positivity : 0 < η / 3)
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_c.continuous
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1)
  have hvolB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 (by positivity)).ne' measure_closedBall_lt_top.ne
  set α : ℝ := η / (3 * ((volume B).toReal ^ (1 / p) + 1))
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc α (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun y hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyδ : ‖y‖ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hg_tr : eLpNorm (fun x ↦ g (x - y) - g x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (η / 3) := by
    have hpt : ∀ x, ‖g (x - y) - g x‖ₑ ≤
        B.indicator (fun _ ↦ ENNReal.ofReal α) x := fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← dist_eq_norm]
        exact (huc (by
          rw [dist_eq_norm, show x - y - x = -y by abel, norm_neg]; exact hyδ)).le
      · have hxR : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun hm ↦
          hx (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) hm)
        have hxyR : x - y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun hm ↦ by
          apply hx
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖x - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hm
          calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
            _ ≤ max R 0 + 1 := add_le_add (h1.trans (le_max_left R 0)) hy1.le
        have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxR (hR hm)
        have hgxy : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxyR (hR hm)
        simp [hgx, hgxy]
    have hgm : AEStronglyMeasurable (fun x ↦ g (x - y) - g x) volume :=
      (hg_c.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.sub
        hg_c.continuous.aestronglyMeasurable
    calc eLpNorm (fun x ↦ g (x - y) - g x) (ENNReal.ofReal p) volume
        ≤ eLpNorm (B.indicator fun _ ↦ α) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_enorm_ae hgm (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ B
          · simpa [hx, ← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ α)] using hpt x
          · simpa [hx] using hpt x
      _ = ENNReal.ofReal α * (volume B) ^ (1 / p) := by
          rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hp_pos.le, ← ofReal_norm,
            Real.norm_of_nonneg (by positivity : 0 ≤ α)]
      _ = ENNReal.ofReal (α * (volume B).toReal ^ (1 / p)) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ α)]
          congr 1
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
      _ ≤ ENNReal.ofReal (η / 3) := ENNReal.ofReal_le_ofReal (by
          dsimp only [α]
          have hpos : 0 ≤ (volume B).toReal ^ (1 / p) := Real.rpow_nonneg hvolB_pos.le _
          calc η / (3 * ((volume B).toReal ^ (1 / p) + 1)) * (volume B).toReal ^ (1 / p)
              ≤ η / (3 * ((volume B).toReal ^ (1 / p) + 1)) * ((volume B).toReal ^ (1 / p) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = η / 3 := by field_simp [(by linarith : (volume B).toReal ^ (1 / p) + 1 ≠ 0)])
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume := by
    simpa only [sub_eq_add_neg] using
      MeasureTheory.measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (-y)
  have htr_eq : eLpNorm (fun x ↦ v (x - y) - g (x - y)) (ENNReal.ofReal p) volume =
      eLpNorm (v - g) (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving
      (hv.aestronglyMeasurable.sub hg_c.continuous.aestronglyMeasurable) hmp
  have hspl : (fun x ↦ v (x - y) - v x) =
      ((fun x ↦ v (x - y) - g (x - y)) + (fun x ↦ g (x - y) - g x)) + (g - v) :=
    funext fun x ↦ by simp
  rw [hspl]
  calc eLpNorm (((fun x ↦ v (x - y) - g (x - y)) + (fun x ↦ g (x - y) - g x)) + (g - v))
          (ENNReal.ofReal p) volume
      ≤ eLpNorm ((fun x ↦ v (x - y) - g (x - y)) + (fun x ↦ g (x - y) - g x))
          (ENNReal.ofReal p) volume + eLpNorm (g - v) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le hp_one
    _ ≤ (eLpNorm (fun x ↦ v (x - y) - g (x - y)) (ENNReal.ofReal p) volume +
          eLpNorm (fun x ↦ g (x - y) - g x) (ENNReal.ofReal p) volume) +
          eLpNorm (v - g) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_sub_comm g v (ENNReal.ofReal p) volume]
        exact add_le_add (eLpNorm_add_le hp_one) le_rfl
    _ ≤ (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) + ENNReal.ofReal (η / 3) := by
        rw [htr_eq]
        exact add_le_add (add_le_add hg_bd hg_tr) hg_bd
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- Strong `L^p` convergence of mollifications `mollifyFn (k + 1)⁻¹ v → v` (`1 ≤ p < ∞`). -/
theorem tendsto_eLpNorm_mollifyFn_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ} (hp1 : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) v x - v x)
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨0, fun _ _ ↦ le_top⟩
  set η : ℝ := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨δ, hδ, htr⟩ := eLpNorm_translate_sub_lt hp1 hv hη
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun k hk ↦ ?_⟩
  set rad : ℝ := ((k : ℝ) + 1)⁻¹
  have hrad_pos : 0 < rad := by positivity
  have hrad_lt : rad < δ := by
    rw [inv_lt_comm₀ (by positivity) hδ]
    linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  set φ := stdMollifier d rad hrad_pos
  have hsub_eq : ∀ x, mollifyFn rad hrad_pos v x - v x =
      ∫ y, φ.normed volume y • (v (x - y) - v x) := fun x ↦ by
    rw [mollifyFn_eq_conv]
    have hi1 : Integrable (fun y ↦ φ.normed volume y • v (x - y)) volume := by
      have hloc := hv.locallyIntegrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
      have hloc_x : LocallyIntegrable (fun y ↦ v (x - y)) volume := fun y ↦ by
        obtain ⟨s, hs, hi⟩ := hloc (x - y)
        refine ⟨(fun t ↦ x - t) ⁻¹' s,
          (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
        exact ((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
          (Homeomorph.subLeft x).measurableEmbedding).mpr hi
      exact hloc_x.integrable_smul_left_of_hasCompactSupport
        φ.continuous_normed φ.hasCompactSupport_normed
    have hi2 : Integrable (fun y ↦ φ.normed volume y • v x) volume :=
      φ.integrable_normed.smul_const (v x)
    have hv_eq : ∫ y, φ.normed volume y • v x = v x := by
      rw [integral_smul_const, φ.integral_normed, one_smul]
    conv_lhs => rw [← hv_eq]
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
  -- Jensen / Hölder on `y`: `‖∫ φ(y) • (v(x-y) - v(x))‖ₑ^p ≤ ∫⁻ φ(y) * ‖v(x-y) - v(x)‖ₑ^p`
  have hpt : ∀ x, ‖mollifyFn rad hrad_pos v x - v x‖ₑ ^ p ≤
      ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p := fun x ↦ by
    rw [hsub_eq x]
    have hnorm : ‖∫ y, φ.normed volume y • (v (x - y) - v x)‖ₑ ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y ↦ enorm_smul _ _)
    by_cases hp_eq : p = 1
    · subst hp_eq; simpa using hnorm
    · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
      set q : ℝ := p / (p - 1)
      have hpq : q.HolderConjugate p :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div (by linarith)).mpr (by linarith), by
          dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
      have hfac : ∀ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ =
          ‖φ.normed volume y‖ₑ ^ (1 / q) * (‖φ.normed volume y‖ₑ ^ (1 / p) * ‖v (x - y) - v x‖ₑ) :=
        fun y ↦ by
          by_cases hKy : ‖φ.normed volume y‖ₑ = 0
          · rw [hKy, zero_mul, ENNReal.zero_rpow_of_pos (by dsimp [q]; positivity), zero_mul]
          · rw [← mul_assoc, ← ENNReal.rpow_add _ _ hKy enorm_ne_top,
              show 1 / q + 1 / p = 1 by
                dsimp [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring,
              ENNReal.rpow_one]
      have hle_h := calc ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ
          = ∫⁻ y, ‖φ.normed volume y‖ₑ ^ (1 / q) *
              (‖φ.normed volume y‖ₑ ^ (1 / p) * ‖v (x - y) - v x‖ₑ) := lintegral_congr hfac
        _ ≤ (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) *
              (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / p) * ‖v (x - y) - v x‖ₑ) ^ p) ^ (1 / p) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
              (φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _)
              ((φ.integrable_normed.aestronglyMeasurable.enorm.pow_const _).mul
                (((hv.aestronglyMeasurable.comp_measurePreserving
                  (Measure.measurePreserving_sub_left volume x)).sub
                  aestronglyMeasurable_const).enorm))
        _ = (∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p) ^ (1 / p) := by
            have h1 : (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
              have : (fun y ↦ (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) =
                  fun y ↦ ‖φ.normed volume y‖ₑ := funext fun y ↦ by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (by dsimp [q]; positivity),
                  ENNReal.rpow_one]
              rw [this, lintegral_enorm_stdMollifier_normed, ENNReal.one_rpow]
            rw [h1, one_mul]
            congr 1; refine lintegral_congr fun y ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
              ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hpow := ENNReal.rpow_le_rpow (hnorm.trans hle_h) hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  have hton : ∫⁻ x, ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p ≤
      ENNReal.ofReal (η ^ p) := by
    have hsub_meas : Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2) :=
      measurable_fst.sub measurable_snd
    have hqmp : Measure.QuasiMeasurePreserving
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2)
        (volume.prod volume) volume := by
      refine ⟨hsub_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
      rw [Measure.map_apply hsub_meas hs, Measure.prod_apply (hs.preimage hsub_meas)]
      have hz : ∀ x : EuclideanSpace ℝ (Fin d),
          volume (Prod.mk x ⁻¹'
            ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2) ⁻¹' s))
            = 0 := fun x ↦ by
        change volume ((fun y ↦ x - y) ⁻¹' s) = 0
        rw [(volume.measurePreserving_sub_left x).measure_preimage hs.nullMeasurableSet]
        exact hs0
      simp [hz]
    have hm_t : AEMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖φ.normed volume q.2‖ₑ * ‖v (q.1 - q.2) - v q.1‖ₑ ^ p)
        (volume.prod volume) :=
      (φ.integrable_normed.aestronglyMeasurable.enorm.comp_snd
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).mul
        (((hv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
          (hv.aestronglyMeasurable.comp_fst
            (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))))).enorm.pow_const p)
    rw [lintegral_lintegral_swap hm_t]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ x, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p ≤
          ‖φ.normed volume y‖ₑ * ENNReal.ofReal (η ^ p) := fun y ↦ by
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      by_cases hy : ‖y‖ < rad
      · have hbd := htr y (lt_trans hy hrad_lt)
        have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) volume volume := by
          simpa only [sub_eq_add_neg] using
            MeasureTheory.measurePreserving_add_right
              (volume : Measure (EuclideanSpace ℝ (Fin d))) (-y)
        change eLpNorm ((v ∘ fun x ↦ x - y) - v) (ENNReal.ofReal p) volume ≤ _ at hbd
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top
          ((hv.aestronglyMeasurable.comp_measurePreserving hmp).sub hv.aestronglyMeasurable),
          ENNReal.toReal_ofReal hp_pos.le] at hbd
        have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hη.le hp_pos.le] at hpow
        exact mul_le_mul' le_rfl hpow
      · have hφ0 : φ.normed volume y = 0 := by
          rw [ContDiffBump.normed_def,
            φ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hy), zero_div]
        simp [hφ0]
    calc ∫⁻ y, ∫⁻ x, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p
        ≤ ∫⁻ y, ‖φ.normed volume y‖ₑ * ENNReal.ofReal (η ^ p) := lintegral_mono hinner
      _ = (∫⁻ y, ‖φ.normed volume y‖ₑ) * ENNReal.ofReal (η ^ p) :=
          lintegral_mul_const'' _ φ.integrable_normed.aestronglyMeasurable.enorm
      _ = ENNReal.ofReal (η ^ p) := by rw [lintegral_enorm_stdMollifier_normed, one_mul]
  have hsub_m := (memLp_mollifyFn hp1 hrad_pos hv).aestronglyMeasurable.sub hv.aestronglyMeasurable
  change eLpNorm (mollifyFn rad hrad_pos v - v) (ENNReal.ofReal p) volume ≤ ε
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hsub_m,
    ENNReal.toReal_ofReal hp_pos.le]
  calc (∫⁻ x, ‖mollifyFn rad hrad_pos v x - v x‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ x, ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖v (x - y) - v x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ ≤ (ENNReal.ofReal (η ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hton (by positivity)
    _ = ENNReal.ofReal η := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hη.le _) (by positivity),
          ← Real.rpow_mul hη.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Weak first partial derivative `∂_j u = g` on `ℝ^d`: both are locally integrable and
`∫ φ • g = -∫ (∂_j φ) • u` for all `φ ∈ C_c^∞(ℝ^d, ℝ)`. -/
@[nolint unusedArguments]
def HasWeakPartial {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (j : Fin d)
    (u g : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, φ x • g x = -∫ x, fderiv ℝ φ x (stdBasis d j) • u x

/-- Weak second partial derivative `∂_i ∂_j u = w` on `ℝ^d`: both are locally integrable and
`∫ φ • w = ∫ (∂_j (∂_i φ)) • u` for all `φ ∈ C_c^∞(ℝ^d, ℝ)`. -/
@[nolint unusedArguments]
def HasWeakPartialTwo {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (i j : Fin d)
    (u w : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable w volume ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, φ x • w x =
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j) • u x

/-- Weak Laplacian `Δu = f` on `ℝ^d`: both are locally integrable and
`∫ φ • f = ∫ (Δφ) • u` for all `φ ∈ C_c^∞(ℝ^d, ℝ)`. -/
@[nolint unusedArguments]
def HasWeakLaplacian {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (u f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable f volume ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, φ x • f x =
      ∫ x, (∑ k : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) • u x

/-- Membership in the Sobolev space `W^{2,p}(ℝ^d, F)` with weak first derivatives `g` and
weak second derivatives `h`: `u`, `g j`, and `h i j` all lie in `L^p(ℝ^d, F)`. -/
structure MemW2p {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (p : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d) → F)
    (g : Fin d → EuclideanSpace ℝ (Fin d) → F)
    (h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → F) : Prop where
  /-- `u ∈ L^p(ℝ^d, F)`. -/
  memLp_u : MemLp u p volume
  /-- Each weak first derivative `∂_j u = g j ∈ L^p(ℝ^d, F)`. -/
  memLp_g : ∀ j, MemLp (g j) p volume
  /-- Each weak second derivative `∂_i ∂_j u = h i j ∈ L^p(ℝ^d, F)`. -/
  memLp_h : ∀ i j, MemLp (h i j) p volume
  /-- Weak first-derivative integration-by-parts identity. -/
  weak_g : ∀ j, HasWeakPartial j u (g j)
  /-- Weak second-derivative integration-by-parts identity. -/
  weak_h : ∀ i j, HasWeakPartial i (g j) (h i j)

lemma MemW2p.hasWeakPartialTwo {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin d) → F}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → F}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → F}
    (hu : MemW2p p u g h) (i j : Fin d) :
    HasWeakPartialTwo i j u (h i j) := by
  refine ⟨(hu.weak_g j).1, (hu.weak_h i j).2.1, fun φ hφ_c hφ_cs ↦ ?_⟩
  rw [(hu.weak_h i j).2.2 φ hφ_c hφ_cs]
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ φ y (stdBasis d i)) :=
    (hφ_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hψ_cs : HasCompactSupport (fun y ↦ fderiv ℝ φ y (stdBasis d i)) :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy ↦ by
      by_contra hnot
      have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      have h0 : fderiv ℝ φ y (stdBasis d i) = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      exact hy h0
  rw [(hu.weak_g j).2.2 _ hψ_c hψ_cs, neg_neg]

lemma MemW2p.hasWeakLaplacian {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → F}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → F}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → F}
    (hu : MemW2p p u g h) :
    HasWeakLaplacian u (fun x ↦ ∑ k : Fin d, h k k x) := by
  refine ⟨hu.memLp_u.locallyIntegrable hp, ?_, ?_⟩
  · exact locallyIntegrable_finsetSum Finset.univ fun k _ ↦ (hu.weak_h k k).2.1
  · intro φ hφ_c hφ_cs
    simp_rw [Finset.smul_sum, Finset.sum_smul]
    rw [integral_finsetSum Finset.univ fun k _ ↦
        (hu.weak_h k k).2.1.integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs,
      integral_finsetSum Finset.univ fun k _ ↦ by
        have hψ2_c : ContDiff ℝ (⊤ : ℕ∞)
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) :=
          (((hφ_c.fderiv_right le_rfl).clm_apply contDiff_const).fderiv_right le_rfl).clm_apply
            contDiff_const
        have hψ2_cs : HasCompactSupport
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy ↦ by
            by_contra hnot
            have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
                fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
            have hev1 : (fun z ↦ fderiv ℝ φ z (stdBasis d k)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
              filter_upwards [eventually_eventually_nhds.mpr hev] with z hz
              rw [Filter.EventuallyEq.fderiv_eq hz, fderiv_const_apply]; simp
            have h0 : fderiv ℝ (fun z ↦ fderiv ℝ φ z (stdBasis d k)) y (stdBasis d k) = 0 := by
              rw [hev1.fderiv_eq, fderiv_const_apply]; simp
            exact hy h0
        exact (hu.hasWeakPartialTwo k k).1.integrable_smul_left_of_hasCompactSupport
          hψ2_c.continuous hψ2_cs]
    exact Finset.sum_congr rfl fun k _ ↦ (hu.hasWeakPartialTwo k k).2.2 φ hφ_c hφ_cs

/-- Differentiation under the integral sign for convolution with a smooth compactly supported
real kernel `ψ ∈ C_c^∞(ℝ^d, ℝ)` against a locally integrable function `v`. -/
@[nolint unusedArguments]
lemma fderiv_conv_left {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : LocallyIntegrable v volume)
    (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ ∫ y, ψ (z - y) • v y) x w =
      ∫ y, fderiv ℝ ψ (x - y) w • v y := by
  obtain ⟨R, hR⟩ := hψ_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set K_y : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x (max R 0 + 1)
  have hψ1_c : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ ψ z) :=
    (hψ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0)).exists_bound_of_continuousOn
      hψ1_c.continuousOn
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self (le_max_right _ _)))
  have hψ1_bd : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ ψ z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0)
    · exact hM z hz
    · have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have hopen := (Metric.isClosed_closedBall
          (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R)).isOpen_compl
        have hmem : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := fun hm ↦
          hz (Metric.closedBall_subset_closedBall (le_max_left R 0) hm)
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hR hm)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hM_nn
  have hint_ball : IntegrableOn v K_y volume := hv.integrableOn_isCompact (isCompact_closedBall _ _)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := K_y.indicator fun y ↦ M * ‖v y‖
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hint_ball.norm.const_mul M)
  have hF_fd : ∀ z ∈ Metric.ball x 1, ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun t ↦ ψ (t - y) • v y) ((fderiv ℝ ψ (z - y)).smulRight (v y)) z :=
    fun z _ y ↦ by
      have h1 : HasFDerivAt (fun t ↦ ψ (t - y)) (fderiv ℝ ψ (z - y)) z :=
        ((hψ_c.differentiable (by simp) (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by ext u; simp)
      exact h1.smul_const (v y)
  have hF_bd : ∀ z ∈ Metric.ball x 1, ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      ‖(fderiv ℝ ψ (z - y)).smulRight (v y)‖ ≤ bound y := fun z hz ↦
    Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ K_y
      · simp only [bound, Set.indicator_of_mem hy]
        exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
          (mul_le_mul_of_nonneg_right (hψ1_bd _) (norm_nonneg _))
      · simp only [bound, Set.indicator_of_notMem hy]
        have hev : ψ =ᶠ[𝓝 (z - y)] fun _ ↦ (0 : ℝ) := by
          have hmem : z - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := fun hm ↦ by
            apply hy
            rw [Metric.mem_closedBall, dist_eq_norm]
            have h1 : ‖z - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hm
            have h2 : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            calc ‖y - x‖ = ‖(z - x) - (z - y)‖ := by congr 1; abel
              _ ≤ ‖z - x‖ + ‖z - y‖ := norm_sub_le _ _
              _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
          filter_upwards [(Metric.isClosed_closedBall
            (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R)).isOpen_compl.mem_nhds hmem] with t ht
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hR hm)
        rw [hev.fderiv_eq, fderiv_const_apply]
        simp
  have hF'_m : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ ψ (x - y)).smulRight (v y)) volume :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) F).aestronglyMeasurable_comp₂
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
    (Eventually.of_forall fun y z hz ↦ by
      by_cases hy : y ∈ K_y
      · simp only [bound, Set.indicator_of_mem hy]
        exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
          (mul_le_mul_of_nonneg_right (hψ1_bd _) (norm_nonneg _))
      · simp only [bound, Set.indicator_of_notMem hy]
        have hev : ψ =ᶠ[𝓝 (z - y)] fun _ ↦ (0 : ℝ) := by
          have hmem : z - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := fun hm ↦ by
            apply hy
            rw [Metric.mem_closedBall, dist_eq_norm]
            have h1 : ‖z - y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hm
            have h2 : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            calc ‖y - x‖ = ‖(z - x) - (z - y)‖ := by congr 1; abel
              _ ≤ ‖z - x‖ + ‖z - y‖ := norm_sub_le _ _
              _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
          filter_upwards [(Metric.isClosed_closedBall
            (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R)).isOpen_compl.mem_nhds hmem] with t ht
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hR hm)
        rw [hev.fderiv_eq, fderiv_const_apply]
        simp)
    hbound_int
    (Eventually.of_forall fun y z hz ↦ hF_fd z hz y)
  change HasFDerivAt (fun z ↦ ∫ y, ψ (z - y) • v y)
    (∫ y, (fderiv ℝ ψ (x - y)).smulRight (v y)) x at hres
  rw [hres.fderiv, ContinuousLinearMap.integral_apply
    (Integrable.mono' hbound_int hF'_m (hF_bd x (Metric.mem_ball_self zero_lt_one)))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)

/-- Exact commutation of partial derivative with mollification for weak derivatives:
`∂_j (η_ε * u) = η_ε * (∂_j u)`. -/
lemma partial_mollifyFn_eq_mollifyFn_weak {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (j : Fin d) {ε : ℝ} (hε : 0 < ε)
    {u g : EuclideanSpace ℝ (Fin d) → F} (hw : HasWeakPartial j u g)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (mollifyFn ε hε u) x (stdBasis d j) = mollifyFn ε hε g x := by
  set ψ := (stdMollifier d ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (stdMollifier d ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (stdMollifier d ε hε).hasCompactSupport_normed
  rw [show fderiv ℝ (mollifyFn ε hε u) x (stdBasis d j) =
      ∫ y, fderiv ℝ ψ (x - y) (stdBasis d j) • u y from
    fderiv_conv_left hψ_c hψ_cs hw.1 x (stdBasis d j)]
  let φ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ (x - y)
  have hφx_c : ContDiff ℝ (⊤ : ℕ∞) φ_x := hψ_c.comp (contDiff_const.sub contDiff_id)
  have hφx_cs : HasCompactSupport φ_x := hψ_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hfd : ∀ y, fderiv ℝ φ_x y (stdBasis d j) = -fderiv ℝ ψ (x - y) (stdBasis d j) := fun y ↦ by
    have h1 : HasFDerivAt φ_x (-(fderiv ℝ ψ (x - y))) y :=
      ((hψ_c.differentiable (by simp) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).congr_fderiv (by ext w; simp)
    rw [h1.fderiv]; simp
  have hibp := hw.2.2 φ_x hφx_c hφx_cs
  change ∫ y, fderiv ℝ ψ (x - y) (stdBasis d j) • u y = ∫ y, φ_x y • g y
  rw [hibp, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [hfd y, neg_smul, neg_neg])

/-- Exact commutation of second partial derivative with mollification for weak derivatives:
`∂_i ∂_j (η_ε * u) = η_ε * (∂_i ∂_j u)`. -/
lemma partial_two_mollifyFn_eq_mollifyFn_weak {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (i j : Fin d) {ε : ℝ} (hε : 0 < ε)
    {u w : EuclideanSpace ℝ (Fin d) → F} (hw : HasWeakPartialTwo i j u w)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn ε hε u) y (stdBasis d i)) x (stdBasis d j) =
      mollifyFn ε hε w x := by
  set ψ := (stdMollifier d ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (stdMollifier d ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (stdMollifier d ε hε).hasCompactSupport_normed
  have h1 : (fun y ↦ fderiv ℝ (mollifyFn ε hε u) y (stdBasis d i)) =
      fun y ↦ ∫ z, fderiv ℝ ψ (y - z) (stdBasis d i) • u z :=
    funext fun y ↦ fderiv_conv_left hψ_c hψ_cs hw.1 y (stdBasis d i)
  rw [h1]
  set ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψ z (stdBasis d i)
  have hψ₁_c : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hψ₁_cs : HasCompactSupport ψ₁ :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hψ_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
      exact hz (by dsimp [ψ₁]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
  rw [fderiv_conv_left hψ₁_c hψ₁_cs hw.1 x (stdBasis d j)]
  let φ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ψ (x - z)
  have hφx_c : ContDiff ℝ (⊤ : ℕ∞) φ_x := hψ_c.comp (contDiff_const.sub contDiff_id)
  have hφx_cs : HasCompactSupport φ_x := hψ_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hfd1 : (fun z ↦ fderiv ℝ φ_x z (stdBasis d i)) = fun z ↦ -ψ₁ (x - z) := funext fun z ↦ by
    have ha : HasFDerivAt φ_x (-(fderiv ℝ ψ (x - z))) z :=
      ((hψ_c.differentiable (by simp) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).congr_fderiv (by ext t; simp)
    rw [ha.fderiv]; simp [ψ₁]
  have hfd2 : ∀ z, fderiv ℝ (fun t ↦ fderiv ℝ φ_x t (stdBasis d i)) z (stdBasis d j) =
      fderiv ℝ ψ₁ (x - z) (stdBasis d j) := fun z ↦ by
    rw [hfd1]
    have ha : HasFDerivAt (fun t ↦ -ψ₁ (x - t)) (fderiv ℝ ψ₁ (x - z)) z :=
      (((hψ₁_c.differentiable (by simp) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).neg).congr_fderiv (by ext t; simp)
    rw [ha.fderiv]
  change ∫ y, fderiv ℝ ψ₁ (x - y) (stdBasis d j) • u y = ∫ y, φ_x y • w y
  rw [hw.2.2 φ_x hφx_c hφx_cs]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hfd2 y])

/-- Exact commutation of Laplacian with mollification for weak Laplacian:
`Δ (η_ε * u) = η_ε * (Δu)`. -/
lemma laplacian_mollifyFn_eq_mollifyFn_weak {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ε : ℝ} (hε : 0 < ε)
    {u f : EuclideanSpace ℝ (Fin d) → F} (hw : HasWeakLaplacian u f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn ε hε u) y (stdBasis d k)) x (stdBasis d k) =
      mollifyFn ε hε f x := by
  set ψ := (stdMollifier d ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (stdMollifier d ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (stdMollifier d ε hε).hasCompactSupport_normed
  have hterm : ∀ k : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn ε hε u) y (stdBasis d k)) x (stdBasis d k) =
        ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (stdBasis d k)) (x - y) (stdBasis d k) • u y :=
    fun k ↦ by
      have h1 : (fun y ↦ fderiv ℝ (mollifyFn ε hε u) y (stdBasis d k)) =
          fun y ↦ ∫ z, fderiv ℝ ψ (y - z) (stdBasis d k) • u z :=
        funext fun y ↦ fderiv_conv_left hψ_c hψ_cs hw.1 y (stdBasis d k)
      rw [h1]
      set ψk : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψ z (stdBasis d k)
      have hψk_c : ContDiff ℝ (⊤ : ℕ∞) ψk := (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
      have hψk_cs : HasCompactSupport ψk :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
          by_contra hnot
          have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (hψ_cs.isClosed.isOpen_compl.mem_nhds hnot)
              fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
          exact hz (by dsimp [ψk]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
      exact fderiv_conv_left hψk_c hψk_cs hw.1 x (stdBasis d k)
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ by
    set ψkk : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ ψ t (stdBasis d k)) z (stdBasis d k)
    have hψk_c : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ fderiv ℝ ψ t (stdBasis d k)) :=
      (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
    have hψkk_c : ContDiff ℝ (⊤ : ℕ∞) ψkk := (hψk_c.fderiv_right le_rfl).clm_apply contDiff_const
    have hψkk_cs : HasCompactSupport ψkk :=
      HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hψ_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
        have hev1 : (fun t ↦ fderiv ℝ ψ t (stdBasis d k)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hev] with t ht
          rw [Filter.EventuallyEq.fderiv_eq ht, fderiv_const_apply]; simp
        exact hz (by dsimp [ψkk]; rw [hev1.fderiv_eq, fderiv_const_apply]; simp)
    exact hw.1.integrable_smul_left_of_hasCompactSupport
      (hψkk_c.continuous.comp (continuous_const.sub continuous_id))
      (hψkk_cs.comp_homeomorph (Homeomorph.subLeft x))]
  let φ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ψ (x - z)
  have hφx_c : ContDiff ℝ (⊤ : ℕ∞) φ_x := hψ_c.comp (contDiff_const.sub contDiff_id)
  have hφx_cs : HasCompactSupport φ_x := hψ_cs.comp_homeomorph (Homeomorph.subLeft x)
  change ∫ y, ∑ k : Fin d, _ = ∫ y, φ_x y • f y
  rw [hw.2.2 φ_x hφx_c hφx_cs]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set ψk : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψ z (stdBasis d k)
  have hψk_c : ContDiff ℝ (⊤ : ℕ∞) ψk := (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hfd1 : (fun z ↦ fderiv ℝ φ_x z (stdBasis d k)) = fun z ↦ -ψk (x - z) := funext fun z ↦ by
    have ha : HasFDerivAt φ_x (-(fderiv ℝ ψ (x - z))) z :=
      ((hψ_c.differentiable (by simp) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).congr_fderiv (by ext t; simp)
    rw [ha.fderiv]; simp [ψk]
  rw [hfd1]
  have ha : HasFDerivAt (fun t ↦ -ψk (x - t)) (fderiv ℝ ψk (x - y)) y :=
    (((hψk_c.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg).congr_fderiv (by ext t; simp)
  rw [ha.fderiv]

/-- For `v ∈ L^p(ℝ^d, F)` (`1 ≤ p < ∞`), every first partial derivative of `mollifyFn ε hε v` lies
in `L^p(ℝ^d, F)`. -/
lemma memLp_partial_mollifyFn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (j : Fin d) {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    MemLp (fun x ↦ fderiv ℝ (mollifyFn ε hε v) x (stdBasis d j)) (ENNReal.ofReal p) volume := by
  have hloc := hv.locallyIntegrable
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
  set ψ := (stdMollifier d ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (stdMollifier d ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (stdMollifier d ε hε).hasCompactSupport_normed
  set ψj : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψ z (stdBasis d j)
  have hψj_c : ContDiff ℝ (⊤ : ℕ∞) ψj := (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hψj_cs : HasCompactSupport ψj :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hψ_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
      exact hz (by dsimp [ψj]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
  have heq : (fun x ↦ fderiv ℝ (mollifyFn ε hε v) x (stdBasis d j)) =
      fun x ↦ ∫ y, ψj y • v (x - y) := funext fun x ↦ by
    change fderiv ℝ (fun z ↦ ∫ y, ψ (z - y) • v y) x (stdBasis d j) = _
    rw [fderiv_conv_left hψ_c hψ_cs hloc x (stdBasis d j)]
    have h := MeasureTheory.integral_sub_left_eq_self (fun y ↦ ψj (x - y) • v y) volume x
    simpa only [sub_sub_cancel] using h.symm
  rw [heq]
  have hψj_int : Integrable ψj volume := hψj_c.continuous.integrable_of_hasCompactSupport hψj_cs
  rw [memLp_iff]
  refine lt_of_le_of_lt (eLpNorm_conv_le hp1 hψj_int hv) ?_
  have hK_fin : ∫⁻ y, ‖ψj y‖ₑ ≠ ⊤ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hψj_int]; exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK_fin) hv.eLpNorm_lt_top

/-- For `v ∈ L^p(ℝ^d, F)` (`1 ≤ p < ∞`), every second partial derivative of `mollifyFn ε hε v` lies
in `L^p(ℝ^d, F)`. -/
lemma memLp_partial_two_mollifyFn {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (i j : Fin d) {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn ε hε v) y (stdBasis d i)) x
        (stdBasis d j)) (ENNReal.ofReal p) volume := by
  have hloc := hv.locallyIntegrable
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
  set ψ := (stdMollifier d ε hε).normed volume
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ := (stdMollifier d ε hε).contDiff_normed
  have hψ_cs : HasCompactSupport ψ := (stdMollifier d ε hε).hasCompactSupport_normed
  set ψi : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψ z (stdBasis d i)
  have hψi_c : ContDiff ℝ (⊤ : ℕ∞) ψi := (hψ_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hψi_cs : HasCompactSupport ψi :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hψ_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
      exact hz (by dsimp [ψi]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
  set ψij : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ ψi z (stdBasis d j)
  have hψij_c : ContDiff ℝ (⊤ : ℕ∞) ψij := (hψi_c.fderiv_right le_rfl).clm_apply contDiff_const
  have hψij_cs : HasCompactSupport ψij :=
    HasCompactSupport.of_support_subset_isCompact hψi_cs.isCompact fun z hz ↦ by
      by_contra hnot
      have hev : ψi =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hψi_cs.isClosed.isOpen_compl.mem_nhds hnot)
          fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
      exact hz (by dsimp [ψij]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
  have heq : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn ε hε v) y (stdBasis d i)) x
        (stdBasis d j)) = fun x ↦ ∫ y, ψij y • v (x - y) := funext fun x ↦ by
    have h1 : (fun y ↦ fderiv ℝ (mollifyFn ε hε v) y (stdBasis d i)) =
        fun y ↦ ∫ z, ψi (y - z) • v z :=
      funext fun y ↦ fderiv_conv_left hψ_c hψ_cs hloc y (stdBasis d i)
    rw [h1, fderiv_conv_left hψi_c hψi_cs hloc x (stdBasis d j)]
    have h := MeasureTheory.integral_sub_left_eq_self (fun y ↦ ψij (x - y) • v y) volume x
    simpa only [sub_sub_cancel] using h.symm
  have hψij_int : Integrable ψij volume := hψij_c.continuous.integrable_of_hasCompactSupport hψij_cs
  rw [memLp_iff, heq]
  refine lt_of_le_of_lt (eLpNorm_conv_le hp1 hψij_int hv) ?_
  have hK_fin : ∫⁻ y, ‖ψij y‖ₑ ≠ ⊤ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hψij_int]; exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK_fin) hv.eLpNorm_lt_top

/-- Smooth compactly supported unit cutoff bump `χ ≡ 1` on `closedBall 0 1`, `0` outside `ball 0 2`.
-/
def cutoffBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Scaled cutoff function `χ_R(x) = χ(R⁻¹ • x)`. -/
def cutoffFn (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cutoffBump d (R⁻¹ • x)

lemma cutoffFn_contDiff {d : ℕ} (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffFn d R) :=
  (cutoffBump d).contDiff.comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFn_hasCompactSupport {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffFn d R) :=
  (cutoffBump d).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

lemma cutoffFn_nonneg {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cutoffFn d R x := (cutoffBump d).nonneg

lemma cutoffFn_le_one {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoffFn d R x ≤ 1 := (cutoffBump d).le_one

lemma cutoffFn_eq_one_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    cutoffFn d R x = 1 :=
  (cutoffBump d).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hR).mpr (by dsimp [cutoffBump]; linarith))

lemma tendsto_cutoffMul_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp1 : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v (ENNReal.ofReal p) volume) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ cutoffFn d ((k : ℝ) + 1) x • v x - v x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hfin : ∫⁻ x, ‖v x‖ₑ ^ p ≠ ⊤ := by
    have := hv.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le] at this
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at this; exact this rfl
  have hlint : Tendsto (fun k : ℕ ↦
      ∫⁻ x, ‖cutoffFn d ((k : ℝ) + 1) x • v x - v x‖ₑ ^ p) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞) by simp]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖v x‖ₑ ^ p)
      (fun k ↦ (((cutoffFn_contDiff ((k : ℝ) + 1)).continuous.aestronglyMeasurable.smul
        hv.aestronglyMeasurable).sub hv.aestronglyMeasurable).enorm.pow_const p)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [show cutoffFn d ((k : ℝ) + 1) x • v x - v x =
            (cutoffFn d ((k : ℝ) + 1) x - 1) • v x by rw [sub_smul, one_smul], enorm_smul]
        refine mul_le_of_le_one_left zero_le ?_
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_le.mpr
          ⟨by linarith [cutoffFn_nonneg ((k : ℝ) + 1) x],
           by linarith [cutoffFn_le_one ((k : ℝ) + 1) x]⟩))
      hfin
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop N] with k hk
        have h1 : cutoffFn d ((k : ℝ) + 1) x = 1 :=
          cutoffFn_eq_one_of_norm_le (by positivity) (by
            linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
        simp [h1, ENNReal.zero_rpow_of_pos hp_pos]))
  have ht := (ENNReal.continuous_rpow_const (y := 1 / p) |>.tendsto (0 : ℝ≥0∞)).comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p)] at ht
  refine ht.congr fun k ↦ ?_
  have hm := ((cutoffFn_contDiff ((k : ℝ) + 1)).continuous.aestronglyMeasurable.smul
    hv.aestronglyMeasurable).sub hv.aestronglyMeasurable
  change (∫⁻ x, ‖(cutoffFn d ((k : ℝ) + 1) • v - v) x‖ₑ ^ p) ^ (1 / p) =
    eLpNorm (cutoffFn d ((k : ℝ) + 1) • v - v) (ENNReal.ofReal p) volume
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp_pos.le]

/-- **Simultaneous approximation by Schwartz functions in `L^{p₁} ∩ L^{p₂}`** (`1 ≤ p₁, p₂ < ∞`):
for any `f ∈ L^{p₁}(ℝ^d, ℂ) ∩ L^{p₂}(ℝ^d, ℂ)`, there exists `φ_k ∈ 𝓢(ℝ^d, ℂ)` with `φ_k → f` in
both `L^{p₁}` and `L^{p₂}`. -/
lemma schwartz_approx_of_memLp_pair {d : ℕ} {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : MemLp f (ENNReal.ofReal p₁) volume)
    (hf₂ : MemLp f (ENNReal.ofReal p₂) volume) :
    ∃ φ : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Tendsto (fun k ↦ eLpNorm (fun x ↦ φ k x - f x) (ENNReal.ofReal p₁) volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ φ k x - f x) (ENNReal.ofReal p₂) volume) atTop (𝓝 0) := by
  have hp₁_one : 1 ≤ ENNReal.ofReal p₁ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₁
  have hp₂_one : 1 ≤ ENNReal.ofReal p₂ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₂
  have hhex : ∀ k : ℕ, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      eLpNorm (fun x ↦ φ x - f x) (ENNReal.ofReal p₁) volume ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ∧
      eLpNorm (fun x ↦ φ x - f x) (ENNReal.ofReal p₂) volume ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ by
      set ε : ℝ := ((k : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      have hm1 := tendsto_eLpNorm_mollifyFn_sub hp₁ hf₁
      have hm2 := tendsto_eLpNorm_mollifyFn_sub hp₂ hf₂
      obtain ⟨m1, hm1_e⟩ := (hm1.eventually (gt_mem_nhds
        (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).exists
      obtain ⟨m2, hm2_e⟩ := (hm2.eventually (gt_mem_nhds
        (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).exists
      -- pick common mollification radius `r = min ((m1+1)⁻¹) ((m2+1)⁻¹)` by taking `m = max m1 m2`
      have hboth : ∃ m : ℕ,
          eLpNorm (fun x ↦ mollifyFn ((m : ℝ) + 1)⁻¹ (by positivity) f x - f x)
            (ENNReal.ofReal p₁) volume < ENNReal.ofReal (ε / 2) ∧
          eLpNorm (fun x ↦ mollifyFn ((m : ℝ) + 1)⁻¹ (by positivity) f x - f x)
            (ENNReal.ofReal p₂) volume < ENNReal.ofReal (ε / 2) :=
        ((hm1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).and
         (hm2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2))))).exists
      obtain ⟨m, hfm1, hfm2⟩ := hboth
      set r : ℝ := ((m : ℝ) + 1)⁻¹
      have hr : 0 < r := by positivity
      set fm := mollifyFn r hr f
      have hfm_c : ContDiff ℝ (⊤ : ℕ∞) fm :=
        mollifyFn_contDiff_top hr (hf₁.locallyIntegrable hp₁_one)
      have hfm_p1 : MemLp fm (ENNReal.ofReal p₁) volume := memLp_mollifyFn hp₁ hr hf₁
      have hfm_p2 : MemLp fm (ENNReal.ofReal p₂) volume := memLp_mollifyFn hp₂ hr hf₂
      have hc_both : ∃ n : ℕ,
          eLpNorm (fun x ↦ cutoffFn d ((n : ℝ) + 1) x • fm x - fm x)
            (ENNReal.ofReal p₁) volume < ENNReal.ofReal (ε / 2) ∧
          eLpNorm (fun x ↦ cutoffFn d ((n : ℝ) + 1) x • fm x - fm x)
            (ENNReal.ofReal p₂) volume < ENNReal.ofReal (ε / 2) :=
        (((tendsto_cutoffMul_eLpNorm hp₁ hfm_p1).eventually
            (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).and
         ((tendsto_cutoffMul_eLpNorm hp₂ hfm_p2).eventually
            (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2))))).exists
      obtain ⟨n, hcn1, hcn2⟩ := hc_both
      let φ_fn : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ cutoffFn d ((n : ℝ) + 1) x • fm x
      have hφ_c : ContDiff ℝ (⊤ : ℕ∞) φ_fn := (cutoffFn_contDiff _).smul hfm_c
      have hφ_cs : HasCompactSupport φ_fn :=
        (cutoffFn_hasCompactSupport (by positivity)).smul_right
      refine ⟨hφ_cs.toSchwartzMap hφ_c, ?_, ?_⟩
      · have hspl : (fun x ↦ φ_fn x - f x) = (fun x ↦ φ_fn x - fm x) + (fun x ↦ fm x - f x) :=
          funext fun x ↦ by simp
        change eLpNorm (fun x ↦ φ_fn x - f x) (ENNReal.ofReal p₁) volume ≤ ENNReal.ofReal ε
        rw [hspl]
        calc eLpNorm ((fun x ↦ φ_fn x - fm x) + (fun x ↦ fm x - f x)) (ENNReal.ofReal p₁) volume
            ≤ eLpNorm (fun x ↦ φ_fn x - fm x) (ENNReal.ofReal p₁) volume +
              eLpNorm (fun x ↦ fm x - f x) (ENNReal.ofReal p₁) volume := eLpNorm_add_le hp₁_one
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hcn1.le hfm1.le
          _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      · have hspl : (fun x ↦ φ_fn x - f x) = (fun x ↦ φ_fn x - fm x) + (fun x ↦ fm x - f x) :=
          funext fun x ↦ by simp
        change eLpNorm (fun x ↦ φ_fn x - f x) (ENNReal.ofReal p₂) volume ≤ ENNReal.ofReal ε
        rw [hspl]
        calc eLpNorm ((fun x ↦ φ_fn x - fm x) + (fun x ↦ fm x - f x)) (ENNReal.ofReal p₂) volume
            ≤ eLpNorm (fun x ↦ φ_fn x - fm x) (ENNReal.ofReal p₂) volume +
              eLpNorm (fun x ↦ fm x - f x) (ENNReal.ofReal p₂) volume := eLpNorm_add_le hp₂_one
          _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hcn2.le hfm2.le
          _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  choose φ hφ1 hφ2 using hhex
  have hinv0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  exact ⟨φ,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0 (fun _ ↦ zero_le) hφ1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv0 (fun _ ↦ zero_le) hφ2⟩

/-- Compatibility of `rieszTransformLp` across exponents `1 < p, q < ∞`:
if `f ∈ L^p(ℝ^d, ℂ) ∩ L^q(ℝ^d, ℂ)`, then `R_j^{(p)} f =ᵐ R_j^{(q)} f`. -/
theorem rieszTransformLp_compat {d : ℕ} (hd : 0 < d) (j : Fin d) {p q : ℝ}
    (hp1 : 1 < p) (hq1 : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfp : MemLp f (ENNReal.ofReal p) volume)
    (hfq : MemLp f (ENNReal.ofReal q) volume) :
    (rieszTransformLp hd j hp1 (hfp.toLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (rieszTransformLp hd j hq1 (hfq.toLp f) : EuclideanSpace ℝ (Fin d) → ℂ) := by
  obtain ⟨φ, hφp, hφq⟩ := schwartz_approx_of_memLp_pair hp1.le hq1.le hfp hfq
  have hlim_p : Tendsto (fun k ↦ (φ k).toLp (ENNReal.ofReal p) volume) atTop (𝓝 (hfp.toLp f)) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm f hfp ?_
    refine hφp.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(φ k).coeFn_toLp _ volume] with x hx; rw [Pi.sub_apply, hx]
  have hlim_q : Tendsto (fun k ↦ (φ k).toLp (ENNReal.ofReal q) volume) atTop (𝓝 (hfq.toLp f)) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm f hfq ?_
    refine hφq.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(φ k).coeFn_toLp _ volume] with x hx; rw [Pi.sub_apply, hx]
  have hRp := (rieszTransformLp hd j hp1).continuous.continuousAt.tendsto.comp hlim_p
  have hRq := (rieszTransformLp hd j hq1).continuous.continuousAt.tendsto.comp hlim_q
  obtain ⟨ns, hns_mono, hns_p⟩ := (tendstoInMeasure_of_tendsto_Lp hRp).exists_seq_tendsto_ae
  have hRq' := hRq.comp hns_mono.tendsto_atTop
  obtain ⟨ms, hms_mono, hms_q⟩ := (tendstoInMeasure_of_tendsto_Lp hRq').exists_seq_tendsto_ae
  have hagree_p : ∀ k, (rieszTransformLp hd j hp1 ((φ k).toLp _ volume) : _ → ℂ) =ᵐ[volume]
      rieszTransform j (φ k) := fun k ↦ rieszTransformLp_ae_eq_schwartz hd j hp1 (φ k)
  have hagree_q : ∀ k, (rieszTransformLp hd j hq1 ((φ k).toLp _ volume) : _ → ℂ) =ᵐ[volume]
      rieszTransform j (φ k) := fun k ↦ rieszTransformLp_ae_eq_schwartz hd j hq1 (φ k)
  filter_upwards [hns_p, hms_q, ae_all_iff.mpr hagree_p, ae_all_iff.mpr hagree_q]
    with x hxp hxq hap haq
  have hp' : Tendsto (fun s ↦ rieszTransform j (φ (ns (ms s))) x) atTop
      (𝓝 (rieszTransformLp hd j hp1 (hfp.toLp f) x)) :=
    (hxp.comp hms_mono.tendsto_atTop).congr fun s ↦ hap (ns (ms s))
  have hq' : Tendsto (fun s ↦ rieszTransform j (φ (ns (ms s))) x) atTop
      (𝓝 (rieszTransformLp hd j hq1 (hfq.toLp f) x)) :=
    hxq.congr fun s ↦ haq (ns (ms s))
  exact tendsto_nhds_unique hp' hq'

/-- **Exact Riesz transform agrees with `rieszConvLp` limit on `L¹ ∩ L^p`** (`1 < p < ∞`):
`rieszConv j (k + 2)⁻¹ f → rieszTransformLp j f` in `L^p(ℝ^d, ℂ)`. -/
lemma tendsto_rieszConv_lp_of_integrable_memLp {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ}
    (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf1 : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszTransformLp hd j hp1 (hfp.toLp f) x)
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp_one : 1 ≤ ENNReal.ofReal p := Fact.out
  obtain ⟨φ, _, hφp⟩ := schwartz_approx_of_memLp_pair le_rfl hp1.le
    (ENNReal.ofReal_one.symm ▸ memLp_one_iff_integrable.mpr hf1) hfp
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨0, fun _ _ ↦ le_top⟩
  set η : ℝ := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
  set C : ℝ := rieszLpConst d p
  have hC_nn : 0 ≤ C := rieszLpConst_nonneg d hp1
  obtain ⟨m, hm⟩ := (hφp.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < η / (3 * (C + 1)))))).exists
  have hmid := tendsto_rieszConv_lp_schwartz hd j hp1 (φ m)
  obtain ⟨N, hN⟩ := (hmid.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < η / 3)))).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
  have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h1 : eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x -
      rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (η / 3) := by
    have heq : (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x -
        rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x) =
        rieszConv j (((k : ℝ) + 2)⁻¹) (fun x ↦ f x - φ m x) := funext fun x ↦ by
      have ha := rieszConv_add hd j hδ0 hδ1 (φ m).integrable (hf1.sub (φ m).integrable) x
      have hf_eq : (⇑(φ m) + (f - ⇑(φ m))) = f := funext fun y ↦ by simp
      rw [hf_eq] at ha
      change rieszConv j _ f x - rieszConv j _ (φ m) x = rieszConv j _ (f - ⇑(φ m)) x
      simpa using congrArg (fun z ↦ z - rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x) ha
    rw [heq]
    calc eLpNorm (rieszConv j (((k : ℝ) + 2)⁻¹) (fun x ↦ f x - φ m x)) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ f x - φ m x) (ENNReal.ofReal p) volume :=
          rieszConv_strong_lp hd j hδ0 hδ1 hp1 (hf1.sub (φ m).integrable)
      _ ≤ ENNReal.ofReal (C + 1) * ENNReal.ofReal (η / (3 * (C + 1))) := by
          rw [show (fun x ↦ f x - φ m x) = f - ⇑(φ m) from rfl,
            eLpNorm_sub_comm f (⇑(φ m)) (ENNReal.ofReal p) volume]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hm.le
      _ = ENNReal.ofReal (η / 3) := by
          rw [← ENNReal.ofReal_mul (by linarith)]; congr 1
          field_simp [(by linarith : C + 1 ≠ 0)]
  have h3 : eLpNorm (fun x ↦ rieszTransform j (φ m) x -
      rieszTransformLp hd j hp1 (hfp.toLp f) x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (η / 3) := by
    have hcongr : eLpNorm (fun x ↦ rieszTransform j (φ m) x -
        rieszTransformLp hd j hp1 (hfp.toLp f) x) (ENNReal.ofReal p) volume =
        eLpNorm (rieszTransformLp hd j hp1 ((φ m).toLp _ volume - hfp.toLp f))
          (ENNReal.ofReal p) volume := by
      apply eLpNorm_congr_ae
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub
        (rieszTransformLp hd j hp1 ((φ m).toLp _ volume))
        (rieszTransformLp hd j hp1 (hfp.toLp f)),
        rieszTransformLp_ae_eq_schwartz hd j hp1 (φ m)] with x hs ha
      rw [hs, Pi.sub_apply, ha]
    rw [hcongr]
    set diffL : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (φ m).toLp _ volume - hfp.toLp f
    calc eLpNorm (rieszTransformLp hd j hp1 diffL) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * eLpNorm diffL (ENNReal.ofReal p) volume :=
          rieszTransformLp_strong_lp hd j hp1 diffL
      _ ≤ ENNReal.ofReal (C + 1) * ENNReal.ofReal (η / (3 * (C + 1))) := by
          have heq_f : eLpNorm diffL (ENNReal.ofReal p) volume =
              eLpNorm (fun x ↦ φ m x - f x) (ENNReal.ofReal p) volume :=
            eLpNorm_congr_ae (by
              filter_upwards [Lp.coeFn_sub ((φ m).toLp _ volume) (hfp.toLp f),
                (φ m).coeFn_toLp _ volume, hfp.coeFn_toLp] with x hs h1 h2
              rw [hs, Pi.sub_apply, h1, h2])
          rw [heq_f]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hm.le
      _ = ENNReal.ofReal (η / 3) := by
          rw [← ENNReal.ofReal_mul (by linarith)]; congr 1
          field_simp [(by linarith : C + 1 ≠ 0)]
  have hspl : (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x -
      rieszTransformLp hd j hp1 (hfp.toLp f) x) =
      ((fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x) +
       (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x - rieszTransform j (φ m) x)) +
      (fun x ↦ rieszTransform j (φ m) x - rieszTransformLp hd j hp1 (hfp.toLp f) x) :=
    funext fun x ↦ by simp
  rw [hspl]
  calc eLpNorm _ (ENNReal.ofReal p) volume
      ≤ (eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x -
            rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x) (ENNReal.ofReal p) volume +
          eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) (φ m) x - rieszTransform j (φ m) x)
            (ENNReal.ofReal p) volume) +
          eLpNorm (fun x ↦ rieszTransform j (φ m) x - rieszTransformLp hd j hp1 (hfp.toLp f) x)
            (ENNReal.ofReal p) volume :=
        (eLpNorm_add_le hp_one).trans (add_le_add (eLpNorm_add_le hp_one) le_rfl)
    _ ≤ (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add h1 (hN k hk).le) h3
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- **Weak `(1, 1)` inequality for the exact Riesz transform on `L¹(ℝ^d, ℂ) ∩ L^p(ℝ^d, ℂ)`**
(`d ≥ 1`, `1 < p < ∞`, [calderonzygmund1952]), with constant `rieszWeakConst d`. This differs from
the general `L¹` statement by applying to the `L^p` extension `rieszTransformLp`. -/
@[main_result, cite calderonzygmund1952 "Section 1 (Weak (1,1) inequality)" (relation := adapted)]
theorem rieszTransformLp_weak_one_one {d : ℕ} (hd : 0 < d) (j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf1 : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam *
        volume {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) x‖ₑ} ≤
      ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖f x‖ₑ := by
  have hp_pos : 0 < p := by linarith
  have hmeas : TendstoInMeasure volume
      (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f) atTop
      (rieszTransformLp hd j hp1 (hfp.toLp f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp_pos).ne'
      (tendsto_rieszConv_lp_of_integrable_memLp hd j hp1 hf1 hfp)
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : volume {x | ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) x‖ₑ} ≤
      liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
        ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop := by
    have h1 : ∀ s : ℕ,
        volume {x | ENNReal.ofReal lam < ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ} =
          ∫⁻ x, {y | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
      fun s ↦ by
        rw [lintegral_indicator
          (measurableSet_lt measurable_const
            (continuous_rieszConv hd j (by positivity)
              (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)]))
              hf1).measurable.enorm),
          setLIntegral_one]
    have h0 : volume {x | ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) x‖ₑ} =
        ∫⁻ x, {y | ENNReal.ofReal lam <
          ‖rieszTransformLp hd j hp1 (hfp.toLp f) y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      rw [lintegral_indicator₀
        (nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).enorm),
        setLIntegral_one]
    rw [h0]
    calc ∫⁻ x, {y | ENNReal.ofReal lam <
            ‖rieszTransformLp hd j hp1 (hfp.toLp f) y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ≤ ∫⁻ x, liminf (fun s : ℕ ↦ {y | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop := by
          refine lintegral_mono_ae (hns_ae.mono fun x hx ↦ ?_)
          by_cases hgt : ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) x‖ₑ
          · rw [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin d) |
                ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) y‖ₑ} from hgt)]
            have hev : ∀ᶠ s in atTop,
                ENNReal.ofReal lam < ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ :=
              hx.enorm.eventually (lt_mem_nhds hgt)
            have ht : Tendsto (fun s : ℕ ↦ {y | ENNReal.ofReal lam <
                ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
                atTop (𝓝 1) :=
              tendsto_const_nhds.congr' (hev.mono fun s hs ↦
                (Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin d) |
                  ENNReal.ofReal lam < ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ} from hs) _).symm)
            rw [ht.liminf_eq]
          · rw [Set.indicator_of_notMem (show x ∉ {y : EuclideanSpace ℝ (Fin d) |
                ENNReal.ofReal lam < ‖rieszTransformLp hd j hp1 (hfp.toLp f) y‖ₑ} from hgt)]
            exact zero_le
      _ ≤ liminf (fun s : ℕ ↦ ∫⁻ x, {y | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop :=
          lintegral_liminf_le fun s ↦ measurable_const.indicator
            (measurableSet_lt measurable_const
              (continuous_rieszConv hd j (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)]))
                hf1).measurable.enorm)
      _ = liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop := by simp_rw [← h1]
  have hmul_le : ENNReal.ofReal lam *
      liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
        ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop ≤
      ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖f x‖ₑ := by
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦
      rieszConv_weak_one_one hd j (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)])) hf1 hlam)
  exact (mul_le_mul' le_rfl hfatou).trans hmul_le

/-- **Off-support Riesz singular-integral representation for compactly supported `f ∈ L^p(ℝ^d, ℂ)`**
(`d ≥ 1`, `1 < p < ∞`, [stein1970]): for a.e. `x ∉ tsupport f`,
`rieszTransformLp j f x = ∫ y, (c_d * (x_j - y_j) / ‖x - y‖^{d+1}) * f y`. This differs from the
textbook statement by stating the identity a.e. outside `tsupport f` for `rieszTransformLp`. -/
@[main_result, cite stein1970 "Chapter II, Section 3 (Off-support kernel representation)"
  (relation := adapted)]
theorem rieszTransformLp_eq_kernel_off_support {d : ℕ} (hd : 0 < d) (j : Fin d)
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfp : MemLp f (ENNReal.ofReal p) volume) (hf_cs : HasCompactSupport f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ∉ tsupport f →
      rieszTransformLp hd j hp1 (hfp.toLp f) x = ∫ y, (rieszKernel j (x - y) : ℂ) * f y := by
  have hp_one : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hf1 : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
      ((hfp.locallyIntegrable hp_one).integrableOn_isCompact hf_cs.isCompact)
  have hmeas : TendstoInMeasure volume
      (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f) atTop
      (rieszTransformLp hd j hp1 (hfp.toLp f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (tendsto_rieszConv_lp_of_integrable_memLp hd j hp1 hf1 hfp)
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hns_ae] with x hx_lim hx
  have hdist : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ tsupport f, r ≤ ‖x - y‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf_cs.isClosed.isOpen_compl x hx
    exact ⟨r, hr, fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt) hy⟩
  obtain ⟨r, hr, hsep⟩ := hdist
  have hlim_conv : Tendsto (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x)
      atTop (𝓝 (∫ y, (rieszKernel j (x - y) : ℂ) * f y)) := by
    unfold rieszConv
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (rieszKernelConst d / r ^ d) * ‖f y‖) ?_ (hf1.norm.const_mul _) ?_ ?_
    · intro k
      exact (Complex.continuous_ofReal.comp
        ((continuous_rieszKernelReg hd j (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hf1.aestronglyMeasurable
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hxy : r ≤ ‖x - y‖ := hsep y hy
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hxy
        have hne : x - y ≠ 0 := fun h ↦ by simp [h] at hxy_pos
        calc ‖(rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y) : ℂ) * f y‖
            = |rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y)| * ‖f y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |rieszKernel j (x - y)| * ‖f y‖ :=
              mul_le_mul_of_nonneg_right (abs_rieszKernelReg_le_abs_rieszKernel j hδ0 hδ1 hne)
                (norm_nonneg _)
          _ = rieszKernelConst d * (|(x - y).ofLp j| / ‖x - y‖ ^ (d + 1)) * ‖f y‖ := by
              unfold rieszKernel
              rw [abs_mul, abs_of_pos (rieszKernelConst_pos d), abs_div,
                abs_of_pos (pow_pos hxy_pos _)]
          _ ≤ rieszKernelConst d * (‖x - y‖ / ‖x - y‖ ^ (d + 1)) * ‖f y‖ := by
              have hpos := (rieszKernelConst_pos d).le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right
                    (abs_ofLp_le_norm (x - y) j) (pow_nonneg hxy_pos.le _))
                  hpos)
                (norm_nonneg _)
          _ = rieszKernelConst d / ‖x - y‖ ^ d * ‖f y‖ := by
              rw [pow_succ']; field_simp [hxy_pos.ne']
          _ ≤ rieszKernelConst d / r ^ d * ‖f y‖ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (rieszKernelConst_pos d).le
                  (pow_pos hr d) (pow_le_pow_left₀ hr.le hxy d))
                (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hne : x - y ≠ 0 := fun h ↦ hx ((sub_eq_zero.mp h) ▸ hy)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_rieszKernelReg j hne)).mul_const (f y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
  exact tendsto_nhds_unique hx_lim (hlim_conv.comp hns_mono.tendsto_atTop)

end MollificationAndSobolev

section CalderonZygmundW2p

/-- Integration by parts for a `C_c^∞` real test function `φ` against a `C¹` function `v`
along coordinate `j`: `∫ φ • ∂_j v = -∫ (∂_j φ) • v`. -/
@[nolint unusedArguments]
lemma integral_smul_partial_eq_neg {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_c : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv_c : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∫ x, φ x • fderiv ℝ v x (stdBasis d j) = -∫ x, fderiv ℝ φ x (stdBasis d j) • v x := by
  let h : EuclideanSpace ℝ (Fin d) → F := fun x ↦ φ x • v x
  have hh_c : ContDiff ℝ (⊤ : ℕ∞) h := by exact hφ_c.smul hv_c
  have hh_cs : HasCompactSupport h := hφ_cs.smul_right
  have hprod : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ h x (stdBasis d j) =
      fderiv ℝ φ x (stdBasis d j) • v x + φ x • fderiv ℝ v x (stdBasis d j) := fun x ↦ by
    have hf : HasFDerivAt h
        (φ x • fderiv ℝ v x + (fderiv ℝ φ x).smulRight (v x)) x :=
      (hφ_c.differentiable (by simp) x).hasFDerivAt.smul
        (hv_c.differentiable (by simp) x).hasFDerivAt
    rw [hf.fderiv, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, add_comm]
  have hi1 : Integrable (fun x ↦ fderiv ℝ φ x (stdBasis d j) • v x) volume := by
    have h1_c : Continuous (fun x ↦ fderiv ℝ φ x (stdBasis d j)) :=
      (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
    have h1_cs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (stdBasis d j)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    exact (h1_c.smul hv_c.continuous).integrable_of_hasCompactSupport h1_cs.smul_right
  have hi2 : Integrable (fun x ↦ φ x • fderiv ℝ v x (stdBasis d j)) volume := by
    have hv1_c : Continuous (fun x ↦ fderiv ℝ v x (stdBasis d j)) :=
      (hv_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
    exact (hφ_c.continuous.smul hv1_c).integrable_of_hasCompactSupport hφ_cs.smul_right
  -- Show `∫ x, fderiv ℝ h x (stdBasis d j) = 0` via translation invariance & DCT / FTC!
  have hzero : ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ h x (stdBasis d j) = 0 := by
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        t⁻¹ • (h (x + t • stdBasis d j) - h x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ h x (stdBasis d j))) := by
      obtain ⟨R, hR⟩ := hh_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
        (max R 0)).exists_bound_of_continuousOn
        (hh_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.continuousOn
      have hM_nn : 0 ≤ M :=
        le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self (le_max_right _ _)))
      have hdh_bd : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ h z‖ ≤ M := fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0)
        · exact hM z hz
        · have hev : h =ᶠ[𝓝 z] fun _ ↦ (0 : F) := by
            have hmem : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := fun hm ↦
              hz (Metric.closedBall_subset_closedBall (le_max_left R 0) hm)
            filter_upwards [(Metric.isClosed_closedBall
              (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R)
              ).isOpen_compl.mem_nhds hmem] with y hy
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hR hm)
          rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hM_nn
      set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max R 0 + 1)
      let bound : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun _ ↦ M
      have hbd_int : Integrable bound volume :=
        integrableOn_const (by exact measure_closedBall_lt_top.ne) |> fun hc ↦
          (integrable_indicator_iff measurableSet_closedBall).mpr hc
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbd_int ?_
      · refine Eventually.of_forall fun t ↦ ?_
        exact (((hh_c.continuous.comp (continuous_id.add continuous_const)).sub
          hh_c.continuous).const_smul t⁻¹).aestronglyMeasurable
      · have hmem : Metric.ball (0 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
          simpa [Set.sdiff_eq, Set.inter_comm] using
            inter_mem_nhdsWithin ({0}ᶜ : Set ℝ)
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        filter_upwards [hmem] with t ht
        have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht.1
        have ht0 : t ≠ 0 := ht.2
        refine Eventually.of_forall fun x ↦ ?_
        have hnorm_e : ‖stdBasis d j‖ = 1 := by
          simp [stdBasis]
        by_cases hx : x ∈ B
        · simp only [bound, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_inv]
          have hmv : ‖h (x + t • stdBasis d j) - h x‖ ≤
              M * ‖(x + t • stdBasis d j) - x‖ :=
            Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
              (fun z _ ↦ hh_c.differentiable (by simp) z)
              (fun z _ ↦ hdh_bd z) convex_univ (Set.mem_univ _) (Set.mem_univ _)
          rw [show (x + t • stdBasis d j) - x = t • stdBasis d j by abel,
            norm_smul, Real.norm_eq_abs, hnorm_e, mul_one] at hmv
          exact (mul_le_mul_of_nonneg_left hmv (by positivity)).trans_eq
            (by field_simp [abs_ne_zero.mpr ht0])
        · simp only [bound, Set.indicator_of_notMem hx]
          have hxR : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun hm ↦
            hx (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) hm)
          have hxtR : x + t • stdBasis d j ∉
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun hm ↦ by
            apply hx
            rw [Metric.mem_closedBall, dist_zero_right]
            have h1 : ‖x + t • stdBasis d j‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hm
            calc ‖x‖ = ‖(x + t • stdBasis d j) - t • stdBasis d j‖ := by congr 1; abel
              _ ≤ ‖x + t • stdBasis d j‖ + ‖t • stdBasis d j‖ := norm_sub_le _ _
              _ = ‖x + t • stdBasis d j‖ + |t| := by
                  rw [norm_smul, Real.norm_eq_abs, hnorm_e, mul_one]
              _ ≤ max R 0 + 1 := add_le_add (h1.trans (le_max_left R 0)) ht1.le
          have h01 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxR (hR hm)
          have h02 : h (x + t • stdBasis d j) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hxtR (hR hm)
          simp [h01, h02]
      · refine Eventually.of_forall fun x ↦ ?_
        have hd1 : HasDerivAt (fun s : ℝ ↦ h (x + s • stdBasis d j))
            (fderiv ℝ h x (stdBasis d j)) 0 := by
          have hg : HasDerivAt (fun s : ℝ ↦ x + s • stdBasis d j) (stdBasis d j) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis d j)).const_add x
          have hfx : HasFDerivAt h (fderiv ℝ h (x + (0 : ℝ) • stdBasis d j))
              (x + (0 : ℝ) • stdBasis d j) := by
            simpa using (hh_c.differentiable (by simp) x).hasFDerivAt
          have hc := hfx.comp_hasDerivAt 0 hg
          change HasDerivAt (fun s : ℝ ↦ h (x + s • stdBasis d j))
            (fderiv ℝ h (x + (0 : ℝ) • stdBasis d j) (stdBasis d j)) 0 at hc
          simpa only [zero_smul, add_zero] using hc
        have hslope := hasDerivAt_iff_tendsto_slope.mp hd1
        refine hslope.congr fun t ↦ ?_
        simp [slope_def_module]
    have hconst : ∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin d),
        t⁻¹ • (h (x + t • stdBasis d j) - h x) = 0 := fun t ↦ by
      rw [integral_smul, integral_sub
        (hh_c.continuous.integrable_of_hasCompactSupport hh_cs |>.comp_add_right _)
        (hh_c.continuous.integrable_of_hasCompactSupport hh_cs),
        MeasureTheory.integral_add_right_eq_self h (t • stdBasis d j), sub_self, smul_zero]
    simp_rw [hconst] at hlim_int
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hsum := integral_add hi1 hi2
  have hrew : (fun x ↦ fderiv ℝ h x (stdBasis d j)) =
      fun x ↦ fderiv ℝ φ x (stdBasis d j) • v x + φ x • fderiv ℝ v x (stdBasis d j) :=
    funext hprod
  rw [hrew, hsum] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Uniqueness of weak second partial derivatives in `L^p(ℝ^d, F)` (`1 ≤ p < ∞`). -/
lemma HasWeakPartialTwo.ae_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {i j : Fin d} {p : ℝ} (hp1 : 1 ≤ p)
    {u w₁ w₂ : EuclideanSpace ℝ (Fin d) → F}
    (h1 : HasWeakPartialTwo i j u w₁) (h2 : HasWeakPartialTwo i j u w₂)
    (hw₁ : MemLp w₁ (ENNReal.ofReal p) volume) (hw₂ : MemLp w₂ (ENNReal.ofReal p) volume) :
    w₁ =ᵐ[volume] w₂ := by
  have hm0 : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) (fun y ↦ w₁ y - w₂ y) x = 0 := fun k x ↦ by
    set r : ℝ := ((k : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    let ψ := (stdMollifier d r hr).normed volume
    let φ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ (x - y)
    have hφx_c : ContDiff ℝ (⊤ : ℕ∞) φ_x :=
      (stdMollifier d r hr).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hφx_cs : HasCompactSupport φ_x :=
      (stdMollifier d r hr).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have hsub : ∫ y, φ_x y • (w₁ y - w₂ y) = (∫ y, φ_x y • w₁ y) - ∫ y, φ_x y • w₂ y := by
      simp_rw [smul_sub]
      exact integral_sub
        (h1.2.1.integrable_smul_left_of_hasCompactSupport hφx_c.continuous hφx_cs)
        (h2.2.1.integrable_smul_left_of_hasCompactSupport hφx_c.continuous hφx_cs)
    change ∫ y, φ_x y • (w₁ y - w₂ y) = 0
    rw [hsub, h1.2.2 φ_x hφx_c hφx_cs, h2.2.2 φ_x hφx_c hφx_cs, sub_self]
  have hlim := tendsto_eLpNorm_mollifyFn_sub hp1 (hw₁.sub hw₂)
  have hconst : ∀ k : ℕ,
      eLpNorm (fun x ↦ mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) (w₁ - w₂) x - (w₁ - w₂) x)
        (ENNReal.ofReal p) volume = eLpNorm (w₁ - w₂) (ENNReal.ofReal p) volume := fun k ↦ by
    have heq : (fun x ↦ mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) (w₁ - w₂) x - (w₁ - w₂) x) =
        -(w₁ - w₂) := funext fun x ↦ by
      have hz := hm0 k x
      change mollifyFn _ _ (w₁ - w₂) x - (w₁ - w₂) x = -(w₁ - w₂) x
      rw [show mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) (w₁ - w₂) x = 0 from hz, zero_sub]
    rw [heq, eLpNorm_neg]
  simp_rw [hconst] at hlim
  have he0 : eLpNorm (w₁ - w₂) (ENNReal.ofReal p) volume = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hzero : (w₁ - w₂) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith)).ne').mp he0
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

/-- Passing to the limit in `∫ φ • v_k → ∫ φ • v` when `v_k → v` in `L^p(ℝ^d, F)` (`1 < p < ∞`)
and `φ ∈ C_c^∞(ℝ^d, ℝ)`. -/
lemma tendsto_integral_smul_of_tendsto_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ} (hp1 : 1 < p)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_c : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → F} {v₀ : EuclideanSpace ℝ (Fin d) → F}
    (hv : ∀ k, MemLp (v k) (ENNReal.ofReal p) volume)
    (hv₀ : MemLp v₀ (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun k ↦ eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, φ x • v k x) atTop (𝓝 (∫ x, φ x • v₀ x)) := by
  have hp_pos : 0 < p := by linarith
  have hp_one : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
  have hφ_q : MemLp φ (ENNReal.ofReal q) volume :=
    hφ_c.continuous.memLp_of_hasCompactSupport hφ_cs
  have hφ_q_fin : eLpNorm φ (ENNReal.ofReal q) volume ≠ ⊤ := hφ_q.eLpNorm_ne_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Mφ : ℝ := (eLpNorm φ (ENNReal.ofReal q) volume).toReal
  have hMφ_nn : 0 ≤ Mφ := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / (Mφ + 1))))).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hi_k : Integrable (fun x ↦ φ x • v k x) volume :=
    ((hv k).locallyIntegrable hp_one).integrable_smul_left_of_hasCompactSupport
      hφ_c.continuous hφ_cs
  have hi_0 : Integrable (fun x ↦ φ x • v₀ x) volume :=
    (hv₀.locallyIntegrable hp_one).integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs
  rw [← integral_sub hi_k hi_0]
  have hsub : (fun x ↦ φ x • v k x - φ x • v₀ x) = fun x ↦ φ x • (v k x - v₀ x) :=
    funext fun x ↦ (smul_sub _ _ _).symm
  rw [hsub]
  have he : ‖∫ x, φ x • (v k x - v₀ x)‖ₑ ≤
      eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume *
        eLpNorm φ (ENNReal.ofReal q) volume := by
    calc ‖∫ x, φ x • (v k x - v₀ x)‖ₑ
        ≤ ∫⁻ x, ‖φ x • (v k x - v₀ x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x, ‖v k x - v₀ x‖ₑ * ‖φ x‖ₑ := lintegral_congr fun x ↦ by
            rw [enorm_smul, mul_comm]
      _ ≤ (∫⁻ x, ‖v k x - v₀ x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖φ x‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
            ((hv k).sub hv₀).aestronglyMeasurable.enorm
            hφ_c.continuous.aestronglyMeasurable.enorm
      _ = eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume *
            eLpNorm φ (ENNReal.ofReal q) volume := by
          change _ = eLpNorm (v k - v₀) (ENNReal.ofReal p) volume *
            eLpNorm φ (ENNReal.ofReal q) volume
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
                ENNReal.ofReal_ne_top ((hv k).sub hv₀).aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
                ENNReal.ofReal_ne_top hφ_c.continuous.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]
          rfl
  have hle : ‖∫ x, φ x • (v k x - v₀ x)‖ ≤
      (eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume).toReal * Mφ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ((hv k).sub hv₀).eLpNorm_ne_top hφ_q_fin) he
    rw [toReal_enorm, ENNReal.toReal_mul] at htr
    exact htr
  have hk_lt : (eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume).toReal <
      ε / (Mφ + 1) := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN k hk)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ‖∫ x, φ x • (v k x - v₀ x)‖
      ≤ (eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume).toReal * Mφ := hle
    _ ≤ (eLpNorm (fun x ↦ v k x - v₀ x) (ENNReal.ofReal p) volume).toReal * (Mφ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    _ < (ε / (Mφ + 1)) * (Mφ + 1) := mul_lt_mul_of_pos_right hk_lt (by linarith)
    _ = ε := by field_simp [(by linarith : Mφ + 1 ≠ 0)]

/-- Exact scaling of first partial derivative of `cutoffFn d R`. -/
lemma cutoffFn_partial_eq {d : ℕ} (R : ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (cutoffFn d R) x (stdBasis d k) =
      R⁻¹ * fderiv ℝ (cutoffBump d) (R⁻¹ • x) (stdBasis d k) := by
  have h1 : HasFDerivAt (cutoffFn d R)
      ((fderiv ℝ (cutoffBump d) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (((cutoffBump d).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (R⁻¹ • x)
      ).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- Exact scaling of second partial derivative of `cutoffFn d R`. -/
lemma cutoffFn_partial_two_eq {d : ℕ} (R : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (cutoffFn d R) y (stdBasis d i)) x (stdBasis d j) =
      R⁻¹ ^ 2 *
        fderiv ℝ (fun z ↦ fderiv ℝ (cutoffBump d) z (stdBasis d i)) (R⁻¹ • x) (stdBasis d j) := by
  rw [show (fun y ↦ fderiv ℝ (cutoffFn d R) y (stdBasis d i)) =
      fun y ↦ R⁻¹ * fderiv ℝ (cutoffBump d) (R⁻¹ • y) (stdBasis d i) from
    funext (cutoffFn_partial_eq R i)]
  set ψi := fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (cutoffBump d) z (stdBasis d i)
  have hψi_d : Differentiable ℝ ψi :=
    ((((cutoffBump d).contDiff (n := (⊤ : ℕ∞))).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).differentiable (by simp)
  have h1 : HasFDerivAt (fun y ↦ R⁻¹ * ψi (R⁻¹ • y))
      (R⁻¹ • ((fderiv ℝ ψi (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
    ((hψi_d (R⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)).const_mul R⁻¹
  rw [h1.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Uniform `L^∞` bound on first and second partial derivatives of `cutoffBump d`. -/
lemma cutoffBump_deriv_bounds (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        |fderiv ℝ (cutoffBump d) x (stdBasis d k)| ≤ M) ∧
      (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        |fderiv ℝ (fun z ↦ fderiv ℝ (cutoffBump d) z (stdBasis d i)) x (stdBasis d j)| ≤ M) := by
  let χ := cutoffBump d
  have hχ_c : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  have h1_bd : ∀ k : Fin d, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), |fderiv ℝ χ x (stdBasis d k)| ≤ M₁ := fun k ↦ by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ χ x (stdBasis d k)) :=
      (hχ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
        hc.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 2
    · have h := hB x (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · push Not at hx
      have hev : (χ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have h2_bd : ∀ i j : Fin d, ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        |fderiv ℝ (fun z ↦ fderiv ℝ χ z (stdBasis d i)) x (stdBasis d j)| ≤ M₂ :=
    fun i j ↦ by
      have hc1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ χ z (stdBasis d i)) :=
        (hχ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      have hc2 : Continuous
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (fun z ↦ fderiv ℝ χ z (stdBasis d i)) x (stdBasis d j)) :=
        (hc1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
      obtain ⟨B, hB⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
          hc2.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : ‖x‖ ≤ 2
      · have h := hB x (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      · push Not at hx
        have hev : (χ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
          exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
        have hev1 :
            (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ χ z (stdBasis d i)) =ᶠ[𝓝 x]
              fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
          rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
        rw [hev1.fderiv_eq, fderiv_const_apply]; simp
  choose M1 hM1_nn hM1 using h1_bd
  choose M2 hM2_nn hM2 using h2_bd
  set M : ℝ := (∑ k : Fin d, M1 k) + (∑ i : Fin d, ∑ j : Fin d, M2 i j)
  refine ⟨M, add_nonneg (Finset.sum_nonneg fun k _ ↦ hM1_nn k)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM2_nn i j), ?_, ?_⟩
  · intro k x
    exact (hM1 k x).trans (le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun m _ ↦ hM1_nn m) (Finset.mem_univ k))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM2_nn i j))
  · intro i j x
    have hi : M2 i j ≤ ∑ m : Fin d, M2 i m :=
      Finset.single_le_sum (fun m _ ↦ hM2_nn i m) (Finset.mem_univ j)
    have hsum : ∑ m : Fin d, M2 i m ≤ ∑ a : Fin d, ∑ b : Fin d, M2 a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hM2_nn a b) (Finset.mem_univ i)
    exact (hM2 i j x).trans (le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun k _ ↦ hM1_nn k) (hi.trans hsum))

/-- Helper: `eLpNorm (fun x ↦ g x • v x) p ≤ ENNReal.ofReal B * eLpNorm v p` when `|g| ≤ B`. -/
lemma eLpNorm_smul_le_of_abs_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p B : ℝ} (hB : 0 ≤ B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ x, |g x| ≤ B)
    {v : EuclideanSpace ℝ (Fin d) → F}
    (hm : AEStronglyMeasurable (fun x ↦ g x • v x) volume := by fun_prop) :
    eLpNorm (fun x ↦ g x • v x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * eLpNorm v (ENNReal.ofReal p) volume := by
  have h1 : eLpNorm (fun x ↦ g x • v x) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ B • v x) (ENNReal.ofReal p) volume :=
    eLpNorm_mono_enorm_ae hm (Eventually.of_forall fun x ↦ by
      rw [enorm_smul, enorm_smul]
      exact mul_le_mul' (by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_of_nonneg hB]
        exact ENNReal.ofReal_le_ofReal (hg x)) le_rfl)
  refine h1.trans_eq ?_
  change eLpNorm (B • v) (ENNReal.ofReal p) volume = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hB]

set_option maxHeartbeats 800000 in
-- Long L^p cutoff density proof combining Leibniz bounds and Riesz transform commutativity.
/-- For a smooth `L^p` function `u` with all first and second partials in `L^p` (`1 < p < ∞`),
the exact Riesz-transform factorization holds in `L^p(ℝ^d, ℂ)`:
`-(∂_i ∂_j u) = R_i (R_j (Δu))`. -/
lemma smooth_hessian_eq_neg_riesz_lap {d : ℕ} (hd : 0 < d) (i j : Fin d) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_c : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_p : MemLp u (ENNReal.ofReal p) volume)
    (hg_p : ∀ k : Fin d, MemLp (fun x ↦ fderiv ℝ u x (stdBasis d k)) (ENNReal.ofReal p) volume)
    (hh_p : ∀ a b : Fin d,
      MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (stdBasis d a)) x (stdBasis d b))
        (ENNReal.ofReal p) volume) :
    -(hh_p i j).toLp _ =
      rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1
        ((memLp_finsetSum Finset.univ fun k _ ↦ hh_p k k).toLp
          (fun x ↦ ∑ k : Fin d,
            fderiv ℝ (fun y ↦ fderiv ℝ u y (stdBasis d k)) x (stdBasis d k)))) := by
  have hp_one : 1 ≤ ENNReal.ofReal p := Fact.out
  let hfn : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun a b x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (stdBasis d a)) x (stdBasis d b)
  let gfn : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun k x ↦ fderiv ℝ u x (stdBasis d k)
  let Δu : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : Fin d, hfn k k x
  have hΔu_p : MemLp Δu (ENNReal.ofReal p) volume :=
    memLp_finsetSum Finset.univ fun k _ ↦ hh_p k k
  obtain ⟨M, hM_nn, hM1, hM2⟩ := cutoffBump_deriv_bounds d
  -- Build compactly supported Schwartz cutoffs `v_n = χ_{n+1} • u`
  let v_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n x ↦ cutoffFn d ((n : ℝ) + 1) x • u x
  let vS : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun n ↦
    ((cutoffFn_hasCompactSupport (d := d) (R := (n : ℝ) + 1) (by positivity)).smul_right
      ).toSchwartzMap ((cutoffFn_contDiff _).smul hu_c)
  have hleib1 : ∀ (n : ℕ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      schwartzPartial k (vS n) x =
        cutoffFn d ((n : ℝ) + 1) x • gfn k x +
          fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d k) • u x := fun n k x ↦ by
    change fderiv ℝ (cutoffFn d ((n : ℝ) + 1) • u) x (stdBasis d k) = _
    have hf := ((cutoffFn_contDiff ((n : ℝ) + 1)).differentiable (by simp) x).hasFDerivAt.smul
      (hu_c.differentiable (by simp) x).hasFDerivAt
    rw [hf.fderiv, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
  have hleib2 : ∀ (n : ℕ) (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      schwartzPartial b (schwartzPartial a (vS n)) x =
        cutoffFn d ((n : ℝ) + 1) x • hfn a b x +
        fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d b) • gfn a x +
        fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d a) • gfn b x +
        fderiv ℝ (fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a)) x
          (stdBasis d b) • u x := fun n a b x ↦ by
    change fderiv ℝ (fun y ↦ schwartzPartial a (vS n) y) x (stdBasis d b) = _
    rw [show (fun y ↦ schwartzPartial a (vS n) y) =
      fun y ↦ cutoffFn d ((n : ℝ) + 1) y • gfn a y +
        fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a) • u y from
      funext (hleib1 n a)]
    have hga_d : DifferentiableAt ℝ (gfn a) x :=
      ((hu_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
        (by simp) x
    have hχa_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a))
        x :=
      (((cutoffFn_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) x
    have h1 := ((cutoffFn_contDiff ((n : ℝ) + 1)).differentiable (by simp) x).hasFDerivAt.smul
      hga_d.hasFDerivAt
    have h2 := hχa_d.hasFDerivAt.smul (hu_c.differentiable (by simp) x).hasFDerivAt
    have h12 := (h1.add h2).fderiv
    change fderiv ℝ ((cutoffFn d ((n : ℝ) + 1) • gfn a) +
        ((fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a)) • u)) x
        (stdBasis d b) = _
    rw [h12, add_apply, add_apply,
      add_apply, smul_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply]
    dsimp only [hfn, gfn]; abel
  -- Convergence of `∂_b ∂_a (vS n) → hfn a b` in `L^p`
  have hconv_h : ∀ a b : Fin d,
      Tendsto (fun n : ℕ ↦
        eLpNorm (fun x ↦ schwartzPartial b (schwartzPartial a (vS n)) x - hfn a b x)
          (ENNReal.ofReal p) volume) atTop (𝓝 0) := fun a b ↦ by
    have hinv0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * M)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * M) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const M
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have hinv2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2 * M)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 * M) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow 2).mul_const M
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have ht0 := tendsto_cutoffMul_eLpNorm hp1.le (hh_p a b)
    have ht1 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * M) * eLpNorm (gfn a) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
      simpa [zero_mul] using
        ENNReal.Tendsto.mul_const hinv0 (Or.inr (hg_p a).eLpNorm_ne_top)
    have ht2 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * M) * eLpNorm (gfn b) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
      simpa [zero_mul] using
        ENNReal.Tendsto.mul_const hinv0 (Or.inr (hg_p b).eLpNorm_ne_top)
    have ht3 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2 * M) * eLpNorm u (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
      simpa [zero_mul] using
        ENNReal.Tendsto.mul_const hinv2 (Or.inr hu_p.eLpNorm_ne_top)
    have hsum_lim := (((ht0.add ht1).add ht2).add ht3)
    simp only [add_zero] at hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hspl : (fun x ↦ schwartzPartial b (schwartzPartial a (vS n)) x - hfn a b x) =
        (((fun x ↦ cutoffFn d ((n : ℝ) + 1) x • hfn a b x - hfn a b x) +
          (fun x ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d b) • gfn a x)) +
         (fun x ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d a) • gfn b x)) +
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a)) x
          (stdBasis d b) • u x) := funext fun x ↦ by
      rw [hleib2 n a b x]; simp only [Pi.add_apply]; abel
    rw [hspl]
    have hb1 : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        |fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d k)| ≤ ((n : ℝ) + 1)⁻¹ * M :=
      fun k x ↦ by
        rw [cutoffFn_partial_eq, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹)]
        exact mul_le_mul_of_nonneg_left (hM1 k _) (by positivity)
    have hb2 : ∀ x : EuclideanSpace ℝ (Fin d),
        |fderiv ℝ (fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y (stdBasis d a)) x
          (stdBasis d b)| ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * M := fun x ↦ by
      rw [cutoffFn_partial_two_eq, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hM2 a b _) (by positivity)
    calc eLpNorm _ (ENNReal.ofReal p) volume
        ≤ ((eLpNorm (fun x ↦ cutoffFn d ((n : ℝ) + 1) x • hfn a b x - hfn a b x)
              (ENNReal.ofReal p) volume +
            eLpNorm (fun x ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d b) • gfn a x)
              (ENNReal.ofReal p) volume) +
            eLpNorm (fun x ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) x (stdBasis d a) • gfn b x)
              (ENNReal.ofReal p) volume) +
            eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (cutoffFn d ((n : ℝ) + 1)) y
              (stdBasis d a)) x (stdBasis d b) • u x) (ENNReal.ofReal p) volume :=
          (eLpNorm_add_le hp_one).trans (add_le_add
            ((eLpNorm_add_le hp_one).trans (add_le_add (eLpNorm_add_le hp_one) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl
          (eLpNorm_smul_le_of_abs_le (by positivity) (hb1 b)
            (((cutoffFn_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
              ).continuous.clm_apply continuous_const |>.aestronglyMeasurable.smul
              (hg_p a).aestronglyMeasurable)))
          (eLpNorm_smul_le_of_abs_le (by positivity) (hb1 a)
            (((cutoffFn_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
              ).continuous.clm_apply continuous_const |>.aestronglyMeasurable.smul
              (hg_p b).aestronglyMeasurable)))
          (eLpNorm_smul_le_of_abs_le (by positivity) hb2
            (((((cutoffFn_contDiff ((n : ℝ) + 1)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
              ).clm_apply contDiff_const).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
              ).continuous.clm_apply continuous_const |>.aestronglyMeasurable.smul
              hu_p.aestronglyMeasurable))
  -- Convergence of `-(∂_j ∂_i (vS n)).toLp → -(hh_p i j).toLp` and `Δ(vS n).toLp → Δu.toLp`
  have hL : Tendsto (fun n : ℕ ↦
      -(schwartzPartial j (schwartzPartial i (vS n))).toLp (ENNReal.ofReal p) volume)
      atTop (𝓝 (-(hh_p i j).toLp _)) := by
    refine Tendsto.neg (Lp.tendsto_Lp_of_tendsto_eLpNorm (hfn i j) (hh_p i j) ?_)
    refine (hconv_h i j).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(schwartzPartial j (schwartzPartial i (vS n))).coeFn_toLp _ volume]
      with x hx; rw [Pi.sub_apply, hx]
  have hΔ_lim : Tendsto (fun n : ℕ ↦
      (schwartzLaplacian (vS n)).toLp (ENNReal.ofReal p) volume)
      atTop (𝓝 (hΔu_p.toLp Δu)) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm Δu hΔu_p ?_
    have hsum_t : Tendsto (fun n : ℕ ↦
        ∑ k : Fin d,
          eLpNorm (fun x ↦ schwartzPartial k (schwartzPartial k (vS n)) x - hfn k k x)
            (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun k _ ↦ hconv_h k k
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_t
      (fun _ ↦ zero_le) fun n ↦ ?_
    have heq : eLpNorm (⇑((schwartzLaplacian (vS n)).toLp (ENNReal.ofReal p) volume) - Δu)
        (ENNReal.ofReal p) volume =
        eLpNorm (∑ k : Fin d, fun x ↦ schwartzPartial k (schwartzPartial k (vS n)) x - hfn k k x)
          (ENNReal.ofReal p) volume :=
      eLpNorm_congr_ae (by
        filter_upwards [(schwartzLaplacian (vS n)).coeFn_toLp _ volume] with x hx
        rw [Pi.sub_apply, hx, schwartzLaplacian, schwartz_sum_apply, Finset.sum_apply,
          ← Finset.sum_sub_distrib])
    rw [heq]
    exact eLpNorm_sum_le hp_one
  have hR : Tendsto (fun n : ℕ ↦
      rieszTransformLp hd j hp1 (rieszTransformLp hd i hp1
        ((schwartzLaplacian (vS n)).toLp (ENNReal.ofReal p) volume)))
      atTop (𝓝 (rieszTransformLp hd j hp1 (rieszTransformLp hd i hp1 (hΔu_p.toLp Δu)))) :=
    ((rieszTransformLp hd j hp1).continuous.comp
      (rieszTransformLp hd i hp1).continuous).continuousAt.tendsto.comp hΔ_lim
  have heq_n : ∀ n : ℕ,
      -(schwartzPartial j (schwartzPartial i (vS n))).toLp (ENNReal.ofReal p) volume =
        rieszTransformLp hd j hp1 (rieszTransformLp hd i hp1
          ((schwartzLaplacian (vS n)).toLp (ENNReal.ofReal p) volume)) :=
    fun n ↦ rieszTransformLp_comp_eq_neg_hessian_schwartz hd j i hp1 (vS n)
  -- Commutativity `R_i (R_j f) = R_j (R_i f)` on `𝓢`, hence on `L^p`!
  have hcomm : rieszTransformLp hd j hp1 (rieszTransformLp hd i hp1 (hΔu_p.toLp Δu)) =
      rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hΔu_p.toLp Δu)) := by
    -- Helper: `rieszConvLp` agrees a.e. with `rieszConv` on `L¹ ∩ L^p`
    have hconv_lp_eq : ∀ (a : Fin d) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
        (h : EuclideanSpace ℝ (Fin d) → ℂ) (hh1 : Integrable h volume)
        (hhp : MemLp h (ENNReal.ofReal p) volume),
        (rieszConvLp hd a hδ0 hδ1 hp1 (hhp.toLp h) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        rieszConv a δ h := by
      intro a δ hδ0 hδ1 h hh1 hhp
      obtain ⟨φ, hφ1, hφp⟩ := schwartz_approx_of_memLp_pair le_rfl hp1.le
        (ENNReal.ofReal_one.symm ▸ memLp_one_iff_integrable.mpr hh1) hhp
      have hφ_to_h : Tendsto (fun m : ℕ ↦ (φ m).toLp (ENNReal.ofReal p) volume)
          atTop (𝓝 (hhp.toLp h)) := by
        refine Lp.tendsto_Lp_of_tendsto_eLpNorm h hhp ?_
        exact hφp.congr fun m ↦ eLpNorm_congr_ae
          ((φ m).coeFn_toLp _ volume |>.mono fun x hx ↦ by rw [Pi.sub_apply, hx])
      have hlp_lim := (rieszConvLp hd a hδ0 hδ1 hp1).continuous.continuousAt.tendsto.comp hφ_to_h
      have hpt_lim : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun m ↦ rieszConv a δ (φ m) x)
          atTop (𝓝 (rieszConv a δ h x)) := fun x ↦ by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set M := rieszKernelRegMax d δ
        have hM_nn : 0 ≤ M := rieszKernelRegMax_nonneg hδ0 hδ1
        obtain ⟨N, hN⟩ := (hφ1.eventually (gt_mem_nhds
          (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / (M + 1))))).exists_forall_of_atTop
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_eq_norm]
        have hsub_eq : rieszConv a δ (φ m) x - rieszConv a δ h x =
            rieszConv a δ (fun y ↦ φ m y - h y) x := by
          have ha := rieszConv_add hd a hδ0 hδ1 hh1 ((φ m).integrable.sub hh1) x
          have hfe : (h + (⇑(φ m) - h)) = ⇑(φ m) := funext fun y ↦ by simp
          rw [hfe] at ha
          change rieszConv a δ (φ m) x - rieszConv a δ h x = rieszConv a δ (⇑(φ m) - h) x
          simpa using congrArg (fun z ↦ z - rieszConv a δ h x) ha
        rw [hsub_eq]
        have hbd := rieszConv_norm_le hd a hδ0 hδ1 ((φ m).integrable.sub hh1) x
        have hi_lt : ∫ y, ‖φ m y - h y‖ < ε / (M + 1) := by
          have h1 := hN m hm
          rw [ENNReal.ofReal_one] at h1
          change eLpNorm (⇑(φ m) - h) 1 volume < _ at h1
          rw [eLpNorm_one_eq_lintegral_enorm ((φ m).integrable.sub hh1).aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_enorm ((φ m).integrable.sub hh1)] at h1
          have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
            ENNReal.toReal_ofReal (by positivity)] at this
        calc ‖rieszConv a δ (fun y ↦ φ m y - h y) x‖
            ≤ M * ∫ y, ‖φ m y - h y‖ := hbd
          _ ≤ (M + 1) * ∫ y, ‖φ m y - h y‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hi_lt (by linarith)
          _ = ε := by field_simp [(by linarith : M + 1 ≠ 0)]
      obtain ⟨ms, hms_mono, hms_ae⟩ :=
        (tendstoInMeasure_of_tendsto_Lp hlp_lim).exists_seq_tendsto_ae
      have hms_eq : ∀ s : ℕ,
          (rieszConvLp hd a hδ0 hδ1 hp1 ((φ (ms s)).toLp _ volume) :
            EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
            rieszConv a δ (φ (ms s)) := fun s ↦ by
        rw [rieszConvLp_toLp]
        exact (memLp_rieszConv_lp hd a hδ0 hδ1 hp1 (φ (ms s)).integrable
          ((φ (ms s)).memLp _ volume)).coeFn_toLp
      filter_upwards [hms_ae, ae_all_iff.mpr hms_eq] with x hx_lim hx_eq
      exact tendsto_nhds_unique (hx_lim.congr fun s ↦ hx_eq s)
        ((hpt_lim x).comp hms_mono.tendsto_atTop)
    -- Commutativity of `rieszTransformLp j ∘ rieszTransformLp i` on `L^p`
    have hclm : (rieszTransformLp hd j hp1).comp (rieszTransformLp hd i hp1) =
        (rieszTransformLp hd i hp1).comp (rieszTransformLp hd j hp1) := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      refine (denseRange_schwartzToLpLin (d := d) ENNReal.ofReal_ne_top).induction ?_
        (isClosed_eq (by fun_prop) (by fun_prop)) f
      rintro _ ⟨ψ, rfl⟩
      have hconv_comm : ∀ k : ℕ,
          rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
            (rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
              (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
              (ψ.toLp _ volume)) =
          rieszConvLp hd i (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
            (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
            (rieszConvLp hd j (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
              (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
              (ψ.toLp _ volume)) := fun k ↦ by
        set δ : ℝ := ((k : ℝ) + 2)⁻¹
        have hδ0 : 0 < δ := by positivity
        have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have h1_i := integrable_rieszConv hd j hδ0 hδ1
          (integrable_rieszConv hd i hδ0 hδ1 ψ.integrable)
        have h2_i := integrable_rieszConv hd i hδ0 hδ1
          (integrable_rieszConv hd j hδ0 hδ1 ψ.integrable)
        have h1_c := continuous_rieszConv hd j hδ0 hδ1
          (integrable_rieszConv hd i hδ0 hδ1 ψ.integrable)
        have h2_c := continuous_rieszConv hd i hδ0 hδ1
          (integrable_rieszConv hd j hδ0 hδ1 ψ.integrable)
        have hF_eq : 𝓕 (rieszConv j δ (rieszConv i δ ψ)) =
            𝓕 (rieszConv i δ (rieszConv j δ ψ)) := funext fun ξ ↦ by
          rw [fourier_rieszConv hd j hδ0 hδ1 (integrable_rieszConv hd i hδ0 hδ1 ψ.integrable) ξ,
            fourier_rieszConv hd i hδ0 hδ1 ψ.integrable ξ,
            fourier_rieszConv hd i hδ0 hδ1 (integrable_rieszConv hd j hδ0 hδ1 ψ.integrable) ξ,
            fourier_rieszConv hd j hδ0 hδ1 ψ.integrable ξ]
          ring
        have hFi_eq : Integrable (𝓕 (rieszConv j δ (rieszConv i δ ψ))) volume := by
          refine Integrable.mono' (𝓕 ψ).integrable.norm
            (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
              (innerSL ℝ).continuous₂ h1_i).aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ ?_)
          rw [fourier_rieszConv hd j hδ0 hδ1 (integrable_rieszConv hd i hδ0 hδ1 ψ.integrable) ξ,
            fourier_rieszConv hd i hδ0 hδ1 ψ.integrable ξ,
            fourier_rieszKernelReg hd j hδ0 hδ1 ξ, fourier_rieszKernelReg hd i hδ0 hδ1 ξ,
            SchwartzMap.fourier_coe]
          simp only [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (rieszTruncWeight_nonneg hδ0 hδ1)]
          have h1 := norm_rieszSymbol_le_one j ξ
          have h2 := norm_rieszSymbol_le_one i ξ
          have h3 := rieszTruncWeight_le_one (r := ‖ξ‖) hδ0 hδ1
          have h3n := rieszTruncWeight_nonneg (r := ‖ξ‖) hδ0 hδ1
          calc ‖rieszSymbol j ξ‖ * rieszTruncWeight δ ‖ξ‖ *
                  (‖rieszSymbol i ξ‖ * rieszTruncWeight δ ‖ξ‖ * ‖𝓕 ψ ξ‖)
              ≤ 1 * 1 * (1 * 1 * ‖𝓕 ψ ξ‖) := by gcongr
            _ = ‖𝓕 ψ ξ‖ := by ring
        have hpt : rieszConv j δ (rieszConv i δ ψ) = rieszConv i δ (rieszConv j δ ψ) := by
          have := congrArg 𝓕⁻ hF_eq
          rw [h1_c.fourierInv_fourier_eq h1_i hFi_eq,
            h2_c.fourierInv_fourier_eq h2_i (hF_eq ▸ hFi_eq)] at this
          exact this
        apply Lp.ext
        have ha1 := hconv_lp_eq j δ hδ0 hδ1 (rieszConv i δ ψ)
          (integrable_rieszConv hd i hδ0 hδ1 ψ.integrable)
          (memLp_rieszConv_lp hd i hδ0 hδ1 hp1 ψ.integrable (ψ.memLp _ volume))
        have ha2 := hconv_lp_eq i δ hδ0 hδ1 (rieszConv j δ ψ)
          (integrable_rieszConv hd j hδ0 hδ1 ψ.integrable)
          (memLp_rieszConv_lp hd j hδ0 hδ1 hp1 ψ.integrable (ψ.memLp _ volume))
        rw [rieszConvLp_toLp, rieszConvLp_toLp]
        filter_upwards [ha1, ha2] with x hx1 hx2
        rw [hx1, hx2, hpt]
      have hcomp_lim : ∀ (a b : Fin d),
          Tendsto (fun k : ℕ ↦
            rieszConvLp hd a (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
              (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
              (rieszConvLp hd b (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹)
                (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp1
                (ψ.toLp _ volume)))
            atTop (𝓝 (rieszTransformLp hd a hp1
              (rieszTransformLp hd b hp1 (ψ.toLp _ volume)))) := fun a b ↦ by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set C := rieszLpConst d p
        have hC_nn := rieszLpConst_nonneg d hp1
        obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp
          (tendsto_rieszConvLp hd b hp1 (ψ.toLp _ volume))) (ε / (2 * (C + 1))) (by positivity)
        obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp
          (tendsto_rieszConvLp hd a hp1 (rieszTransformLp hd b hp1 (ψ.toLp _ volume))))
          (ε / 2) (by positivity)
        refine ⟨max N1 N2, fun k hk ↦ ?_⟩
        have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
        have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        set Ta := rieszConvLp hd a hδ0 hδ1 hp1
        set Tb := rieszConvLp hd b hδ0 hδ1 hp1
        set Rb := rieszTransformLp hd b hp1
        set ψL := ψ.toLp (ENNReal.ofReal p) volume
        have h1 : dist (Ta (Tb ψL)) (Ta (Rb ψL)) < ε / 2 := by
          rw [dist_eq_norm, ← map_sub]
          calc ‖Ta (Tb ψL - Rb ψL)‖
              ≤ C * ‖Tb ψL - Rb ψL‖ := (Ta.le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (rieszConvLp_opNorm_le hd a hδ0 hδ1 hp1)
                  (norm_nonneg _))
            _ ≤ (C + 1) * dist (Tb ψL) (Rb ψL) := by
                rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (C + 1) * (ε / (2 * (C + 1))) :=
                mul_lt_mul_of_pos_left (hN1 k (le_trans (le_max_left _ _) hk)) (by linarith)
            _ = ε / 2 := by field_simp [(by linarith : C + 1 ≠ 0)]
        have h2 := hN2 k (le_trans (le_max_right _ _) hk)
        linarith [dist_triangle (Ta (Tb ψL)) (Ta (Rb ψL)) (rieszTransformLp hd a hp1 (Rb ψL))]
      exact tendsto_nhds_unique ((hcomp_lim j i).congr hconv_comm) (hcomp_lim i j)
    exact congrArg (fun L ↦ L (hΔu_p.toLp Δu)) hclm
  exact (tendsto_nhds_unique (hL.congr heq_n) hR).trans hcomm

set_option maxHeartbeats 800000 in
-- Long mollification passage to the limit combining weak Laplacian commutation and L^p continuity.
/-- **Full Calderón–Zygmund `L^p` Hessian Estimate (Gilbarg–Trudinger Theorem 9.9,
[gilbargtrudinger2001])** on `ℝ^d` for ALL `d ≥ 1`, ALL `1 < p < ∞`, and ALL `u ∈ L^p(ℝ^d, ℂ)`
with weak Laplacian `f ∈ L^p(ℝ^d, ℂ)`: `u` possesses weak second derivatives
`w_{ij} = -R_i (R_j f) ∈ L^p(ℝ^d, ℂ)` with `eLpNorm w_{ij} p ≤ C(d, p)² * eLpNorm f p`. This
differs from the textbook statement by working on `ℂ`-valued functions with explicit constant
`rieszLpConst d p ^ 2`. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 9.9" (relation := adapted)]
theorem calderon_zygmund_hessian_Lp_of_weakLaplacian {d : ℕ} (hd : 0 < d) (i j : Fin d)
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {u f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemLp u (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hwlap : HasWeakLaplacian u f) :
    let w : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      -rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hf.toLp f))
    HasWeakPartialTwo i j u w ∧
    eLpNorm w (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((rieszLpConst d p) ^ 2) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_one : 1 ≤ ENNReal.ofReal p := Fact.out
  set w : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    -rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hf.toLp f))
  refine ⟨?_, ?_⟩
  · -- Show `HasWeakPartialTwo i j u w` by mollifying `u_k = mollifyFn (k+1)⁻¹ u`
    refine ⟨hu.locallyIntegrable hp_one, (Lp.memLp w).locallyIntegrable hp_one,
      fun φ hφ_c hφ_cs ↦ ?_⟩
    let u_k : ℕ → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun k ↦ mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) u
    let f_k : ℕ → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun k ↦ mollifyFn ((k : ℝ) + 1)⁻¹ (by positivity) f
    let h_k : ℕ → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun k x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (u_k k) y (stdBasis d i)) x (stdBasis d j)
    have hfk_lim : Tendsto (fun k : ℕ ↦ (memLp_mollifyFn hp1.le (by positivity) hf).toLp (f_k k))
        atTop (𝓝 (hf.toLp f)) := by
      refine Lp.tendsto_Lp_of_tendsto_eLpNorm f hf ?_
      refine (tendsto_eLpNorm_mollifyFn_sub hp1.le hf).congr fun k ↦ eLpNorm_congr_ae ?_
      have hc : ((memLp_mollifyFn hp1.le (by positivity) hf).toLp (f_k k) : _ → ℂ) =ᵐ[volume]
          f_k k := (memLp_mollifyFn hp1.le (by positivity) hf).coeFn_toLp
      filter_upwards [hc] with x hx
      exact congrArg (· - f x) hx.symm
    have hhk_eq : ∀ k : ℕ,
        (memLp_partial_two_mollifyFn i j hp1.le (ε := ((k : ℝ) + 1)⁻¹) (by positivity) hu).toLp
          (h_k k) =
          -rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1
            ((memLp_mollifyFn hp1.le (ε := ((k : ℝ) + 1)⁻¹) (by positivity) hf).toLp
              (f_k k))) := fun k ↦ by
      set r : ℝ := ((k : ℝ) + 1)⁻¹
      have hr : 0 < r := by positivity
      have hs := smooth_hessian_eq_neg_riesz_lap hd i j hp1
        (mollifyFn_contDiff_top (ε := r) hr hwlap.1)
        (memLp_mollifyFn hp1.le (ε := r) hr hu)
        (fun m ↦ memLp_partial_mollifyFn m hp1.le (ε := r) hr hu)
        (fun a b ↦ memLp_partial_two_mollifyFn a b hp1.le (ε := r) hr hu)
      set lap_k : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ m : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (mollifyFn r hr u) y (stdBasis d m)) x (stdBasis d m)
      have hsum_p : MemLp lap_k (ENNReal.ofReal p) volume :=
        memLp_finsetSum Finset.univ fun m _ ↦
          memLp_partial_two_mollifyFn m m hp1.le (ε := r) hr hu
      have hf_kp : MemLp (f_k k) (ENNReal.ofReal p) volume :=
        memLp_mollifyFn hp1.le (ε := r) hr hf
      have hlap_eq : hsum_p.toLp lap_k = hf_kp.toLp (f_k k) := by
        apply Lp.ext
        filter_upwards [hsum_p.coeFn_toLp, hf_kp.coeFn_toLp] with x h1 h2
        rw [h1, h2]
        exact laplacian_mollifyFn_eq_mollifyFn_weak (ε := r) hr hwlap x
      have hres := hs.trans (congrArg
        (fun L ↦ rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 L)) hlap_eq)
      exact neg_eq_iff_eq_neg.mp hres
    have hhk_lim : Tendsto (fun k : ℕ ↦
        (memLp_partial_two_mollifyFn i j hp1.le (ε := ((k : ℝ) + 1)⁻¹) (by positivity) hu).toLp
          (h_k k))
        atTop (𝓝 w) := by
      simp_rw [hhk_eq]
      exact (((rieszTransformLp hd i hp1).continuous.comp
        (rieszTransformLp hd j hp1).continuous).neg).continuousAt.tendsto.comp hfk_lim
    have hhk_eLp : Tendsto (fun k : ℕ ↦
        eLpNorm (fun x ↦ h_k k x - w x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      have hε_pos : ∀ m : ℕ, 0 < ((m : ℝ) + 1)⁻¹ := fun m ↦ by positivity
      have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ (⇑w) (Lp.memLp w)).mp
        (by rwa [Lp.toLp_coeFn] : Tendsto (fun k : ℕ ↦
          (memLp_partial_two_mollifyFn i j hp1.le (ε := ((k : ℝ) + 1)⁻¹) (hε_pos k) hu).toLp
            (h_k k))
          atTop (𝓝 ((Lp.memLp w).toLp (⇑w))))
      refine ht.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [(memLp_partial_two_mollifyFn i j hp1.le (ε := ((k : ℝ) + 1)⁻¹)
        (hε_pos k) hu).coeFn_toLp] with x hx
      rw [Pi.sub_apply, hx]
    have hL := tendsto_integral_smul_of_tendsto_eLpNorm hp1 hφ_c hφ_cs
      (fun k ↦ memLp_partial_two_mollifyFn i j hp1.le (ε := ((k : ℝ) + 1)⁻¹) (by positivity) hu)
      (Lp.memLp w) hhk_eLp
    have hφi_c : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ φ y (stdBasis d i)) :=
      (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hφi_cs : HasCompactSupport (fun y ↦ fderiv ℝ φ y (stdBasis d i)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        exact hy (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    have hφij_c : ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j)) :=
      (hφi_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hφij_cs : HasCompactSupport
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j)) :=
      HasCompactSupport.of_support_subset_isCompact hφi_cs.isCompact fun y hy ↦ by
        by_contra hnot
        have hev : (fun z ↦ fderiv ℝ φ z (stdBasis d i)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hφi_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport
              (f := fun t ↦ fderiv ℝ φ t (stdBasis d i)) hz
        exact hy (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    have hR := tendsto_integral_smul_of_tendsto_eLpNorm hp1 hφij_c hφij_cs
      (fun k ↦ memLp_mollifyFn hp1.le (by positivity) hu) hu
      (tendsto_eLpNorm_mollifyFn_sub hp1.le hu)
    have hibp : ∀ k : ℕ, ∫ x, φ x • h_k k x =
        ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j) • u_k k x :=
      fun k ↦ by
        have huk_c : ContDiff ℝ (⊤ : ℕ∞) (u_k k) :=
          mollifyFn_contDiff_top (by positivity) hwlap.1
        have hgi_c : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ (u_k k) y (stdBasis d i)) :=
          (huk_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
        have h1 := integral_smul_partial_eq_neg j hφ_c hφ_cs hgi_c
        dsimp only [h_k]
        rw [h1]
        have hφj_c : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ φ y (stdBasis d j)) :=
          (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
        have hφj_cs : HasCompactSupport (fun y ↦ fderiv ℝ φ y (stdBasis d j)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy ↦ by
            by_contra hnot
            have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
                fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
            exact hy (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
        rw [integral_smul_partial_eq_neg i hφj_c hφj_cs huk_c, neg_neg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hsym := (ContDiff.contDiffAt (n := (2 : ℕ)) (hφ_c.of_le (by simp)) (x := x)
          ).isSymmSndFDerivAt (by simp)
        have hclap : ∀ (a b : Fin d),
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d a)) x (stdBasis d b) =
              fderiv ℝ (fderiv ℝ φ) x (stdBasis d b) (stdBasis d a) := fun a b ↦ by
          have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
            ((hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
          have h := (hd.clm_apply (hasFDerivAt_const (stdBasis d a) x)).fderiv
          change (fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d a)) x) (stdBasis d b) = _
          rw [h]; simp
        dsimp only
        rw [hclap j i, hclap i j, hsym.eq (stdBasis d i) (stdBasis d j)]
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hibp k).symm)
  · -- Norm bound
    have hC := rieszLpConst_nonneg d hp1
    calc eLpNorm (⇑w) (ENNReal.ofReal p) volume
        = eLpNorm (⇑(rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hf.toLp f))))
            (ENNReal.ofReal p) volume := by
          dsimp only [w]
          rw [eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
      _ ≤ ENNReal.ofReal (rieszLpConst d p) *
            eLpNorm (⇑(rieszTransformLp hd j hp1 (hf.toLp f))) (ENNReal.ofReal p) volume :=
          rieszTransformLp_strong_lp hd i hp1 _
      _ ≤ ENNReal.ofReal (rieszLpConst d p) *
            (ENNReal.ofReal (rieszLpConst d p) * eLpNorm (⇑(hf.toLp f)) (ENNReal.ofReal p) volume)
          := mul_le_mul' le_rfl (rieszTransformLp_strong_lp hd j hp1 _)
      _ = ENNReal.ofReal ((rieszLpConst d p) ^ 2) * eLpNorm f (ENNReal.ofReal p) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC, ← sq, eLpNorm_congr_ae hf.coeFn_toLp]

/-- **Calderón–Zygmund `L^p` Hessian Estimate on `W^{2,p}(ℝ^d, ℂ)`** ([gilbargtrudinger2001],
Corollary 9.10) for ALL `d ≥ 1` and ALL `1 < p < ∞`:
`eLpNorm (h i j) p ≤ C(d, p)² * eLpNorm (Δu) p` (and `h i j =ᵐ -R_i (R_j (Δu))`). This differs from
the textbook statement by working on `ℂ`-valued functions with explicit constant
`rieszLpConst d p ^ 2`. -/
@[main_result, cite gilbargtrudinger2001 "Corollary 9.10" (relation := adapted)]
theorem calderon_zygmund_hessian_W2p {d : ℕ} (hd : 0 < d) (i j : Fin d)
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemW2p (ENNReal.ofReal p) u g h) :
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : Fin d, h k k x
    have hf : MemLp f (ENNReal.ofReal p) volume :=
      memLp_finsetSum Finset.univ fun k _ ↦ hu.memLp_h k k
    h i j =ᵐ[volume]
      (-rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hf.toLp f)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ∧
    eLpNorm (h i j) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((rieszLpConst d p) ^ 2) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_one : 1 ≤ ENNReal.ofReal p := Fact.out
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : Fin d, h k k x
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    memLp_finsetSum Finset.univ fun k _ ↦ hu.memLp_h k k
  obtain ⟨hw_pt, hw_bd⟩ := calderon_zygmund_hessian_Lp_of_weakLaplacian hd i j hp1
    hu.memLp_u hf (hu.hasWeakLaplacian hp_one)
  have hae := (hu.hasWeakPartialTwo i j).ae_eq hp1.le hw_pt (hu.memLp_h i j) (Lp.memLp _)
  refine ⟨hae.trans (Lp.coeFn_neg _), ?_⟩
  rwa [eLpNorm_congr_ae hae]

/-- **Calderón–Zygmund `L^p` Hessian Estimate on real `W^{2,p}(ℝ^d, ℝ)`**
([gilbargtrudinger2001], Corollary 9.10) for ALL `d ≥ 1` and ALL `1 < p < ∞`. This differs from
the textbook statement by exposing the explicit constant `rieszLpConst d p ^ 2`. -/
@[main_result, cite gilbargtrudinger2001 "Corollary 9.10" (relation := adapted)]
theorem calderon_zygmund_hessian_W2p_real {d : ℕ} (hd : 0 < d) (i j : Fin d)
    {p : ℝ} (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemW2p (ENNReal.ofReal p) u g h) :
    eLpNorm (h i j) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((rieszLpConst d p) ^ 2) *
        eLpNorm (fun x ↦ ∑ k : Fin d, h k k x) (ENNReal.ofReal p) volume := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal_of_one_lt hp1
  have lift_loc : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrable v volume →
      LocallyIntegrable (fun x ↦ (v x : ℂ)) volume := fun hv x ↦ by
    obtain ⟨s, hs, hi⟩ := hv x
    exact ⟨s, hs, Complex.ofRealCLM.integrable_comp hi⟩
  have lift_lp : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp v (ENNReal.ofReal p) volume →
      MemLp (fun x ↦ (v x : ℂ)) (ENNReal.ofReal p) volume := fun {v} hv ↦
    hv.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [Complex.norm_real])
  have lift_wp : ∀ {k : Fin d} {v w : EuclideanSpace ℝ (Fin d) → ℝ},
      HasWeakPartial k v w → HasWeakPartial k (fun x ↦ (v x : ℂ)) (fun x ↦ (w x : ℂ)) :=
    fun {k v w} hw ↦ ⟨lift_loc hw.1, lift_loc hw.2.1, fun φ hφ_c hφ_cs ↦ by
      have hi1 := hw.2.1.integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs
      have hψ_c : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ φ x (stdBasis d k)) :=
        (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      have hψ_cs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (stdBasis d k)) :=
        HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
          by_contra hnot
          have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
          exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
      have hi2 := hw.1.integrable_smul_left_of_hasCompactSupport hψ_c.continuous hψ_cs
      have h1 : ∫ x, φ x • (w x : ℂ) = ((∫ x, φ x • w x : ℝ) : ℂ) := by
        simpa [Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi1
      have h2 : ∫ x, fderiv ℝ φ x (stdBasis d k) • (v x : ℂ) =
          ((∫ x, fderiv ℝ φ x (stdBasis d k) • v x : ℝ) : ℂ) := by
        simpa [Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi2
      rw [h1, h2, hw.2.2 φ hφ_c hφ_cs, Complex.ofReal_neg]⟩
  have huC : MemW2p (ENNReal.ofReal p) (fun x ↦ (u x : ℂ))
      (fun k x ↦ (g k x : ℂ)) (fun a b x ↦ (h a b x : ℂ)) :=
    ⟨lift_lp hu.memLp_u, fun k ↦ lift_lp (hu.memLp_g k), fun a b ↦ lift_lp (hu.memLp_h a b),
      fun k ↦ lift_wp (hu.weak_g k), fun a b ↦ lift_wp (hu.weak_h a b)⟩
  have hbd := (calderon_zygmund_hessian_W2p hd i j hp1 huC).2
  have he : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, AEStronglyMeasurable v volume →
      eLpNorm (fun x ↦ (v x : ℂ)) (ENNReal.ofReal p) volume =
        eLpNorm v (ENNReal.ofReal p) volume := fun {v} hv ↦
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hv)
      hv (Eventually.of_forall fun x ↦ by rw [Complex.norm_real])
  have hsum : (fun x ↦ ∑ k : Fin d, (h k k x : ℂ)) =
      fun x ↦ ((∑ k : Fin d, h k k x : ℝ) : ℂ) := funext fun x ↦ (Complex.ofReal_sum _ _).symm
  rw [hsum, he (hu.memLp_h i j).aestronglyMeasurable,
    he (memLp_finsetSum Finset.univ fun k _ ↦ hu.memLp_h k k).aestronglyMeasurable] at hbd
  exact hbd

set_option maxHeartbeats 800000 in
-- Real-part projection of the complex Calderón–Zygmund weak-Laplacian theorem.
/-- **Real weak-Laplacian Calderón–Zygmund theorem** ([gilbargtrudinger2001], Theorem 9.9):
for any `d ≥ 1`, `1 < p < ∞`, and real `u, f ∈ L^p(ℝ^d, ℝ)` with weak Laplacian `Δu = f`,
there exists a real weak second derivative `w ∈ L^p(ℝ^d, ℝ)` with `HasWeakPartialTwo i j u w`
and `eLpNorm w p ≤ C(d, p)² * eLpNorm f p`. This differs from the textbook statement by exposing
the explicit constant `rieszLpConst d p ^ 2` via real-part projection. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 9.9" (relation := adapted)]
theorem calderon_zygmund_hessian_Lp_of_weakLaplacian_real {d : ℕ} (hd : 0 < d) (i j : Fin d)
    {p : ℝ} (hp1 : 1 < p)
    {u f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hwlap : HasWeakLaplacian u f) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp w (ENNReal.ofReal p) volume ∧
      HasWeakPartialTwo i j u w ∧
      eLpNorm w (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((rieszLpConst d p) ^ 2) * eLpNorm f (ENNReal.ofReal p) volume := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal_of_one_lt hp1
  have hp_one : 1 ≤ ENNReal.ofReal p := Fact.out
  let uC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (u x : ℂ)
  let fC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  have huC : MemLp uC (ENNReal.ofReal p) volume :=
    hu.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by dsimp only [uC]; simp [Complex.norm_real])
  have hfC : MemLp fC (ENNReal.ofReal p) volume :=
    hf.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by dsimp only [fC]; simp [Complex.norm_real])
  have lift_loc : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrable v volume →
      LocallyIntegrable (fun x ↦ (v x : ℂ)) volume := fun hv x ↦ by
    obtain ⟨s, hs, hi⟩ := hv x
    exact ⟨s, hs, Complex.ofRealCLM.integrable_comp hi⟩
  have hwC : HasWeakLaplacian uC fC :=
    ⟨lift_loc hwlap.1, lift_loc hwlap.2.1, fun φ hφ_c hφ_cs ↦ by
        have hψ_c : ContDiff ℝ (⊤ : ℕ∞)
            (fun x ↦ ∑ k : Fin d,
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) :=
          ContDiff.sum fun k _ ↦
            (((hφ_c.fderiv_right le_rfl).clm_apply contDiff_const).fderiv_right le_rfl).clm_apply
              contDiff_const
        have hψ_cs : HasCompactSupport
            (fun x ↦ ∑ k : Fin d,
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
            by_contra hnot
            have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
            refine hx (Finset.sum_eq_zero fun k _ ↦ ?_)
            have hev1 : (fun y ↦ fderiv ℝ φ y (stdBasis d k)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
              filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
              rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
            rw [hev1.fderiv_eq, fderiv_const_apply]; simp
        have hi1 := hwlap.2.1.integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs
        have hi2 := hwlap.1.integrable_smul_left_of_hasCompactSupport hψ_c.continuous hψ_cs
        have h1 : ∫ x, φ x • fC x = ((∫ x, φ x • f x : ℝ) : ℂ) := by
          simpa [fC, Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi1
        have h2 : ∫ x, (∑ k : Fin d,
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) • uC x =
            ((∫ x, (∑ k : Fin d,
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d k)) x (stdBasis d k)) • u x : ℝ) : ℂ) := by
          simpa [uC, Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi2
        rw [h1, h2, hwlap.2.2 φ hφ_c hφ_cs]⟩
  obtain ⟨hw_pt, hw_bd⟩ := calderon_zygmund_hessian_Lp_of_weakLaplacian hd i j hp1 huC hfC hwC
  set wC : Lp ℂ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    -rieszTransformLp hd i hp1 (rieszTransformLp hd j hp1 (hfC.toLp fC))
  let wR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (wC x).re
  have hwR_lp : MemLp wR (ENNReal.ofReal p) volume :=
    (Lp.memLp wC).mono
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.memLp wC).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by dsimp only [wR]; exact Complex.abs_re_le_norm _)
  refine ⟨wR, hwR_lp, ?_, ?_⟩
  · refine ⟨hwlap.1, hwR_lp.locallyIntegrable hp_one, fun φ hφ_c hφ_cs ↦ ?_⟩
    have hre := congrArg Complex.re (hw_pt.2.2 φ hφ_c hφ_cs)
    have hL : (∫ x, φ x • wC x).re = ∫ x, φ x • wR x := by
      have hi := hw_pt.2.1.integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs
      have := Complex.reCLM.integral_comp_comm hi
      simpa [wR, Complex.real_smul] using this.symm
    have hψ_c : ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j)) :=
      (((hφ_c.fderiv_right le_rfl).clm_apply contDiff_const).fderiv_right le_rfl).clm_apply
        contDiff_const
    have hψ_cs : HasCompactSupport
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hev1 : (fun y ↦ fderiv ℝ φ y (stdBasis d i)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_eventually_nhds.mpr hev] with y hy
          rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
        exact hx (by dsimp only; rw [hev1.fderiv_eq, fderiv_const_apply]; simp)
    have hR : (∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j) • uC x).re =
        ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j) • u x := by
      have hi := hwlap.1.integrable_smul_left_of_hasCompactSupport hψ_c.continuous hψ_cs
      have hof := Complex.ofRealCLM.integral_comp_comm hi
      have heq : ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x (stdBasis d j) • uC x =
          ((∫ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (stdBasis d i)) x
            (stdBasis d j) • u x : ℝ) : ℂ) := by
        simpa [uC, Complex.real_smul] using hof
      rw [heq, Complex.ofReal_re]
    rw [hL, hR] at hre
    exact hre
  · have hle_w : eLpNorm wR (ENNReal.ofReal p) volume ≤
        eLpNorm (⇑wC) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_enorm_ae hwR_lp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm (wC x)))
    have hf_eq : eLpNorm fC (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
      eLpNorm_congr_norm_ae hfC.aestronglyMeasurable hf.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by dsimp only [fC]; rw [Complex.norm_real])
    exact hle_w.trans (hw_bd.trans_eq (by rw [hf_eq]))

/-- **Exact Miranda–Talenti `L²` identity on `W^{2,2}(ℝ^d, ℂ)`** ([gilbargtrudinger2001]):
`∑_{i,j} ∫ ‖∂_i ∂_j u‖² = ∫ ‖Δu‖²` for all `d` and all `u ∈ W^{2,2}(ℝ^d, ℂ)`. This differs from the
bounded-domain inequality by stating exact equality on whole-space `ℝ^d` via Plancherel. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 9.9 (p = 2 whole-space identity)"
  (relation := adapted)]
theorem miranda_talenti_l2_eq_W22 {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemW2p 2 u g h) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x, ‖h i j x‖ ^ 2 =
      ∫ x, ‖∑ k : Fin d, h k k x‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal_of_one_lt (by norm_num)
  have hu2 : MemW2p (ENNReal.ofReal 2) u g h := h2_eq ▸ hu
  set f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑ k : Fin d, h k k x
  have hf_p : MemLp f (ENNReal.ofReal 2) volume :=
    memLp_finsetSum Finset.univ fun k _ ↦ hu2.memLp_h k k
  have hplan_r : ∀ (a b : Fin d),
      (rieszTransformLp hd_pos a (p := 2) (by norm_num)
        (rieszTransformLp hd_pos b (p := 2) (by norm_num) (hf_p.toLp f)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ -(h a b x) := fun a b ↦ by
    have hae := (calderon_zygmund_hessian_W2p hd_pos a b (p := 2) (by norm_num) hu2).1
    filter_upwards [hae] with x hx
    rw [Pi.neg_apply] at hx
    exact neg_eq_iff_eq_neg.mp hx.symm
  -- Use `∑_j ‖R_j v‖₂² = ‖v‖₂²` on `L²` (by density from `rieszTransform_l2_sum_eq`)!
  have hsum_R : ∀ v : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∑ j : Fin d, ‖rieszTransformLp hd_pos j (by norm_num) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hcont : Continuous (fun v : Lp ℂ (ENNReal.ofReal (2 : ℝ)) volume ↦
        ∑ j : Fin d, ‖rieszTransformLp hd_pos j (by norm_num) v‖ ^ 2) :=
      continuous_finsetSum _ fun j _ ↦
        ((rieszTransformLp hd_pos j (by norm_num)).continuous.norm).pow 2
    intro v
    refine (denseRange_schwartzToLpLin (d := d) ENNReal.ofReal_ne_top).induction ?_
      (isClosed_eq hcont (continuous_norm.pow 2)) v
    rintro _ ⟨φ, rfl⟩
    have hnorm_sq : ∀ w : Lp ℂ (ENNReal.ofReal (2 : ℝ))
          (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 := fun w ↦ by
      have hm2 : MemLp (⇑w) 2 volume :=
        lt_of_eq_of_lt (congrArg (eLpNorm (⇑w) · volume) h2_eq) (Lp.memLp w)
      have h1 : ENNReal.ofReal (‖w‖ ^ 2) = ENNReal.ofReal (∫ x, ‖w x‖ ^ 2) := by
        rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq hm2, Lp.norm_def,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_ne_top, ← ENNReal.rpow_two]
        exact congrArg (fun p : ℝ≥0∞ ↦ eLpNorm (⇑w) p volume ^ (2 : ℝ)) h2_eq.symm
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
    simp_rw [hnorm_sq]
    have hL : ∀ j : Fin d,
        ∫ x, ‖rieszTransformLp hd_pos j (by norm_num) (schwartzToLpLin (ENNReal.ofReal 2) φ) x‖ ^ 2
          = ∫ x, ‖rieszTransform j φ x‖ ^ 2 := fun j ↦ by
      refine integral_congr_ae ?_
      filter_upwards [rieszTransformLp_ae_eq_schwartz hd_pos j (p := 2) (by norm_num) φ] with x hx
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx
    have hR : ∫ x, ‖schwartzToLpLin (ENNReal.ofReal 2) φ x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp (ENNReal.ofReal 2) volume] with x hx
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx
    simp_rw [hL]; rw [hR]
    exact rieszTransform_l2_sum_eq hd_pos φ
  have hterm : ∀ i j : Fin d,
      ∫ x, ‖h i j x‖ ^ 2 =
        ‖rieszTransformLp hd_pos i (p := 2) (by norm_num)
          (rieszTransformLp hd_pos j (p := 2) (by norm_num) (hf_p.toLp f))‖ ^ 2 := fun i j ↦ by
    set wij := rieszTransformLp hd_pos i (p := 2) (by norm_num)
      (rieszTransformLp hd_pos j (p := 2) (by norm_num) (hf_p.toLp f))
    have h1 : ∫ x, ‖h i j x‖ ^ 2 = ∫ x, ‖wij x‖ ^ 2 :=
      integral_congr_ae ((hplan_r i j).mono fun x hx ↦ by
        change ‖h i j x‖ ^ 2 = ‖wij x‖ ^ 2
        rw [show wij x = -(h i j x) from hx, norm_neg])
    rw [h1]
    have hm2 : MemLp (⇑wij) 2 volume :=
      lt_of_eq_of_lt (congrArg (eLpNorm (⇑wij) · volume) h2_eq) (Lp.memLp wij)
    have hEq : ENNReal.ofReal (‖wij‖ ^ 2) = ENNReal.ofReal (∫ x, ‖wij x‖ ^ 2) := by
      rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq hm2, Lp.norm_def,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Lp.memLp wij).eLpNorm_ne_top, ← ENNReal.rpow_two]
      exact congrArg (fun p : ℝ≥0∞ ↦ eLpNorm (⇑wij) p volume ^ (2 : ℝ)) h2_eq.symm
    exact ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hEq).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [hsum_R]
  set fLp := hf_p.toLp f
  have hm2 : MemLp (⇑fLp) 2 volume :=
    lt_of_eq_of_lt (congrArg (eLpNorm (⇑fLp) · volume) h2_eq) (Lp.memLp fLp)
  have hEq : ENNReal.ofReal (‖fLp‖ ^ 2) = ENNReal.ofReal (∫ x, ‖fLp x‖ ^ 2) := by
    rw [← eLpNorm_two_rpow_eq_ofReal_integral_sq hm2, Lp.norm_def,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.memLp fLp).eLpNorm_ne_top, ← ENNReal.rpow_two]
    exact congrArg (fun p : ℝ≥0∞ ↦ eLpNorm (⇑fLp) p volume ^ (2 : ℝ)) h2_eq.symm
  rw [(ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hEq]
  exact integral_congr_ae (hf_p.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Exact Miranda–Talenti `L²` identity on real `W^{2,2}(ℝ^d, ℝ)`** ([gilbargtrudinger2001]):
`∑_{i,j} ∫ (∂_i ∂_j u)² = ∫ (Δu)²` for all `d` and all `u ∈ W^{2,2}(ℝ^d, ℝ)`. This differs from the
bounded-domain inequality by stating exact equality on whole-space `ℝ^d` via Plancherel. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 9.9 (p = 2 whole-space identity)"
  (relation := adapted)]
theorem miranda_talenti_l2_eq_W22_real {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemW2p 2 u g h) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x, (h i j x) ^ 2 =
      ∫ x, (∑ k : Fin d, h k k x) ^ 2 := by
  have lift_loc : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, LocallyIntegrable v volume →
      LocallyIntegrable (fun x ↦ (v x : ℂ)) volume := fun hv x ↦ by
    obtain ⟨s, hs, hi⟩ := hv x
    exact ⟨s, hs, Complex.ofRealCLM.integrable_comp hi⟩
  have lift_lp : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp v 2 volume →
      MemLp (fun x ↦ (v x : ℂ)) 2 volume := fun {v} hv ↦
    hv.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [Complex.norm_real])
  have lift_wp : ∀ {k : Fin d} {v w : EuclideanSpace ℝ (Fin d) → ℝ},
      HasWeakPartial k v w → HasWeakPartial k (fun x ↦ (v x : ℂ)) (fun x ↦ (w x : ℂ)) :=
    fun {k v w} hw ↦ ⟨lift_loc hw.1, lift_loc hw.2.1, fun φ hφ_c hφ_cs ↦ by
      have hi1 := hw.2.1.integrable_smul_left_of_hasCompactSupport hφ_c.continuous hφ_cs
      have hψ_c : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ φ x (stdBasis d k)) :=
        (hφ_c.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      have hψ_cs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (stdBasis d k)) :=
        HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
          by_contra hnot
          have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (hφ_cs.isClosed.isOpen_compl.mem_nhds hnot)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
          exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
      have hi2 := hw.1.integrable_smul_left_of_hasCompactSupport hψ_c.continuous hψ_cs
      have h1 : ∫ x, φ x • (w x : ℂ) = ((∫ x, φ x • w x : ℝ) : ℂ) := by
        simpa [Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi1
      have h2 : ∫ x, fderiv ℝ φ x (stdBasis d k) • (v x : ℂ) =
          ((∫ x, fderiv ℝ φ x (stdBasis d k) • v x : ℝ) : ℂ) := by
        simpa [Complex.real_smul] using Complex.ofRealCLM.integral_comp_comm hi2
      rw [h1, h2, hw.2.2 φ hφ_c hφ_cs, Complex.ofReal_neg]⟩
  have huC : MemW2p 2 (fun x ↦ (u x : ℂ))
      (fun k x ↦ (g k x : ℂ)) (fun a b x ↦ (h a b x : ℂ)) :=
    ⟨lift_lp hu.memLp_u, fun k ↦ lift_lp (hu.memLp_g k), fun a b ↦ lift_lp (hu.memLp_h a b),
      fun k ↦ lift_wp (hu.weak_g k), fun a b ↦ lift_wp (hu.weak_h a b)⟩
  have hm := miranda_talenti_l2_eq_W22 huC
  simpa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hm

end CalderonZygmundW2p

section WeakOneOneRieszTransform

/-- For every `f ∈ L¹(ℝ^d, ℂ)`, the Schwinger-regularized Riesz transforms `rieszConv j (k + 2)⁻¹ f`
form a Cauchy sequence in measure (`d ≥ 1`). -/
lemma rieszConv_cauchy_in_measure {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k m : ℕ, N ≤ k → N ≤ m →
      volume {x | ENNReal.ofReal ε ≤
        ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((m : ℝ) + 2)⁻¹) f x‖ₑ} ≤
        ENNReal.ofReal η := by
  set C₁ : ℝ := rieszWeakConst d
  have hC₁_nn : 0 ≤ C₁ := rieszWeakConst_nonneg d
  have hδ_pos : 0 < ε * η / (16 * (C₁ + 1)) := by positivity
  obtain ⟨g, hg_cs, hg_c, hg_bd⟩ := MemLp.exist_eLpNorm_sub_le (p := 1) (by norm_num) le_rfl
    (memLp_one_iff_integrable.mpr hf) hδ_pos
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hg_cs.toSchwartzMap hg_c
  have hφ_int_le : ∫⁻ x, ‖f x - φ x‖ₑ ≤ ENNReal.ofReal (ε * η / (16 * (C₁ + 1))) := by
    change ∫⁻ x, ‖(f - ⇑φ) x‖ₑ ≤ _
    rw [← eLpNorm_one_eq_lintegral_enorm (hf.sub φ.integrable).aestronglyMeasurable]
    exact hg_bd
  have hmid : Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x) 2 volume)
      atTop (𝓝 0) := tendsto_rieszConv_l2_schwartz hd j φ
  have ht_pos : 0 < ENNReal.ofReal (ε / 8 * Real.sqrt (η / 4)) := by positivity
  obtain ⟨N, hN⟩ := (hmid.eventually (gt_mem_nhds ht_pos)).exists_forall_of_atTop
  refine ⟨N, fun k m hk hm ↦ ?_⟩
  have hk0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
  have hk1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hm0 : 0 < (((m : ℝ) + 2)⁻¹ : ℝ) := by positivity
  have hm1 : (((m : ℝ) + 2)⁻¹ : ℝ) < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hweak_err : ∀ {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1),
      volume {x | ENNReal.ofReal (ε / 4) < ‖rieszConv j δ (fun y ↦ f y - φ y) x‖ₑ} ≤
        ENNReal.ofReal (η / 4) := fun {δ} hδ0 hδ1 ↦ by
    have h1 := rieszConv_weak_one_one hd j hδ0 hδ1 (hf.sub φ.integrable) (lam := ε / 4)
      (by linarith)
    have h2 : ENNReal.ofReal (ε / 4) *
        volume {x | ENNReal.ofReal (ε / 4) < ‖rieszConv j δ (fun y ↦ f y - φ y) x‖ₑ} ≤
        ENNReal.ofReal (ε / 4) * ENNReal.ofReal (η / 4) := by
      calc ENNReal.ofReal (ε / 4) * _
          ≤ ENNReal.ofReal C₁ * ∫⁻ x, ‖f x - φ x‖ₑ := h1
        _ ≤ ENNReal.ofReal (C₁ + 1) * ENNReal.ofReal (ε * η / (16 * (C₁ + 1))) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hφ_int_le
        _ = ENNReal.ofReal (ε * η / 16) := by
            rw [← ENNReal.ofReal_mul (by linarith)]; congr 1
            field_simp [(by linarith : C₁ + 1 ≠ 0)]
        _ = ENNReal.ofReal (ε / 4) * ENNReal.ofReal (η / 4) := by
            rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top).mp h2
  have hL2_err : ∀ {r : ℕ} (hr : N ≤ r),
      volume {x | ENNReal.ofReal (ε / 8) <
        ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ} ≤
        ENNReal.ofReal (η / 4) := fun {r} hr ↦ by
    have hr0 : 0 < (((r : ℝ) + 2)⁻¹ : ℝ) := by positivity
    have hr1 : (((r : ℝ) + 2)⁻¹ : ℝ) < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hbd := (hN r hr).le
    change eLpNorm (rieszConv j (((r : ℝ) + 2)⁻¹) ⇑φ - rieszTransform j φ) 2 volume ≤ _ at hbd
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((continuous_rieszConv hd j hr0 hr1 φ.integrable).aestronglyMeasurable.sub
        (memLp_two_rieszTransform j φ).aestronglyMeasurable)] at hbd
    simp only [ENNReal.toReal_ofNat] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)] at hpow
    have hmk : ENNReal.ofReal ((ε / 8) ^ 2) *
        volume {x | ENNReal.ofReal (ε / 8) <
          ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ} ≤
        ∫⁻ x, ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ ^ (2 : ℝ) := by
      have hset : ENNReal.ofReal ((ε / 8) ^ 2) = ENNReal.ofReal (ε / 8) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two]
      rw [hset]
      calc ENNReal.ofReal (ε / 8) ^ (2 : ℝ) *
              volume {x | ENNReal.ofReal (ε / 8) <
                ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ}
          = ∫⁻ _ in {x | ENNReal.ofReal (ε / 8) <
                ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ},
              ENNReal.ofReal (ε / 8) ^ (2 : ℝ) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in {x | ENNReal.ofReal (ε / 8) <
                ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ},
              ‖rieszConv j (((r : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ ^ (2 : ℝ) :=
            setLIntegral_mono_ae
              ((((continuous_rieszConv hd j hr0 hr1 φ.integrable).aestronglyMeasurable.sub
                (memLp_two_rieszTransform j φ).aestronglyMeasurable).enorm.pow_const
                (2 : ℝ)).restrict)
              (Eventually.of_forall fun x hx ↦
                ENNReal.rpow_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2))
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hfin := hmk.trans hpow
    rw [ENNReal.ofReal_mul (sq_nonneg _)] at hfin
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hfin
  have hsub_add : ∀ {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : EuclideanSpace ℝ (Fin d)),
      rieszConv j δ f x - rieszConv j δ φ x = rieszConv j δ (fun y ↦ f y - φ y) x :=
    fun {δ} hδ0 hδ1 x ↦ by
      have ha := rieszConv_add hd j hδ0 hδ1 φ.integrable (hf.sub φ.integrable) x
      have hf_eq : (⇑φ + (f - ⇑φ)) = f := funext fun y ↦ by simp
      rw [hf_eq] at ha
      change rieszConv j δ f x - rieszConv j δ φ x = rieszConv j δ (f - ⇑φ) x
      simpa using congrArg (fun z ↦ z - rieszConv j δ φ x) ha
  let s1 := {x | ENNReal.ofReal (ε / 4) < ‖rieszConv j (((k : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ}
  let s2 := {x | ENNReal.ofReal (ε / 8) <
    ‖rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ}
  let s3 := {x | ENNReal.ofReal (ε / 8) <
    ‖rieszConv j (((m : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ}
  let s4 := {x | ENNReal.ofReal (ε / 4) < ‖rieszConv j (((m : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ}
  have hsub : {x | ENNReal.ofReal ε ≤
      ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((m : ℝ) + 2)⁻¹) f x‖ₑ} ⊆
      s1 ∪ (s2 ∪ (s3 ∪ s4)) := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, s1, s2, s3, s4] at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hrew : rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((m : ℝ) + 2)⁻¹) f x =
        rieszConv j (((k : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x +
        ((rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x) +
         (-(rieszConv j (((m : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x) +
          -rieszConv j (((m : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x)) := by
      rw [← hsub_add hk0 hk1 x, ← hsub_add hm0 hm1 x]; ring
    have hle : ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((m : ℝ) + 2)⁻¹) f x‖ₑ ≤
        ENNReal.ofReal (3 * ε / 4) := by
      rw [hrew]
      calc _ ≤ ‖rieszConv j (((k : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ +
              (‖rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ +
               (‖-(rieszConv j (((m : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x)‖ₑ +
                ‖-rieszConv j (((m : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ)) :=
            (enorm_add_le _ _).trans (add_le_add le_rfl
              ((enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _))))
        _ = ‖rieszConv j (((k : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ +
              (‖rieszConv j (((k : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ +
               (‖rieszConv j (((m : ℝ) + 2)⁻¹) φ x - rieszTransform j φ x‖ₑ +
                ‖rieszConv j (((m : ℝ) + 2)⁻¹) (fun y ↦ f y - φ y) x‖ₑ)) := by
            rw [enorm_neg, enorm_neg]
        _ ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 8) +
              (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 4))) :=
            add_le_add h1 (add_le_add h2 (add_le_add h3 h4))
        _ = ENNReal.ofReal (3 * ε / 4) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    have hlt : ENNReal.ofReal (3 * ε / 4) < ENNReal.ofReal ε :=
      ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)
    exact not_lt_of_ge (hx.trans hle) hlt
  calc volume {x | ENNReal.ofReal ε ≤
          ‖rieszConv j (((k : ℝ) + 2)⁻¹) f x - rieszConv j (((m : ℝ) + 2)⁻¹) f x‖ₑ}
      ≤ volume s1 + (volume s2 + (volume s3 + volume s4)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))))
    _ ≤ ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) +
          (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4))) :=
        add_le_add (hweak_err hk0 hk1) (add_le_add (hL2_err hk)
          (add_le_add (hL2_err hm) (hweak_err hm0 hm1)))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-- Completeness of convergence in measure on `ℝ^d`: every Cauchy-in-measure sequence of
continuous `ℂ`-valued functions has a subsequence converging a.e. (and the full sequence converges
in measure) to a measurable limit function. -/
lemma exists_ae_limit_of_cauchy_in_measure {d : ℕ}
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} (hg_c : ∀ k, Continuous (g k))
    (hcauchy : ∀ {ε η : ℝ}, 0 < ε → 0 < η → ∃ N : ℕ, ∀ k m : ℕ, N ≤ k → N ≤ m →
      volume {x | ENNReal.ofReal ε ≤ ‖g k x - g m x‖ₑ} ≤ ENNReal.ofReal η) :
    ∃ (G : EuclideanSpace ℝ (Fin d) → ℂ) (ns : ℕ → ℕ),
      StrictMono ns ∧
      AEStronglyMeasurable G volume ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin d), Tendsto (fun i ↦ g (ns i) x) atTop (𝓝 (G x))) ∧
      TendstoInMeasure volume g atTop G := by
  have hstep : ∀ n : ℕ, ∃ N : ℕ, ∀ k m : ℕ, N ≤ k → N ≤ m →
      volume {x | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ≤ ‖g k x - g m x‖ₑ} ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦
    hcauchy (by positivity) (by positivity)
  choose N hN using hstep
  let ns : ℕ → ℕ := fun n ↦ Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1))) n
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self (ns m)) (le_max_left _ _)
  have hns_ge : ∀ n : ℕ, N n ≤ ns n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ≤ ‖g (ns n) x - g (ns (n + 1)) x‖ₑ}
  have hμS : ∀ n : ℕ, volume (S n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := fun n ↦ by
    have h1 := hN n (ns n) (ns (n + 1)) (hns_ge n)
      (le_trans (hns_ge n) (hns_mono (Nat.lt_succ_self n)).le)
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hnull : volume (Filter.atTop.limsup S) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top
      (by simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        using ENNReal.ofNat_ne_top)
      (ENNReal.tsum_le_tsum hμS))
  -- Cleanly apply `cauchySeq_of_le_geometric` to the tail `m ↦ g (ns (K + m)) x`
  have hae_lim : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ∃ z : ℂ, Tendsto (fun n ↦ g (ns n) x) atTop (𝓝 z) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hnot
    have hx' : x ∈ (Filter.atTop.limsup S)ᶜ := hnot
    rw [limsup_eq_iInf_iSup_of_nat] at hx'
    simp only [S, Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.compl_iInter, Set.compl_iUnion,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx'
    obtain ⟨K, hKx⟩ := hx'
    have hc_tail : CauchySeq (fun m : ℕ ↦ g (ns (K + m)) x) := by
      refine cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ ^ K) (by norm_num) fun m ↦ ?_
      have h1 := hKx (K + m) (Nat.le_add_right K m)
      have hdist : ‖g (ns (K + m)) x - g (ns (K + m + 1)) x‖ ≤ (2 : ℝ)⁻¹ ^ (K + m) := by
        rw [← ofReal_norm] at h1
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1).le
      rw [dist_eq_norm, show K + (m + 1) = K + m + 1 by omega, ← pow_add]
      exact hdist
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc_tail
    refine hx ⟨z, ?_⟩
    exact (tendsto_add_atTop_iff_nat K).mp (by
      simpa only [add_comm] using hz)
  classical
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    if h : ∃ z : ℂ, Tendsto (fun n ↦ g (ns n) x) atTop (𝓝 z) then Classical.choose h else 0
  have hG_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ g (ns n) x) atTop (𝓝 (G x)) :=
    hae_lim.mono fun x hx ↦ by
      dsimp only [G]; rw [dite_eq_left hx]; exact Classical.choose_spec hx
  have hG_m : AEStronglyMeasurable G volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_c (ns n)).aestronglyMeasurable) hG_ae
  have htim : TendstoInMeasure volume g atTop G := by
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact ⟨0, fun _ _ ↦ by simp⟩
    by_cases hη_top : η = ⊤
    · subst hη_top; exact ⟨0, fun _ _ ↦ le_top⟩
    set εr : ℝ := ε.toReal
    set ηr : ℝ := η.toReal
    have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
    have hηr : 0 < ηr := ENNReal.toReal_pos hη.ne' hη_top
    obtain ⟨N, hN⟩ := hcauchy (by positivity : 0 < εr / 2) (by positivity : 0 < ηr)
    refine ⟨N, fun k hk ↦ ?_⟩
    -- Fatou along `ns m`: `vol {ε ≤ edist (g k) G} ≤ liminf_m vol {ε/2 ≤ edist (g k) (g (ns m))}`
    have hsub_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
        ε ≤ edist (g k x) (G x) →
          ∀ᶠ m in atTop, ENNReal.ofReal (εr / 2) ≤ ‖g k x - g (ns m) x‖ₑ :=
      hG_ae.mono fun x hx hge ↦ by
        have hlt : ENNReal.ofReal (εr / 2) < edist (g k x) (G x) := by
          calc ENNReal.ofReal (εr / 2) < ENNReal.ofReal εr :=
                ENNReal.ofReal_lt_ofReal_iff hεr |>.mpr (by linarith)
            _ = ε := ENNReal.ofReal_toReal hε_top
            _ ≤ edist (g k x) (G x) := hge
        have ht : Tendsto (fun m ↦ edist (g k x) (g (ns m) x)) atTop (𝓝 (edist (g k x) (G x))) :=
          tendsto_const_nhds.edist hx
        exact (ht.eventually (lt_mem_nhds hlt)).mono fun m hm ↦ by
          rw [edist_eq_enorm_sub] at hm; exact hm.le
    have hfat : volume {x | ε ≤ edist (g k x) (G x)} ≤
        liminf (fun m : ℕ ↦ volume {x | ENNReal.ofReal (εr / 2) ≤ ‖g k x - g (ns m) x‖ₑ})
          atTop := by
      have h0 : volume {x | ε ≤ edist (g k x) (G x)} =
          ∫⁻ x, {y | ε ≤ edist (g k y) (G y)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        have hnm : NullMeasurableSet {y | ε ≤ edist (g k y) (G y)} volume := by
          have heq : {y | ε ≤ edist (g k y) (G y)} = {y | ε ≤ ‖g k y - G y‖ₑ} := by
            ext y; simp [edist_eq_enorm_sub]
          rw [heq]
          exact nullMeasurableSet_le aemeasurable_const
            ((hg_c k).aestronglyMeasurable.sub hG_m).enorm
        rw [lintegral_indicator₀ hnm, setLIntegral_one]
      have h1 : ∀ m : ℕ, volume {x | ENNReal.ofReal (εr / 2) ≤ ‖g k x - g (ns m) x‖ₑ} =
          ∫⁻ x, {y | ENNReal.ofReal (εr / 2) ≤ ‖g k y - g (ns m) y‖ₑ}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) x := fun m ↦ by
        have hm1 : MeasurableSet {y | ENNReal.ofReal (εr / 2) ≤ ‖g k y - g (ns m) y‖ₑ} :=
          measurableSet_le measurable_const ((hg_c k).sub (hg_c (ns m))).measurable.enorm
        rw [lintegral_indicator hm1, setLIntegral_one]
      rw [h0]
      calc ∫⁻ x, {y | ε ≤ edist (g k y) (G y)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
          ≤ ∫⁻ x, liminf (fun m : ℕ ↦ {y | ENNReal.ofReal (εr / 2) ≤
              ‖g k y - g (ns m) y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop := by
            refine lintegral_mono_ae (hsub_ae.mono fun x hx ↦ ?_)
            by_cases hm : ε ≤ edist (g k x) (G x)
            · rw [Set.indicator_of_mem (show x ∈ {y | ε ≤ edist (g k y) (G y)} from hm)]
              have ht : Tendsto (fun m : ℕ ↦ {y | ENNReal.ofReal (εr / 2) ≤
                  ‖g k y - g (ns m) y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop (𝓝 1) :=
                tendsto_const_nhds.congr' ((hx hm).mono fun m h ↦
                  (Set.indicator_of_mem
                    (show x ∈ {y | ENNReal.ofReal (εr / 2) ≤ ‖g k y - g (ns m) y‖ₑ} from h) _).symm)
              rw [ht.liminf_eq]
            · rw [Set.indicator_of_notMem (show x ∉ {y | ε ≤ edist (g k y) (G y)} from hm)]
              exact zero_le
        _ ≤ liminf (fun m : ℕ ↦ ∫⁻ x, {y | ENNReal.ofReal (εr / 2) ≤
              ‖g k y - g (ns m) y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop :=
            lintegral_liminf_le fun m ↦ measurable_const.indicator
              (measurableSet_le measurable_const ((hg_c k).sub (hg_c (ns m))).measurable.enorm)
        _ = liminf (fun m : ℕ ↦ volume {x | ENNReal.ofReal (εr / 2) ≤ ‖g k x - g (ns m) x‖ₑ})
              atTop := by simp_rw [← h1]
    refine hfat.trans ?_
    have hfreq : ∀ᶠ m in atTop,
        volume {x | ENNReal.ofReal (εr / 2) ≤ ‖g k x - g (ns m) x‖ₑ} ≤ η := by
      filter_upwards [eventually_ge_atTop N] with m hm
      have := hN k (ns m) hk (le_trans hm (hns_mono.id_le m))
      rwa [ENNReal.ofReal_toReal hη_top] at this
    exact liminf_le_of_frequently_le' hfreq.frequently
  exact ⟨G, ns, hns_mono, hG_m, hG_ae, htim⟩

/-- **Exact `L¹(ℝ^d, ℂ)` Riesz transform** (Calderón–Zygmund 1952; Stein 1970, Ch. II–III),
defined for every `f ∈ L¹(ℝ^d, ℂ)` as the limit in measure (and a.e. limit along a subsequence)
of the Schwinger-regularized convolutions `rieszConv j (k + 2)⁻¹ f` (and `0` outside `L¹`). -/
noncomputable def rieszTransformL1 {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  @dite _ (Integrable f volume) (Classical.propDecidable _)
    (fun hf ↦ Classical.choose (exists_ae_limit_of_cauchy_in_measure
      (g := fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f)
      (fun k ↦ continuous_rieszConv hd j (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hf)
      (rieszConv_cauchy_in_measure hd j hf)))
    (fun _ ↦ 0)

lemma tendstoInMeasure_rieszConv_rieszTransformL1 {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    TendstoInMeasure volume
      (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f) atTop (rieszTransformL1 hd j f) := by
  unfold rieszTransformL1; rw [dite_eq_left hf]
  obtain ⟨_, _, _, _, htim⟩ := Classical.choose_spec (exists_ae_limit_of_cauchy_in_measure
    (g := fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f)
    (fun k ↦ continuous_rieszConv hd j (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hf)
    (rieszConv_cauchy_in_measure hd j hf))
  exact htim

lemma aestronglyMeasurable_rieszTransformL1 {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) :
    AEStronglyMeasurable (rieszTransformL1 hd j f) volume := by
  unfold rieszTransformL1; rw [dite_eq_left hf]
  obtain ⟨_, _, hGm, _, _⟩ := Classical.choose_spec (exists_ae_limit_of_cauchy_in_measure
    (g := fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f)
    (fun k ↦ continuous_rieszConv hd j (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hf)
    (rieszConv_cauchy_in_measure hd j hf))
  exact hGm

/-- **Full Weak `(1, 1)` Boundedness of the Exact Riesz Transform on ALL of `L¹(ℝ^d, ℂ)`**
([calderonzygmund1952]; Stein 1970, Ch. II–III) for ALL `d ≥ 1`, ALL `f ∈ L¹(ℝ^d, ℂ)`, and ALL
`λ > 0`: `λ · volume {x | λ < ‖R_j f x‖} ≤ C(d) · ‖f‖_{L¹}`. This differs from the classical
statement by exposing the explicit constant `rieszWeakConst d` for `rieszTransformL1`. -/
@[main_result, cite calderonzygmund1952 "Section 1 (Weak (1,1) inequality on L¹)"
  (relation := adapted)]
theorem rieszTransformL1_weak_one_one {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam *
        volume {x | ENNReal.ofReal lam < ‖rieszTransformL1 hd j f x‖ₑ} ≤
      ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_rieszConv_rieszTransformL1 hd j hf).exists_seq_tendsto_ae
  have h1 : ∀ s : ℕ,
      volume {x | ENNReal.ofReal lam < ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ} =
        ∫⁻ x, {y | ENNReal.ofReal lam <
          ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    fun s ↦ by
      rw [lintegral_indicator (measurableSet_lt measurable_const
        (continuous_rieszConv hd j (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)]))
          hf).measurable.enorm), setLIntegral_one]
  have h0 : volume {x | ENNReal.ofReal lam < ‖rieszTransformL1 hd j f x‖ₑ} =
      ∫⁻ x, {y | ENNReal.ofReal lam <
        ‖rieszTransformL1 hd j f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator₀
      (nullMeasurableSet_lt aemeasurable_const
        (aestronglyMeasurable_rieszTransformL1 hd j hf).enorm), setLIntegral_one]
  have hfatou : volume {x | ENNReal.ofReal lam < ‖rieszTransformL1 hd j f x‖ₑ} ≤
      liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
        ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop := by
    rw [h0]
    calc ∫⁻ x, {y | ENNReal.ofReal lam <
            ‖rieszTransformL1 hd j f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ≤ ∫⁻ x, liminf (fun s : ℕ ↦ {y | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop := by
          refine lintegral_mono_ae (hns_ae.mono fun x hx ↦ ?_)
          by_cases hgt : ENNReal.ofReal lam < ‖rieszTransformL1 hd j f x‖ₑ
          · rw [Set.indicator_of_mem (show x ∈ {y | ENNReal.ofReal lam <
                ‖rieszTransformL1 hd j f y‖ₑ} from hgt)]
            have ht : Tendsto (fun s : ℕ ↦ {y | ENNReal.ofReal lam <
                ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
                atTop (𝓝 1) :=
              tendsto_const_nhds.congr' ((hx.enorm.eventually (lt_mem_nhds hgt)).mono fun s hs ↦
                (Set.indicator_of_mem (show x ∈ {y | ENNReal.ofReal lam <
                  ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ} from hs) _).symm)
            rw [ht.liminf_eq]
          · rw [Set.indicator_of_notMem (show x ∉ {y | ENNReal.ofReal lam <
                ‖rieszTransformL1 hd j f y‖ₑ} from hgt)]
            exact zero_le
      _ ≤ liminf (fun s : ℕ ↦ ∫⁻ x, {y | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f y‖ₑ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) atTop :=
          lintegral_liminf_le fun s ↦ measurable_const.indicator
            (measurableSet_lt measurable_const
              (continuous_rieszConv hd j (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)]))
                hf).measurable.enorm)
      _ = liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
            ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop := by simp_rw [← h1]
  have hmul_le : ENNReal.ofReal lam *
      liminf (fun s : ℕ ↦ volume {x | ENNReal.ofReal lam <
        ‖rieszConv j (((ns s : ℝ) + 2)⁻¹) f x‖ₑ}) atTop ≤
      ENNReal.ofReal (rieszWeakConst d) * ∫⁻ x, ‖f x‖ₑ := by
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦
      rieszConv_weak_one_one hd j (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns s)])) hf hlam)
  exact (mul_le_mul' le_rfl hfatou).trans hmul_le

/-- Agreement `rieszTransformL1 hd j f =ᵐ rieszTransformLp hd j hp1 f` for all `f ∈ L¹ ∩ L^p`. -/
theorem rieszTransformL1_ae_eq_rieszTransformLp {d : ℕ} (hd : 0 < d) (j : Fin d)
    {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf1 : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    rieszTransformL1 hd j f =ᵐ[volume] rieszTransformLp hd j hp1 (hfp.toLp f) := by
  have hm1 := tendstoInMeasure_rieszConv_rieszTransformL1 hd j hf1
  have hm2 : TendstoInMeasure volume
      (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f) atTop
      (rieszTransformLp hd j hp1 (hfp.toLp f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (tendsto_rieszConv_lp_of_integrable_memLp hd j hp1 hf1 hfp)
  obtain ⟨ns, hns_mono, hns1⟩ := hm1.exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms2⟩ := (hm2.comp hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hns1, hms2] with x hx1 hx2
  exact tendsto_nhds_unique (hx1.comp hms_mono.tendsto_atTop) hx2

/-- Agreement `rieszTransformL1 hd j f =ᵐ rieszTransform j f` for all `f ∈ 𝓢(ℝ^d, ℂ)`. -/
theorem rieszTransformL1_ae_eq_schwartz {d : ℕ} (hd : 0 < d) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    rieszTransformL1 hd j f =ᵐ[volume] rieszTransform j f := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_rieszConv_rieszTransformL1 hd j f.integrable).exists_seq_tendsto_ae
  filter_upwards [hns_ae] with x hx
  exact tendsto_nhds_unique hx ((tendsto_rieszConv_schwartz hd j f x).comp hns_mono.tendsto_atTop)

/-- **Off-support singular-integral representation for compactly supported `f ∈ L¹(ℝ^d, ℂ)`**
(`d ≥ 1`, [stein1970]): for a.e. `x ∉ tsupport f`,
`rieszTransformL1 hd j f x = ∫ y, (c_d * (x_j - y_j) / ‖x - y‖^{d+1}) * f y`. This differs from the
textbook statement by stating the identity a.e. outside `tsupport f` for `rieszTransformL1`. -/
@[main_result, cite stein1970 "Chapter II, Section 3 (Off-support kernel representation on L¹)"
  (relation := adapted)]
theorem rieszTransformL1_eq_kernel_off_support {d : ℕ} (hd : 0 < d) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume) (hf_cs : HasCompactSupport f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ∉ tsupport f →
      rieszTransformL1 hd j f x = ∫ y, (rieszKernel j (x - y) : ℂ) * f y := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_rieszConv_rieszTransformL1 hd j hf).exists_seq_tendsto_ae
  filter_upwards [hns_ae] with x hx_lim hx
  have hdist : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ tsupport f, r ≤ ‖x - y‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf_cs.isClosed.isOpen_compl x hx
    exact ⟨r, hr, fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt) hy⟩
  obtain ⟨r, hr, hsep⟩ := hdist
  have hlim_conv : Tendsto (fun k : ℕ ↦ rieszConv j (((k : ℝ) + 2)⁻¹) f x)
      atTop (𝓝 (∫ y, (rieszKernel j (x - y) : ℂ) * f y)) := by
    unfold rieszConv
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (rieszKernelConst d / r ^ d) * ‖f y‖) ?_ (hf.norm.const_mul _) ?_ ?_
    · intro k
      exact (Complex.continuous_ofReal.comp
        ((continuous_rieszKernelReg hd j (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    · intro k
      have hδ0 : 0 < (((k : ℝ) + 2)⁻¹ : ℝ) := by positivity
      have hδ1 : (((k : ℝ) + 2)⁻¹ : ℝ) < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hxy : r ≤ ‖x - y‖ := hsep y hy
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hxy
        have hne : x - y ≠ 0 := fun h ↦ by simp [h] at hxy_pos
        calc ‖(rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y) : ℂ) * f y‖
            = |rieszKernelReg j (((k : ℝ) + 2)⁻¹) (x - y)| * ‖f y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |rieszKernel j (x - y)| * ‖f y‖ :=
              mul_le_mul_of_nonneg_right (abs_rieszKernelReg_le_abs_rieszKernel j hδ0 hδ1 hne)
                (norm_nonneg _)
          _ = rieszKernelConst d * (|(x - y).ofLp j| / ‖x - y‖ ^ (d + 1)) * ‖f y‖ := by
              unfold rieszKernel
              rw [abs_mul, abs_of_pos (rieszKernelConst_pos d), abs_div,
                abs_of_pos (pow_pos hxy_pos _)]
          _ ≤ rieszKernelConst d * (‖x - y‖ / ‖x - y‖ ^ (d + 1)) * ‖f y‖ := by
              have hpos := (rieszKernelConst_pos d).le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right
                    (abs_ofLp_le_norm (x - y) j) (pow_nonneg hxy_pos.le _))
                  hpos)
                (norm_nonneg _)
          _ = rieszKernelConst d / ‖x - y‖ ^ d * ‖f y‖ := by
              rw [pow_succ']; field_simp [hxy_pos.ne']
          _ ≤ rieszKernelConst d / r ^ d * ‖f y‖ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (rieszKernelConst_pos d).le
                  (pow_pos hr d) (pow_le_pow_left₀ hr.le hxy d))
                (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport f
      · have hne : x - y ≠ 0 := fun h ↦ hx ((sub_eq_zero.mp h) ▸ hy)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_rieszKernelReg j hne)).mul_const (f y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
  exact tendsto_nhds_unique hx_lim (hlim_conv.comp hns_mono.tendsto_atTop)

end WeakOneOneRieszTransform

end OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
