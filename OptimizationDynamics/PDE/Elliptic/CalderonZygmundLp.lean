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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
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

## References

* [evans2010]
* [brezis2011]
-/

set_option linter.style.longFile 3800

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
`𝓕(∂_i ∂_j u)(ξ) = -(rieszSymbol i ξ * rieszSymbol j ξ) * 𝓕(Δu)(ξ)`. -/
@[main_result,
  cite evans2010 "Section 5.8 (Fourier transform characterization)" (relation := adapted)]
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

/-- Exact Plancherel `L²` norm inequality `‖R_j f‖₂ ≤ ‖f‖₂` on `𝓢(ℝ^d, ℂ)`. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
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
`∑_j ‖R_j f‖₂² = ‖f‖₂²` for all `d ≥ 1` and all `f ∈ 𝓢(ℝ^d, ℂ)`. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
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
`∑_{i,j} ‖∂_i ∂_j u‖₂² = ‖Δu‖₂²` for all `d` and all `u ∈ 𝓢(ℝ^d, ℂ)`. -/
@[main_result, cite evans2010 "Section 6.3 (Energy estimates)" (relation := adapted)]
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

/-- Exact **Miranda–Talenti `L²` identity** for real-valued Schwartz functions `u ∈ 𝓢(ℝ^d, ℝ)`. -/
@[main_result, cite evans2010 "Section 6.3 (Energy estimates)" (relation := adapted)]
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
`𝓕 (ofReal ∘ K_j^δ) ξ = rieszSymbol j ξ * rieszTruncWeight δ ‖ξ‖`. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity on L^1 ∩ L^2)" (relation := adapted)]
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
independent of `δ ∈ (0, 1)`, via `CalderonZygmundOperator.hormander_of_lip_kernel`. -/
@[main_result, cite evans2010 "Section 1.5, Covering and decomposition" (relation := adapted)]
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
`K_j(z) = c_d · z_j / ‖z‖^{d + 1}` on `ℝ^d` (`∀ d ≥ 1`). -/
@[main_result, cite evans2010 "Section 1.5, Covering and decomposition" (relation := adapted)]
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
`rieszKernelReg_hormander` with constant `rieszWeakConst d` independent of `δ`. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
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
`eLpNorm (rieszTransform j f) (ENNReal.ofReal p) volume ≤ C(d, p) * ‖f‖_{L^p}`. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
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
`rieszTransform j f x = ∫ y, (c_d * (x_j - y_j) / ‖x - y‖^{d+1}) * f y`. -/
@[main_result, cite evans2010 "Section 1.5, Covering and decomposition" (relation := adapted)]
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
`‖∂_i ∂_j u‖_{L^p} ≤ C(d, p)² ‖Δu‖_{L^p}` (zero proxy hypotheses!). -/
@[main_result, cite evans2010 "Section 6.3 (Energy estimates)" (relation := adapted)]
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
`∀ 1 < p < ∞`). -/
@[main_result, cite evans2010 "Section 6.3 (Energy estimates)" (relation := adapted)]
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
`B(0, 2)` (uniformly bounded `‖Δ u_ε‖_{L^∞}`, while `|∂₀ ∂₁ u_ε(0)| = -log ε → ∞`). -/
@[main_result, cite evans2010 "Section 6.3 (Energy estimates)" (relation := adapted)]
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

end OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
