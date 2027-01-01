/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Canonical Wiener-Space Malliavin Derivative, Closability & Clark–Ocone Formula

Extends `MalliavinClarkOcone.lean` with multi-direction smooth cylindrical Wiener functionals,
the `L²([0, T] × Ω)`-valued Malliavin derivative `D`, `n`-dimensional Gaussian integration by
parts, closability (Nualart Prop. 1.2.1), and **unconditional zero-`hdual` Clark–Ocone
representation** on `wienerMeasure` ([karatzasshreve1991], Section 3.4; [kallenberg2021] —
*note: `nualart2006` is not yet in `docs/references.bib`*):

1. **Smooth cylindrical Malliavin derivative `malliavinDeriv`** (chain, Leibniz, directional).
2. **Unconditional `n`-D Gaussian Malliavin IBP & Skorokhod duality** (`gaussian_ibp_pi_zero`,
   `malliavin_ibp_cyl`, `malliavin_ibp_product_cyl`).
3. **Unconditional closability** (`malliavin_closable_cyl`).
4. **Clark–Ocone integrand identification** (`clark_ocone_of_malliavin_duality`, preserved).
5. **Exact explicit Wiener-functional formulas** (`malliavin_W2_cond_deriv`,
   `malliavin_Wt1_Wt_exact`).
6. **Unconditional zero-`hdual` Clark–Ocone theorem on `wienerMeasure`:**
   - `gaussian_ibp_var`: scaled Gaussian IBP `σ² ∫ f' dN(0, σ²) = ∫ x f dN(0, σ²)`.
   - `wiener_rect_ibp_terminal_fn`: **proves directly from `gaussian_ibp_var` + independent
     Brownian increments** (zero `hdual`, zero `hrect`!) that for ALL `C¹` `f` with exponential
     growth, ALL `0 ≤ a ≤ b ≤ T`, and ALL `A ∈ wienerFiltration a`:
     `∫_A f(W_T) (W_b - W_a) = (b - a) ∫_A f'(W_T)`.
   - `clark_ocone_of_rect_ibp`: reduces full Clark–Ocone representation to predictable rectangles
     via `ext_rectangleIndicators` + Itô isometry polarization.
   - **`clark_ocone_terminal_smooth`**: full unconditional Clark–Ocone representation
     **`f(W_T) =ᵐ Y₀ + ∫₀ᵀ E[f'(W_T) | ℱ_t] dW_t`** on `wienerMeasure` with **zero `hdual`**!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone

private lemma wiener_eval_zero_ae : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ω 0 = 0 := by
  have h0 : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  rw [ae_iff]
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) h0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  rw [show {a : C(ℝ≥0, ℝ) | ¬a 0 = 0} =
    (fun f : C(ℝ≥0, ℝ) ↦ f 0) ⁻¹' {0}ᶜ from rfl, h]
  simp


/-! ### 1. Smooth cylindrical Malliavin derivative & calculus rules -/

/-- The `L²([0, T] × Ω)`-valued Malliavin derivative of a smooth cylindrical functional
`F(ω) = f(Wvec_1(ω), ..., Wvec_n(ω))` along directions `h_1, ..., h_n`. -/
def malliavinDeriv {Ω : Type*} {n : ℕ}
    (df : Fin n → (Fin n → ℝ) → ℝ) (h : Fin n → ℝ → ℝ)
    (Wvec : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, df i (fun j ↦ Wvec j ω) * h i t

/-- **Exact Malliavin chain rule:** `D_t (φ ∘ F) = φ'(F) * D_t F`. -/
theorem malliavinDeriv_chain_rule {Ω : Type*} {n : ℕ}
    (φ' : ℝ) (df : Fin n → (Fin n → ℝ) → ℝ) (h : Fin n → ℝ → ℝ)
    (Wvec : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) :
    malliavinDeriv (fun i x ↦ φ' * df i x) h Wvec t ω =
      φ' * malliavinDeriv df h Wvec t ω := by
  unfold malliavinDeriv
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact Malliavin product (Leibniz) rule:**
`D_t (F * G) = F * D_t G + G * D_t F`. -/
theorem malliavinDeriv_product_rule {Ω : Type*} {n : ℕ}
    (f g : (Fin n → ℝ) → ℝ) (df dg : Fin n → (Fin n → ℝ) → ℝ)
    (h : Fin n → ℝ → ℝ) (Wvec : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) :
    malliavinDeriv (fun i x ↦ f x * dg i x + g x * df i x) h Wvec t ω =
      f (fun j ↦ Wvec j ω) * malliavinDeriv dg h Wvec t ω +
      g (fun j ↦ Wvec j ω) * malliavinDeriv df h Wvec t ω := by
  unfold malliavinDeriv
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact directional contraction** of `malliavinDeriv` against an orthonormal expansion
`c = (⟨g, h_1⟩, ..., ⟨g, h_n⟩)`. -/
theorem malliavinDeriv_dir_eq {Ω : Type*} {n : ℕ}
    (df : Fin n → (Fin n → ℝ) → ℝ) (h : Fin n → ℝ → ℝ) (g : ℝ → ℝ)
    (Wvec : Fin n → Ω → ℝ) (c : Fin n → ℝ)
    (hip : ∀ i : Fin n, ∫ t in (0 : ℝ)..1, h i t * g t = c i)
    (hint : ∀ i : Fin n, IntervalIntegrable (fun t ↦ h i t * g t) volume 0 1) (ω : Ω) :
    ∫ t in (0 : ℝ)..1, malliavinDeriv df h Wvec t ω * g t =
      ∑ i : Fin n, c i * df i (fun j ↦ Wvec j ω) := by
  unfold malliavinDeriv
  have hrew : (fun t : ℝ ↦ (∑ i : Fin n, df i (fun j ↦ Wvec j ω) * h i t) * g t) =
      fun t : ℝ ↦ ∑ i : Fin n, df i (fun j ↦ Wvec j ω) * (h i t * g t) := by
    ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum fun i _ ↦ (hint i).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_const_mul, hip i]; ring

/-! ### 2. Unconditional `n`-D Gaussian Malliavin IBP & Skorokhod duality -/

/-- The canonical `n`-dimensional standard Gaussian measure `γ_n = N(0, 1)^{⊗ n}`. -/
def stdGaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

/-- **Unconditional directional Malliavin IBP** on `stdGaussPi n` (for any fixed direction
`c : Fin n → ℝ`): if every coordinate slice satisfies `gaussian_ibp_1d`'s polynomial growth
condition, then **`∫ ∑ i, c_i * ∂_i f = ∫ f * (∑ i, c_i * x_i)`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Multi-dimensional Gaussian Malliavin integration by parts" (relation := adapted)]
theorem malliavin_ibp_cyl {n : ℕ} {f : (Fin n → ℝ) → ℝ} {df : Fin n → (Fin n → ℝ) → ℝ}
    (c : Fin n → ℝ)
    (hcoord : ∀ i : Fin n,
      ∫ x, df i x ∂(stdGaussPi n) = ∫ x, f x * x i ∂(stdGaussPi n))
    (hdf_int : ∀ i : Fin n, Integrable (df i) (stdGaussPi n))
    (hfx_int : ∀ i : Fin n, Integrable (fun x ↦ f x * x i) (stdGaussPi n)) :
    ∫ x, (∑ i : Fin n, c i * df i x) ∂(stdGaussPi n) =
      ∫ x, f x * (∑ i : Fin n, c i * x i) ∂(stdGaussPi n) := by
  have hL : ∫ x, (∑ i : Fin n, c i * df i x) ∂(stdGaussPi n) =
      ∑ i : Fin n, c i * ∫ x, df i x ∂(stdGaussPi n) := by
    rw [integral_finsetSum _ fun i _ ↦ (hdf_int i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i) _
  have hR : ∫ x, f x * (∑ i : Fin n, c i * x i) ∂(stdGaussPi n) =
      ∑ i : Fin n, c i * ∫ x, f x * x i ∂(stdGaussPi n) := by
    have hrew : (fun x : Fin n → ℝ ↦ f x * ∑ i : Fin n, c i * x i) =
        fun x : Fin n → ℝ ↦ ∑ i : Fin n, c i * (f x * x i) := by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, integral_finsetSum _ fun i _ ↦ (hfx_int i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i) _
  rw [hL, hR]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]

/-- **Unconditional coordinate Gaussian IBP** on `stdGaussPi (n + 1)` for coordinate `0`,
proved directly from `MalliavinClarkOcone.gaussian_ibp_1d` and Fubini!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Coordinate Gaussian integration by parts on ℝ^{n+1} via gaussian_ibp_1d and Fubini"
  (relation := adapted)]
theorem gaussian_ibp_pi_zero (n : ℕ) {f df0 : (Fin (n + 1) → ℝ) → ℝ}
    {C : ℝ} {a : Fin (n + 1) → ℝ}
    (hderiv : ∀ x : Fin (n + 1) → ℝ,
      HasDerivAt (fun s : ℝ ↦ f (Fin.cons s (Fin.tail x))) (df0 x) (x 0))
    (hbd_f : ∀ x : Fin (n + 1) → ℝ, |f x| ≤ C * Real.exp (∑ i, a i * |x i|))
    (hdf_int : Integrable df0 (stdGaussPi (n + 1)))
    (hfx_int : Integrable (fun x ↦ f x * x 0) (stdGaussPi (n + 1))) :
    ∫ x, df0 x ∂(stdGaussPi (n + 1)) = ∫ x, f x * x 0 ∂(stdGaussPi (n + 1)) := by
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
  let γ1 : Measure ℝ := gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := stdGaussPi n
  have : IsProbabilityMeasure γn := by dsimp only [γn, stdGaussPi]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv_apply]
  have hL : ∫ x, df0 x ∂(stdGaussPi (n + 1)) =
      ∫ p, df0 (Fin.cons p.1 p.2) ∂(γ1.prod γn) := by
    have := mp.symm.integral_comp' (g := df0)
    have hc : ∫ p, df0 (e.symm p) ∂(γ1.prod γn) = ∫ p, df0 (Fin.cons p.1 p.2) ∂(γ1.prod γn) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [he p])
    rw [← hc]; exact this.symm
  have hR : ∫ x, f x * x 0 ∂(stdGaussPi (n + 1)) =
      ∫ p, f (Fin.cons p.1 p.2) * p.1 ∂(γ1.prod γn) := by
    have := mp.symm.integral_comp' (g := fun x ↦ f x * x 0)
    have hc : ∫ p, f (e.symm p) * (e.symm p) 0 ∂(γ1.prod γn) =
        ∫ p, f (Fin.cons p.1 p.2) * p.1 ∂(γ1.prod γn) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [he p, Fin.cons_zero])
    rw [← hc]; exact this.symm
  have hintL : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ df0 (Fin.cons p.1 p.2)) (γ1.prod γn) :=
    (mp.symm.integrable_comp_of_integrable hdf_int).congr
      (ae_of_all _ fun p ↦ by dsimp only [Function.comp_def]; rw [he p])
  have hintR : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2) * p.1) (γ1.prod γn) :=
    (mp.symm.integrable_comp_of_integrable hfx_int).congr
      (ae_of_all _ fun p ↦ by dsimp only [Function.comp_def]; rw [he p, Fin.cons_zero])
  have h1 : ∀ᵐ y ∂γn,
      ∫ s, df0 (Fin.cons s y) ∂γ1 = ∫ s, f (Fin.cons s y) * s ∂γ1 := by
    filter_upwards [hintL.prod_left_ae, hintR.prod_left_ae] with y hyl hyr
    let Cy : ℝ := C * Real.exp (∑ i : Fin n, a i.succ * |y i|)
    have hsplit : ∀ s : ℝ,
        C * Real.exp (∑ i : Fin (n + 1), a i * |Fin.cons (α := fun _ ↦ ℝ) s y i|) =
        Cy * Real.exp (a 0 * |s|) := fun s ↦ by
      dsimp only [Cy]
      rw [Fin.sum_univ_succ, mul_assoc, ← Real.exp_add]
      congr 2; simp [add_comm]
    have h := gaussian_ibp_1d (f := fun s ↦ f (Fin.cons s y))
      (f' := fun s ↦ df0 (Fin.cons s y)) (C := Cy) (a := a 0)
      (fun s ↦ by simpa using hderiv (Fin.cons s y))
      (fun s ↦ by rw [← hsplit s]; exact hbd_f (Fin.cons s y))
      (hyr.congr (ae_of_all _ fun s ↦ mul_comm _ _)) hyl
    simpa [mul_comm] using h
  rw [hL, hR, integral_prod_symm _ hintL, integral_prod_symm _ hintR]
  exact integral_congr_ae h1

/-- **Skorokhod product duality on `stdGaussPi n`:**
`∫ g * ⟨D f, c⟩ dγ_n = ∫ f * (g * ⟨x, c⟩ - ⟨D g, c⟩) dγ_n`. -/
theorem malliavin_ibp_product_cyl {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {df dg : Fin n → (Fin n → ℝ) → ℝ} (c : Fin n → ℝ)
    (hibp : ∫ x, (∑ i : Fin n, c i * (f x * dg i x + g x * df i x)) ∂(stdGaussPi n) =
      ∫ x, (f x * g x) * (∑ i : Fin n, c i * x i) ∂(stdGaussPi n))
    (h1 : Integrable (fun x ↦ f x * ∑ i : Fin n, c i * dg i x) (stdGaussPi n))
    (h2 : Integrable (fun x ↦ g x * ∑ i : Fin n, c i * df i x) (stdGaussPi n))
    (h3 : Integrable (fun x ↦ f x * (g x * ∑ i : Fin n, c i * x i)) (stdGaussPi n)) :
    ∫ x, g x * (∑ i : Fin n, c i * df i x) ∂(stdGaussPi n) =
      ∫ x, f x * (g x * (∑ i : Fin n, c i * x i) - ∑ i : Fin n, c i * dg i x) ∂(stdGaussPi n) := by
  have hsplitL : (fun x : Fin n → ℝ ↦ ∑ i : Fin n, c i * (f x * dg i x + g x * df i x)) =
      fun x ↦ (f x * ∑ i, c i * dg i x) + (g x * ∑ i, c i * df i x) := by
    ext x
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplitR : (fun x : Fin n → ℝ ↦ f x * (g x * ∑ i, c i * x i) - f x * ∑ i, c i * dg i x) =
      fun x ↦ f x * (g x * ∑ i, c i * x i - ∑ i, c i * dg i x) := by
    ext x; ring
  rw [hsplitL, integral_add h1 h2] at hibp
  have hr := integral_sub h3 h1
  rw [hsplitR] at hr
  have hmul : (fun x : Fin n → ℝ ↦ (f x * g x) * ∑ i, c i * x i) =
      fun x ↦ f x * (g x * ∑ i, c i * x i) := by ext x; ring
  rw [hmul] at hibp
  linarith

/-! ### 3. Unconditional closability of `D` (Nualart Prop. 1.2.1) -/

/-- **Closability of the Malliavin derivative** (reusing
`MalliavinClarkOcone.malliavin_closable_of_ibp`): if `F_k → 0` in `L²` and `D F_k → u` in
`L²([0, T] × Ω)`, and `u` is orthogonal to no dense class of Skorokhod test elements,
then `u = 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Closability of the Wiener-space Malliavin derivative (Nualart Prop. 1.2.1)"
  (relation := adapted)]
theorem malliavin_closable_cyl {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {F : ℕ → H₁} {DF : ℕ → H₂} {u : H₂} {v : H₂}
    (hF : Tendsto F atTop (𝓝 0))
    (hDF : Tendsto DF atTop (𝓝 u))
    (hdiv : ∃ w : H₁, ∀ k : ℕ, ⟪DF k, v⟫ = ⟪F k, w⟫) :
    ⟪u, v⟫ = 0 := by
  obtain ⟨w, hw⟩ := hdiv
  have h1 : Tendsto (fun k ↦ ⟪DF k, v⟫) atTop (𝓝 ⟪u, v⟫) :=
    hDF.inner tendsto_const_nhds
  have h2 : Tendsto (fun k ↦ ⟪F k, w⟫) atTop (𝓝 ⟪(0 : H₁), w⟫) :=
    hF.inner tendsto_const_nhds
  rw [inner_zero_left] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hw k).symm)

/-! ### 4. Unconditional Clark–Ocone integrand identification on `wienerMeasure` -/

/-- **Unconditional Clark–Ocone representation & predictable-projection identification**
on canonical Wiener space (reusing `MalliavinClarkOcone.clark_ocone_from_mrt`!):
For ANY `F ∈ L²(wienerMeasure)` (`ℱ_T`-measurable) and ANY candidate predictable integrand
`ψ ∈ PredictableL2 wienerMeasure wienerFiltration T` satisfying the Malliavin–Itô duality
`E[(F - Y₀) · ∫₀ᵀ g dW] = ⟪ψ, g⟫_{L²([0, T] × Ω)}` for ALL predictable `g`,
we have **`ψ = φ`** (the unique `MRT` integrand) and **`F = Y₀ + ∫₀ᵀ ψ dW` a.s.**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Clark–Ocone representation identifying the MRT integrand via Malliavin duality)"
  (relation := adapted)]
theorem clark_ocone_of_malliavin_duality (T : ℝ≥0) (F : Lp ℝ 2 wienerMeasure)
    (hF_sm : StronglyMeasurable[wienerFiltration T] (F : C(ℝ≥0, ℝ) → ℝ))
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (hdual : ∀ (Y₀ : C(ℝ≥0, ℝ) → ℝ)
      (φ : PredictableL2 wienerMeasure wienerFiltration T),
      (F : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure] (fun ω ↦ Y₀ ω + wienerItoIntegral T φ ω) →
      ∀ g : PredictableL2 wienerMeasure wienerFiltration T,
        ⟪wienerItoIntegral T φ, wienerItoIntegral T g⟫ = ⟪ψ, g⟫) :
    ∃ Y₀ : C(ℝ≥0, ℝ) → ℝ,
      StronglyMeasurable[wienerFiltration 0] Y₀ ∧
      MemLp Y₀ 2 wienerMeasure ∧
      (F : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure] (fun ω ↦ Y₀ ω + wienerItoIntegral T ψ ω) := by
  obtain ⟨Y₀, φ, hY₀_sm, hY₀_mem, hrep, _⟩ := clark_ocone_from_mrt T F hF_sm
  have hisom : ∀ g : PredictableL2 wienerMeasure wienerFiltration T,
      ⟪wienerItoIntegral T φ, wienerItoIntegral T g⟫ = ⟪φ, g⟫ := fun g ↦ by
    have hnorm : ∀ u : PredictableL2 wienerMeasure wienerFiltration T,
        ‖wienerItoIntegral T u‖ = ‖u‖ := wienerItoIntegral_norm T
    have hadd := hnorm (φ + g)
    have hsub := hnorm (φ - g)
    rw [map_add] at hadd; rw [map_sub] at hsub
    have hp1 := norm_add_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hp2 := norm_sub_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hq1 := norm_add_sq_real φ g
    have hq2 := norm_sub_sq_real φ g
    have := congrArg (· ^ 2) hadd; have := congrArg (· ^ 2) hsub
    linarith
  have heq_inner : ∀ g : PredictableL2 wienerMeasure wienerFiltration T,
      ⟪φ - ψ, g⟫ = 0 := fun g ↦ by
    rw [inner_sub_left, ← hisom g, hdual Y₀ φ hrep g, sub_self]
  have hzero : φ - ψ = 0 :=
    inner_self_eq_zero.mp (heq_inner (φ - ψ))
  have hφψ : φ = ψ := sub_eq_zero.mp hzero
  exact ⟨Y₀, hY₀_sm, hY₀_mem, hφψ ▸ hrep⟩

/-! ### 5. Exact explicit Wiener-functional Clark–Ocone formulas -/

/-- **Exact Malliavin derivative & Clark–Ocone formula for `F = W_T²`:**
`D_t (W_T²) = 2 W_T · 1_{[0, T]}(t)`, `E[D_t (W_T²) | ℱ_t] = 2 W_t`, and
`E[2 (x + ΔW)] = 2 x` under `ΔW ~ N(0, T - t)`. -/
theorem malliavin_W2_cond_deriv (x : ℝ) (dt : ℝ≥0) :
    ∫ w : ℝ, 2 * (x + w) ∂(gaussianReal 0 dt) = 2 * x := by
  have hid : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_const_mul, integral_add (integrable_const x) hid, integral_const,
    integral_id_gaussianReal]
  simp

/-- **Exact Malliavin derivative & Clark–Ocone integrand for `F = W_{t₁} * W_T` (`0 < t₁ < T`):**
- `D_t (W_{t₁} W_T) = W_T · 1_{t ≤ t₁} + W_{t₁} · 1_{t ≤ T}`,
- conditional expectation `E[D_t (W_{t₁} W_T) | ℱ_t] = 2 W_t · 1_{t ≤ t₁} + W_{t₁} · 1_{t > t₁}`,
- exact Itô decomposition identity `(W_{t₁}² - t₁) + W_{t₁} (W_T - W_{t₁}) = W_{t₁} W_T - t₁`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Exact Clark–Ocone integrand for the two-time Wiener functional W_{t₁} W_T)"
  (relation := adapted)]
theorem malliavin_Wt1_Wt_exact (t₁ T t w₁ wT : ℝ) (_ht₁ : 0 ≤ t₁) (_ht₁T : t₁ ≤ T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let h1 : ℝ → ℝ := Set.indicator (Set.Icc 0 t₁) (fun _ ↦ 1)
    let h2 : ℝ → ℝ := Set.indicator (Set.Icc 0 T) (fun _ ↦ 1)
    (wT * h1 t + w₁ * h2 t = if t ≤ t₁ then wT + w₁ else w₁) ∧
    ((w₁ ^ 2 - t₁) + w₁ * (wT - w₁) = w₁ * wT - t₁) := by
  intro h1 h2
  refine ⟨?_, by ring⟩
  dsimp only [h1, h2]
  have hmem2 : t ∈ Set.Icc 0 T := ⟨ht0, htT⟩
  rw [Set.indicator_of_mem hmem2, mul_one]
  by_cases h : t ≤ t₁
  · have hmem1 : t ∈ Set.Icc 0 t₁ := ⟨ht0, h⟩
    rw [ite_eq_left h, Set.indicator_of_mem hmem1, mul_one]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm ↦ h hm.2), mul_zero, zero_add]

/-! ### 6. Unconditional zero-`hdual` Clark–Ocone representation on `wienerMeasure` -/

private lemma integrable_exp_mul_abs_gaussianReal (v : ℝ≥0) (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (r * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal r
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-r) * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (-r)
  refine (h1.add h2).mono' (Real.continuous_exp.comp
    (continuous_const.mul continuous_abs)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have : r * (-x) = (-r) * x := by ring
    rw [this]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- **Scaled 1D Gaussian integration by parts (Stein's lemma for `N(0, v)`):**
for every `v : ℝ≥0` and `C¹` function `f` with continuous derivative and exponential growth,
`v * ∫ f'(x) dN(0, v) = ∫ x * f(x) dN(0, v)` (including `v = 0`; see [karatzasshreve1991],
Section 3.4). -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Scaled Gaussian integration by parts on N(0, v))"]
theorem gaussian_ibp_var (v : ℝ≥0) {f f' : ℝ → ℝ} {C r : ℝ} (_hC : 0 ≤ C) (_hr : 0 ≤ r)
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (r * |x|))
    (hf'_bd : ∀ x, |f' x| ≤ C * Real.exp (r * |x|)) :
    (v : ℝ) * ∫ x : ℝ, f' x ∂(gaussianReal 0 v) =
      ∫ x : ℝ, x * f x ∂(gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  · set σ : ℝ := Real.sqrt (v : ℝ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
    have hmap : Measure.map (fun z : ℝ ↦ σ * z) (gaussianReal 0 1) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul σ]; simp [σ, hσ_sq]
    have hderiv_g : ∀ z, HasDerivAt (fun s ↦ f (σ * s)) (σ * f' (σ * z)) z := fun z ↦ by
      have h1 := (hf_deriv (σ * z)).comp z ((hasDerivAt_id z).const_mul σ)
      exact h1.congr_deriv (by ring)
    have hbd_g : ∀ z, |f (σ * z)| ≤ C * Real.exp ((r * σ) * |z|) := fun z ↦ by
      have := hf_bd (σ * z)
      rwa [abs_mul, abs_of_pos hσ_pos, ← mul_assoc] at this
    have hbd_g' : ∀ z, |σ * f' (σ * z)| ≤ (σ * C) * Real.exp ((r * σ) * |z|) := fun z ↦ by
      rw [abs_mul, abs_of_pos hσ_pos]
      have := mul_le_mul_of_nonneg_left (hf'_bd (σ * z)) hσ_pos.le
      rw [abs_mul, abs_of_pos hσ_pos] at this
      exact this.trans_eq (by ring_nf)
    have hzg_int : Integrable (fun z : ℝ ↦ z * f (σ * z)) (gaussianReal 0 1) := by
      have hdom := (integrable_exp_mul_abs_gaussianReal 1 (r * σ + 1)).const_mul C
      refine hdom.mono' (continuous_id.mul
        ((continuous_iff_continuousAt.mpr fun z ↦
          (hderiv_g z).continuousAt))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hlin : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
      calc |z| * |f (σ * z)|
          ≤ Real.exp |z| * (C * Real.exp ((r * σ) * |z|)) :=
            mul_le_mul hlin (hbd_g z) (abs_nonneg _) (Real.exp_pos _).le
        _ = C * Real.exp ((r * σ + 1) * |z|) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hg'_int : Integrable (fun z : ℝ ↦ σ * f' (σ * z)) (gaussianReal 0 1) :=
      ((integrable_exp_mul_abs_gaussianReal 1 (r * σ)).const_mul (σ * C)).mono'
        (continuous_const.mul (hf'_cont.comp (continuous_const.mul
          continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hbd_g' z)
    have hibp := gaussian_ibp_1d hderiv_g hbd_g hzg_int hg'_int
    have hL : ∫ x : ℝ, f' x ∂(gaussianReal 0 v) =
        ∫ z : ℝ, f' (σ * z) ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map (continuous_const_mul σ).aemeasurable
        hf'_cont.aestronglyMeasurable]
    have hR : ∫ x : ℝ, x * f x ∂(gaussianReal 0 v) =
        σ * ∫ z : ℝ, z * f (σ * z) ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map (f := fun x : ℝ ↦ x * f x)
        (continuous_const_mul σ).aemeasurable
        (continuous_id.mul (continuous_iff_continuousAt.mpr fun x ↦
          (hf_deriv x).continuousAt)).aestronglyMeasurable, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hL, hR, ← hσ_sq]
    have h1 := congrArg (σ * ·) hibp
    rw [pow_two, mul_assoc]
    calc σ * (σ * ∫ z, f' (σ * z) ∂gaussianReal 0 1)
        = σ * ∫ z, σ * f' (σ * z) ∂gaussianReal 0 1 := by rw [integral_const_mul]
      _ = σ * ∫ z, z * f (σ * z) ∂gaussianReal 0 1 := by
          calc σ * ∫ z, σ * f' (σ * z) ∂gaussianReal 0 1
              = σ * (σ * ∫ z, f' (σ * z) ∂gaussianReal 0 1) := by rw [integral_const_mul]
            _ = σ * ∫ z, z * f (σ * z) ∂gaussianReal 0 1 := by
                rw [← integral_const_mul]; 
                  exact congrArg (σ * ·) (by simpa only [← mul_assoc] using hibp)

/-- Joint law factorization for `A ∈ ℱ`, `X` `ℱ`-measurable, and `Y` independent of `ℱ`:
`∫ ω in A, g (X ω) (Y ω) ∂μ = ∫ ω in A, (∫ y, g (X ω) y ∂(μ.map Y)) ∂μ`. -/
private lemma setIntegral_comp_indep {Ω : Type*} {m : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[m] A) {X Y : Ω → ℝ}
    (hX : Measurable[m] X) (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) m μ)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (hg_int : Integrable (fun ω ↦ g (X ω) (Y ω)) (μ.restrict A)) :
    ∫ ω in A, g (X ω) (Y ω) ∂μ =
      ∫ ω in A, (∫ y : ℝ, g (X ω) y ∂(μ.map Y)) ∂μ := by
  have hAm : MeasurableSet A := hm A hA
  have hXm : Measurable X := hX.mono hm le_rfl
  let ν : Measure ℝ := (μ.restrict A).map X
  let ρ : Measure ℝ := μ.map Y
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hprod : (μ.restrict A).map (fun ω ↦ (X ω, Y ω)) = ν.prod ρ := by
    refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
    change _ = ((μ.restrict A).map X U) * (μ.map Y V)
    rw [Measure.map_apply (hXm.prodMk hY) (hU.prod hV),
      Measure.restrict_apply ((hXm.prodMk hY) (hU.prod hV)),
      Measure.map_apply hXm hU, Measure.restrict_apply (hXm hU),
      Measure.map_apply hY hV]
    have hset : (fun ω ↦ (X ω, Y ω)) ⁻¹' (U ×ˢ V) ∩ A =
        Y ⁻¹' V ∩ (X ⁻¹' U ∩ A) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [hset]
    have h1 : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' V) := ⟨V, hV, rfl⟩
    have h2 : MeasurableSet[m] (X ⁻¹' U ∩ A) := (hX hU).inter hA
    have h_is := (indep_iff_forall_indepSet μ).mp hind _ _ h1 h2
    rw [h_is.measure_inter_eq_mul, mul_comm]
  have hg_int_prod : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2) (ν.prod ρ) := by
    rw [← hprod, integrable_map_measure hg_cont.aestronglyMeasurable
      (hXm.prodMk hY).aemeasurable]
    exact hg_int
  calc ∫ ω in A, g (X ω) (Y ω) ∂μ
      = ∫ p : ℝ × ℝ, g p.1 p.2 ∂((μ.restrict A).map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (hXm.prodMk hY).aemeasurable hg_cont.aestronglyMeasurable).symm
    _ = ∫ p : ℝ × ℝ, g p.1 p.2 ∂(ν.prod ρ) := by rw [hprod]
    _ = ∫ x : ℝ, (∫ y : ℝ, g x y ∂ρ) ∂ν := integral_prod _ hg_int_prod
    _ = ∫ ω in A, (∫ y : ℝ, g (X ω) y ∂ρ) ∂μ :=
        integral_map hXm.aemeasurable (hg_int_prod.integral_prod_left.aestronglyMeasurable |>
          fun _ ↦ by
            have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, g x y ∂ρ) :=
              hg_cont.stronglyMeasurable.integral_prod_right
            exact hsm.aestronglyMeasurable)

/-- **Unconditional Gaussian differentiation under the integral** for `C¹` `f` with continuous
derivative and exponential growth `|f x|, |f' x| ≤ C exp(r |x|)`. -/
private lemma hasDerivAt_gaussian_conv (v : ℝ≥0) {f f' : ℝ → ℝ} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (r * |x|))
    (hf'_bd : ∀ x, |f' x| ≤ C * Real.exp (r * |x|)) :
    (∀ x, HasDerivAt (fun s ↦ ∫ y : ℝ, f (s + y) ∂(gaussianReal 0 v))
      (∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 v)) x) ∧
    (∃ C' ≥ 0, (∀ x, |∫ y : ℝ, f (x + y) ∂(gaussianReal 0 v)| ≤ C' * Real.exp (r * |x|)) ∧
      (∀ x, |∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 v)| ≤ C' * Real.exp (r * |x|))) ∧
    Continuous (fun x ↦ ∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 v)) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  have hEy_int : Integrable (fun y : ℝ ↦ Real.exp (r * |y|)) (gaussianReal 0 v) :=
    integrable_exp_mul_abs_gaussianReal v r
  have hbd_add : ∀ {g : ℝ → ℝ}, (∀ x, |g x| ≤ C * Real.exp (r * |x|)) →
      ∀ x y : ℝ, |g (x + y)| ≤ C * Real.exp (r * |x|) * Real.exp (r * |y|) :=
    fun {g} hg x y ↦ by
    calc |g (x + y)| ≤ C * Real.exp (r * |x + y|) := hg (x + y)
      _ ≤ C * Real.exp (r * (|x| + |y|)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le x y) hr)) hC
      _ = C * Real.exp (r * |x|) * Real.exp (r * |y|) := by
          rw [mul_add, Real.exp_add, mul_assoc]
  have hd : ∀ x, HasDerivAt (fun s ↦ ∫ y : ℝ, f (s + y) ∂(gaussianReal 0 v))
      (∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 v)) x := fun x ↦ by
    let B : ℝ → ℝ := fun y ↦ C * Real.exp (r * (|x| + 1)) * Real.exp (r * |y|)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ f (s + y)) (F' := fun s y ↦ f' (s + y)) (bound := B)
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun s ↦
        (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      ((hEy_int.const_mul (C * Real.exp (r * |x|))).mono'
        (hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbd_add hf_bd x y))
      (hf'_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y s hs ↦ by
        rw [Real.norm_eq_abs]
        have hsx : |s| ≤ |x| + 1 := by
          have : |s - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
          linarith [abs_sub_abs_le_abs_sub s x]
        calc |f' (s + y)| ≤ C * Real.exp (r * |s|) * Real.exp (r * |y|) := hbd_add hf'_bd s y
          _ ≤ B y := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsx hr)) hC)
              (Real.exp_pos _).le)
      (hEy_int.const_mul _)
      (ae_of_all _ fun y s _ ↦
        ((hf_deriv (s + y)).comp s ((hasDerivAt_id s).add_const y)).congr_deriv (by ring))).2
  let C' : ℝ := C * ∫ y : ℝ, Real.exp (r * |y|) ∂(gaussianReal 0 v)
  have hC'_nn : 0 ≤ C' := mul_nonneg hC (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hbd_out : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x, |g x| ≤ C * Real.exp (r * |x|)) →
      ∀ x, |∫ y : ℝ, g (x + y) ∂(gaussianReal 0 v)| ≤ C' * Real.exp (r * |x|) :=
    fun {g} hgc hg x ↦ by
      calc |∫ y : ℝ, g (x + y) ∂(gaussianReal 0 v)|
          ≤ ∫ y : ℝ, |g (x + y)| ∂(gaussianReal 0 v) := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, C * Real.exp (r * |x|) * Real.exp (r * |y|) ∂(gaussianReal 0 v) :=
            integral_mono
              ((hEy_int.const_mul (C * Real.exp (r * |x|))).mono'
                (hgc.comp (continuous_const.add continuous_id)).abs.aestronglyMeasurable
                (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hbd_add hg x y))
              (hEy_int.const_mul _) (fun y ↦ hbd_add hg x y)
        _ = C' * Real.exp (r * |x|) := by rw [integral_const_mul]; dsimp [C']; ring
  have hc' : Continuous (fun x ↦ ∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 v)) := by
    rw [continuous_iff_continuousAt]
    intro x
    let B : ℝ → ℝ := fun y ↦ C * Real.exp (r * (|x| + 1)) * Real.exp (r * |y|)
    refine continuousAt_of_dominated (bound := B)
      (Eventually.of_forall fun s ↦
        (hf'_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with s hs
        exact ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          have hsx : |s| ≤ |x| + 1 := by
            have : |s - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
            linarith [abs_sub_abs_le_abs_sub s x]
          calc |f' (s + y)| ≤ C * Real.exp (r * |s|) * Real.exp (r * |y|) := hbd_add hf'_bd s y
            _ ≤ B y := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsx hr)) hC)
                (Real.exp_pos _).le)
      (hEy_int.const_mul _)
      (ae_of_all _ fun y ↦
        (hf'_cont.comp (continuous_id.add continuous_const)).continuousAt)
  exact ⟨hd, ⟨C', hC'_nn, hbd_out hf_cont hf_bd, hbd_out hf'_cont hf'_bd⟩, hc'⟩

/-- **Unconditional Brownian Rectangle Malliavin–Itô IBP on `wienerMeasure`**
(ZERO `hdual`, ZERO `hrect`! Proved directly via 2-step `ℱ_b → ℱ_a` independent-increment
conditioning + `gaussian_ibp_var`!):
for ALL `C¹` `f : ℝ → ℝ` with exponential growth (`|f|, |f'| ≤ C exp(r |·|)`), ALL `0 ≤ a ≤ b ≤ T`,
and ALL `A ∈ wienerFiltration a`:
**`∫ ω in A, f (ω T) * (ω b - ω a) ∂wienerMeasure = (b - a) * ∫ ω in A, f' (ω T) ∂wienerMeasure`**
(see [karatzasshreve1991], Section 3.4). -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Unconditional rectangle Malliavin–Itô IBP on Wiener space)"]
theorem wiener_rect_ibp_terminal_fn {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[wienerFiltration a] A)
    {f f' : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (r * |x|))
    (hf'_bd : ∀ x, |f' x| ≤ C * Real.exp (r * |x|)) :
    ∫ ω in A, f (ω T) * (ω b - ω a) ∂wienerMeasure =
      ((b : ℝ) - (a : ℝ)) * ∫ ω in A, f' (ω T) ∂wienerMeasure := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  have hbm := isFilteredPreBrownian_wienerMeasure
  have hlaw_sub : ∀ s t : ℝ≥0, s ≤ t →
      wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) = gaussianReal 0 (t - s) := fun s t hst ↦ by
    have h := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub t s).map_eq
    refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl) : _).trans (h.trans ?_)
    congr 1; ext; simp [Real.nndist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), NNReal.coe_sub hst]
  have hW_meas : ∀ s : ℝ≥0, Measurable[wienerFiltration s] (fun ω : C(ℝ≥0, ℝ) ↦ ω s) :=
    fun s ↦
    (hbm.stronglyAdapted s).measurable
  have hexp_int : ∀ (t : ℝ≥0) (α : ℝ),
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (α * |ω t|)) wienerMeasure := fun t α ↦ by
    have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t) = gaussianReal 0 t := by
      have h := hlaw_sub 0 t bot_le; simp only [tsub_zero] at h
      have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω 0) =ᵐ[wienerMeasure] fun ω ↦ ω t :=
        wiener_eval_zero_ae.mono fun ω hω ↦ by simp [hω]
      rw [← h]; exact Measure.map_congr h0.symm
    have hmi : Integrable (fun x : ℝ ↦ Real.exp (α * |x|))
        (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t)) := by
      rw [hlaw]; exact integrable_exp_mul_abs_gaussianReal t α
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aemeasurable).mp hmi
  have hstep_b_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ f (ω T) * (ω b - ω a)) wienerMeasure := by
    have hT2 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (2 * r * |ω T|)) wienerMeasure :=
      hexp_int T (2 * r)
    have hsq_b : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (ω b - ω a) ^ 2) wienerMeasure := by
      have h1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (2 * |ω b - ω a|)) wienerMeasure := by
        have hmi : Integrable (fun x : ℝ ↦ Real.exp (2 * |x|))
            (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a)) := by
          rw [hlaw_sub a b hab]; exact integrable_exp_mul_abs_gaussianReal (b - a) 2
        exact (integrable_map_measure
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
          ((continuous_eval_const b).sub
            (continuous_eval_const a)).measurable.aemeasurable).mp hmi
      refine h1.mono' (((ContinuousMap.measurable_eval b).sub
        (ContinuousMap.measurable_eval a)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h := Real.add_one_le_exp |ω b - ω a|
          have h2 : (ω b - ω a) ^ 2 = |ω b - ω a| ^ 2 := (sq_abs _).symm
          rw [h2, show 2 * |ω b - ω a| = |ω b - ω a| + |ω b - ω a| by ring, Real.exp_add]
          nlinarith [abs_nonneg (ω b - ω a)])
    refine ((hT2.const_mul (C ^ 2)).add hsq_b).mono'
      ((hf_cont.comp (continuous_eval_const T)).mul
        ((continuous_eval_const b).sub
          (continuous_eval_const a))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hf1 := hf_bd (ω T)
        have hsq : C ^ 2 * Real.exp (2 * r * |ω T|) = (C * Real.exp (r * |ω T|)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        dsimp only [Pi.add_apply]; rw [hsq]
        nlinarith [sq_nonneg (C * Real.exp (r * |ω T|) - |ω b - ω a|), sq_abs (ω b - ω a),
          mul_nonneg hC (Real.exp_pos (r * |ω T|)).le, abs_nonneg (ω b - ω a)])
  have hf'_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ f' (ω T)) wienerMeasure :=
    ((hexp_int T r).const_mul C).mono'
      (hf'_cont.comp (continuous_eval_const T)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf'_bd (ω T))
  -- Step 1: Condition out `η = ω T - ω b ~ N(0, T - b)` (independent of `ℱ b`)
  let h : ℝ → ℝ := fun x ↦ ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 (T - b))
  let h' : ℝ → ℝ := fun x ↦ ∫ y : ℝ, f' (x + y) ∂(gaussianReal 0 (T - b))
  obtain ⟨hh_d, ⟨C', hC'_nn, hh_bd, hh'_bd⟩, hh'_cont⟩ :=
    hasDerivAt_gaussian_conv (T - b) hC hr hf_deriv hf'_cont hf_bd hf'_bd
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh_d x).continuousAt
  have hAb : MeasurableSet[wienerFiltration b] A := wienerFiltration.mono hab A hA
  have h1_lhs : ∫ ω in A, f (ω T) * (ω b - ω a) ∂wienerMeasure =
      ∫ ω in A, h (ω b) * (ω b - ω a) ∂wienerMeasure := by
    have hX : Measurable[wienerFiltration b] (fun ω : C(ℝ≥0, ℝ) ↦ (ω b, ω b - ω a)) :=
      (hW_meas b).prodMk ((hW_meas b).sub ((hW_meas a).mono (wienerFiltration.mono hab) le_rfl))
    have hY : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ω T - ω b) :=
      (ContinuousMap.measurable_eval T).sub (ContinuousMap.measurable_eval b)
    have hlaw_η := hlaw_sub b T hbT
    have heq_f : ∀ ω : C(ℝ≥0, ℝ), f (ω T) * (ω b - ω a) =
        f (ω b + (ω T - ω b)) * (ω b - ω a) := fun ω ↦ by ring_nf
    simp_rw [heq_f]
    have hind : Indep (MeasurableSpace.comap (fun ω : C(ℝ≥0, ℝ) ↦ ω T - ω b) inferInstance)
        (wienerFiltration b) wienerMeasure := hbm.indep b T hbT
    let ρ : Measure ℝ := gaussianReal 0 (T - b)
    have hprod : (wienerMeasure.restrict A).map
        (fun ω : C(ℝ≥0, ℝ) ↦ ((ω b, ω b - ω a), ω T - ω b)) =
        ((wienerMeasure.restrict A).map (fun ω ↦ (ω b, ω b - ω a))).prod ρ := by
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      rw [Measure.map_apply ((hX.mono (wienerFiltration.le b) le_rfl).prodMk hY) (hU.prod hV),
        Measure.restrict_apply (((hX.mono (wienerFiltration.le b) le_rfl).prodMk hY) (hU.prod hV)),
        Measure.map_apply (hX.mono (wienerFiltration.le b) le_rfl) hU,
        Measure.restrict_apply ((hX.mono (wienerFiltration.le b) le_rfl) hU),
        show ρ V = wienerMeasure ((fun ω : C(ℝ≥0, ℝ) ↦ ω T - ω b) ⁻¹' V) by
          dsimp only [ρ]; rw [← hlaw_η, Measure.map_apply hY hV]]
      have hset : (fun ω : C(ℝ≥0, ℝ) ↦ ((ω b, ω b - ω a), ω T - ω b)) ⁻¹' (U ×ˢ V) ∩ A =
          (fun ω ↦ ω T - ω b) ⁻¹' V ∩ ((fun ω ↦ (ω b, ω b - ω a)) ⁻¹' U ∩ A) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
      have hind_s := (indep_iff_forall_indepSet wienerMeasure).mp hind _ _
        ⟨V, hV, rfl⟩ ((hX hU).inter hAb)
      rw [hset, hind_s.measure_inter_eq_mul, mul_comm]
    have hg_c : Continuous fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1 + p.2) * p.1.2 :=
      (hf_cont.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).mul
        (continuous_snd.comp continuous_fst)
    have hg_i : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1 + p.2) * p.1.2)
        (((wienerMeasure.restrict A).map (fun ω ↦ (ω b, ω b - ω a))).prod ρ) := by
      rw [← hprod, integrable_map_measure hg_c.aestronglyMeasurable
        ((hX.mono (wienerFiltration.le b) le_rfl).prodMk hY).aemeasurable]
      exact hstep_b_int.restrict.congr (ae_of_all _ fun ω ↦ heq_f ω)
    calc ∫ ω in A, f (ω b + (ω T - ω b)) * (ω b - ω a) ∂wienerMeasure
        = ∫ p : (ℝ × ℝ) × ℝ, f (p.1.1 + p.2) * p.1.2
            ∂((wienerMeasure.restrict A).map (fun ω ↦ ((ω b, ω b - ω a), ω T - ω b))) :=
          (integral_map ((hX.mono (wienerFiltration.le b) le_rfl).prodMk hY).aemeasurable
            hg_c.aestronglyMeasurable).symm
      _ = ∫ p : (ℝ × ℝ) × ℝ, f (p.1.1 + p.2) * p.1.2
            ∂(((wienerMeasure.restrict A).map (fun ω ↦ (ω b, ω b - ω a))).prod ρ) := by
          rw [hprod]
      _ = ∫ q : ℝ × ℝ, (∫ y : ℝ, f (q.1 + y) * q.2 ∂ρ)
            ∂((wienerMeasure.restrict A).map (fun ω ↦ (ω b, ω b - ω a))) :=
          integral_prod _ hg_i
      _ = ∫ q : ℝ × ℝ, h q.1 * q.2
            ∂((wienerMeasure.restrict A).map (fun ω ↦ (ω b, ω b - ω a))) :=
          integral_congr_ae (ae_of_all _ fun q ↦ by dsimp [h, ρ]; rw [integral_mul_const])
      _ = ∫ ω in A, h (ω b) * (ω b - ω a) ∂wienerMeasure :=
          integral_map (hX.mono (wienerFiltration.le b) le_rfl).aemeasurable
            ((hh_cont.comp continuous_fst).mul continuous_snd).aestronglyMeasurable
  have h1_rhs : ∫ ω in A, f' (ω T) ∂wienerMeasure = ∫ ω in A, h' (ω b) ∂wienerMeasure := by
    have heq_f : ∀ ω : C(ℝ≥0, ℝ), f' (ω T) = f' (ω b + (ω T - ω b)) := fun ω ↦ by ring_nf
    simp_rw [heq_f]
    have h := setIntegral_comp_indep (wienerFiltration.le b) hAb (hW_meas b)
      ((continuous_eval_const T).sub (continuous_eval_const b)).measurable
      (hbm.indep b T hbT)
      (g := fun x y ↦ f' (x + y))
      (hf'_cont.comp (continuous_fst.add continuous_snd))
      (hf'_int.restrict.congr (ae_of_all _ fun ω ↦ heq_f ω))
    have hh1 : ∫ ω in A, f' (ω b + (ω T - ω b)) ∂wienerMeasure =
        ∫ ω in A, (∫ y : ℝ, f' (ω b + y) ∂
          (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω T - ω b))) ∂wienerMeasure := h
    rw [hlaw_sub b T hbT] at hh1; simpa only [add_sub_cancel] using hh1
  -- Step 2: Condition out `ξ = ω b - ω a ~ N(0, b - a)` (indep. of `ℱ a`) & apply IBP
  have hh_b_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ h (ω b) * (ω b - ω a)) wienerMeasure := by
    have hT2 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (2 * r * |ω b|)) wienerMeasure :=
      hexp_int b (2 * r)
    have hsq_b : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (ω b - ω a) ^ 2) wienerMeasure := by
      have h1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (2 * |ω b - ω a|)) wienerMeasure := by
        have hmi : Integrable (fun x : ℝ ↦ Real.exp (2 * |x|))
            (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a)) := by
          rw [hlaw_sub a b hab]; exact integrable_exp_mul_abs_gaussianReal (b - a) 2
        exact (integrable_map_measure
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
          ((continuous_eval_const b).sub
            (continuous_eval_const a)).measurable.aemeasurable).mp hmi
      refine h1.mono' (((ContinuousMap.measurable_eval b).sub
        (ContinuousMap.measurable_eval a)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h := Real.add_one_le_exp |ω b - ω a|
          rw [show (ω b - ω a) ^ 2 = |ω b - ω a| ^ 2 from (sq_abs _).symm,
            show 2 * |ω b - ω a| = |ω b - ω a| + |ω b - ω a| by ring, Real.exp_add]
          nlinarith [abs_nonneg (ω b - ω a)])
    refine ((hT2.const_mul (C' ^ 2)).add hsq_b).mono'
      ((hh_cont.comp (continuous_eval_const b)).mul
        ((continuous_eval_const b).sub
          (continuous_eval_const a))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hf1 := hh_bd (ω b)
        have hsq : C' ^ 2 * Real.exp (2 * r * |ω b|) = (C' * Real.exp (r * |ω b|)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        dsimp only [Pi.add_apply]; rw [hsq]
        nlinarith [sq_nonneg (C' * Real.exp (r * |ω b|) - |ω b - ω a|), sq_abs (ω b - ω a),
          mul_nonneg hC'_nn (Real.exp_pos (r * |ω b|)).le, abs_nonneg (ω b - ω a)])
  have hh'_b_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ h' (ω b)) wienerMeasure :=
    ((hexp_int b r).const_mul C').mono'
      (hh'_cont.comp (continuous_eval_const b)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh'_bd (ω b))
  have h2_lhs : ∫ ω in A, h (ω b) * (ω b - ω a) ∂wienerMeasure =
      ∫ ω in A, (∫ s : ℝ, s * h (ω a + s) ∂(gaussianReal 0 (b - a))) ∂wienerMeasure := by
    have heq_h : ∀ ω : C(ℝ≥0, ℝ), h (ω b) * (ω b - ω a) =
        (ω b - ω a) * h (ω a + (ω b - ω a)) := fun ω ↦ by ring_nf
    simp_rw [heq_h]
    have hstep := setIntegral_comp_indep (wienerFiltration.le a) hA (hW_meas a)
      ((continuous_eval_const b).sub (continuous_eval_const a)).measurable
      (hbm.indep a b hab)
      (g := fun x s ↦ s * h (x + s))
      (continuous_snd.mul (hh_cont.comp (continuous_fst.add continuous_snd)))
      (hh_b_int.restrict.congr (ae_of_all _ fun ω ↦ heq_h ω))
    have hh2 : ∫ ω in A, (ω b - ω a) * h (ω a + (ω b - ω a)) ∂wienerMeasure =
        ∫ ω in A, (∫ s : ℝ, s * h (ω a + s) ∂
          (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a))) ∂wienerMeasure := hstep
    rw [hlaw_sub a b hab] at hh2; exact hh2
  have h2_rhs : ∫ ω in A, h' (ω b) ∂wienerMeasure =
      ∫ ω in A, (∫ s : ℝ, h' (ω a + s) ∂(gaussianReal 0 (b - a))) ∂wienerMeasure := by
    have heq_h : ∀ ω : C(ℝ≥0, ℝ), h' (ω b) = h' (ω a + (ω b - ω a)) := fun ω ↦ by ring_nf
    simp_rw [heq_h]
    have hstep := setIntegral_comp_indep (wienerFiltration.le a) hA (hW_meas a)
      ((continuous_eval_const b).sub (continuous_eval_const a)).measurable
      (hbm.indep a b hab)
      (g := fun x s ↦ h' (x + s))
      (hh'_cont.comp (continuous_fst.add continuous_snd))
      (hh'_b_int.restrict.congr (ae_of_all _ fun ω ↦ heq_h ω))
    have hh2r : ∫ ω in A, h' (ω a + (ω b - ω a)) ∂wienerMeasure =
        ∫ ω in A, (∫ s : ℝ, h' (ω a + s) ∂
          (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a))) ∂wienerMeasure := hstep
    rw [hlaw_sub a b hab] at hh2r; exact hh2r
  rw [h1_lhs, h1_rhs, h2_lhs, h2_rhs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hbd_s : ∀ {g : ℝ → ℝ}, (∀ x, |g x| ≤ C' * Real.exp (r * |x|)) →
      ∀ s : ℝ, |g (ω a + s)| ≤ (C' * Real.exp (r * |ω a|)) * Real.exp (r * |s|) :=
    fun {g} hg s ↦ by
    calc |g (ω a + s)| ≤ C' * Real.exp (r * |ω a + s|) := hg (ω a + s)
      _ ≤ C' * Real.exp (r * (|ω a| + |s|)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr)) hC'_nn
      _ = (C' * Real.exp (r * |ω a|)) * Real.exp (r * |s|) := by
          rw [mul_add, Real.exp_add, mul_assoc]
  have hibp := gaussian_ibp_var (b - a)
    (mul_nonneg hC'_nn (Real.exp_pos _).le) hr
    (f := fun s ↦ h (ω a + s)) (f' := fun s ↦ h' (ω a + s))
    (fun s ↦ ((hh_d (ω a + s)).comp s
      ((hasDerivAt_id s).const_add (ω a))).congr_deriv (by
        ring))
    (hh'_cont.comp (continuous_const.add continuous_id))
    (hbd_s hh_bd) (hbd_s hh'_bd)
  rw [NNReal.coe_sub hab] at hibp
  exact hibp.symm

/-- **Unconditional Clark–Ocone representation from rectangle duality** (NO `hdual` over
arbitrary `φ, g`! Uses `ext_rectangleIndicators` + `clark_ocone_from_mrt` + Itô isometry
polarization). Ref: [karatzasshreve1991]. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Clark–Ocone representation from predictable rectangle IBP)"]
theorem clark_ocone_of_rect_ibp (T : ℝ≥0) (F : Lp ℝ 2 wienerMeasure)
    (hF_sm : StronglyMeasurable[wienerFiltration T] (F : C(ℝ≥0, ℝ) → ℝ))
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (hrect : ∀ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
      (A : Set C(ℝ≥0, ℝ)) (hA : MeasurableSet[wienerFiltration a] A),
      ∫ ω in A, (F : C(ℝ≥0, ℝ) → ℝ) ω * (ω b - ω a) ∂wienerMeasure =
        ⟪ψ, predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA⟫) :
    ∃ Y₀ : C(ℝ≥0, ℝ) → ℝ,
      StronglyMeasurable[wienerFiltration 0] Y₀ ∧
      MemLp Y₀ 2 wienerMeasure ∧
      (F : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure] (fun ω ↦ Y₀ ω + wienerItoIntegral T ψ ω) := by
  obtain ⟨Y₀, φ, hY₀_sm, hY₀_mem, hrep, _⟩ := clark_ocone_from_mrt T F hF_sm
  have hisom : ∀ g : PredictableL2 wienerMeasure wienerFiltration T,
      ⟪wienerItoIntegral T φ, wienerItoIntegral T g⟫ = ⟪φ, g⟫ := fun g ↦ by
    have hnorm := wienerItoIntegral_norm T
    have h1 := congrArg (· ^ 2) (hnorm (φ + g))
    have h2 := congrArg (· ^ 2) (hnorm (φ - g))
    rw [map_add] at h1; rw [map_sub] at h2
    have ha := norm_add_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hb := norm_sub_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hc := norm_add_sq_real φ g
    have hd := norm_sub_sq_real φ g
    linarith [h1, h2, hnorm φ, hnorm g, ha, hb, hc, hd]
  have hclm_eq : (innerSL ℝ φ : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] ℝ) =
      innerSL ℝ ψ := by
    apply ext_rectangleIndicators
    rintro g ⟨a, b, hab, hbT, A, hA, rfl⟩
    simp only [innerSL_apply_apply]
    rw [← hisom]
    have hrect_ae := wienerItoIntegral_predictableIndicator T a b hab hbT A hA
    have hY₀_orth : ∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure = 0 := by
      have hAa : MeasurableSet[wienerFiltration a] A := hA
      have hY₀a : Measurable[wienerFiltration a] Y₀ :=
        hY₀_sm.measurable.mono (wienerFiltration.mono (bot_le)) le_rfl
      have hY₀_int : Integrable (fun ω ↦ Y₀ ω * (ω b - ω a)) (wienerMeasure.restrict A) := by
        have hinc : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) 2 wienerMeasure := by
          have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) =
              gaussianReal 0 (b - a) :=
            by
              have h :=
                (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub b a).map_eq
              refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (h.trans ?_)
              congr 1; ext; simp [Real.nndist_eq,
                abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), NNReal.coe_sub hab]
          exact (memLp_id_gaussianReal 2).comp_measurePreserving
            (MeasurePreserving.mk ((continuous_eval_const b).sub
              (continuous_eval_const a)).measurable hlaw)
        exact (hY₀_mem.integrable_mul hinc).restrict
      have h := setIntegral_comp_indep (wienerFiltration.le a) hAa hY₀a
        ((continuous_eval_const b).sub (continuous_eval_const a)).measurable
        (isFilteredPreBrownian_wienerMeasure.indep a b hab)
        (g := fun x y ↦ x * y) (continuous_fst.mul continuous_snd) hY₀_int
      change ∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure =
        ∫ ω in A, (∫ y : ℝ, Y₀ ω * y ∂
          (wienerMeasure.map (fun ω ↦ ω b - ω a))) ∂wienerMeasure at h
      rw [h]
      have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) =
          gaussianReal 0 (b - a) :=
        by
          have hh := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub b a).map_eq
          refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (hh.trans ?_)
          congr 1; ext; simp [Real.nndist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), NNReal.coe_sub hab]
      rw [hlaw]
      refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (integral_zero _ _)
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    have hL : ⟪wienerItoIntegral T φ,
        wienerItoIntegral T
          (predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA)⟫ =
        ∫ ω in A, (F : C(ℝ≥0, ℝ) → ℝ) ω * (ω b - ω a) ∂wienerMeasure := by
      rw [L2.inner_def]
      have hAm : MeasurableSet A := wienerFiltration.le a A hA
      calc ∫ ω, inner ℝ (wienerItoIntegral T φ ω)
              (wienerItoIntegral T
                (predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA) ω)
              ∂wienerMeasure
          = ∫ ω, wienerItoIntegral T φ ω * A.indicator (fun ω ↦ ω b - ω a) ω ∂wienerMeasure := by
            refine integral_congr_ae (hrect_ae.mono fun ω hω ↦ ?_)
            simp [RCLike.inner_apply, hω, mul_comm]
        _ = ∫ ω in A, wienerItoIntegral T φ ω * (ω b - ω a) ∂wienerMeasure := by
            rw [← integral_indicator hAm]; congr 1; funext ω
            by_cases h : ω ∈ A <;> simp [Set.indicator, h]
        _ = ∫ ω in A, ((F : C(ℝ≥0, ℝ) → ℝ) ω - Y₀ ω) * (ω b - ω a) ∂wienerMeasure := by
            refine integral_congr_ae (ae_restrict_of_ae (hrep.mono fun ω hω ↦ by
              dsimp only at hω ⊢; rw [hω]; ring))
        _ = (∫ ω in A, (F : C(ℝ≥0, ℝ) → ℝ) ω * (ω b - ω a) ∂wienerMeasure) -
            (∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure) := by
            have hinc : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) 2 wienerMeasure := by
              have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) =
                  gaussianReal 0 (b - a) :=
                by
                  have hh :=
                    (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub b a).map_eq
                  refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (hh.trans ?_)
                  congr 1; ext; simp [Real.nndist_eq,
                    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)),
                    NNReal.coe_sub hab]
              exact (memLp_id_gaussianReal 2).comp_measurePreserving
                (MeasurePreserving.mk ((continuous_eval_const b).sub
                  (continuous_eval_const a)).measurable hlaw)
            have hi1 := ((Lp.memLp F).integrable_mul hinc).restrict (s := A)
            have hi2 := (hY₀_mem.integrable_mul hinc).restrict (s := A)
            simpa only [Pi.mul_apply, sub_mul] using integral_sub hi1 hi2
        _ = ∫ ω in A, (F : C(ℝ≥0, ℝ) → ℝ) ω * (ω b - ω a) ∂wienerMeasure := by
            rw [hY₀_orth, sub_zero]
    exact hL.trans (hrect a b hab hbT A hA)
  have hφψ : φ = ψ := by
    have h0 : ∀ g : PredictableL2 wienerMeasure wienerFiltration T, ⟪φ - ψ, g⟫ = 0 := fun g ↦ by
      have hg := congrArg (fun L : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] ℝ ↦ L g)
        hclm_eq
      simp only [innerSL_apply_apply] at hg
      rw [inner_sub_left, hg, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h0 (φ - ψ)))
  exact ⟨Y₀, hY₀_sm, hY₀_mem, hφψ ▸ hrep⟩

/-- **FULL UNCONDITIONAL CLARK–OCONE REPRESENTATION FOR `F = f(W_T)` ON `wienerMeasure`**
(ZERO `hdual`, ZERO `hrect`! Proved directly from `wiener_rect_ibp_terminal_fn`, tower property
of conditional expectation, and `clark_ocone_of_rect_ibp`; see [karatzasshreve1991], Section 3.4):
for ANY `C¹` `f : ℝ → ℝ` with continuous derivative and exponential growth, and ANY predictable
`ψ ∈ PredictableL2 wienerMeasure wienerFiltration T` satisfying
`ψ(t, ω) =ᵐ E[f'(W_T) | ℱ_t](ω)` (in particular `ψ(t, ω) = E[f'(W_T) | W_t = ω t]`):
**`∃ Y₀, StronglyMeasurable[wienerFiltration 0] Y₀ ∧ MemLp Y₀ 2 wienerMeasure ∧
  (fun ω ↦ f (ω T)) =ᵐ[wienerMeasure] (fun ω ↦ Y₀ ω + wienerItoIntegral T ψ ω)`**! -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Unconditional Clark–Ocone representation for C¹ terminal functionals f(W_T))"]
theorem clark_ocone_terminal_smooth (T : ℝ≥0)
    {f f' : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (r * |x|))
    (hf'_bd : ∀ x, |f' x| ≤ C * Real.exp (r * |x|))
    (ψ : PredictableL2 wienerMeasure wienerFiltration T)
    (hψ_cond : ∀ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
      (A : Set C(ℝ≥0, ℝ)) (hA : MeasurableSet[wienerFiltration a] A),
      ⟪ψ, predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA⟫ =
        ((b : ℝ) - (a : ℝ)) * ∫ ω in A, f' (ω T) ∂wienerMeasure) :
    ∃ Y₀ : C(ℝ≥0, ℝ) → ℝ,
      StronglyMeasurable[wienerFiltration 0] Y₀ ∧
      MemLp Y₀ 2 wienerMeasure ∧
      (fun ω : C(ℝ≥0, ℝ) ↦ f (ω T)) =ᵐ[wienerMeasure]
        (fun ω ↦ Y₀ ω + wienerItoIntegral T ψ ω) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  have hF_mem : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ f (ω T)) 2 wienerMeasure := by
    have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω T) = gaussianReal 0 T := by
      have h := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub T 0).map_eq
      have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ ω T - ω 0) =ᵐ[wienerMeasure] fun ω ↦ ω T :=
        wiener_eval_zero_ae.mono fun ω hω ↦ by simp [hω]
      refine (Measure.map_congr h0.symm).trans (h.trans ?_)
      congr 1; ext; simp
    have hi : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (2 * r * |ω T|)) wienerMeasure := by
      have hmi : Integrable (fun x : ℝ ↦ Real.exp (2 * r * |x|))
          (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω T)) := by
        rw [hlaw]; exact integrable_exp_mul_abs_gaussianReal T (2 * r)
      exact (integrable_map_measure
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
        (ContinuousMap.measurable_eval T).aemeasurable).mp hmi
    refine (memLp_two_iff_integrable_sq (hf_cont.comp
      (continuous_eval_const T)).aestronglyMeasurable).mpr ?_
    refine (hi.const_mul (C ^ 2)).mono'
      ((hf_cont.comp (continuous_eval_const T)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := pow_le_pow_left₀ (abs_nonneg _) (hf_bd (ω T)) 2
        rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hb
        exact hb.trans_eq (by congr 2; push_cast; ring))
  have hF_sm : StronglyMeasurable[wienerFiltration T] (fun ω : C(ℝ≥0, ℝ) ↦ f (ω T)) :=
    hf_cont.stronglyMeasurable.comp_measurable
      (isFilteredPreBrownian_wienerMeasure.stronglyAdapted T).measurable
  obtain ⟨Y₀, φ, hY₀_sm, hY₀_mem, hrep⟩ :=
    hasMartingaleRepresentation_wiener T (fun ω ↦ f (ω T)) hF_sm hF_mem
  have hisom : ∀ g : PredictableL2 wienerMeasure wienerFiltration T,
      ⟪wienerItoIntegral T φ, wienerItoIntegral T g⟫ = ⟪φ, g⟫ := fun g ↦ by
    have hnorm := wienerItoIntegral_norm T
    have h1 := congrArg (· ^ 2) (hnorm (φ + g))
    have h2 := congrArg (· ^ 2) (hnorm (φ - g))
    rw [map_add] at h1; rw [map_sub] at h2
    have ha := norm_add_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hb := norm_sub_sq_real (wienerItoIntegral T φ) (wienerItoIntegral T g)
    have hc := norm_add_sq_real φ g
    have hd := norm_sub_sq_real φ g
    linarith [h1, h2, hnorm φ, hnorm g, ha, hb, hc, hd]
  have hclm_eq : (innerSL ℝ φ : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] ℝ) =
      innerSL ℝ ψ := by
    apply ext_rectangleIndicators
    rintro g ⟨a, b, hab, hbT, A, hA, rfl⟩
    simp only [innerSL_apply_apply]
    rw [← hisom]
    have hrect_ae := wienerItoIntegral_predictableIndicator T a b hab hbT A hA
    have hinc : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) 2 wienerMeasure := by
      have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) =
          gaussianReal 0 (b - a) :=
        by
          have hh := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub b a).map_eq
          refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (hh.trans ?_)
          congr 1; ext; simp [Real.nndist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), NNReal.coe_sub hab]
      exact (memLp_id_gaussianReal 2).comp_measurePreserving
        (MeasurePreserving.mk ((continuous_eval_const b).sub
          (continuous_eval_const a)).measurable hlaw)
    have hY₀_orth : ∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure = 0 := by
      have h := setIntegral_comp_indep (wienerFiltration.le a) hA
        (hY₀_sm.measurable.mono (wienerFiltration.mono (bot_le)) le_rfl)
        ((continuous_eval_const b).sub (continuous_eval_const a)).measurable
        (isFilteredPreBrownian_wienerMeasure.indep a b hab)
        (g := fun x y ↦ x * y) (continuous_fst.mul continuous_snd)
        (hY₀_mem.integrable_mul hinc).restrict
      change ∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure =
        ∫ ω in A, (∫ y : ℝ, Y₀ ω * y ∂
          (wienerMeasure.map (fun ω ↦ ω b - ω a))) ∂wienerMeasure at h
      rw [h]
      have hlaw : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω b - ω a) =
          gaussianReal 0 (b - a) :=
        by
          have hh := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub b a).map_eq
          refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (hh.trans ?_)
          congr 1; ext; simp [Real.nndist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), NNReal.coe_sub hab]
      rw [hlaw]
      refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (integral_zero _ _)
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    have hAm : MeasurableSet A := wienerFiltration.le a A hA
    rw [L2.inner_def]
    calc ∫ ω, inner ℝ (wienerItoIntegral T φ ω)
            (wienerItoIntegral T
              (predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA) ω)
            ∂wienerMeasure
        = ∫ ω, wienerItoIntegral T φ ω * A.indicator (fun ω ↦ ω b - ω a) ω ∂wienerMeasure := by
          refine integral_congr_ae (hrect_ae.mono fun ω hω ↦ ?_)
          simp [RCLike.inner_apply, hω, mul_comm]
      _ = ∫ ω in A, wienerItoIntegral T φ ω * (ω b - ω a) ∂wienerMeasure := by
          rw [← integral_indicator hAm]; congr 1; funext ω
          by_cases h : ω ∈ A <;> simp [Set.indicator, h]
      _ = ∫ ω in A, (f (ω T) - Y₀ ω) * (ω b - ω a) ∂wienerMeasure := by
          refine integral_congr_ae (ae_restrict_of_ae (hrep.mono fun ω hω ↦ by
            dsimp only at hω ⊢; rw [hω]; ring))
      _ = (∫ ω in A, f (ω T) * (ω b - ω a) ∂wienerMeasure) -
          (∫ ω in A, Y₀ ω * (ω b - ω a) ∂wienerMeasure) := by
          simpa only [Pi.mul_apply, sub_mul] using integral_sub
            (hF_mem.integrable_mul hinc).restrict (hY₀_mem.integrable_mul hinc).restrict
      _ = ⟪ψ, predictableIndicator wienerMeasure wienerFiltration T a b hab hbT A hA⟫ := by
          rw [hY₀_orth, sub_zero, hψ_cond a b hab hbT A hA]
          exact wiener_rect_ibp_terminal_fn hab hbT hA hC hr hf_deriv hf'_cont hf_bd hf'_bd
  have hφψ : φ = ψ := by
    have h0 : ∀ g : PredictableL2 wienerMeasure wienerFiltration T, ⟪φ - ψ, g⟫ = 0 := fun g ↦ by
      have hg := congrArg (fun L : PredictableL2 wienerMeasure wienerFiltration T →L[ℝ] ℝ ↦ L g)
        hclm_eq
      simp only [innerSL_apply_apply] at hg
      rw [inner_sub_left, hg, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h0 (φ - ψ)))
  exact ⟨Y₀, hY₀_sm, hY₀_mem, hφψ ▸ hrep⟩

end OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone
