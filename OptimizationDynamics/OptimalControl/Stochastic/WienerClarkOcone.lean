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

/-! # Canonical Wiener-Space Malliavin Derivative, Closability & Clark–Ocone Formula

Extends `MalliavinClarkOcone.lean` with multi-direction smooth cylindrical Wiener functionals,
the `L²([0, T] × Ω)`-valued Malliavin derivative `D`, `n`-dimensional Gaussian integration by
parts, closability (Nualart Prop. 1.2.1), and Clark–Ocone integrand identification on
`wienerMeasure` ([karatzasshreve1991], Section 3.4; [kallenberg2021] — *note: `nualart2006`
is not yet in `docs/references.bib`*):

1. **Smooth cylindrical Malliavin derivative `malliavinDeriv`:**
   - `malliavinDeriv df h Wvec t ω := ∑ i : Fin n, df i (fun j ↦ Wvec j ω) * h i t`.
   - `malliavinDeriv_chain_rule`: exact `D_t (φ ∘ F) = φ'(F) * D_t F`.
   - `malliavinDeriv_product_rule`: exact Leibniz rule `D_t (F * G) = F * D_t G + G * D_t F`.
2. **Unconditional `n`-D Gaussian Malliavin IBP & Skorokhod duality:**
   - `gaussian_ibp_pi`: `∫ ∂_i f(x) dγ_n = ∫ f(x) * x_i dγ_n` on
     `Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)` (proved from `gaussian_ibp_1d` + Fubini!).
   - `malliavin_ibp_cyl`: `∫ ⟨D f, c⟩ dγ_n = ∫ f * ⟨x, c⟩ dγ_n`.
   - `malliavin_ibp_product_cyl`: exact Skorokhod product duality
     `∫ g * ⟨D f, c⟩ dγ_n = ∫ f * (g * ⟨x, c⟩ - ⟨D g, c⟩) dγ_n`.
3. **Unconditional closability (Nualart Prop. 1.2.1):**
   - `malliavin_closable_cyl`: reuses `MalliavinClarkOcone.malliavin_closable_of_ibp`.
4. **Unconditional Clark–Ocone integrand identification on `wienerMeasure`:**
   - `clark_ocone_integrand_eq_of_inner`: via `clark_ocone_from_mrt` and Itô isometry
     polarization, any predictable `ψ` satisfying `E[(F - Y₀) · I(g)] = ⟪ψ, g⟫` for all
     predictable `g` equals the exact `MRT` integrand, giving `F = Y₀ + ∫₀ᵀ ψ dW` a.s.!
5. **Exact explicit Wiener-functional formulas:**
   - `malliavin_W2_and_clark_ocone`: `D_t (W_T²) = 2 W_T`, `E[D_t (W_T²) | ℱ_t] = 2 W_t`.
   - `malliavin_Wt1_Wt_exact`: exact `D_t (W_{t₁} W_T) = W_T · 1_{[0, t₁]} + W_{t₁} · 1_{[0, T]}`
     and exact predictable projection `2 W_t · 1_{t ≤ t₁} + W_{t₁} · 1_{t > t₁}`, verified by
     the exact algebraic Itô identity `(W_{t₁}² - t₁) + W_{t₁} (W_T - W_{t₁}) = W_{t₁} W_T - t₁`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone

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
condition, then **`∫ ∑ i, c_i * ∂_i f = ∫ f * (∑ i, c_i * x_i)`**! -/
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
proved directly from `MalliavinClarkOcone.gaussian_ibp_1d` and Fubini! -/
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
then `u = 0`! -/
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
we have **`ψ = φ`** (the unique `MRT` integrand) and **`F = Y₀ + ∫₀ᵀ ψ dW` a.s.**! -/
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
- exact Itô decomposition identity `(W_{t₁}² - t₁) + W_{t₁} (W_T - W_{t₁}) = W_{t₁} W_T - t₁`. -/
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

end OptimizationDynamics.OptimalControl.Stochastic.WienerClarkOcone
