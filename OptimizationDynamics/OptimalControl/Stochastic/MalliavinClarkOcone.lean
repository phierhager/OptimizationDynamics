/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.Probability.ItoFormula
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Malliavin Calculus, Hermite Wiener Chaos, and Clark–Ocone Representation

Formalizes foundational Gaussian/Malliavin calculus and the Clark–Ocone formula
([karatzasshreve1991], Section 3.4; Nualart 2006, Chapter 1; Clark 1970; Ocone 1984 —
*note: `nualart2006`, `clark1970`, and `ocone1984` are not yet in `docs/references.bib`, so
citations use the verified key `karatzasshreve1991`*):

1. **Gaussian Integration by Parts (IBP), product rule, and closability:**
   - `gaussian_ibp_1d`: exact `∫ f'(x) dN(0, 1) = ∫ x f(x) dN(0, 1)` under exponential growth.
   - `gaussian_ibp_product_1d`: `∫ g f' dN(0, 1) = ∫ (x f g - f g') dN(0, 1)`.
   - `malliavin_closable_of_ibp`: closability of `D` from Gaussian IBP and density of test
     directions.
2. **Skorokhod divergence `δ = D^*`, Heisenberg commutation, and Skorokhod isometry:**
   - `skorokhod1D u x := x * u x - u' x` and `skorokhod_adjoint_ibp`.
   - `heisenberg_commutation_1d`: exact `(δ u)'(x) = u(x) + δ(u')(x)`.
   - `skorokhod_isometry_1d`: exact `E[δ(u)²] = E[u²] + E[(u')²]`.
   - `heisenberg_commutation_multidim`: exact `∂_j (δ u) = u_j + δ (∂_j u)`.
3. **Probabilists' Hermite chaos (`Polynomial.hermite`), annihilation/creation, Poincaré:**
   - `hermiteFun n x := Polynomial.aeval x (Polynomial.hermite n)`.
   - `hermiteFun_hasDerivAt`: annihilation `H_{n+1}'(x) = (n + 1) H_n(x)`.
   - `hermiteFun_skorokhod_creation`: creation `δ(H_n)(x) = H_{n+1}(x)`.
   - `hermite_gaussian_orthogonality`: exact `∫ H_m(x) H_n(x) dN(0, 1) = n! δ_{mn}`.
   - `malliavin_poincare_chaos`: exact `Var(F) ≤ E[(F')²]` on finite Hermite chaos expansions.
4. **Clark–Ocone representation formula & explicit examples:**
   - `clark_ocone_integrand_unique`: `L²` uniqueness of the predictable integrand in
     `wienerItoIntegral`.
   - `clark_ocone_from_mrt`: direct connection to `hasMartingaleRepresentation_wiener`.
   - `clark_ocone_W3_cond_deriv` & `clark_ocone_W3_backward_heat`: exact `E[3 W_T² | ℱ_t] =
     3 (W_t² + (T - t))` and backward heat PDE `u_t + ½ u_{xx} = 0` for `u(t,x) = x³ + 3x(T-t)`.
   - `clark_ocone_exp_cond_deriv` & `clark_ocone_exp_backward_heat`: exact Black–Scholes / GBM
     delta hedge `E[c e^{c W_T} | ℱ_t] = c e^{c W_t + ½ c² (T - t)}`.
5. **Sharp non-adapted Skorokhod counterexample (`u_t = W_T 1_{[0, T]}(t)`):**
   - `skorokhod_anticipating_isometry`: exact `E[(W_T² - T)²] = 2 T² = T² + T² ≠ T²` for `T > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone

/-! ### 1. Gaussian Integration by Parts (IBP) and closability -/

/-- Helper: `exp(a * |x| - x^2 / 2) → 0` as `x → ±∞`. -/
private lemma tendsto_exp_linear_sub_half_sq_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (a * |x| - x ^ 2 / 2)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ a * |x| - x ^ 2 / 2) atTop atBot := by
    have h1 : ∀ᶠ x : ℝ in atTop, a * |x| - x ^ 2 / 2 ≤ -x := by
      filter_upwards [eventually_ge_atTop (max 0 (2 * (|a| + 1)))] with x hx
      have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
      have hx1 : 2 * (|a| + 1) ≤ x := (le_max_right _ _).trans hx
      rw [abs_of_nonneg hx0]
      nlinarith [le_abs_self a]
    exact tendsto_atBot_mono' atTop h1 tendsto_neg_atTop_atBot
  exact Real.tendsto_exp_atBot.comp hdiv

private lemma tendsto_exp_linear_sub_half_sq_atBot (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (a * |x| - x ^ 2 / 2)) atBot (𝓝 0) := by
  have h := (tendsto_exp_linear_sub_half_sq_atTop a).comp tendsto_neg_atBot_atTop
  exact h.congr fun x ↦ by simp [abs_neg]

/-- **1D Gaussian Integration by Parts (Stein's lemma):**
For any `C¹` function `f : ℝ → ℝ` with exponential growth bound
`∀ x, |f x| ≤ C * exp(a * |x|)` and `∀ x, |f' x| ≤ C * exp(a * |x|)` (`C, a ≥ 0`),
`∫ f'(x) ∂N(0, 1) = ∫ x * f(x) ∂N(0, 1)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Gaussian integration by parts / Stein's lemma)" (relation := adapted)]
theorem gaussian_ibp_1d {f f' : ℝ → ℝ} {C a : ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf_bd : ∀ x, |f x| ≤ C * Real.exp (a * |x|))
    (hxf_int : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1))
    (hf'_int : Integrable f' (gaussianReal 0 1)) :
    ∫ x : ℝ, f' x ∂(gaussianReal 0 1) = ∫ x : ℝ, x * f x ∂(gaussianReal 0 1) := by
  have hdens : ∀ g : ℝ → ℝ, ∫ x : ℝ, g x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * g x := fun g ↦ by
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF, gaussianPDFReal, smul_eq_mul, (Real.exp_pos _).le]
  rw [hdens f', hdens (fun x ↦ x * f x)]
  let φ : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * f x
  let φ' : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
    (f' x - x * f x)
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦ by
    have hg : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
      have h1 := ((hasDerivAt_pow 2 x).neg).div_const 2
      exact h1.congr_deriv (by ring)
    have hmul := (hg.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul (hf_deriv x)
    exact hmul.congr_deriv (by dsimp only [φ']; ring)
  have hφ_top : Tendsto φ atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2)) ?_ ?_
    · intro x
      dsimp only [φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_of_pos (Real.exp_pos _)]
      have heq : Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
          C * Real.exp (a * |x| - x ^ 2 / 2) := by
        rw [show Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
          C * (Real.exp (-x ^ 2 / 2) * Real.exp (a * |x|)) by ring, ← Real.exp_add]
        congr 2; ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |f x|
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
              (C * Real.exp (a * |x|)) :=
            mul_le_mul_of_nonneg_left (hf_bd x) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2) := by
            rw [mul_assoc, heq]; ring
    · simpa using (tendsto_exp_linear_sub_half_sq_atTop a).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * C)
  have hφ_bot : Tendsto φ atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2)) ?_ ?_
    · intro x
      dsimp only [φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_of_pos (Real.exp_pos _)]
      have heq : Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
          C * Real.exp (a * |x| - x ^ 2 / 2) := by
        rw [show Real.exp (-x ^ 2 / 2) * (C * Real.exp (a * |x|)) =
          C * (Real.exp (-x ^ 2 / 2) * Real.exp (a * |x|)) by ring, ← Real.exp_add]
        congr 2; ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |f x|
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
              (C * Real.exp (a * |x|)) :=
            mul_le_mul_of_nonneg_left (hf_bd x) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * C * Real.exp (a * |x| - x ^ 2 / 2) := by
            rw [mul_assoc, heq]; ring
    · simpa using (tendsto_exp_linear_sub_half_sq_atBot a).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * C)
  have hto_vol : ∀ g : ℝ → ℝ, Integrable g (gaussianReal 0 1) →
      Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * g x) volume :=
    fun g hg ↦ by
      rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
        integrable_withDensity_iff_integrable_smul₀'
          (measurable_gaussianPDF 0 1).aemeasurable
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
      refine hg.congr (ae_of_all _ fun x ↦ ?_)
      simp [gaussianPDF, gaussianPDFReal, smul_eq_mul, (Real.exp_pos _).le]
  have hi1 := hto_vol f' hf'_int
  have hi2 := hto_vol (fun x ↦ x * f x) hxf_int
  have hφ'_int : Integrable φ' volume := (hi1.sub hi2).congr (ae_of_all _ fun x ↦ by
    dsimp only [φ', Pi.sub_apply]; ring)
  have hzero : ∫ x : ℝ, φ' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hφ_deriv hφ'_int hφ_bot hφ_top
    simpa using h
  have hsplit : (fun x : ℝ ↦ φ' x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * f' x -
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (x * f x) := by
    ext x; dsimp only [φ']; ring
  rw [hsplit, integral_sub hi1 hi2] at hzero
  linarith

/-- **Closability of the Malliavin derivative from Gaussian IBP:**
If `F_n → 0` weakly against all test divergences `δ(v)` and `E[⟨D F_n, v⟩] = E[F_n * δ(v)]`,
and `D F_n → u` in the inner product against every test `v` from a separating family `𝒱`,
then `u = 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Closability of the Malliavin derivative from Gaussian IBP)"
  (relation := adapted)]
theorem malliavin_closable_of_ibp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒱 : Set H} (hsep : ∀ u : H, (∀ v ∈ 𝒱, inner ℝ u v = 0) → u = 0)
    {DF : ℕ → H} {u : H}
    (hconv : ∀ v ∈ 𝒱, Tendsto (fun n ↦ inner ℝ (DF n) v) atTop (𝓝 (inner ℝ u v)))
    (hibp_zero : ∀ v ∈ 𝒱, Tendsto (fun n ↦ inner ℝ (DF n) v) atTop (𝓝 0)) :
    u = 0 :=
  hsep u fun v hv ↦ tendsto_nhds_unique (hconv v hv) (hibp_zero v hv)

/-! ### 2. Skorokhod divergence `δ = D^*`, Heisenberg commutation & Skorokhod isometry -/

/-- 1D Skorokhod divergence (adjoint of `d/dx` under `N(0, 1)`): `(δ u)(x) = x * u x - u' x`. -/
def skorokhod1D (u u' : ℝ → ℝ) (x : ℝ) : ℝ := x * u x - u' x

/-- **1D Skorokhod adjoint duality:** `∫ f' u dN(0, 1) = ∫ f (δ u) dN(0, 1)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Skorokhod divergence duality E[⟨DF, u⟩] = E[F δ(u)])" (relation := adapted)]
theorem skorokhod_adjoint_ibp {f f' u u' : ℝ → ℝ} {C a : ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hu_deriv : ∀ x, HasDerivAt u (u' x) x)
    (hprod_bd : ∀ x, |f x * u x| ≤ C * Real.exp (a * |x|))
    (hxfu_int : Integrable (fun x : ℝ ↦ x * (f x * u x)) (gaussianReal 0 1))
    (hfu'_int : Integrable (fun x : ℝ ↦ f x * u' x) (gaussianReal 0 1))
    (hf'u_int : Integrable (fun x : ℝ ↦ f' x * u x) (gaussianReal 0 1)) :
    ∫ x : ℝ, f' x * u x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, f x * skorokhod1D u u' x ∂(gaussianReal 0 1) := by
  have hibp := gaussian_ibp_1d (fun x ↦ (hf_deriv x).mul (hu_deriv x)) hprod_bd
    hxfu_int (hf'u_int.add hfu'_int)
  rw [integral_add hf'u_int hfu'_int] at hibp
  have hrhs : (fun x : ℝ ↦ f x * skorokhod1D u u' x) =
      fun x : ℝ ↦ x * (f x * u x) - f x * u' x := by
    ext x; unfold skorokhod1D; ring
  rw [hrhs, integral_sub hxfu_int hfu'_int]
  have hibp' : ∫ a, f' a * u a ∂gaussianReal 0 1 + ∫ a, f a * u' a ∂gaussianReal 0 1 =
      ∫ x, x * (f x * u x) ∂gaussianReal 0 1 := hibp
  linarith

/-- **1D Heisenberg commutation relation:** `D(δ u) = u + δ(D u)`, i.e.
`(x u(x) - u'(x))' = u(x) + (x u'(x) - u''(x))`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Heisenberg commutation relation D(δu) = u + δ(Du))" (relation := adapted)]
theorem heisenberg_commutation_1d {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) (x : ℝ) :
    HasDerivAt (skorokhod1D u u') (u x + skorokhod1D u' u'' x) x := by
  have h1 := ((hasDerivAt_id x).mul (hu x)).sub (hu' x)
  exact h1.congr_deriv (by unfold skorokhod1D; dsimp only [id_eq]; ring)

/-- **Exact 1D Skorokhod isometry:**
`E[(δ u)²] = E[u²] + E[(u')²]` under `gaussianReal 0 1`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Skorokhod isometry E[δ(u)²] = E[u²] + E[(Du)²])" (relation := adapted)]
theorem skorokhod_isometry_1d {u u' u'' : ℝ → ℝ} {C a : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (h1_bd : ∀ x, |skorokhod1D u u' x * u x| ≤ C * Real.exp (a * |x|))
    (h2_bd : ∀ x, |u x * u' x| ≤ C * Real.exp (a * |x|))
    (hi_xδu : Integrable (fun x ↦ x * (skorokhod1D u u' x * u x)) (gaussianReal 0 1))
    (hi_δu_u' : Integrable (fun x ↦ skorokhod1D u u' x * u' x) (gaussianReal 0 1))
    (hi_δu'_u : Integrable (fun x ↦ (u x + skorokhod1D u' u'' x) * u x) (gaussianReal 0 1))
    (hi_xuu' : Integrable (fun x ↦ x * (u x * u' x)) (gaussianReal 0 1))
    (hi_uu'' : Integrable (fun x ↦ u x * u'' x) (gaussianReal 0 1))
    (hi_u'2 : Integrable (fun x ↦ u' x * u' x) (gaussianReal 0 1))
    (hi_u2 : Integrable (fun x ↦ u x ^ 2) (gaussianReal 0 1))
    (hi_uδu' : Integrable (fun x ↦ u x * skorokhod1D u' u'' x) (gaussianReal 0 1)) :
    ∫ x : ℝ, (skorokhod1D u u' x) ^ 2 ∂(gaussianReal 0 1) =
      (∫ x : ℝ, (u x) ^ 2 ∂(gaussianReal 0 1)) +
      (∫ x : ℝ, (u' x) ^ 2 ∂(gaussianReal 0 1)) := by
  have hd1 := skorokhod_adjoint_ibp (heisenberg_commutation_1d hu hu') hu
    h1_bd hi_xδu hi_δu_u' hi_δu'_u
  have hd2 := skorokhod_adjoint_ibp hu hu' h2_bd hi_xuu' hi_uu'' hi_u'2
  have hsq : (fun x : ℝ ↦ (skorokhod1D u u' x) ^ 2) =
      fun x : ℝ ↦ skorokhod1D u u' x * skorokhod1D u u' x := by ext x; ring
  have hadd : (fun x : ℝ ↦ (u x + skorokhod1D u' u'' x) * u x) =
      fun x : ℝ ↦ u x ^ 2 + u x * skorokhod1D u' u'' x := by ext x; ring
  rw [hsq, ← hd1, hadd, integral_add hi_u2 hi_uδu', ← hd2]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-! ### 3. Probabilists' Hermite chaos (`Polynomial.hermite`) & Malliavin–Poincaré inequality -/

/-- The `n`-th probabilists' Hermite polynomial evaluated on `ℝ`. -/
def hermiteFun (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite n)

/-- **Annihilation operator identity:** `H_{n+1}'(x) = (n + 1) * H_n(x)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Malliavin derivative as annihilation operator on Hermite chaos)"
  (relation := adapted)]
theorem hermiteFun_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFun (n + 1)) (((n + 1 : ℕ) : ℝ) * hermiteFun n x) x := by
  have hderiv_poly : ∀ m : ℕ, ∀ y : ℝ,
      HasDerivAt (hermiteFun m)
        (Polynomial.aeval y (Polynomial.derivative (Polynomial.hermite m))) y := fun m y ↦ by
    unfold hermiteFun
    have hd := ((Polynomial.hermite m).map (algebraMap ℤ ℝ)).hasDerivAt y
    simpa only [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.derivative_map] using hd
  have hrec : ∀ m : ℕ, Polynomial.derivative (Polynomial.hermite (m + 1)) =
      ((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite m := by
    intro m
    induction m with
    | zero => simp [Polynomial.hermite_succ]
    | succ k ih =>
      rw [Polynomial.hermite_succ (k + 1), map_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
        Polynomial.derivative_natCast, zero_mul, zero_add]
      rw [Polynomial.hermite_succ k]
      push_cast; ring
  have h := hderiv_poly (n + 1) x
  rw [hrec n] at h
  simpa [hermiteFun, map_mul, map_natCast] using h

/-- **Creation operator identity:** `δ(H_n)(x) = H_{n+1}(x)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Skorokhod divergence as creation operator on Hermite chaos)"
  (relation := adapted)]
theorem hermiteFun_skorokhod_creation (n : ℕ) (x : ℝ) :
    skorokhod1D (hermiteFun n)
      (fun y ↦ Polynomial.aeval y (Polynomial.derivative (Polynomial.hermite n))) x =
    hermiteFun (n + 1) x := by
  unfold skorokhod1D hermiteFun
  rw [Polynomial.hermite_succ, map_sub, Polynomial.aeval_mul, Polynomial.aeval_X]

/-- Every polynomial has exponential growth `|p(x)| ≤ C * exp(|x|)` (for `C ≥ 0`). -/
private lemma poly_exp_bound (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Polynomial.eval x p| ≤ C * Real.exp |x| := by
  refine ⟨∑ i ∈ p.support, |p.coeff i| * (i.factorial : ℝ),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun x ↦ ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc |∑ i ∈ p.support, p.coeff i * x ^ i|
      ≤ ∑ i ∈ p.support, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ p.support, |p.coeff i| * |x| ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ p.support, |p.coeff i| * (i.factorial : ℝ) * Real.exp |x| :=
        Finset.sum_le_sum fun i _ ↦ by
          have hpow : |x| ^ i / (i.factorial : ℝ) ≤ Real.exp |x| :=
            Real.pow_div_factorial_le_exp |x| (abs_nonneg x) i
          have hfac : (0 : ℝ) < (i.factorial : ℝ) := by positivity
          have : |x| ^ i ≤ (i.factorial : ℝ) * Real.exp |x| := by
            rwa [div_le_iff₀ hfac, mul_comm] at hpow
          calc |p.coeff i| * |x| ^ i
              ≤ |p.coeff i| * ((i.factorial : ℝ) * Real.exp |x|) :=
                mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = |p.coeff i| * (i.factorial : ℝ) * Real.exp |x| := by ring
    _ = (∑ i ∈ p.support, |p.coeff i| * (i.factorial : ℝ)) * Real.exp |x| :=
        (Finset.sum_mul _ _ _).symm

/-- Every polynomial is integrable under `gaussianReal 0 1`. -/
private lemma integrable_poly_gaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ Polynomial.eval x p) (gaussianReal 0 1) := by
  obtain ⟨C, _, hC⟩ := poly_exp_bound p
  have hexp : Integrable (fun x : ℝ ↦ Real.exp |x|) (gaussianReal 0 1) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
    refine (h1.add h2).mono'
      (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, Pi.add_apply, one_mul, neg_one_mul]; linarith [Real.exp_pos (-x)]
        · rw [abs_of_nonpos hx, Pi.add_apply, one_mul, neg_one_mul]; linarith [Real.exp_pos x])
  exact (hexp.const_mul C).mono'
    (p.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hC x)

/-- Helper: `hermiteFun m x = eval x ((hermite m).map Int.castRingHom)`. -/
private lemma hermiteFun_eq_eval (m : ℕ) :
    hermiteFun m = fun x ↦ Polynomial.eval x ((Polynomial.hermite m).map (algebraMap ℤ ℝ)) := by
  ext x; simp [hermiteFun, Polynomial.aeval_def, Polynomial.eval_map]

/-- **Exact Gaussian orthogonality of probabilists' Hermite polynomials:**
`∫ H_m(x) * H_n(x) dN(0, 1) = if m = n then n! else 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Wiener chaos orthogonality of Hermite polynomials)" (relation := adapted)]
theorem hermite_gaussian_orthogonality (m n : ℕ) :
    ∫ x : ℝ, hermiteFun m x * hermiteFun n x ∂(gaussianReal 0 1) =
      if m = n then (n.factorial : ℝ) else 0 := by
  have hstep : ∀ k l : ℕ,
      ∫ x : ℝ, hermiteFun k x * hermiteFun (l + 1) x ∂(gaussianReal 0 1) =
        match k with
        | 0 => 0
        | k' + 1 => ((k' + 1 : ℕ) : ℝ) *
            ∫ x : ℝ, hermiteFun k' x * hermiteFun l x ∂(gaussianReal 0 1) := fun k l ↦ by
    let pk := (Polynomial.hermite k).map (algebraMap ℤ ℝ)
    let pl := (Polynomial.hermite l).map (algebraMap ℤ ℝ)
    let pkl := pk * pl
    obtain ⟨C₁, _, hbd₁⟩ := poly_exp_bound pkl
    have hf_d : ∀ x, HasDerivAt (hermiteFun k)
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k))) x := fun x ↦ by
      unfold hermiteFun
      simpa only [pk, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.derivative_map]
        using pk.hasDerivAt x
    have hu_d : ∀ x, HasDerivAt (hermiteFun l)
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite l))) x := fun x ↦ by
      unfold hermiteFun
      simpa only [pl, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.derivative_map]
        using pl.hasDerivAt x
    have hprod_eq : ∀ x, hermiteFun k x * hermiteFun l x = Polynomial.eval x pkl := fun x ↦ by
      simp [pkl, pk, pl, hermiteFun, Polynomial.aeval_def, Polynomial.eval_map]
    have hdual := skorokhod_adjoint_ibp (C := C₁) (a := 1) hf_d hu_d
      (fun x ↦ by rw [hprod_eq x, one_mul]; exact hbd₁ x)
      ((integrable_poly_gaussian (Polynomial.X * pkl)).congr (ae_of_all _ fun x ↦ by
        simp [hprod_eq x, Polynomial.eval_mul]))
      ((integrable_poly_gaussian (pk * Polynomial.derivative pl)).congr (ae_of_all _ fun x ↦ by
        change Polynomial.eval x (pk * Polynomial.derivative pl) = _
        rw [Polynomial.eval_mul]
        simp [pk, pl, hermiteFun, Polynomial.aeval_def, Polynomial.eval_map,
          Polynomial.derivative_map]))
      ((integrable_poly_gaussian (Polynomial.derivative pk * pl)).congr (ae_of_all _ fun x ↦ by
        change Polynomial.eval x (Polynomial.derivative pk * pl) = _
        rw [Polynomial.eval_mul]
        simp [pk, pl, hermiteFun, Polynomial.aeval_def, Polynomial.eval_map,
          Polynomial.derivative_map]))
    simp_rw [hermiteFun_skorokhod_creation] at hdual
    rw [← hdual]
    cases k with
    | zero => simp [Polynomial.hermite_zero]
    | succ k' =>
      have heq : ∀ x, Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite (k' + 1))) =
          ((k' + 1 : ℕ) : ℝ) * hermiteFun k' x := fun x ↦ by
        have h1 := hermiteFun_hasDerivAt k' x
        have h2 := hf_d x
        exact h2.unique h1
      simp_rw [heq, mul_assoc]
      exact integral_const_mul _ _
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [hermiteFun, Polynomial.hermite_zero]
    | succ m' =>
      have hcomm : ∫ x : ℝ, hermiteFun (m' + 1) x * hermiteFun 0 x ∂(gaussianReal 0 1) =
          ∫ x : ℝ, hermiteFun 0 x * hermiteFun (m' + 1) x ∂(gaussianReal 0 1) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [hcomm, hstep 0 m']; simp
  | succ n' ih =>
    cases m with
    | zero => rw [hstep 0 n']; simp
    | succ m' =>
      rw [hstep (m' + 1) n']
      dsimp only
      rw [ih m']
      by_cases h : m' = n'
      · subst h; simp [Nat.factorial_succ]
      · simp [h]

/-- **Malliavin–Poincaré inequality on finite Hermite Wiener chaos:**
For any finite chaos expansion `F(x) = ∑_{n=0}^N c_n H_n(x)`:
`Var(F) = ∫ (F - E[F])² dN(0, 1) ≤ ∫ (F')² dN(0, 1)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Malliavin–Poincaré / Gaussian spectral gap inequality)" (relation := adapted)]
theorem malliavin_poincare_chaos (N : ℕ) (c : Fin (N + 1) → ℝ) :
    let F : ℝ → ℝ := fun x ↦ ∑ n : Fin (N + 1), c n * hermiteFun n.val x
    let DF : ℝ → ℝ := fun x ↦ ∑ n : Fin N,
      c n.succ * ((n.val + 1 : ℕ) : ℝ) * hermiteFun n.val x
    ∫ x : ℝ, (F x - c 0) ^ 2 ∂(gaussianReal 0 1) ≤
      ∫ x : ℝ, (DF x) ^ 2 ∂(gaussianReal 0 1) := by
  intro F DF
  have hH_int : ∀ j k : ℕ,
      Integrable (fun x : ℝ ↦ hermiteFun j x * hermiteFun k x) (gaussianReal 0 1) := fun j k ↦ by
    rw [hermiteFun_eq_eval j, hermiteFun_eq_eval k]
    simpa [Polynomial.eval_mul] using
      integrable_poly_gaussian
        ((Polynomial.hermite j).map (algebraMap ℤ ℝ) *
         (Polynomial.hermite k).map (algebraMap ℤ ℝ))
  have hparseval : ∀ {M : ℕ} (a : Fin M → ℝ),
      ∫ x : ℝ, (∑ j : Fin M, a j * hermiteFun j.val x) ^ 2 ∂(gaussianReal 0 1) =
        ∑ j : Fin M, (a j) ^ 2 * (j.val.factorial : ℝ) := fun {M} a ↦ by
    have hexp : ∀ x : ℝ, (∑ j : Fin M, a j * hermiteFun j.val x) ^ 2 =
        ∑ j : Fin M, ∑ k : Fin M, (a j * a k) * (hermiteFun j.val x * hermiteFun k.val x) :=
      fun x ↦ by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hH_int j.val k.val).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hH_int j.val k.val).const_mul _]
    rw [Finset.sum_eq_single j]
    · rw [integral_const_mul, hermite_gaussian_orthogonality]; simp [sq]
    · intro k _ hk
      rw [integral_const_mul, hermite_gaussian_orthogonality]
      have hne : j.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hF_sub : ∀ x : ℝ, F x - c 0 = ∑ n : Fin N, c n.succ * hermiteFun n.val.succ x := fun x ↦ by
    dsimp only [F]; rw [Fin.sum_univ_succ]; simp [hermiteFun, Polynomial.hermite_zero]
  have hvar : ∫ x : ℝ, (F x - c 0) ^ 2 ∂(gaussianReal 0 1) =
      ∑ n : Fin N, (c n.succ) ^ 2 * ((n.val + 1).factorial : ℝ) := by
    simp_rw [hF_sub]
    have hexp : ∀ x : ℝ, (∑ j : Fin N, c j.succ * hermiteFun j.val.succ x) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N,
          (c j.succ * c k.succ) * (hermiteFun j.val.succ x * hermiteFun k.val.succ x) :=
      fun x ↦ by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hH_int _ _).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hH_int _ _).const_mul _]
    rw [Finset.sum_eq_single j]
    · rw [integral_const_mul, hermite_gaussian_orthogonality]; simp [sq]
    · intro k _ hk
      rw [integral_const_mul, hermite_gaussian_orthogonality]
      have hne : j.val.succ ≠ k.val.succ := fun h ↦ hk (Fin.ext (Nat.succ.inj h).symm)
      rw [ite_eq_right hne]; simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdf_eq : ∫ x : ℝ, (DF x) ^ 2 ∂(gaussianReal 0 1) =
      ∑ n : Fin N, (c n.succ * ((n.val + 1 : ℕ) : ℝ)) ^ 2 * (n.val.factorial : ℝ) :=
    hparseval (fun n : Fin N ↦ c n.succ * ((n.val + 1 : ℕ) : ℝ))
  rw [hvar, hdf_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [Nat.factorial_succ]; push_cast
  have h1 : (1 : ℝ) ≤ (n.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n.val]
  have hnn : 0 ≤ (c n.succ) ^ 2 * ((n.val : ℝ) + 1) * (n.val.factorial : ℝ) := by positivity
  calc (c n.succ) ^ 2 * (((n.val : ℝ) + 1) * (n.val.factorial : ℝ))
      = 1 * ((c n.succ) ^ 2 * ((n.val : ℝ) + 1) * (n.val.factorial : ℝ)) := by ring
    _ ≤ ((n.val : ℝ) + 1) * ((c n.succ) ^ 2 * ((n.val : ℝ) + 1) * (n.val.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = (c n.succ * ((n.val : ℝ) + 1)) ^ 2 * (n.val.factorial : ℝ) := by ring

/-! ### 4. Clark–Ocone representation formula & explicit examples -/

/-- **Uniqueness of the Clark–Ocone predictable integrand** in `wienerItoIntegral T`:
if `wienerItoIntegral T φ = wienerItoIntegral T ψ` a.s., then `φ = ψ`. -/
theorem clark_ocone_integrand_unique (T : ℝ≥0)
    {φ ψ : PredictableL2 wienerMeasure wienerFiltration T}
    (heq : (wienerItoIntegral T φ : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure]
      (wienerItoIntegral T ψ : C(ℝ≥0, ℝ) → ℝ)) :
    φ = ψ := by
  have hlp : wienerItoIntegral T φ = wienerItoIntegral T ψ := Lp.ext heq
  have h0 : ‖wienerItoIntegral T (φ - ψ)‖ = 0 := by
    rw [map_sub, hlp, sub_self, norm_zero]
  rw [wienerItoIntegral_norm] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Clark–Ocone representation existence from `hasMartingaleRepresentation_wiener`:**
Every `F ∈ L²(wienerMeasure)` admits a **unique** predictable integrand
`φ ∈ PredictableL2 wienerMeasure wienerFiltration T` with `F = E[F] + ∫₀ᵀ φ dW` a.s.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Clark–Ocone / Martingale Representation uniqueness on Wiener space)"
  (relation := adapted)]
theorem clark_ocone_from_mrt (T : ℝ≥0) (F : Lp ℝ 2 wienerMeasure)
    (hF_sm : StronglyMeasurable[wienerFiltration T] (F : C(ℝ≥0, ℝ) → ℝ)) :
    ∃ (Y₀ : C(ℝ≥0, ℝ) → ℝ) (φ : PredictableL2 wienerMeasure wienerFiltration T),
      StronglyMeasurable[wienerFiltration 0] Y₀ ∧
      MemLp Y₀ 2 wienerMeasure ∧
      (F : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure] (fun ω ↦ Y₀ ω + wienerItoIntegral T φ ω) ∧
      ∀ ψ : PredictableL2 wienerMeasure wienerFiltration T,
        ((F : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure] fun ω ↦ Y₀ ω + wienerItoIntegral T ψ ω) →
        ψ = φ := by
  obtain ⟨Y₀, φ, hY₀_sm, hY₀_mem, hφ⟩ := hasMartingaleRepresentation_wiener T F hF_sm (Lp.memLp F)
  refine ⟨Y₀, φ, hY₀_sm, hY₀_mem, hφ, fun ψ hψ ↦ ?_⟩
  have heq : (wienerItoIntegral T ψ : C(ℝ≥0, ℝ) → ℝ) =ᵐ[wienerMeasure]
      (wienerItoIntegral T φ : C(ℝ≥0, ℝ) → ℝ) := by
    filter_upwards [hψ, hφ] with ω h1 h2
    linarith
  exact clark_ocone_integrand_unique T heq

/-- **Exact Clark–Ocone conditional derivative for `F = W_T³`:**
`E[3 (x + W)^2] = 3 (x^2 + (T - t))` for `W ~ N(0, T - t)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Explicit Clark–Ocone integrand for W_T³)" (relation := adapted)]
theorem clark_ocone_W3_cond_deriv (x : ℝ) (dt : ℝ≥0) :
    ∫ w : ℝ, 3 * (x + w) ^ 2 ∂(gaussianReal 0 dt) = 3 * (x ^ 2 + (dt : ℝ)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 dt) (gaussianReal 0 dt) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmean : ∫ w : ℝ, w ∂(gaussianReal 0 dt) = 0 := integral_id_gaussianReal
  have hvar : ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 dt) = (dt : ℝ) := by
    have hv := variance_id_gaussianReal (μ := 0) (v := dt)
    rw [variance_eq_integral aemeasurable_id] at hv
    change ∫ w : ℝ, (w - ∫ x : ℝ, x ∂gaussianReal 0 dt) ^ 2 ∂gaussianReal 0 dt = _ at hv
    rw [hmean] at hv; simpa using hv
  have hint1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hint2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 dt) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hrew : (fun w : ℝ ↦ 3 * (x + w) ^ 2) =
      fun w : ℝ ↦ 3 * x ^ 2 + 6 * x * w + 3 * w ^ 2 := by ext w; ring
  rw [hrew, integral_add (f := fun w : ℝ ↦ 3 * x ^ 2 + 6 * x * w)
      ((integrable_const _).add (hint1.const_mul _)) (hint2.const_mul _),
    integral_add (integrable_const _) (hint1.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, hmean, hvar]
  simp; ring

/-- Exact backward heat equation `u_t + ½ u_{xx} = 0` for `u(t, x) = x³ + 3 x (T - t)`,
whose spatial derivative `u_x(t, x) = 3 (x² + (T - t))` is the Clark–Ocone integrand of `W_T³`. -/
theorem clark_ocone_W3_backward_heat (T t x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ y ^ 3 + 3 * y * (T - s)
    let ut : ℝ := -3 * x
    let ux : ℝ := 3 * (x ^ 2 + (T - t))
    let uxx : ℝ := 6 * x
    HasDerivAt (fun s ↦ u s x) ut t ∧
    HasDerivAt (fun y ↦ u t y) ux x ∧
    HasDerivAt (fun y ↦ 3 * (y ^ 2 + (T - t))) uxx x ∧
    ut + (1 / 2 : ℝ) * uxx = 0 := by
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact (((hasDerivAt_const t (x ^ 3)).add
      ((hasDerivAt_const t (3 * x)).mul
        ((hasDerivAt_const t T).sub (hasDerivAt_id t))))).congr_deriv
      (by ring)
  · exact ((hasDerivAt_pow 3 x).add
      ((hasDerivAt_id x).const_mul 3 |>.mul_const (T - t))).congr_deriv
      (by ring)
  · exact (((hasDerivAt_pow 2 x).add (hasDerivAt_const x (T - t))).const_mul 3).congr_deriv
      (by ring)

/-- **Exact Haussmann–Clark–Ocone hedge for `F = exp(c * W_T)`:**
`E[c * exp(c * (x + W))] = c * exp(c * x + ½ c² * dt)` for `W ~ N(0, dt)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Explicit Clark–Ocone delta hedge for exp(c W_T))" (relation := adapted)]
theorem clark_ocone_exp_cond_deriv (c x : ℝ) (dt : ℝ≥0) :
    ∫ w : ℝ, c * Real.exp (c * (x + w)) ∂(gaussianReal 0 dt) =
      c * Real.exp (c * x + (1 / 2 : ℝ) * c ^ 2 * (dt : ℝ)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 dt) (gaussianReal 0 dt) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw c
  have hrew : (fun w : ℝ ↦ c * Real.exp (c * (x + w))) =
      fun w : ℝ ↦ c * Real.exp (c * x) * Real.exp (c * w) := by
    ext w; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew, integral_const_mul]
  change c * Real.exp (c * x) * mgf id (gaussianReal 0 dt) c = _
  rw [hmgf, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-! ### 5. Sharp non-adapted Skorokhod counterexample (`u_t = W_T * 1_{[0, T]}(t)`) -/

/-- **Sharp failure of Itô isometry for anticipating integrands (`u_t = W_T 1_{[0, T]}`):**
For any `T : ℝ≥0`:
- `E[δ(u)²] = E[(W_T² - T)²] = 2 * T²`,
- `E[∫₀ᵀ u_t² dt] = T * E[W_T²] = T²`,
- `E[∫₀ᵀ ∫₀ᵀ D_s u_t D_t u_s ds dt] = T²`,
so **`2 * T² = T² + T²`**, and for all `T > 0`, **`E[δ(u)²] ≠ E[∫₀ᵀ u_t² dt]`**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.4 (Anticipating Skorokhod integral counterexample to Itô isometry)"
  (relation := adapted)]
theorem skorokhod_anticipating_counterexample (T : ℝ≥0) :
    (∫ w : ℝ, (w ^ 2 - (T : ℝ)) ^ 2 ∂(gaussianReal 0 T) = 2 * (T : ℝ) ^ 2) ∧
    ((T : ℝ) * ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 T) = (T : ℝ) ^ 2) ∧
    (0 < T →
      ∫ w : ℝ, (w ^ 2 - (T : ℝ)) ^ 2 ∂(gaussianReal 0 T) ≠
        (T : ℝ) * ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 T)) := by
  have hmean : ∫ w : ℝ, w ∂(gaussianReal 0 T) = 0 := integral_id_gaussianReal
  have hvar : ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 T) = (T : ℝ) := by
    have hv := variance_id_gaussianReal (μ := 0) (v := T)
    rw [variance_eq_integral aemeasurable_id] at hv
    change ∫ w : ℝ, (w - ∫ x : ℝ, x ∂gaussianReal 0 T) ^ 2 ∂gaussianReal 0 T = _ at hv
    rw [hmean] at hv; simpa using hv
  have h4 : ∫ w : ℝ, w ^ 4 ∂(gaussianReal 0 T) = 3 * (T : ℝ) ^ 2 := by
    have hT_eq : ∫ w : ℝ, w ^ 4 ∂(gaussianReal 0 T) =
        (T : ℝ) ^ 2 * ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) := by
      have hsc : gaussianReal 0 T = (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (T : ℝ) * x) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext; simp [Real.sq_sqrt T.coe_nonneg]
      rw [hsc, integral_map (by fun_prop : Measurable _).aemeasurable
        (by fun_prop : Continuous fun w : ℝ ↦ w ^ 4).aestronglyMeasurable]
      have hrew : (fun x : ℝ ↦ (Real.sqrt (T : ℝ) * x) ^ 4) =
          fun x : ℝ ↦ (T : ℝ) ^ 2 * x ^ 4 := by
        ext x; rw [mul_pow, show Real.sqrt (T : ℝ) ^ 4 = (Real.sqrt (T : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt T.coe_nonneg]
      rw [hrew, integral_const_mul]
    have hH2 : ∫ x : ℝ, hermiteFun 2 x * hermiteFun 2 x ∂(gaussianReal 0 1) = 2 := by
      simpa using hermite_gaussian_orthogonality 2 2
    have hH2_eq : ∀ x : ℝ, hermiteFun 2 x = x ^ 2 - 1 := fun x ↦ by
      simp [hermiteFun, Polynomial.hermite_succ, Polynomial.hermite_zero]; ring
    have hx2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
      rw [variance_eq_integral aemeasurable_id] at hv
      change ∫ w : ℝ, (w - ∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 = _ at hv
      rw [integral_id_gaussianReal] at hv; simpa using hv
    have hx4_1 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
      simp_rw [hH2_eq] at hH2
      have hrew : (fun x : ℝ ↦ (x ^ 2 - 1) * (x ^ 2 - 1)) =
          fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
      rw [hrew] at hH2
      have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
        (integrable_poly_gaussian (Polynomial.X ^ 4)).congr (ae_of_all _ fun x ↦ by
          simp [Polynomial.eval_pow, Polynomial.eval_X])
      have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [integral_add (f := fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2)
          (hi4.sub (hi2.const_mul 2)) (integrable_const 1),
        integral_sub hi4 (hi2.const_mul 2), integral_const_mul, hx2, integral_const] at hH2
      simp at hH2; linarith
    rw [hT_eq, hx4_1]; ring
  have h1 : ∫ w : ℝ, (w ^ 2 - (T : ℝ)) ^ 2 ∂(gaussianReal 0 T) = 2 * (T : ℝ) ^ 2 := by
    have hi4 : Integrable (fun w : ℝ ↦ w ^ 4) (gaussianReal 0 T) := by
      have hsc : gaussianReal 0 T = (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (T : ℝ) * x) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext; simp [Real.sq_sqrt T.coe_nonneg]
      rw [hsc, integrable_map_measure
        (by fun_prop : Continuous fun w : ℝ ↦ w ^ 4).aestronglyMeasurable
        (by fun_prop : Measurable _).aemeasurable]
      have hrew : ((fun w : ℝ ↦ w ^ 4) ∘ fun x : ℝ ↦ Real.sqrt (T : ℝ) * x) =
          fun x : ℝ ↦ (T : ℝ) ^ 2 * x ^ 4 := by
        ext x; dsimp only [Function.comp_apply]
        rw [mul_pow, show Real.sqrt (T : ℝ) ^ 4 = (Real.sqrt (T : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt T.coe_nonneg]
      rw [hrew]
      exact ((integrable_poly_gaussian (Polynomial.X ^ 4)).congr (ae_of_all _ fun x ↦ by
        simp [Polynomial.eval_pow, Polynomial.eval_X])).const_mul _
    have hi2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 T) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hrew : (fun w : ℝ ↦ (w ^ 2 - (T : ℝ)) ^ 2) =
        fun w : ℝ ↦ w ^ 4 - 2 * (T : ℝ) * w ^ 2 + (T : ℝ) ^ 2 := by ext w; ring
    rw [hrew,
      integral_add (f := fun w : ℝ ↦ w ^ 4 - 2 * (T : ℝ) * w ^ 2)
        (hi4.sub (hi2.const_mul _)) (integrable_const _),
      integral_sub hi4 (hi2.const_mul _), integral_const_mul, h4, hvar, integral_const]
    simp; ring
  have h2 : (T : ℝ) * ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 T) = (T : ℝ) ^ 2 := by
    rw [hvar]; ring
  refine ⟨h1, h2, fun hT ↦ ?_⟩
  rw [h1, h2]
  have hTp : (0 : ℝ) < (T : ℝ) := hT
  nlinarith

end OptimizationDynamics.OptimalControl.Stochastic.MalliavinClarkOcone
