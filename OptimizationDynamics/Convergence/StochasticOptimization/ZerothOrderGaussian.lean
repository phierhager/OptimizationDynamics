/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Algebra.Order.Chebyshev

/-!
# Isotropic random smoothing distributions on `ℝ^d`

Shared foundations for zeroth-order optimization on `Euc d := EuclideanSpace ℝ (Fin d)`:

* `smoothedObj`, `smoothedGrad`, `zoForwardEst`, `zoTwoPointEst`: the smoothed objective and
  gradient together with the forward and central two-point finite-difference estimators.
* `IsotropicSmoothing`: symmetric isotropic probability measures on `ℝ^d` with explicit moment
  bounds `M₃`, `M₄`, `M₆`, and `C₂` up to order 6.
* `isotropicSmoothing_of_scaled_sphere`: sharp constants `M₃ = d √d`, `M₄ = d²`, `M₆ = d³`,
  `C₂ = d` for any symmetric isotropic law on `√d · S^{d-1}`.
* `stdGaussianVec`: the standard Gaussian `𝒩(0, I_d)` on `Euc d`, proved via 1D Gaussian
  integration by parts (`gaussianReal_ibp_of_hasDerivAt`) to satisfy `IsotropicSmoothing` with
  exact constants `M₃ = d √(d + 2)`, `M₄ = d (d + 2)`, `M₆ = d (d + 2) (d + 4)`, `C₂ = d + 2`.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace OptimizationDynamics.StochasticOptimization

/-- Euclidean space `ℝ^d` used for derivative-free random smoothing. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Smoothing operators and finite-difference estimators -/

/-- The `μ`-smoothed objective `f_μ(x) = ∫ u, f (x + μ • u) ∂ν`. -/
@[expose]
def smoothedObj {d : ℕ} (ν : Measure (Euc d)) (f : Euc d → ℝ) (μ : ℝ) (x : Euc d) : ℝ :=
  ∫ u, f (x + μ • u) ∂ν

/-- The smoothed gradient `∫ u, F (x + μ • u) ∂ν`. -/
@[expose]
def smoothedGrad {d : ℕ} (ν : Measure (Euc d)) (F : Euc d → Euc d) (μ : ℝ) (x : Euc d) : Euc d :=
  ∫ u, F (x + μ • u) ∂ν

/-- Forward finite-difference zeroth-order gradient estimator `((f(x + μu) - f(x)) / μ) • u`. -/
@[expose]
def zoForwardEst {d : ℕ} (f : Euc d → ℝ) (μ : ℝ) (x u : Euc d) : Euc d :=
  ((f (x + μ • u) - f x) / μ) • u

/-- Central two-point zeroth-order gradient estimator
`((f(x + μu) - f(x - μu)) / (2μ)) • u`. -/
@[expose]
def zoTwoPointEst {d : ℕ} (f : Euc d → ℝ) (μ : ℝ) (x u : Euc d) : Euc d :=
  ((f (x + μ • u) - f (x - μ • u)) / (2 * μ)) • u

/-! ### 2. Isotropic smoothing distributions -/

/-- A symmetric isotropic probability measure on `ℝ^d` with explicit moment bounds up to order 6.
The standard Gaussian `𝒩(0, I_d)` satisfies this with `M₃ = d √(d + 2)`, `M₄ = d (d + 2)`,
`M₆ = d (d + 2) (d + 4)`, and `C₂ = d + 2`; a uniform distribution on the scaled sphere
`√d · S^{d-1}` satisfies it with `M₃ = d √d`, `M₄ = d²`, `M₆ = d³`, and `C₂ = d`. -/
structure IsotropicSmoothing {d : ℕ} (ν : Measure (Euc d)) (M₃ M₄ M₆ C₂ : ℝ) : Prop where
  /-- `ν` is a probability measure. -/
  isProbability : IsProbabilityMeasure ν
  /-- `ν` is centrally symmetric (`u` and `-u` have the same law). -/
  symm : ν.map Neg.neg = ν
  /-- `‖u‖` lies in `L⁶(ν)`. -/
  memLp_six : MemLp (fun u : Euc d ↦ ‖u‖) 6 ν
  /-- Isotropic covariance `E[u uᵀ] = I_d`. -/
  integral_inner_mul_inner : ∀ x y : Euc d, ∫ u, ⟪x, u⟫_ℝ * ⟪y, u⟫_ℝ ∂ν = ⟪x, y⟫_ℝ
  /-- Exact second moment `E[‖u‖²] = d`. -/
  integral_norm_sq : ∫ u, ‖u‖ ^ 2 ∂ν = (d : ℝ)
  /-- Nonnegativity of `M₃`. -/
  hM₃ : 0 ≤ M₃
  /-- Third-moment bound `E[‖u‖³] ≤ M₃`. -/
  integral_norm_cube_le : ∫ u, ‖u‖ ^ 3 ∂ν ≤ M₃
  /-- Nonnegativity of `M₄`. -/
  hM₄ : 0 ≤ M₄
  /-- Fourth-moment bound `E[‖u‖⁴] ≤ M₄`. -/
  integral_norm_four_le : ∫ u, ‖u‖ ^ 4 ∂ν ≤ M₄
  /-- Nonnegativity of `M₆`. -/
  hM₆ : 0 ≤ M₆
  /-- Sixth-moment bound `E[‖u‖⁶] ≤ M₆`. -/
  integral_norm_six_le : ∫ u, ‖u‖ ^ 6 ∂ν ≤ M₆
  /-- Nonnegativity of `C₂`. -/
  hC₂ : 0 ≤ C₂
  /-- Weighted covariance bound `E[⟪g, u⟫² ‖u‖²] ≤ C₂ ‖g‖²`. -/
  integral_inner_sq_norm_sq_le : ∀ g : Euc d, ∫ u, ⟪g, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ∂ν ≤ C₂ * ‖g‖ ^ 2

attribute [nolint provenance taxonomy]
  IsotropicSmoothing.isProbability IsotropicSmoothing.symm IsotropicSmoothing.memLp_six
  IsotropicSmoothing.integral_inner_mul_inner IsotropicSmoothing.integral_norm_sq
  IsotropicSmoothing.hM₃ IsotropicSmoothing.integral_norm_cube_le
  IsotropicSmoothing.hM₄ IsotropicSmoothing.integral_norm_four_le
  IsotropicSmoothing.hM₆ IsotropicSmoothing.integral_norm_six_le
  IsotropicSmoothing.hC₂ IsotropicSmoothing.integral_inner_sq_norm_sq_le

/-- Moment integrability for `‖u‖^k` (`k ≤ 6`) from `MemLp ‖·‖ 6 ν`. -/
@[nolint provenance taxonomy]
theorem integrable_norm_pow_of_six {d : ℕ} {ν : Measure (Euc d)} [IsProbabilityMeasure ν]
    (h6 : MemLp (fun u : Euc d ↦ ‖u‖) 6 ν) (k : ℕ) (hk : k ≤ 6) :
    Integrable (fun u : Euc d ↦ ‖u‖ ^ k) ν := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk_mem : MemLp (fun u : Euc d ↦ ‖u‖) (k : ℝ≥0∞) ν :=
      h6.mono_exponent (by exact_mod_cast hk)
    simpa using hk_mem.integrable_norm_pow hk0

/-- Centered first directional moment for a symmetric isotropic smoothing distribution. -/
@[nolint provenance taxonomy]
theorem integral_inner_eq_zero_of_symm {d : ℕ} {ν : Measure (Euc d)}
    (hsymm : ν.map Neg.neg = ν) {x : Euc d} :
    ∫ u, ⟪x, u⟫_ℝ ∂ν = 0 := by
  have hneg : ∫ u, ⟪x, u⟫_ℝ ∂ν = -∫ u, ⟪x, u⟫_ℝ ∂ν := by
    calc ∫ u, ⟪x, u⟫_ℝ ∂ν
        = ∫ u, ⟪x, u⟫_ℝ ∂(ν.map Neg.neg) := by rw [hsymm]
      _ = ∫ u, ⟪x, -u⟫_ℝ ∂ν := by
          rw [integral_map continuous_neg.measurable.aemeasurable
            (continuous_const.inner continuous_id).aestronglyMeasurable]
      _ = -∫ u, ⟪x, u⟫_ℝ ∂ν := by simp [inner_neg_right, integral_neg]
  linarith

/-- Centered vector mean for a symmetric smoothing distribution. -/
@[nolint provenance taxonomy]
theorem integral_vec_eq_zero_of_symm {d : ℕ} {ν : Measure (Euc d)}
    (hsymm : ν.map Neg.neg = ν) :
    ∫ u, u ∂ν = (0 : Euc d) := by
  have hneg : ∫ u, u ∂ν = -∫ u, u ∂ν := by
    calc ∫ u, u ∂ν
        = ∫ u, id u ∂(ν.map Neg.neg) := by rw [hsymm]; rfl
      _ = ∫ u, -u ∂ν := by
          rw [integral_map continuous_neg.measurable.aemeasurable aestronglyMeasurable_id]
          rfl
      _ = -∫ u, u ∂ν := integral_neg _
  have h2 : (2 : ℝ) • ∫ u, u ∂ν = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Covariance reproduction identity `∫ ⟪g, u⟫ • u ∂ν = g`. -/
@[nolint provenance taxonomy]
theorem integral_inner_smul_eq {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂) (g : Euc d) :
    ∫ u, ⟪g, u⟫_ℝ • u ∂ν = g := by
  have := hν.isProbability
  have hint : Integrable (fun u : Euc d ↦ ⟪g, u⟫_ℝ • u) ν := by
    refine ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul ‖g‖).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    calc |⟪g, u⟫_ℝ| * ‖u‖ ≤ (‖g‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g u) (norm_nonneg u)
      _ = ‖g‖ * (‖u‖ * ‖u‖) := by ring
  refine ext_inner_left ℝ fun y ↦ ?_
  calc ⟪y, ∫ u, ⟪g, u⟫_ℝ • u ∂ν⟫_ℝ
      = ∫ u, innerSL ℝ y (⟪g, u⟫_ℝ • u) ∂ν :=
          ((innerSL ℝ y).integral_comp_comm hint).symm
    _ = ∫ u, ⟪g, u⟫_ℝ * ⟪y, u⟫_ℝ ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          change ⟪y, ⟪g, u⟫_ℝ • u⟫_ℝ = ⟪g, u⟫_ℝ * ⟪y, u⟫_ℝ
          exact real_inner_smul_right y u ⟪g, u⟫_ℝ
    _ = ⟪g, y⟫_ℝ := hν.integral_inner_mul_inner g y
    _ = ⟪y, g⟫_ℝ := real_inner_comm y g

/-- Any symmetric isotropic probability measure supported on the scaled sphere `√d · S^{d-1}`
satisfies `IsotropicSmoothing` with the sharper constants `M₃ = d √d`, `M₄ = d²`, `M₆ = d³`,
and `C₂ = d`. -/
@[nolint provenance taxonomy]
theorem isotropicSmoothing_of_scaled_sphere {d : ℕ} {ν : Measure (Euc d)}
    [IsProbabilityMeasure ν] (hsymm : ν.map Neg.neg = ν)
    (hcov : ∀ x y : Euc d, ∫ u, ⟪x, u⟫_ℝ * ⟪y, u⟫_ℝ ∂ν = ⟪x, y⟫_ℝ)
    (hsphere : ∀ᵐ u ∂ν, ‖u‖ = Real.sqrt (d : ℝ)) :
    IsotropicSmoothing ν ((d : ℝ) * Real.sqrt (d : ℝ)) ((d : ℝ) ^ 2) ((d : ℝ) ^ 3) (d : ℝ) := by
  have hmem6 : MemLp (fun u : Euc d ↦ ‖u‖) 6 ν :=
    (memLp_const (Real.sqrt (d : ℝ))).ae_eq (hsphere.mono fun u hu ↦ hu.symm)
  have hpow_ae (k : ℕ) : (fun u : Euc d ↦ ‖u‖ ^ k) =ᵐ[ν] fun _ ↦ (Real.sqrt (d : ℝ)) ^ k :=
    hsphere.mono fun u hu ↦ by change ‖u‖ ^ k = _; rw [hu]
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  refine
    { isProbability := inferInstance
      symm := hsymm
      memLp_six := hmem6
      integral_inner_mul_inner := hcov
      integral_norm_sq := by
        rw [integral_congr_ae (hpow_ae 2), hsq, integral_const, probReal_univ, one_smul]
      hM₃ := by positivity
      integral_norm_cube_le := by
        rw [integral_congr_ae (hpow_ae 3), show Real.sqrt (d : ℝ) ^ 3 =
          Real.sqrt (d : ℝ) ^ 2 * Real.sqrt (d : ℝ) by ring, hsq,
          integral_const, probReal_univ, one_smul]
      hM₄ := by positivity
      integral_norm_four_le := by
        rw [integral_congr_ae (hpow_ae 4), show Real.sqrt (d : ℝ) ^ 4 =
          (Real.sqrt (d : ℝ) ^ 2) ^ 2 by ring, hsq, integral_const, probReal_univ, one_smul]
      hM₆ := by positivity
      integral_norm_six_le := by
        rw [integral_congr_ae (hpow_ae 6), show Real.sqrt (d : ℝ) ^ 6 =
          (Real.sqrt (d : ℝ) ^ 2) ^ 3 by ring, hsq, integral_const, probReal_univ, one_smul]
      hC₂ := by positivity
      integral_inner_sq_norm_sq_le := fun g ↦ ?_ }
  have hae : (fun u : Euc d ↦ ⟪g, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) =ᵐ[ν]
      fun u ↦ (d : ℝ) * (⟪g, u⟫_ℝ * ⟪g, u⟫_ℝ) :=
    hsphere.mono fun u hu ↦ by change ⟪g, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 = _; rw [hu, hsq]; ring
  rw [integral_congr_ae hae, integral_const_mul, hcov g g, real_inner_self_eq_norm_sq]

/-! ### 3. Standard Gaussian measure on `ℝ^d` and 1D integration by parts -/

/-- Standard `d`-dimensional Gaussian probability measure `𝒩(0, I_d)` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def stdGaussianVec (d : ℕ) : Measure (Euc d) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)

/-- Continuity of `WithLp.toLp 2 : (Fin d → ℝ) → Euc d`. -/
@[nolint provenance taxonomy]
theorem continuous_toLp_euc (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous

/-- Measurability of `WithLp.toLp 2 : (Fin d → ℝ) → Euc d`. -/
@[nolint provenance taxonomy]
theorem measurable_toLp_euc (d : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) :=
  (continuous_toLp_euc d).measurable

/-- `stdGaussianVec d` is a probability measure. -/
@[nolint provenance taxonomy]
instance stdGaussianVec_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianVec d) := by
  unfold stdGaussianVec
  exact (Measure.isProbabilityMeasure_map_iff (measurable_toLp_euc d).aemeasurable).mpr
    inferInstance

private lemma gaussianReal_symm : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

private lemma gaussianReal_integrable_abs_pow (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) (gaussianReal 0 1) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow hk0

private lemma gaussianReal_integrable_pow (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  refine (gaussianReal_integrable_abs_pow k).mono'
    (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- 1D standard Gaussian integration by parts (Stein's lemma) for smooth functions with
polynomial growth: `∫ t, g' t ∂γ₁ = ∫ t, t * g t ∂γ₁`. -/
@[nolint provenance taxonomy]
theorem gaussianReal_ibp_of_hasDerivAt {g g' : ℝ → ℝ} {C : ℝ} {p : ℕ}
    (_hC : 0 ≤ C)
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg'_cont : Continuous g')
    (hg_bnd : ∀ t : ℝ, |g t| ≤ C * (1 + |t| ^ p))
    (hg'_bnd : ∀ t : ℝ, |g' t| ≤ C * (1 + |t| ^ p)) :
    ∫ t : ℝ, g' t ∂(gaussianReal 0 1) = ∫ t : ℝ, t * g t ∂(gaussianReal 0 1) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hφ_eq (t : ℝ) : φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [φ, gaussianPDFReal]
  have hφ_cont : Continuous φ := by
    rw [show φ = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) from
      funext hφ_eq]
    fun_prop
  have hφ_nn (t : ℝ) : 0 ≤ φ t := by rw [hφ_eq]; positivity
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hφ_deriv (t : ℝ) : HasDerivAt φ (-t * φ t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    rw [show φ = fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) from
      funext hφ_eq]
    convert h2 using 1; ring
  have hprod_deriv (t : ℝ) : HasDerivAt (fun s ↦ g s * φ s) (g' t * φ t - t * g t * φ t) t := by
    convert (hg t).mul (hφ_deriv t) using 1; ring
  have h_int_eq (h : ℝ → ℝ) :
      ∫ t, h t ∂(gaussianReal 0 1) = ∫ t, h t * φ t ∂volume := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [smul_eq_mul, toReal_gaussianPDF, φ]; ring)
  have h_poly_int (k : ℕ) : Integrable (fun t : ℝ ↦ |t| ^ k * φ t) volume := by
    have h := gaussianReal_integrable_abs_pow k
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    exact h.congr (ae_of_all _ fun t ↦ by simp [toReal_gaussianPDF, φ])
  have h_int_g' : Integrable (fun t : ℝ ↦ g' t * φ t) volume := by
    have hdom := ((h_poly_int 0).add (h_poly_int p)).const_mul C
    refine hdom.mono' (hg'_cont.mul hφ_cont).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t)]
    change |g' t| * φ t ≤ C * (|t| ^ 0 * φ t + |t| ^ p * φ t)
    rw [pow_zero]
    linarith [mul_le_mul_of_nonneg_right (hg'_bnd t) (hφ_nn t)]
  have h_int_tg : Integrable (fun t : ℝ ↦ t * g t * φ t) volume := by
    have hdom := ((h_poly_int 1).add (h_poly_int (p + 1))).const_mul C
    refine hdom.mono' ((continuous_id.mul hg_cont).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ_nn t)]
    change |t| * |g t| * φ t ≤ C * (|t| ^ 1 * φ t + |t| ^ (p + 1) * φ t)
    rw [pow_one, pow_succ']
    linarith [mul_le_mul_of_nonneg_right (hg_bnd t) (mul_nonneg (abs_nonneg t) (hφ_nn t))]
  have h_tendsto_abs (k : ℕ) :
      Tendsto (fun s : ℝ ↦ s ^ k * Real.exp (-(s ^ 2) / 2)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hpos : 0 ≤ s ^ k * Real.exp (-(s ^ 2) / 2) := by positivity
    rw [Real.norm_of_nonneg hpos]
    have hle : -(s ^ 2) / 2 ≤ -s := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
  have h_tendsto_zero (l : Filter ℝ) (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) :
      Tendsto (fun t : ℝ ↦ g t * φ t) l (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦ C * (Real.sqrt (2 * Real.pi))⁻¹ *
        (|t| ^ 0 * Real.exp (-(|t| ^ 2) / 2) + |t| ^ p * Real.exp (-(|t| ^ 2) / 2))) l (𝓝 0) := by
      have ht0 := (h_tendsto_abs 0).comp hl
      have htp := (h_tendsto_abs p).comp hl
      simpa using ((ht0.add htp).const_mul (C * (Real.sqrt (2 * Real.pi))⁻¹))
    refine squeeze_zero_norm (fun t ↦ ?_) hdom
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t), hφ_eq, sq_abs]
    have h := mul_le_mul_of_nonneg_right (hg_bnd t)
      (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
    simp only [pow_zero]; linarith
  have hzero : ∫ t : ℝ, (g' t * φ t - t * g t * φ t) ∂volume = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hprod_deriv (h_int_g'.sub h_int_tg)
      (h_tendsto_zero atBot (by
        refine tendsto_neg_atBot_atTop.congr' ?_
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        exact (abs_of_nonpos ht).symm))
      (h_tendsto_zero atTop (by
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (abs_of_nonneg ht).symm))
    simpa using h
  rw [h_int_eq g', h_int_eq (fun t ↦ t * g t)]
  rw [integral_sub h_int_g' h_int_tg] at hzero
  linarith

private lemma gaussianReal_moment_two : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := gaussianReal_ibp_of_hasDerivAt (g := fun t ↦ t) (g' := fun _ ↦ 1) (C := 1) (p := 1)
    zero_le_one (fun t ↦ hasDerivAt_id t) continuous_const
    (fun t ↦ by simp) (fun t ↦ by simp)
  simpa [pow_two] using h.symm

private lemma gaussianReal_moment_four : ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := gaussianReal_ibp_of_hasDerivAt (g := fun t ↦ t ^ 3) (g' := fun t ↦ 3 * t ^ 2)
    (C := 3) (p := 3) (by norm_num)
    (fun t ↦ by simpa using hasDerivAt_pow 3 t) (by fun_prop)
    (fun t ↦ by rw [abs_pow]; nlinarith [pow_nonneg (abs_nonneg t) 3])
    (fun t ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
      have : |t| ^ 2 ≤ 1 + |t| ^ 3 := by
        by_cases h1 : |t| ≤ 1
        · nlinarith [sq_nonneg |t|, pow_nonneg (abs_nonneg t) 3]
        · push Not at h1; nlinarith [sq_nonneg |t|]
      linarith)
  have h4 : ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = ∫ t : ℝ, 3 * t ^ 2 ∂(gaussianReal 0 1) := by
    rw [show (fun t : ℝ ↦ t ^ 4) = fun t ↦ t * t ^ 3 from funext fun t ↦ by ring]
    exact h.symm
  rw [h4, integral_const_mul, gaussianReal_moment_two, mul_one]

private lemma gaussianReal_moment_six : ∫ t : ℝ, t ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h := gaussianReal_ibp_of_hasDerivAt (g := fun t ↦ t ^ 5) (g' := fun t ↦ 5 * t ^ 4)
    (C := 5) (p := 5) (by norm_num)
    (fun t ↦ by simpa using hasDerivAt_pow 5 t) (by fun_prop)
    (fun t ↦ by rw [abs_pow]; nlinarith [pow_nonneg (abs_nonneg t) 5])
    (fun t ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_pow]
      have : |t| ^ 4 ≤ 1 + |t| ^ 5 := by
        by_cases h1 : |t| ≤ 1
        · have := pow_le_one₀ (abs_nonneg t) h1 (n := 4)
          linarith [pow_nonneg (abs_nonneg t) 5]
        · push Not at h1; nlinarith [pow_nonneg (abs_nonneg t) 4]
      linarith)
  have h6 : ∫ t : ℝ, t ^ 6 ∂(gaussianReal 0 1) = ∫ t : ℝ, 5 * t ^ 4 ∂(gaussianReal 0 1) := by
    rw [show (fun t : ℝ ↦ t ^ 6) = fun t ↦ t * t ^ 5 from funext fun t ↦ by ring]
    exact h.symm
  rw [h6, integral_const_mul, gaussianReal_moment_four]; norm_num

private lemma gaussianReal_moment_odd (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  have hneg : ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) =
      -∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
    calc ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1)
        = ∫ t : ℝ, t ^ (2 * k + 1) ∂((gaussianReal 0 1).map Neg.neg) := by
            rw [gaussianReal_symm]
      _ = ∫ t : ℝ, (-t) ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
            rw [integral_map continuous_neg.measurable.aemeasurable
              (continuous_pow _).aestronglyMeasurable]
      _ = -∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
            simp [Odd.neg_pow ⟨k, rfl⟩, integral_neg]
  linarith

private lemma stdGaussianPi_integral_monomial {d : ℕ} (a : Fin d → ℕ) :
    ∫ u : Fin d → ℝ, (∏ m : Fin d, u m ^ a m) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1) :=
  integral_fintype_prod_eq_prod (fun m t ↦ t ^ a m)

private lemma stdGaussianPi_integrable_monomial {d : ℕ} (a : Fin d → ℕ) :
    Integrable (fun u : Fin d → ℝ ↦ ∏ m : Fin d, u m ^ a m)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  Integrable.fintype_prod (fun m ↦ gaussianReal_integrable_pow (a m))

private lemma stdGaussianPi_integral_pair {d : ℕ} (i j : Fin d) :
    ∫ u : Fin d → ℝ, u i * u j ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  let a : Fin d → ℕ := fun m ↦ (if m = i then 1 else 0) + (if m = j then 1 else 0)
  have hprod (u : Fin d → ℝ) : u i * u j = ∏ m : Fin d, u m ^ a m := by
    simp only [a, pow_add, prod_mul_distrib]; congr 1 <;> simp
  simp_rw [hprod, stdGaussianPi_integral_monomial]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    refine prod_eq_one fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi; simp [a, gaussianReal_moment_two]
    · simp [a, hmi]
  · rw [ite_eq_right hij]
    refine prod_eq_zero (mem_univ i) ?_
    simp [a, hij]

private lemma stdGaussianPi_integral_pair_sq {d : ℕ} (i j : Fin d) :
    ∫ u : Fin d → ℝ, u i ^ 2 * u j ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if i = j then 3 else 1 := by
  let a : Fin d → ℕ := fun m ↦ (if m = i then 2 else 0) + (if m = j then 2 else 0)
  have hprod (u : Fin d → ℝ) : u i ^ 2 * u j ^ 2 = ∏ m : Fin d, u m ^ a m := by
    simp only [a, pow_add, prod_mul_distrib]; congr 1 <;> simp
  simp_rw [hprod, stdGaussianPi_integral_monomial]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
        = ∫ t : ℝ, t ^ a i ∂(gaussianReal 0 1) :=
          prod_eq_single i (fun m _ hmi ↦ by simp [a, hmi]) (fun h ↦ (h (mem_univ i)).elim)
      _ = 3 := by simp [a, gaussianReal_moment_four]
  · rw [ite_eq_right hij]
    refine prod_eq_one fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi; simp [a, hij, gaussianReal_moment_two]
    · by_cases hmj : m = j
      · subst hmj; simp [a, hmi, gaussianReal_moment_two]
      · simp [a, hmi, hmj]

private lemma stdGaussianPi_integral_pair_mul_sq {d : ℕ} (i j k : Fin d) :
    ∫ u : Fin d → ℝ, u i * u j * u k ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if i = j then (if i = k then 3 else 1) else 0 := by
  let a : Fin d → ℕ := fun m ↦
    (if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 2 else 0)
  have hprod (u : Fin d → ℝ) : u i * u j * u k ^ 2 = ∏ m : Fin d, u m ^ a m := by
    simp only [a, pow_add, prod_mul_distrib]
    congr 1; · congr 1 <;> simp
    · simp
  simp_rw [hprod, stdGaussianPi_integral_monomial]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl]
      calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
          = ∫ t : ℝ, t ^ a i ∂(gaussianReal 0 1) :=
            prod_eq_single i (fun m _ hmi ↦ by simp [a, hmi]) (fun h ↦ (h (mem_univ i)).elim)
        _ = 3 := by simp [a, gaussianReal_moment_four]
    · rw [ite_eq_right hik]
      refine prod_eq_one fun m _ ↦ ?_
      by_cases hmi : m = i
      · subst hmi; simp [a, hik, gaussianReal_moment_two]
      · by_cases hmk : m = k
        · subst hmk; simp [a, hmi, gaussianReal_moment_two]
        · simp [a, hmi, hmk]
  · rw [ite_eq_right hij]
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hik : i = k
    · subst hik
      simp [a, hij, show ∫ t : ℝ, t ^ 3 ∂(gaussianReal 0 1) = 0 from by
        simpa using gaussianReal_moment_odd 1]
    · simp [a, hij, hik]

private lemma stdGaussianPi_integral_triple_sq {d : ℕ} (i j k : Fin d) :
    ∫ u : Fin d → ℝ, u i ^ 2 * u j ^ 2 * u k ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if i = j then (if i = k then 15 else 3)
      else (if i = k then 3 else if j = k then 3 else 1) := by
  let a : Fin d → ℕ := fun m ↦
    (if m = i then 2 else 0) + (if m = j then 2 else 0) + (if m = k then 2 else 0)
  have hprod (u : Fin d → ℝ) : u i ^ 2 * u j ^ 2 * u k ^ 2 = ∏ m : Fin d, u m ^ a m := by
    simp only [a, pow_add, prod_mul_distrib]
    congr 1; · congr 1 <;> simp
    · simp
  simp_rw [hprod, stdGaussianPi_integral_monomial]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl]
      calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
          = ∫ t : ℝ, t ^ a i ∂(gaussianReal 0 1) :=
            prod_eq_single i (fun m _ hmi ↦ by simp [a, hmi]) (fun h ↦ (h (mem_univ i)).elim)
        _ = 15 := by simp [a, gaussianReal_moment_six]
    · rw [ite_eq_right hik]
      calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
          = ∫ t : ℝ, t ^ a i ∂(gaussianReal 0 1) :=
            prod_eq_single i (fun m _ hmi ↦ by
              by_cases hmk : m = k
              · subst hmk; simp [a, hmi, gaussianReal_moment_two]
              · simp [a, hmi, hmk]) (fun h ↦ (h (mem_univ i)).elim)
        _ = 3 := by simp [a, hik, gaussianReal_moment_four]
  · rw [ite_eq_right hij]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl]
      calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
          = ∫ t : ℝ, t ^ a i ∂(gaussianReal 0 1) :=
            prod_eq_single i (fun m _ hmi ↦ by
              by_cases hmj : m = j
              · subst hmj; simp [a, hmi, gaussianReal_moment_two]
              · simp [a, hmi, hmj]) (fun h ↦ (h (mem_univ i)).elim)
        _ = 3 := by simp [a, hij, gaussianReal_moment_four]
    · rw [ite_eq_right hik]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl]
        calc ∏ m : Fin d, ∫ t : ℝ, t ^ a m ∂(gaussianReal 0 1)
            = ∫ t : ℝ, t ^ a j ∂(gaussianReal 0 1) :=
              prod_eq_single j (fun m _ hmj ↦ by
                by_cases hmi : m = i
                · subst hmi; simp [a, hmj, gaussianReal_moment_two]
                · simp [a, hmi, hmj]) (fun h ↦ (h (mem_univ j)).elim)
          _ = 3 := by simp [a, Ne.symm hij, gaussianReal_moment_four]
      · rw [ite_eq_right hjk]
        refine prod_eq_one fun m _ ↦ ?_
        by_cases hmi : m = i
        · subst hmi; simp [a, hij, hik, gaussianReal_moment_two]
        · by_cases hmj : m = j
          · subst hmj; simp [a, hmi, hjk, gaussianReal_moment_two]
          · by_cases hmk : m = k
            · subst hmk; simp [a, hmi, hmj, gaussianReal_moment_two]
            · simp [a, hmi, hmj, hmk]

private lemma euc_norm_sq_eq_sum {d : ℕ} (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
  simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma euc_inner_eq_sum {d : ℕ} (x : Euc d) (u : Fin d → ℝ) :
    ⟪x, WithLp.toLp 2 u⟫_ℝ = ∑ i : Fin d, x i * u i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma stdGaussianPi_integrable_norm_sq_pow {d : ℕ} (k : ℕ) :
    Integrable (fun u : Fin d → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ (2 * (k + 1)))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have h1 (u : Fin d → ℝ) :
      ‖WithLp.toLp 2 u‖ ^ (2 * (k + 1)) = (∑ i : Fin d, u i ^ 2) ^ (k + 1) := by
    rw [pow_mul, euc_norm_sq_eq_sum]
  simp_rw [h1]
  have hdom (u : Fin d → ℝ) :
      (∑ i : Fin d, u i ^ 2) ^ (k + 1) ≤ (d : ℝ) ^ k * ∑ i : Fin d, (u i ^ 2) ^ (k + 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun i ↦ u i ^ 2)
      (fun i _ ↦ sq_nonneg (u i)) k
    rwa [card_univ, Fintype.card_fin] at h
  have hi_term (i : Fin d) :
      Integrable (fun u : Fin d → ℝ ↦ (u i ^ 2) ^ (k + 1))
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have : (fun u : Fin d → ℝ ↦ (u i ^ 2) ^ (k + 1)) =
        fun u ↦ ∏ m : Fin d, u m ^ (if m = i then 2 * (k + 1) else 0) := funext fun u ↦ by
      rw [← pow_mul]; simp
    rw [this]; exact stdGaussianPi_integrable_monomial _
  have hcont : Continuous (fun u : Fin d → ℝ ↦ (∑ i : Fin d, u i ^ 2) ^ (k + 1)) :=
    (continuous_finsetSum univ fun i _ ↦ (continuous_apply i).pow 2).pow (k + 1)
  refine ((integrable_finsetSum univ fun i _ ↦ hi_term i).const_mul ((d : ℝ) ^ k)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (k + 1))]
  exact hdom u

private lemma stdGaussianPi_integral_norm_sq (d : ℕ) :
    ∫ u : Fin d → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (d : ℝ) := by
  have hi (i : Fin d) : Integrable (fun u : Fin d → ℝ ↦ u i ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have : (fun u : Fin d → ℝ ↦ u i ^ 2) = fun u ↦ ∏ m : Fin d, u m ^ (if m = i then 2 else 0) :=
      funext fun u ↦ by simp
    rw [this]; exact stdGaussianPi_integrable_monomial _
  simp_rw [euc_norm_sq_eq_sum]
  rw [integral_finsetSum univ fun i _ ↦ hi i]
  have h1 (i : Fin d) :
      ∫ u : Fin d → ℝ, u i ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 := by
    simpa [pow_two] using stdGaussianPi_integral_pair i i
  simp [h1]

private lemma stdGaussianPi_integral_norm_four (d : ℕ) :
    ∫ u : Fin d → ℝ, ‖WithLp.toLp 2 u‖ ^ 4 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (d : ℝ) * ((d : ℝ) + 2) := by
  have hi (i j : Fin d) : Integrable (fun u : Fin d → ℝ ↦ u i ^ 2 * u j ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    let a : Fin d → ℕ := fun m ↦ (if m = i then 2 else 0) + (if m = j then 2 else 0)
    have : (fun u : Fin d → ℝ ↦ u i ^ 2 * u j ^ 2) = fun u ↦ ∏ m : Fin d, u m ^ a m :=
      funext fun u ↦ by simp only [a, pow_add, prod_mul_distrib]; congr 1 <;> simp
    rw [this]; exact stdGaussianPi_integrable_monomial a
  have hrew (u : Fin d → ℝ) : ‖WithLp.toLp 2 u‖ ^ 4 =
      ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * u j ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, euc_norm_sq_eq_sum, sq, sum_mul]
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]
  simp_rw [hrew]
  rw [integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hi i j]
  have hinner (i : Fin d) :
      ∫ u : Fin d → ℝ, ∑ j : Fin d, u i ^ 2 * u j ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = (d : ℝ) + 2 := by
    rw [integral_finsetSum univ fun j _ ↦ hi i j]
    simp_rw [stdGaussianPi_integral_pair_sq]
    have hsplit : ∑ j : Fin d, (if i = j then (3 : ℝ) else 1) =
        ∑ j : Fin d, ((1 : ℝ) + if i = j then 2 else 0) :=
      sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num
    rw [hsplit, sum_add_distrib]; simp
  simp [hinner]; ring

private lemma stdGaussianPi_integral_norm_six (d : ℕ) :
    ∫ u : Fin d → ℝ, ‖WithLp.toLp 2 u‖ ^ 6 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) := by
  have hi (i j k : Fin d) : Integrable (fun u : Fin d → ℝ ↦ u i ^ 2 * u j ^ 2 * u k ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    let a : Fin d → ℕ := fun m ↦
      (if m = i then 2 else 0) + (if m = j then 2 else 0) + (if m = k then 2 else 0)
    have : (fun u : Fin d → ℝ ↦ u i ^ 2 * u j ^ 2 * u k ^ 2) = fun u ↦ ∏ m : Fin d, u m ^ a m :=
      funext fun u ↦ by
        simp only [a, pow_add, prod_mul_distrib]
        congr 1; · congr 1 <;> simp
        · simp
    rw [this]; exact stdGaussianPi_integrable_monomial a
  have hrew (u : Fin d → ℝ) : ‖WithLp.toLp 2 u‖ ^ 6 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i ^ 2 * u j ^ 2 * u k ^ 2 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, euc_norm_sq_eq_sum,
      show (∑ i : Fin d, u i ^ 2) ^ 3 =
        (∑ i : Fin d, u i ^ 2) * ((∑ j : Fin d, u j ^ 2) * (∑ k : Fin d, u k ^ 2)) by ring,
      Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp_rw [hrew]
  rw [integral_finsetSum univ fun i _ ↦
    integrable_finsetSum univ fun j _ ↦ integrable_finsetSum univ fun k _ ↦ hi i j k]
  have hinner_k (i j : Fin d) :
      ∫ u : Fin d → ℝ, ∑ k : Fin d, u i ^ 2 * u j ^ 2 * u k ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if i = j then 3 * ((d : ℝ) + 4) else (d : ℝ) + 4 := by
    rw [integral_finsetSum univ fun k _ ↦ hi i j k]
    simp_rw [stdGaussianPi_integral_triple_sq]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have hsplit : ∑ k : Fin d, (if i = k then (15 : ℝ) else 3) =
          ∑ k : Fin d, ((3 : ℝ) + if i = k then 12 else 0) :=
        sum_congr rfl fun k _ ↦ by split_ifs <;> norm_num
      rw [hsplit, sum_add_distrib]; simp; ring
    · simp only [hij, ite_false]
      have hsplit : ∑ k : Fin d, (if i = k then (3 : ℝ) else if j = k then 3 else 1) =
          ∑ k : Fin d, ((1 : ℝ) + (if i = k then 2 else 0) + (if j = k then 2 else 0)) :=
        sum_congr rfl fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]; norm_num
          · by_cases hjk : j = k
            · subst hjk; simp [hij]; norm_num
            · simp [hik, hjk]
      rw [hsplit, sum_add_distrib, sum_add_distrib]; simp; ring
  have hinner_j (i : Fin d) :
      ∫ u : Fin d → ℝ, ∑ j : Fin d, ∑ k : Fin d, u i ^ 2 * u j ^ 2 * u k ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ((d : ℝ) + 2) * ((d : ℝ) + 4) := by
    rw [integral_finsetSum univ fun j _ ↦ integrable_finsetSum univ fun k _ ↦ hi i j k]
    simp_rw [hinner_k]
    have hsplit : ∑ j : Fin d, (if i = j then 3 * ((d : ℝ) + 4) else (d : ℝ) + 4) =
        ∑ j : Fin d, (((d : ℝ) + 4) + if i = j then 2 * ((d : ℝ) + 4) else 0) :=
      sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsplit, sum_add_distrib]; simp; ring
  simp_rw [hinner_j]; simp; ring

/-- The standard `d`-dimensional Gaussian `stdGaussianVec d` is an isotropic smoothing
distribution with exact constants `M₃ = d √(d + 2)`, `M₄ = d (d + 2)`,
`M₆ = d (d + 2) (d + 4)`, and `C₂ = d + 2` (matching [nesterov2017]). -/
@[nolint provenance taxonomy]
theorem isotropicSmoothing_stdGaussianVec (d : ℕ) :
    IsotropicSmoothing (stdGaussianVec d)
      ((d : ℝ) * Real.sqrt ((d : ℝ) + 2))
      ((d : ℝ) * ((d : ℝ) + 2))
      ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4))
      ((d : ℝ) + 2) := by
  let π := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsymm_pi : π.map Neg.neg = π := by
    have h : (Neg.neg : (Fin d → ℝ) → Fin d → ℝ) = fun u i ↦ -u i := rfl
    have hmp := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun _ : Fin d ↦ (Neg.neg : ℝ → ℝ))
      (fun _ ↦ continuous_neg.measurable.aemeasurable)
    simp_rw [gaussianReal_symm] at hmp
    rw [h]
    exact hmp
  have hsymm : (stdGaussianVec d).map Neg.neg = stdGaussianVec d := by
    unfold stdGaussianVec
    rw [Measure.map_map continuous_neg.measurable (measurable_toLp_euc d)]
    have hcomm : (Neg.neg ∘ (WithLp.toLp 2 : (Fin d → ℝ) → Euc d)) =
        (WithLp.toLp 2) ∘ Neg.neg := funext fun _ ↦ rfl
    rw [hcomm, ← Measure.map_map (measurable_toLp_euc d) continuous_neg.measurable, hsymm_pi]
  have hmem6 : MemLp (fun u : Euc d ↦ ‖u‖) 6 (stdGaussianVec d) := by
    rw [stdGaussianVec, memLp_map_measure_iff continuous_norm.aestronglyMeasurable
      (measurable_toLp_euc d).aemeasurable]
    have hsm : AEStronglyMeasurable ((fun u : Euc d ↦ ‖u‖) ∘ WithLp.toLp 2) π :=
      (continuous_norm.comp (continuous_toLp_euc d)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hsm (by norm_num) (by norm_num)).mp ?_
    refine (stdGaussianPi_integrable_norm_sq_pow (d := d) 2).congr (ae_of_all _ fun u ↦ ?_)
    have h6 : ((6 : ℝ≥0∞).toReal) = ((6 : ℕ) : ℝ) := by norm_num
    simp only [Function.comp_apply, norm_norm, h6, Real.rpow_natCast]
  have hcov (x y : Euc d) :
      ∫ u, ⟪x, u⟫_ℝ * ⟪y, u⟫_ℝ ∂(stdGaussianVec d) = ⟪x, y⟫_ℝ := by
    rw [stdGaussianVec, integral_map (measurable_toLp_euc d).aemeasurable
      (((continuous_const.inner continuous_id).mul
        (continuous_const.inner continuous_id)).aestronglyMeasurable)]
    have hi (i j : Fin d) : Integrable (fun u : Fin d → ℝ ↦ (x i * y j) * (u i * u j)) π := by
      have : (fun u : Fin d → ℝ ↦ u i * u j) =
          fun u ↦ ∏ m : Fin d, u m ^ ((if m = i then 1 else 0) + (if m = j then 1 else 0)) :=
        funext fun u ↦ by simp only [pow_add, prod_mul_distrib]; congr 1 <;> simp
      refine Integrable.const_mul ?_ (x i * y j)
      rw [this]; exact stdGaussianPi_integrable_monomial _
    have hrew (u : Fin d → ℝ) : ⟪x, WithLp.toLp 2 u⟫_ℝ * ⟪y, WithLp.toLp 2 u⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, (x i * y j) * (u i * u j) := by
      rw [euc_inner_eq_sum, euc_inner_eq_sum, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hi i j]
    have hinner (i : Fin d) :
        ∫ u : Fin d → ℝ, ∑ j : Fin d, (x i * y j) * (u i * u j) ∂π = x i * y i := by
      rw [integral_finsetSum univ fun j _ ↦ hi i j]
      have hterm (j : Fin d) :
          ∫ u : Fin d → ℝ, (x i * y j) * (u i * u j) ∂π =
            (x i * y j) * (if i = j then 1 else 0) := by
        rw [integral_const_mul, stdGaussianPi_integral_pair]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hsq : ∫ u, ‖u‖ ^ 2 ∂(stdGaussianVec d) = (d : ℝ) := by
    rw [stdGaussianVec, integral_map (measurable_toLp_euc d).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact stdGaussianPi_integral_norm_sq d
  have hfour : ∫ u, ‖u‖ ^ 4 ∂(stdGaussianVec d) = (d : ℝ) * ((d : ℝ) + 2) := by
    rw [stdGaussianVec, integral_map (measurable_toLp_euc d).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact stdGaussianPi_integral_norm_four d
  have hsix : ∫ u, ‖u‖ ^ 6 ∂(stdGaussianVec d) =
      (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) := by
    rw [stdGaussianVec, integral_map (measurable_toLp_euc d).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact stdGaussianPi_integral_norm_six d
  have hcube : ∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d) ≤ (d : ℝ) * Real.sqrt ((d : ℝ) + 2) := by
    have hi1 := integrable_norm_pow_of_six hmem6 2 (by decide)
    have hi2 := integrable_norm_pow_of_six hmem6 4 (by decide)
    have hi3 := integrable_norm_pow_of_six hmem6 3 (by decide)
    have hquad (t : ℝ) : 0 ≤ (∫ u, ‖u‖ ^ 2 ∂(stdGaussianVec d)) * t ^ 2 -
        2 * (∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) * t +
        (∫ u, ‖u‖ ^ 4 ∂(stdGaussianVec d)) := by
      have hnn : 0 ≤ ∫ u, (t * ‖u‖ - ‖u‖ ^ 2) ^ 2 ∂(stdGaussianVec d) :=
        integral_nonneg fun u ↦ sq_nonneg _
      have hpt (u : Euc d) : (t * ‖u‖ - ‖u‖ ^ 2) ^ 2 =
          t ^ 2 * ‖u‖ ^ 2 - 2 * t * ‖u‖ ^ 3 + ‖u‖ ^ 4 := by ring
      simp_rw [hpt] at hnn
      have hi1' := hi1.const_mul (t ^ 2)
      have hi3' := hi3.const_mul (2 * t)
      have heq : (∫ u, (t ^ 2 * ‖u‖ ^ 2 - 2 * t * ‖u‖ ^ 3 + ‖u‖ ^ 4) ∂(stdGaussianVec d)) =
          t ^ 2 * (∫ u, ‖u‖ ^ 2 ∂(stdGaussianVec d)) -
            2 * t * (∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) +
            ∫ u, ‖u‖ ^ 4 ∂(stdGaussianVec d) := by
        calc _ = (∫ u, (t ^ 2 * ‖u‖ ^ 2 - 2 * t * ‖u‖ ^ 3) ∂(stdGaussianVec d)) +
              ∫ u, ‖u‖ ^ 4 ∂(stdGaussianVec d) := integral_add (hi1'.sub hi3') hi2
          _ = (∫ u, t ^ 2 * ‖u‖ ^ 2 ∂(stdGaussianVec d)) -
              (∫ u, 2 * t * ‖u‖ ^ 3 ∂(stdGaussianVec d)) +
              ∫ u, ‖u‖ ^ 4 ∂(stdGaussianVec d) := by rw [integral_sub hi1' hi3']
          _ = _ := by rw [integral_const_mul, integral_const_mul]
      linarith
    rw [hsq, hfour] at hquad
    by_cases hd : d = 0
    · subst hd
      have h0 : ∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec 0) = 0 := by
        refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
        have : u = 0 := Subsingleton.elim _ _; simp [this]
      simp [h0]
    · have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have ht := hquad ((∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) / (d : ℝ))
      have hcs : (∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) ^ 2 ≤
          ((d : ℝ) * Real.sqrt ((d : ℝ) + 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left ht hdp.le
        have hsim : (d : ℝ) * ((d : ℝ) * ((∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) / (d : ℝ)) ^ 2 -
            2 * (∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) *
              ((∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) / (d : ℝ)) +
            (d : ℝ) * ((d : ℝ) + 2)) =
            (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 2)) - (∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)) ^ 2 := by
          field_simp; ring
        linarith
      nlinarith [sq_nonneg ((d : ℝ) * Real.sqrt ((d : ℝ) + 2) -
        ∫ u, ‖u‖ ^ 3 ∂(stdGaussianVec d)),
        integral_nonneg (μ := stdGaussianVec d) fun u ↦ pow_nonneg (norm_nonneg u) 3,
        show 0 ≤ (d : ℝ) * Real.sqrt ((d : ℝ) + 2) by positivity]
  have hweighted (g : Euc d) :
      ∫ u, ⟪g, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussianVec d) ≤ ((d : ℝ) + 2) * ‖g‖ ^ 2 := by
    refine le_of_eq ?_
    rw [stdGaussianVec, integral_map (measurable_toLp_euc d).aemeasurable
      (((continuous_const.inner continuous_id).pow 2).mul
        (continuous_norm.pow 2)).aestronglyMeasurable]
    have hi (i j k : Fin d) :
        Integrable (fun u : Fin d → ℝ ↦ (g i * g j) * (u i * u j * u k ^ 2)) π := by
      let a : Fin d → ℕ := fun m ↦
        (if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 2 else 0)
      have : (fun u : Fin d → ℝ ↦ u i * u j * u k ^ 2) = fun u ↦ ∏ m : Fin d, u m ^ a m :=
        funext fun u ↦ by
          simp only [a, pow_add, prod_mul_distrib]
          congr 1; · congr 1 <;> simp
          · simp
      refine Integrable.const_mul ?_ (g i * g j)
      rw [this]; exact stdGaussianPi_integrable_monomial a
    have hrew (u : Fin d → ℝ) : ⟪g, WithLp.toLp 2 u⟫_ℝ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (g i * g j) * (u i * u j * u k ^ 2) := by
      rw [euc_inner_eq_sum, euc_norm_sq_eq_sum, sq, mul_assoc,
        Finset.sum_mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finsetSum univ fun i _ ↦
      integrable_finsetSum univ fun j _ ↦ integrable_finsetSum univ fun k _ ↦ hi i j k]
    have hinner_k (i j : Fin d) :
        ∫ u : Fin d → ℝ, ∑ k : Fin d, (g i * g j) * (u i * u j * u k ^ 2) ∂π =
        if i = j then ((d : ℝ) + 2) * g i ^ 2 else 0 := by
      rw [integral_finsetSum univ fun k _ ↦ hi i j k]
      have hterm (k : Fin d) :
          ∫ u : Fin d → ℝ, (g i * g j) * (u i * u j * u k ^ 2) ∂π =
            (g i * g j) * (if i = j then (if i = k then 3 else 1) else 0) := by
        rw [integral_const_mul, stdGaussianPi_integral_pair_mul_sq]
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; rw [← mul_sum]
        have hsplit : ∑ k : Fin d, (if i = k then (3 : ℝ) else 1) =
            ∑ k : Fin d, ((1 : ℝ) + if i = k then 2 else 0) :=
          sum_congr rfl fun k _ ↦ by split_ifs <;> norm_num
        rw [hsplit, sum_add_distrib]; simp; ring
      · simp [hij]
    have hinner_j (i : Fin d) :
        ∫ u : Fin d → ℝ, ∑ j : Fin d, ∑ k : Fin d, (g i * g j) * (u i * u j * u k ^ 2) ∂π =
        ((d : ℝ) + 2) * g i ^ 2 := by
      rw [integral_finsetSum univ fun j _ ↦ integrable_finsetSum univ fun k _ ↦ hi i j k]
      simp_rw [hinner_k]; simp
    simp_rw [hinner_j]
    rw [← mul_sum, show ∑ i : Fin d, g i ^ 2 = ‖g‖ ^ 2 by
      simpa using (euc_norm_sq_eq_sum g.ofLp).symm]
  exact
    { isProbability := inferInstance
      symm := hsymm
      memLp_six := hmem6
      integral_inner_mul_inner := hcov
      integral_norm_sq := hsq
      hM₃ := by positivity
      integral_norm_cube_le := hcube
      hM₄ := by positivity
      integral_norm_four_le := hfour.le
      hM₆ := by positivity
      integral_norm_six_le := hsix.le
      hC₂ := by positivity
      integral_inner_sq_norm_sq_le := hweighted }

end OptimizationDynamics.StochasticOptimization
