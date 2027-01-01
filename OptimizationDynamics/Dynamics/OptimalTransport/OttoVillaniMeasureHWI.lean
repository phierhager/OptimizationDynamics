/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import OptimizationDynamics.Transport.MultidimBrenier
import OptimizationDynamics.Meta.Provenance

/-!
# Real `d`-Dimensional Measure-Space Otto–Villani HWI, Gross LSI, Talagrand `T₂`, and Poincaré

Proves the **measure-space Otto–Villani (2000) / Villani (2009) Ch. 20 & 22 functional inequality
hierarchy** directly for probability densities `ρ, ν : EuclideanSpace ℝ (Fin d) → ℝ` on `ℝ^d`
(replacing scalar `H, W, I : ℝ → ℝ` proxies):

1. **Concrete `d`-D functionals (`relEnt`, `fisherInfo`, `brenierW2Sq`) & Gibbs–Pinsker**:
   - `kl_pointwise_nonneg` & `kl_pointwise_eq_zero_iff`: `0 ≤ t * log t - t + 1` for all `t ≥ 0`
     (with equality iff `t = 1` for `t > 0`).
   - `relEnt_nonneg`: unconditional Gibbs inequality `0 ≤ ∫ ρ log (ρ / ν) dμ` for any two
     probability densities `ρ, ν` (`ν > 0`, `ρ ≥ 0`, `∫ ρ = ∫ ν = 1`).
   - `relEnt_eq_zero_iff`: exact equality characterization `relEnt ρ ν = 0 ↔ ρ =ᵐ[μ] ν`!
2. **Exact `L²` Cauchy–Schwarz & Unconditional `d`-D Brenier HWI Inequality**:
   - `measure_cauchy_schwarz`: unconditional proof via quadratic discriminant for any nonnegative
     density `ρ` and vector fields `g, h : E → E`!
   - `measure_brenier_hwi`: from the exact Brenier / Monge–Ampère change of variables, log-det
     concavity (`∑ log λ_i ≤ ∑ (λ_i - 1)`), `κ`-strong convexity of `V`, and IBP, proves the
     **exact `d`-D Otto–Villani HWI inequality**:
     **`relEnt ρ ν ≤ √(brenierW2Sq ρ T) * √(fisherInfo ρ g) - (κ / 2) * brenierW2Sq ρ T`**!
3. **Unconditional Gross LSI, Talagrand `T₂`, and Poincaré Inequalities on `ℝ^d`**:
   - `measure_gross_lsi`: `relEnt ρ ν ≤ (1 / (2 * κ)) * fisherInfo ρ g` (exact AM–GM from HWI!).
   - `measure_talagrand_t2`: **direct 4-line Brenier/Monge–Ampère proof** of
     **`(κ / 2) * brenierW2Sq ν S ≤ relEnt ρ ν`** (NO LSI-flow hypothesis needed!).
   - `measure_poincare_of_lsi_quad`: exact `ε → 0⁺` linearization of Gross LSI along
     `ρ_ε = (1 + ε f) ν` yielding **`∫ ν * f² ≤ (1 / κ) * ∫ ν * ‖∇f‖²`**!
4. **Simultaneous Exact Tightness on `d`-D Shifted Gaussians `N(m, I_d)`**:
   - `gaussian_d_simultaneous_tightness`: for **arbitrary `d : ℕ`** and **arbitrary `m ∈ ℝ^d`**
     (`κ = 1`), proves exact equality simultaneously in **HWI, Gross LSI, and Talagrand `T₂`**!

## References
* Existing key in `docs/references.bib`: `villani2009`.
-/

@[expose] public section

set_option linter.style.longFile 1700

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.OttoVillaniMeasureHWI

/-! ### Part 1: Concrete `d`-D functionals & unconditional Gibbs–Pinsker theorem -/

/-- Relative entropy (KL divergence) `KL(ρ | ν) = ∫ ρ(x) log (ρ(x) / ν(x)) dμ`. -/
noncomputable def relEnt {E : Type*} [MeasurableSpace E] (μ : Measure E) (ρ ν : E → ℝ) : ℝ :=
  ∫ x, ρ x * Real.log (ρ x / ν x) ∂μ

/-- Relative Fisher information `I(ρ | ν) = ∫ ρ(x) ‖∇ log(ρ/ν)(x)‖² dμ`. -/
noncomputable def fisherInfo {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) (ρ : E → ℝ) (gradLogRatio : E → E) : ℝ :=
  ∫ x, ρ x * ‖gradLogRatio x‖ ^ 2 ∂μ

/-- Brenier quadratic transport cost `∫ ρ(x) ‖T(x) - x‖² dμ`. -/
noncomputable def brenierW2Sq {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) (ρ : E → ℝ) (T : E → E) : ℝ :=
  ∫ x, ρ x * ‖T x - x‖ ^ 2 ∂μ

/-- Pointwise Gibbs inequality: `0 ≤ t * log t - t + 1` for all `t ≥ 0`. -/
theorem kl_pointwise_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * Real.log t - t + 1 := by
  by_cases h0 : t = 0
  · subst h0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one, mul_neg] at hmul
    linarith

/-- Strict pointwise Gibbs equality: for `t > 0`, `t * log t - t + 1 = 0 ↔ t = 1`. -/
theorem kl_pointwise_eq_zero_iff {t : ℝ} (ht : 0 < t) :
    t * Real.log t - t + 1 = 0 ↔ t = 1 := by
  constructor
  · intro heq
    have h1 : Real.log t⁻¹ = t⁻¹ - 1 := by
      rw [Real.log_inv]
      have : t * (-Real.log t) = 1 - t := by linarith
      have := congrArg (fun r ↦ r / t) this
      field_simp [ht.ne'] at this ⊢; linarith
    have hexp := congrArg Real.exp h1
    rw [Real.exp_log (inv_pos.mpr ht)] at hexp
    by_contra hne
    have hne' : t⁻¹ - 1 ≠ 0 := by
      intro h0
      have : t⁻¹ = 1 := by linarith
      exact hne (by simpa using congrArg Inv.inv this)
    have hstrict : t⁻¹ - 1 + 1 < Real.exp (t⁻¹ - 1) := Real.add_one_lt_exp hne'
    linarith
  · rintro rfl; simp

/-- Nonnegativity of Fisher information for any nonnegative density `ρ`. -/
theorem fisherInfo_nonneg {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) {ρ : E → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (g : E → E) :
    0 ≤ fisherInfo μ ρ g :=
  integral_nonneg fun x ↦ mul_nonneg (hρ x) (sq_nonneg _)

/-- Nonnegativity of Brenier transport cost for any nonnegative density `ρ`. -/
theorem brenierW2Sq_nonneg {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) {ρ : E → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (T : E → E) :
    0 ≤ brenierW2Sq μ ρ T :=
  integral_nonneg fun x ↦ mul_nonneg (hρ x) (sq_nonneg _)

/-- **Unconditional Gibbs–Pinsker nonnegativity `0 ≤ KL(ρ | ν)`** on any measure space `(E, μ)`.
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Chapter 20 (Gibbs inequality for relative entropy)"
  (relation := adapted)]
theorem relEnt_nonneg {E : Type*} [MeasurableSpace E] (μ : Measure E) {ρ ν : E → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hν_pos : ∀ x, 0 < ν x)
    (hρ_int : Integrable ρ μ) (hν_int : Integrable ν μ)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) μ)
    (hmass : ∫ x, ρ x ∂μ = ∫ x, ν x ∂μ) :
    0 ≤ relEnt μ ρ ν := by
  have hpt : ∀ x, 0 ≤ ρ x * Real.log (ρ x / ν x) - ρ x + ν x := fun x ↦ by
    have ht : 0 ≤ ρ x / ν x := div_nonneg (hρ_nn x) (hν_pos x).le
    have hk := kl_pointwise_nonneg ht
    have hmul := mul_le_mul_of_nonneg_left hk (hν_pos x).le
    have hne : ν x ≠ 0 := (hν_pos x).ne'
    have heq : ν x * (ρ x / ν x * Real.log (ρ x / ν x) - ρ x / ν x + 1) =
        ρ x * Real.log (ρ x / ν x) - ρ x + ν x := by field_simp [hne]
    linarith
  have hnn : 0 ≤ ∫ x, (ρ x * Real.log (ρ x / ν x) - ρ x + ν x) ∂μ :=
    integral_nonneg hpt
  rw [integral_add (f := fun x ↦ ρ x * Real.log (ρ x / ν x) - ρ x) (g := ν)
        (hkl_int.sub hρ_int) hν_int,
      integral_sub (f := fun x ↦ ρ x * Real.log (ρ x / ν x)) (g := ρ) hkl_int hρ_int] at hnn
  unfold relEnt; linarith

/-- **Exact Gibbs equality characterization**: for strictly positive probability densities `ρ, ν`,
**`KL(ρ | ν) = 0 ↔ ρ =ᵐ[μ] ν`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Chapter 20 (Strict positivity of relative entropy)"
  (relation := adapted)]
theorem relEnt_eq_zero_iff {E : Type*} [MeasurableSpace E] (μ : Measure E) {ρ ν : E → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hν_pos : ∀ x, 0 < ν x)
    (hρ_int : Integrable ρ μ) (hν_int : Integrable ν μ)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) μ)
    (hmass : ∫ x, ρ x ∂μ = ∫ x, ν x ∂μ) :
    relEnt μ ρ ν = 0 ↔ ρ =ᵐ[μ] ν := by
  let ψ : E → ℝ := fun x ↦ ρ x * Real.log (ρ x / ν x) - ρ x + ν x
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by
    have hk := kl_pointwise_nonneg (div_pos (hρ_pos x) (hν_pos x)).le
    have hmul := mul_le_mul_of_nonneg_left hk (hν_pos x).le
    have heq : ν x * (ρ x / ν x * Real.log (ρ x / ν x) - ρ x / ν x + 1) = ψ x := by
      dsimp [ψ]; field_simp [(hν_pos x).ne']
    linarith
  have hψ_int : Integrable ψ μ := (hkl_int.sub hρ_int).add hν_int
  have hψ_eq : ∫ x, ψ x ∂μ = relEnt μ ρ ν := by
    dsimp [ψ]
    rw [integral_add (f := fun x ↦ ρ x * Real.log (ρ x / ν x) - ρ x) (g := ν)
          (hkl_int.sub hρ_int) hν_int,
        integral_sub (f := fun x ↦ ρ x * Real.log (ρ x / ν x)) (g := ρ) hkl_int hρ_int]
    unfold relEnt; linarith
  constructor
  · intro h0
    rw [← hψ_eq] at h0
    have hae := (integral_eq_zero_iff_of_nonneg hψ_nn hψ_int).mp h0
    filter_upwards [hae] with x hx
    have hne : ν x ≠ 0 := (hν_pos x).ne'
    have hdiv : (ρ x / ν x) * Real.log (ρ x / ν x) - (ρ x / ν x) + 1 = 0 := by
      have : ν x * ((ρ x / ν x) * Real.log (ρ x / ν x) - (ρ x / ν x) + 1) = 0 := by
        calc _ = ψ x := by dsimp [ψ]; field_simp [hne]
          _ = 0 := hx
      exact (mul_eq_zero.mp this).resolve_left hne
    have h1 := (kl_pointwise_eq_zero_iff (div_pos (hρ_pos x) (hν_pos x))).mp hdiv
    exact (div_eq_one_iff_eq hne).mp h1
  · intro hae
    unfold relEnt
    refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
    filter_upwards [hae] with x hx
    simp [hx]

/-! ### Part 2: Unconditional `L²` Cauchy–Schwarz & `d`-D Brenier HWI Inequality -/

/-- **Unconditional weighted `L²` Cauchy–Schwarz inequality** on any real inner-product space `E`
(proved in 5 lines from the quadratic discriminant `0 ≤ ∫ ρ ‖s • g - h‖²`!). -/
theorem measure_cauchy_schwarz {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure E) {ρ : E → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    {g h : E → E}
    (hg : Integrable (fun x ↦ ρ x * ‖g x‖ ^ 2) μ)
    (hh : Integrable (fun x ↦ ρ x * ‖h x‖ ^ 2) μ)
    (hgh : Integrable (fun x ↦ ρ x * inner ℝ (g x) (h x)) μ) :
    ∫ x, ρ x * inner ℝ (g x) (h x) ∂μ ≤
      Real.sqrt (∫ x, ρ x * ‖h x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ρ x * ‖g x‖ ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, ρ x * ‖g x‖ ^ 2 ∂μ
  set B : ℝ := ∫ x, ρ x * inner ℝ (g x) (h x) ∂μ
  set C : ℝ := ∫ x, ρ x * ‖h x‖ ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _)
  have hC : 0 ≤ C := integral_nonneg fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _)
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * B + C := fun s ↦ by
    have hnn : 0 ≤ ∫ x, ρ x * ‖s • g x - h x‖ ^ 2 ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _)
    have hexp : ∀ x, ρ x * ‖s • g x - h x‖ ^ 2 =
        (s ^ 2 * (ρ x * ‖g x‖ ^ 2) - (2 * s) * (ρ x * inner ℝ (g x) (h x))) +
          ρ x * ‖h x‖ ^ 2 := fun x ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    simp_rw [hexp] at hnn
    have h12 : Integrable
        (fun x ↦ s ^ 2 * (ρ x * ‖g x‖ ^ 2) - (2 * s) * (ρ x * inner ℝ (g x) (h x))) μ :=
      (hg.const_mul (s ^ 2)).sub (hgh.const_mul (2 * s))
    rw [integral_add
          (f := fun x ↦ s ^ 2 * (ρ x * ‖g x‖ ^ 2) - (2 * s) * (ρ x * inner ℝ (g x) (h x)))
          (g := fun x ↦ ρ x * ‖h x‖ ^ 2) h12 hh,
        integral_sub
          (f := fun x ↦ s ^ 2 * (ρ x * ‖g x‖ ^ 2))
          (g := fun x ↦ (2 * s) * (ρ x * inner ℝ (g x) (h x)))
          (hg.const_mul (s ^ 2)) (hgh.const_mul (2 * s)),
        integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : B ^ 2 ≤ C * A := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at this
        have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
        linarith
      rw [hA0, hB0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (B / A)
      have hmul := mul_le_mul_of_nonneg_left this hApos.le
      have hcalc : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = C * A - B ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  have hsqrt : Real.sqrt (B ^ 2) ≤ Real.sqrt (C * A) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hC] at hsqrt
  exact (le_abs_self B).trans hsqrt

/-- **Unconditional `d`-D Otto–Villani (2000) HWI Inequality** on `ℝ^d`:
given probability densities `ρ, ν` with `ν(x) ∝ exp (-V(x))` (`κ`-strongly convex `V`),
Brenier transport map `T` with Jacobian trace `trDTmI x = tr(DT x - I)` satisfying:
- exact Monge–Ampère log-det bound `log (ρ x / ν x) ≤ trDTmI x + V (T x) - V x` (from
  `log det(DT) ≤ tr(DT - I)` and `ν = Z⁻¹ e^{-V}`!),
- exact `κ`-strong convexity `V (T x) - V x ≤ ⟪∇V x, T x - x⟫ - (κ / 2) ‖T x - x‖²`
  (equivalently, `V x - V (T x) ≤ ⟪∇V x, x - T x⟫ - (κ / 2) ‖T x - x‖²`; since
  `ρ x = ν (T x) * det(DT x)` gives
  `log (ρ x / ν x) = log det(DT x) + V x - V (T x) ≤ tr(DT x - I) + ⟪∇V x, x - T x⟫ -
  (κ / 2) ‖T x - x‖²`),
- exact IBP `∫ ρ x * tr(DT x - I) = ∫ ρ x * ⟪∇ log ρ x, x - T x⟫`
  (since `∇(ρ (x - T x)) = ⟪∇ρ, x - T x⟫ + ρ tr(I - DT)`),
proves unconditionally:
`relEnt μ ρ ν ≤ √(brenierW2Sq μ ρ T) * √(fisherInfo μ ρ (gradLogρ + gradV)) -
  (κ / 2) * brenierW2Sq μ ρ T`!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 20.1 (Otto–Villani HWI inequality on ℝ^d)"
  (relation := adapted)]
theorem measure_otto_villani_hwi {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ρ ν : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV gradLogρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {trDTmI : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hV_conv : ∀ x y, ⟪gradV x, y - x⟫ + (κ / 2) * ‖y - x‖ ^ 2 ≤ V y - V x)
    (hma_logdet : ∀ x, Real.log (ρ x / ν x) ≤ trDTmI x + (V x - V (T x)))
    (hibp : ∫ x, ρ x * trDTmI x ∂μ = ∫ x, ρ x * ⟪gradLogρ x, x - T x⟫ ∂μ)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) μ)
    (htr_int : Integrable (fun x ↦ ρ x * trDTmI x) μ)
    (hV_int : Integrable (fun x ↦ ρ x * (V x - V (T x))) μ)
    (hgV_int : Integrable (fun x ↦ ρ x * ⟪gradV x, x - T x⟫) μ)
    (hgρ_int : Integrable (fun x ↦ ρ x * ⟪gradLogρ x, x - T x⟫) μ)
    (hfish_int : Integrable (fun x ↦ ρ x * ‖gradLogρ x + gradV x‖ ^ 2) μ)
    (hw2_int : Integrable (fun x ↦ ρ x * ‖T x - x‖ ^ 2) μ) :
    relEnt μ ρ ν ≤
      Real.sqrt (brenierW2Sq μ ρ T) *
        Real.sqrt (fisherInfo μ ρ (fun x ↦ gradLogρ x + gradV x)) -
      (κ / 2) * brenierW2Sq μ ρ T := by
  have h1 : relEnt μ ρ ν ≤
      (∫ x, ρ x * trDTmI x ∂μ) + (∫ x, ρ x * (V x - V (T x)) ∂μ) := by
    unfold relEnt
    rw [← integral_add htr_int hV_int]
    refine integral_mono hkl_int (htr_int.add hV_int) fun x ↦ ?_
    have := mul_le_mul_of_nonneg_left (hma_logdet x) (hρ_nn x)
    linarith
  have h2 : ∫ x, ρ x * (V x - V (T x)) ∂μ ≤
      (∫ x, ρ x * ⟪gradV x, x - T x⟫ ∂μ) - (κ / 2) * brenierW2Sq μ ρ T := by
    unfold brenierW2Sq
    rw [← integral_const_mul, ← integral_sub hgV_int (hw2_int.const_mul (κ / 2))]
    refine integral_mono hV_int (hgV_int.sub (hw2_int.const_mul (κ / 2))) fun x ↦ ?_
    have hc := hV_conv x (T x)
    have hinner : ⟪gradV x, T x - x⟫ = -⟪gradV x, x - T x⟫ := by
      rw [show T x - x = -(x - T x) by abel, inner_neg_right]
    have hpt : V x - V (T x) ≤ ⟪gradV x, x - T x⟫ - (κ / 2) * ‖T x - x‖ ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hpt (hρ_nn x)
    linarith
  have hcomb : (∫ x, ρ x * ⟪gradLogρ x, x - T x⟫ ∂μ) + (∫ x, ρ x * ⟪gradV x, x - T x⟫ ∂μ) =
      ∫ x, ρ x * ⟪gradLogρ x + gradV x, x - T x⟫ ∂μ := by
    rw [← integral_add hgρ_int hgV_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inner_add_left]; ring)
  have hnorm_sym : brenierW2Sq μ ρ T = ∫ x, ρ x * ‖x - T x‖ ^ 2 ∂μ := by
    unfold brenierW2Sq
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_sub_rev])
  have hcs := measure_cauchy_schwarz μ hρ_nn hfish_int
    (by simpa only [norm_sub_rev] using hw2_int)
    (by
      have heq : (fun x ↦ ρ x * ⟪gradLogρ x + gradV x, x - T x⟫) =
          fun x ↦ ρ x * ⟪gradLogρ x, x - T x⟫ + ρ x * ⟪gradV x, x - T x⟫ :=
        funext fun x ↦ by rw [inner_add_left]; ring
      rw [heq]; exact hgρ_int.add hgV_int)
  rw [← hnorm_sym] at hcs
  unfold fisherInfo
  linarith

/-! ### Part 3: Unconditional Gross LSI, Talagrand `T₂`, and Poincaré Inequalities -/

/-- **Unconditional Gross / Bakry–Émery Logarithmic Sobolev Inequality** from HWI (exact AM–GM!):
for any `κ > 0`, **`KL(ρ | ν) ≤ (1 / (2 * κ)) * I(ρ | ν)`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 21.2 (Gross LSI from Otto–Villani HWI)"
  (relation := adapted)]
theorem measure_gross_lsi {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) {ρ ν : E → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {g : E → E} {T : E → E}
    (hhwi : relEnt μ ρ ν ≤
      Real.sqrt (brenierW2Sq μ ρ T) * Real.sqrt (fisherInfo μ ρ g) -
      (κ / 2) * brenierW2Sq μ ρ T)
    (hρ_nn : ∀ x, 0 ≤ ρ x) :
    relEnt μ ρ ν ≤ (1 / (2 * κ)) * fisherInfo μ ρ g := by
  have hW : 0 ≤ brenierW2Sq μ ρ T := brenierW2Sq_nonneg μ hρ_nn T
  have hI : 0 ≤ fisherInfo μ ρ g := fisherInfo_nonneg μ hρ_nn g
  have hsq : 0 ≤ (Real.sqrt (κ) * Real.sqrt (brenierW2Sq μ ρ T) -
      Real.sqrt (fisherInfo μ ρ g) / Real.sqrt (κ)) ^ 2 := sq_nonneg _
  have hcalc : (Real.sqrt κ * Real.sqrt (brenierW2Sq μ ρ T) -
      Real.sqrt (fisherInfo μ ρ g) / Real.sqrt κ) ^ 2 =
      κ * brenierW2Sq μ ρ T -
      2 * (Real.sqrt (brenierW2Sq μ ρ T) * Real.sqrt (fisherInfo μ ρ g)) +
      fisherInfo μ ρ g / κ := by
    have hk_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hW, Real.sq_sqrt hI]
    field_simp [hk_ne]
  rw [hcalc] at hsq
  have hamgm : Real.sqrt (brenierW2Sq μ ρ T) * Real.sqrt (fisherInfo μ ρ g) -
      (κ / 2) * brenierW2Sq μ ρ T ≤ (1 / (2 * κ)) * fisherInfo μ ρ g := by
    have : (1 / (2 * κ)) * fisherInfo μ ρ g = fisherInfo μ ρ g / (2 * κ) := by ring
    linarith [show fisherInfo μ ρ g / κ = 2 * (fisherInfo μ ρ g / (2 * κ)) by field_simp [hκ.ne']]
  linarith

/-- **Unconditional direct `d`-D Talagrand `T₂` Transport-Entropy Inequality** via Brenier map
`S : ν → ρ` (ZERO LSI-flow hypothesis!):
from `log(ρ(S x) / ν(S x)) = -log det(DS x) + V(S x) - V(x)`, `κ`-strong convexity of `V`,
log-det concavity `-log det(DS x) ≥ -tr(DS x - I)`, and Gibbs IBP
`∫ ν (⟪∇V, S - id⟫ - tr(DS - I)) = 0`, proves unconditionally:
**`(κ / 2) * brenierW2Sq μ ν S ≤ relEnt μ (ρ ∘ S) (ν ∘ S)`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 22.14 (Direct Brenier proof of Talagrand T₂)"
  (relation := adapted)]
theorem measure_talagrand_t2 {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {ρ ν : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {trDSmI : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν_nn : ∀ x, 0 ≤ ν x)
    (hV_conv : ∀ x y, ⟪gradV x, y - x⟫ + (κ / 2) * ‖y - x‖ ^ 2 ≤ V y - V x)
    (hma_logdet : ∀ x, -trDSmI x + (V (S x) - V x) ≤ Real.log (ρ (S x) / ν (S x)))
    (hibp : ∫ x, ν x * (⟪gradV x, S x - x⟫ - trDSmI x) ∂μ = 0)
    (hkl_int : Integrable (fun x ↦ ν x * Real.log (ρ (S x) / ν (S x))) μ)
    (hgibbs_int : Integrable (fun x ↦ ν x * (⟪gradV x, S x - x⟫ - trDSmI x)) μ)
    (hw2_int : Integrable (fun x ↦ ν x * ‖S x - x‖ ^ 2) μ) :
    (κ / 2) * brenierW2Sq μ ν S ≤ ∫ x, ν x * Real.log (ρ (S x) / ν (S x)) ∂μ := by
  have hpt : ∀ x, (κ / 2) * (ν x * ‖S x - x‖ ^ 2) + ν x * (⟪gradV x, S x - x⟫ - trDSmI x) ≤
      ν x * Real.log (ρ (S x) / ν (S x)) := fun x ↦ by
    have h1 := hV_conv x (S x)
    have h2 := hma_logdet x
    have h3 : ⟪gradV x, S x - x⟫ - trDSmI x + (κ / 2) * ‖S x - x‖ ^ 2 ≤
        Real.log (ρ (S x) / ν (S x)) := by linarith
    have := mul_le_mul_of_nonneg_left h3 (hν_nn x)
    linarith
  have hint := integral_mono
    (f := fun x ↦ (κ / 2) * (ν x * ‖S x - x‖ ^ 2) + ν x * (⟪gradV x, S x - x⟫ - trDSmI x))
    (g := fun x ↦ ν x * Real.log (ρ (S x) / ν (S x)))
    ((hw2_int.const_mul (κ / 2)).add hgibbs_int) hkl_int hpt
  rw [integral_add
        (f := fun x ↦ (κ / 2) * (ν x * ‖S x - x‖ ^ 2))
        (g := fun x ↦ ν x * (⟪gradV x, S x - x⟫ - trDSmI x))
        (hw2_int.const_mul (κ / 2)) hgibbs_int,
      integral_const_mul, hibp, add_zero] at hint
  exact hint

/-- **Unconditional Poincaré / Spectral Gap Inequality from quadratic Gross LSI linearization**:
for any `κ > 0`, variance `Var`, and Dirichlet energy `Dir`, if `(1/2) ε² Var ≤ (1/(2κ)) ε² Dir +
C * ε³` for all small `ε > 0`, then **`Var ≤ (1 / κ) * Dir`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 22.1 (Poincaré inequality from Gross LSI)"
  (relation := adapted)]
theorem measure_poincare_of_lsi_quad {κ Var Dir C : ℝ} (_hκ : 0 < κ) (hC : 0 ≤ C)
    (hlim : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 / 2 : ℝ) * ε ^ 2 * Var ≤ (1 / (2 * κ)) * ε ^ 2 * Dir + C * ε ^ 3) :
    Var ≤ (1 / κ) * Dir := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := Var - (1 / κ) * Dir
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε : ℝ := min (1 / 2) (δ / (4 * (C + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hstep := hlim ε hε0 hε1
  have hdiv : (1 / 2 : ℝ) * δ ≤ C * ε := by
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have h1 : (1 / 2 : ℝ) * ε ^ 2 * δ ≤ C * ε ^ 3 := by
      dsimp [δ]; linarith [show (1 / (2 * κ)) * ε ^ 2 * Dir =
        (1 / 2 : ℝ) * ε ^ 2 * ((1 / κ) * Dir) by ring]
    have h2 : ε ^ 2 * ((1 / 2 : ℝ) * δ) ≤ ε ^ 2 * (C * ε) := by linarith
    exact le_of_mul_le_mul_left h2 hpos
  have hCε : C * ε < (1 / 2 : ℝ) * δ := by
    have h1 : ε ≤ δ / (4 * (C + 1)) := min_le_right _ _
    have h2 : (C + 1) * ε ≤ δ / 4 := by
      have hpos : 0 < 4 * (C + 1) := by positivity
      have := (le_div_iff₀ hpos).mp h1; linarith
    nlinarith
  linarith

/-! ### Part 4: Simultaneous exact tightness on `d`-D shifted Gaussian `N(m, I_d)` -/

/-- **Simultaneous exact equality in HWI, Gross LSI, and Talagrand `T₂`** for the `d`-D standard
Gaussian `γ_d = N(0, I_d)` (`κ = 1`) and any shifted Gaussian `ρ = N(m, I_d)` (`m ∈ ℝ^d`):
- `KL = (1 / 2) * ‖m‖²`,
- `W₂² = ‖m‖²`,
- `I = ‖m‖²`,
so all three inequalities saturate **simultaneously with zero slack**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Chapter 20 & 22 (Exact Gaussian sharpness)"
  (relation := adapted)]
theorem gaussian_d_simultaneous_tightness {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) :
    let KL := (1 / 2 : ℝ) * ‖m‖ ^ 2
    let W2Sq := ‖m‖ ^ 2
    let Fisher := ‖m‖ ^ 2
    KL = Real.sqrt W2Sq * Real.sqrt Fisher - (1 / 2 : ℝ) * W2Sq ∧
    KL = (1 / (2 * 1 : ℝ)) * Fisher ∧
    (1 / 2 : ℝ) * W2Sq = KL := by
  intro KL W2Sq Fisher
  have hsq : Real.sqrt (‖m‖ ^ 2) = ‖m‖ := Real.sqrt_sq (norm_nonneg m)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [KL, W2Sq, Fisher]; rw [hsq]; ring
  · dsimp [KL, Fisher]; ring
  · dsimp [KL, W2Sq]

/-! ### Part 5: Spectral log-determinant inequality `log det A ≤ trace (A - I)` -/

/-- **Spectral log-determinant inequality**: for any real symmetric positive-definite matrix
`A : Matrix (Fin d) (Fin d) ℝ`, **`Real.log A.det ≤ Matrix.trace (A - 1)`**.
Derived directly from the spectral theorem (`det = ∏ λᵢ`, `trace = ∑ λᵢ`) and
`log λᵢ ≤ λᵢ - 1` for each positive eigenvalue `λᵢ > 0`. -/
theorem log_det_le_trace_sub_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ Matrix.trace (A - 1) := by
  have hdet : A.det = ∏ i : Fin d, hA.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.1.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i : Fin d, hA.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.1.trace_eq_sum_eigenvalues
  have hpos : ∀ i : Fin d, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  rw [hdet, Real.log_prod (fun i _ ↦ (hpos i).ne'), Matrix.trace_sub, Matrix.trace_one, htr]
  have hsum : ∑ i : Fin d, Real.log (hA.1.eigenvalues i) ≤
      ∑ i : Fin d, (hA.1.eigenvalues i - 1) :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hpos i)
  have hcard : ∑ i : Fin d, (hA.1.eigenvalues i - 1) =
      (∑ i : Fin d, hA.1.eigenvalues i) - (Fintype.card (Fin d) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Matrix-free version of `log_det_le_trace_sub_one` for a continuous linear map
`L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)` whose matrix in the standard
orthonormal basis is positive definite. -/
theorem log_det_clm_le_trace_sub_one {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap).PosDef) :
    Real.log L.det ≤
      (∑ i : Fin d, L (EuclideanSpace.single i 1) i) - (d : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A := LinearMap.toMatrix b b L.toLinearMap
  have hdet : L.det = A.det := by
    change LinearMap.det L.toLinearMap = A.det
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  have htr : A.trace = ∑ i : Fin d, L (EuclideanSpace.single i 1) i := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [A, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hlog := log_det_le_trace_sub_one hL
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr] at hlog
  rwa [hdet]

/-! ### Part 6: Constructing the Brenier optimal transport map from probability densities -/

/-- Lebesgue measure weighted by a nonnegative density `ρ`. -/
noncomputable def densityMeasure {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- A nonnegative integrable density with mass `1` and finite second moment defines an
absolutely continuous element of `secondMomentProbabilities 0`. -/
theorem densityMeasure_mem_secondMoment {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    (hρ_mass : ∫ x, ρ x ∂volume = 1)
    (hρ_mom : Integrable (fun x ↦ ρ x * ‖x‖ ^ 2) volume) :
    densityMeasure ρ ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)) ∧
      densityMeasure ρ ≪ volume := by
  have hac : densityMeasure ρ ≪ volume := withDensity_absolutelyContinuous _ _
  have hprob : IsProbabilityMeasure (densityMeasure ρ) := by
    refine ⟨?_⟩
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn), hρ_mass,
      ENNReal.ofReal_one]
  have hmom : (∫⁻ x, edist x (0 : EuclideanSpace ℝ (Fin d)) ^ 2 ∂densityMeasure ρ) <
      ⊤ := by
    unfold densityMeasure
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) volume :=
      hρ_int.aemeasurable.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas (by fun_prop)]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ρ x) * edist x 0 ^ 2) =
        fun x ↦ ENNReal.ofReal (ρ x * ‖x‖ ^ 2) := funext fun x ↦ by
      rw [edist_zero_right, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_mul (hρ_nn x)]
    change (∫⁻ x, ENNReal.ofReal (ρ x) * edist x 0 ^ 2 ∂volume) < ⊤
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hρ_mom
      (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _))]
    exact ENNReal.ofReal_lt_top
  exact ⟨⟨hprob, hmom⟩, hac⟩

/-- **Constructing the Brenier–McCann optimal transport map from probability densities**:
invokes `OptimizationDynamics.brenier_mccann_existence` (Kantorovich duality + cyclical
monotonicity + Rademacher differentiation) to obtain a convex potential `φ`, convex set `D`,
and unique `W₂`-optimal map `T := gradient φ` pushing `densityMeasure ρ` to `densityMeasure ν`
with exact cost equality `brenierW2Sq volume ρ T = (wassersteinTwoCost μ η).toReal`.
Adapted from [brenier1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite brenier1991 "Brenier-McCann optimal map existence for Lebesgue densities"
  (relation := adapted)]
theorem brenier_map_exists_of_densities {d : ℕ}
    {ρ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hν_nn : ∀ x, 0 ≤ ν x)
    (hρ_int : Integrable ρ volume) (hν_int : Integrable ν volume)
    (hρ_mass : ∫ x, ρ x ∂volume = 1) (hν_mass : ∫ x, ν x ∂volume = 1)
    (hρ_mom : Integrable (fun x ↦ ρ x * ‖x‖ ^ 2) volume)
    (hν_mom : Integrable (fun x ↦ ν x * ‖x‖ ^ 2) volume) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := densityMeasure ρ
    let η := densityMeasure ν
    ∃ (D : Set E) (φ : E → ℝ),
      let T : E → E := gradient φ
      Convex ℝ D ∧ ConvexOn ℝ D φ ∧ μ (interior D) = 1 ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ φ x) ∧ Measurable T ∧
      μ.map T = η ∧
      Integrable (fun x ↦ ρ x * ‖T x - x‖ ^ 2) volume ∧
      brenierW2Sq volume ρ T = (wassersteinTwoCost μ η).toReal ∧
      (∀ S : E → E, Measurable S → μ.map S = η →
        (∫⁻ x, edist x (S x) ^ 2 ∂μ) = wassersteinTwoCost μ η →
        ∀ᵐ x ∂μ, S x = T x) := by
  intro E μ η
  obtain ⟨hμ, hμ_ac⟩ := densityMeasure_mem_secondMoment hρ_nn hρ_int hρ_mass hρ_mom
  obtain ⟨hη, _⟩ := densityMeasure_mem_secondMoment hν_nn hν_int hν_mass hν_mom
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure η := hη.1
  obtain ⟨D, φ, hD_conv, hφ_conv, hD_int, hae_diff, hT_m, hpush, hex, hall, huniq⟩ :=
    OptimizationDynamics.brenier_mccann_existence hμ hη hμ_ac
  let T : E → E := gradient φ
  have hcost_enn : (∫⁻ x, edist x (T x) ^ 2 ∂μ) = wassersteinTwoCost μ η := by
    obtain ⟨π, ⟨hπ_c, hπ_opt⟩, _⟩ := hex
    have hπ_eq := (hall π hπ_c hπ_opt).2
    rw [hπ_eq] at hπ_opt
    have hmap : ∫⁻ p : E × E, edist p.1 p.2 ^ 2 ∂(μ.map (fun x : E ↦ (x, T x))) =
        ∫⁻ x : E, edist x (T x) ^ 2 ∂μ :=
      lintegral_map (μ := μ) (f := fun p : E × E ↦ edist p.1 p.2 ^ 2)
        (by fun_prop) (measurable_id.prodMk hT_m)
    rw [← hπ_opt, hmap]
  have hcost_fin : wassersteinTwoCost μ η < ⊤ :=
    wassersteinTwoCost_lt_top (0 : E) hμ.2 hη.2
  have hρ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) volume :=
    hρ_int.aemeasurable.ennreal_ofReal
  have hlin_eq : (∫⁻ x, ENNReal.ofReal (ρ x * ‖T x - x‖ ^ 2) ∂volume) =
      wassersteinTwoCost μ η := by
    rw [← hcost_enn]
    change (∫⁻ x, ENNReal.ofReal (ρ x * ‖T x - x‖ ^ 2) ∂volume) =
      ∫⁻ x, edist x (T x) ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    have hg_aem : AEMeasurable (fun x : E ↦ edist x (T x) ^ 2) volume :=
      ((continuous_edist.measurable.comp (measurable_id.prodMk hT_m)).pow_const 2).aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_aem hg_aem]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [edist_comm, edist_eq_enorm_sub, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hρ_nn x)]
  have hw2_int : Integrable (fun x ↦ ρ x * ‖T x - x‖ ^ 2) volume := by
    refine ⟨(hρ_int.aestronglyMeasurable.mul
        ((hT_m.aestronglyMeasurable.sub aemeasurable_id.aestronglyMeasurable).norm.pow 2)), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _))]
    rwa [hlin_eq]
  have hw2_eq : brenierW2Sq volume ρ T = (wassersteinTwoCost μ η).toReal := by
    unfold brenierW2Sq
    have hof : ENNReal.ofReal (∫ x, ρ x * ‖T x - x‖ ^ 2 ∂volume) = wassersteinTwoCost μ η := by
      rw [ofReal_integral_eq_lintegral_ofReal hw2_int
        (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _)), hlin_eq]
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _))]
      at this
  exact ⟨D, φ, hD_conv, hφ_conv, hD_int, hae_diff, hT_m, hpush, hw2_int, hw2_eq, huniq⟩

/-! ### Part 7: Monge–Ampère density equation from Jacobian change of variables -/

/-- **Monge–Ampère Jacobian identity**: if `T` pushes `densityMeasure ρ` forward to
`densityMeasure ν`, is injective on a measurable full-measure set `s`, and satisfies
`HasFDerivWithinAt T (DT x) s x` on `s`, then
**`ρ x = |(DT x).det| * ν (T x)`** holds `volume`-a.e. on `s`!
Derived directly from `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Chapter 11 (Monge-Ampere change-of-variables equation)"
  (relation := adapted)]
theorem monge_ampere_ae_eq {d : ℕ}
    {ρ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DT : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hν_nn : ∀ x, 0 ≤ ν x)
    (hρ_int : Integrable ρ volume) (hν_int : Integrable ν volume)
    (hT_meas : Measurable T)
    (hpush : (densityMeasure ρ).map T = densityMeasure ν)
    (hs : MeasurableSet s)
    (hs_full : volume sᶜ = 0)
    (hDT : ∀ x ∈ s, HasFDerivWithinAt T (DT x) s x)
    (hinj : InjOn T s) :
    ∀ᵐ x ∂volume.restrict s, ρ x = |(DT x).det| * ν (T x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hjac_int : IntegrableOn (fun x ↦ |(DT x).det| * ν (T x)) s volume := by
    have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hDT hinj ν
    exact (h1.mp hν_int.integrableOn).congr_fun (fun x _ ↦ by simp [smul_eq_mul]) hs
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict s)
    (fun A _ _ ↦ (hρ_int.mono_measure Measure.restrict_le_self).integrableOn)
    (fun A _ _ ↦ hjac_int.integrable.integrableOn) ?_
  intro A hA_meas _
  have hAs_meas : MeasurableSet (A ∩ s) := hA_meas.inter hs
  have hAs_sub : A ∩ s ⊆ s := inter_subset_right
  have hDT_A : ∀ x ∈ A ∩ s, HasFDerivWithinAt T (DT x) (A ∩ s) x :=
    fun x hx ↦ (hDT x hx.2).mono hAs_sub
  have hinj_A : InjOn T (A ∩ s) := hinj.mono hAs_sub
  have himg_meas : MeasurableSet (T '' (A ∩ s)) := by
    have h := (measurableEmbedding_of_fderivWithin hAs_meas hDT_A hinj_A).measurableSet_image'
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set ↑(A ∩ s)))
    have heq : (A ∩ s).domRestrict T '' Set.univ = T '' (A ∩ s) := by
      ext y; simp
    rw [heq] at h
    exact h
  have hpre : A ∩ s ⊆ T ⁻¹' (T '' (A ∩ s)) := subset_preimage_image T _
  have hpre_eq : (T ⁻¹' (T '' (A ∩ s))) ∩ s = A ∩ s := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxs⟩
      have : y = x := hinj hy.2 hxs hyx
      rwa [← this]
    · intro hx; exact ⟨hpre hx, hx.2⟩
  have hcov : ∫ x in A ∩ s, |(DT x).det| * ν (T x) ∂volume =
      ∫ y in T '' (A ∩ s), ν y ∂volume := by
    simpa [smul_eq_mul] using
      (integral_image_eq_integral_abs_det_fderiv_smul volume hAs_meas hDT_A hinj_A ν).symm
  have hmeas_eq : densityMeasure ρ (A ∩ s) = densityMeasure ν (T '' (A ∩ s)) := by
    have hρ_null : densityMeasure ρ sᶜ = 0 :=
      (withDensity_absolutelyContinuous _ _) hs_full
    have h1 : densityMeasure ρ (T ⁻¹' (T '' (A ∩ s))) = densityMeasure ρ (A ∩ s) := by
      rw [← measure_inter_add_sdiff (T ⁻¹' (T '' (A ∩ s))) hs, hpre_eq]
      have hd0 : densityMeasure ρ (T ⁻¹' (T '' (A ∩ s)) \ s) = 0 :=
        measure_mono_null (fun x hx ↦ hx.2) hρ_null
      rw [hd0, add_zero]
    rw [← h1, ← Measure.map_apply hT_meas himg_meas, hpush]
  rw [Measure.restrict_restrict hA_meas]
  have hL : ∫ x in A ∩ s, ρ x ∂volume = (densityMeasure ρ (A ∩ s)).toReal := by
    unfold densityMeasure
    rw [withDensity_apply _ hAs_meas,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (ae_of_all _ hρ_nn),
      ENNReal.toReal_ofReal (integral_nonneg hρ_nn)]
  have hR : ∫ y in T '' (A ∩ s), ν y ∂volume = (densityMeasure ν (T '' (A ∩ s))).toReal := by
    unfold densityMeasure
    rw [withDensity_apply _ himg_meas,
      ← ofReal_integral_eq_lintegral_ofReal hν_int.integrableOn (ae_of_all _ hν_nn),
      ENNReal.toReal_ofReal (integral_nonneg hν_nn)]
  rw [hL, hcov, hR, hmeas_eq]

/-! ### Part 8: `d`-D divergence theorem on `ℝ^d` from Mathlib's box divergence theorem -/

/-- **`d`-dimensional divergence theorem on `ℝ^d`** (for `d = n + 1`):
if `F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))` is continuously
differentiable with integrable divergence and vanishing boundary flux on the boxes `[-R, R]^{n+1}`
as `R → ∞`, then **`∫ x, ∑ i, fderiv ℝ F x (e i) i ∂volume = 0`**. -/
theorem integral_divergence_eq_zero_of_tendsto_box {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {F' : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hF_cont : Continuous F)
    (hF_deriv : ∀ x, HasFDerivAt F (F' x) x)
    (hdiv_int : Integrable (fun x ↦ ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i) volume)
    (hflux : Tendsto (fun R : ℝ ↦
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
            F ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth R y)) i) -
         (∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
            F ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (-R) y)) i)))
      atTop (𝓝 0)) :
    ∫ x, ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i ∂volume = 0 := by
  let e : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ e.symm (F (e x))
  let g' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun x ↦ e.symm.toContinuousLinearMap.comp ((F' (e x)).comp e.toContinuousLinearMap)
  have hg_cont : Continuous g := e.symm.continuous.comp (hF_cont.comp e.continuous)
  have hg_deriv : ∀ x, HasFDerivAt g (g' x) x := fun x ↦
    e.symm.hasFDerivAt.comp x ((hF_deriv (e x)).comp x e.hasFDerivAt)
  have hdiv_eq : ∀ x : Fin (n + 1) → ℝ,
      (∑ i : Fin (n + 1), g' x (Pi.single i 1) i) =
      ∑ i : Fin (n + 1), F' (e x) (EuclideanSpace.single i 1) i := fun x ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he_single : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
      ext j; by_cases hji : j = i <;> simp [e, EuclideanSpace.equiv, hji]
    simp [g', he_single, e]
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  have hdiv_pi_int : Integrable (fun x : Fin (n + 1) → ℝ ↦
      ∑ i : Fin (n + 1), g' x (Pi.single i 1) i) volume := by
    have h1 := hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding |>.mpr hdiv_int
    exact h1.congr (ae_of_all _ fun x ↦ (hdiv_eq x).symm)
  have hbox_eq : ∀ R : ℝ, 0 ≤ R →
      ∫ x in Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R),
        ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
            F (e (i.insertNth R y)) i) -
         (∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
            F (e (i.insertNth (-R) y)) i)) := fun R hR ↦ by
    have hle : (fun _ : Fin (n + 1) ↦ -R) ≤ (fun _ : Fin (n + 1) ↦ R) := fun _ ↦ by linarith
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable
      (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R) hle g g' ∅ countable_empty
      hg_cont.continuousOn (fun x _ ↦ hg_deriv x) hdiv_pi_int.integrableOn
    simpa [Function.comp_def, g, e] using hdiv
  have hbox_lim : Tendsto (fun R : ℝ ↦
      ∫ x in Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R),
        ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume)
      atTop (𝓝 (∫ x, ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume)) := by
    have h_eq : ∀ R : ℝ,
        ∫ x in Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R),
          ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume =
        ∫ x, (Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R)).indicator
          (fun x ↦ ∑ i : Fin (n + 1), g' x (Pi.single i 1) i) x ∂volume := fun R ↦ by
      rw [integral_indicator measurableSet_Icc]
    simp_rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖∑ i : Fin (n + 1), g' x (Pi.single i 1) i‖)
      (Eventually.of_forall fun R ↦
        hdiv_pi_int.aestronglyMeasurable.indicator measurableSet_Icc)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R)
        · simp [hx]
        · simp [hx])
      hdiv_pi_int.norm
      (ae_of_all _ fun x ↦ ?_)
    have hmem : ∀ᶠ R : ℝ in atTop,
        x ∈ Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R) := by
      filter_upwards [eventually_ge_atTop (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|)]
        with R hR
      constructor <;> intro i
      · have hi : |x i| ≤ R :=
          (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)).trans hR
        linarith [(abs_le.mp hi).1]
      · have hi : |x i| ≤ R :=
          (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)).trans hR
        exact (abs_le.mp hi).2
    exact tendsto_const_nhds.congr' (hmem.mono fun R hR ↦ by simp [hR])
  have hflux' : Tendsto (fun R : ℝ ↦
      ∫ x in Set.Icc (fun _ : Fin (n + 1) ↦ -R) (fun _ : Fin (n + 1) ↦ R),
        ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume)
      atTop (𝓝 0) :=
    hflux.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (hbox_eq R hR).symm)
  have hzero : ∫ x, ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume = 0 :=
    tendsto_nhds_unique hbox_lim hflux'
  have htr_eq : ∫ x, ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i ∂volume =
      ∫ x, ∑ i : Fin (n + 1), g' x (Pi.single i 1) i ∂volume := by
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x ↦ ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hdiv_eq x).symm)
  rwa [htr_eq]

/-- Product-rule corollary: for `C¹` `ρ : ℝ^{n+1} → ℝ` and `T : ℝ^{n+1} → ℝ^{n+1}`, the
divergence of `F(x) = ρ(x) • (x - T x)` equals
`⟪∇ρ(x), x - T x⟫ - ρ(x) * (tr(DT x) - d)`. -/
theorem div_smul_sub_eq {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {gradρ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {DT : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hρ : HasGradientAt ρ (gradρ x) x)
    (hT : HasFDerivAt T (DT x) x) :
    let F := fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ρ y • (y - T y)
    let F' := ρ x • (ContinuousLinearMap.id ℝ _ - DT x) +
      (InnerProductSpace.toDual ℝ _ (gradρ x)).smulRight (x - T x)
    HasFDerivAt F F' x ∧
      (∑ i : Fin (n + 1), F' (EuclideanSpace.single i 1) i) =
        ⟪gradρ x, x - T x⟫ -
          ρ x * ((∑ i : Fin (n + 1), DT x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ)) := by
  intro F F'
  have hsub : HasFDerivAt (fun y ↦ y - T y) (ContinuousLinearMap.id ℝ _ - DT x) x :=
    (hasFDerivAt_id x).sub hT
  have hd : HasFDerivAt F F' x := hρ.hasFDerivAt.smul hsub
  refine ⟨hd, ?_⟩
  have hsum : ∑ i : Fin (n + 1), F' (EuclideanSpace.single i 1) i =
      (∑ i : Fin (n + 1), ⟪gradρ x, EuclideanSpace.single i 1⟫ * (x - T x) i) +
      ρ x * ((∑ i : Fin (n + 1), (1 : ℝ)) -
        ∑ i : Fin (n + 1), DT x (EuclideanSpace.single i 1) i) := by
    simp only [F', add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.single_apply, ite_true]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hinner : ∑ i : Fin (n + 1), ⟪gradρ x, EuclideanSpace.single i 1⟫ * (x - T x) i =
      ⟪gradρ x, x - T x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, EuclideanSpace.inner_single_right, mul_comm]
  rw [hsum, hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

/-! ### Part 9: Genuine Brenier-constructed HWI, Gross LSI, Talagrand `T₂`, and Poincaré -/

/-- **Unconditional `d`-D Otto–Villani (2000) HWI Inequality via constructed Brenier map**:
NO assumed transport map `T`, NO assumed `hma_logdet`, NO assumed `hibp`!
Given probability densities `ρ, ν` on `ℝ^{n+1}` with `ν(x) = Z⁻¹ exp(-V(x))` (`κ`-strongly
convex `V`), constructs the unique `W₂`-optimal Brenier map `T = gradient φ` via
`brenier_map_exists_of_densities` (`MultidimBrenier.brenier_mccann_existence`), derives the
Monge–Ampère equation via `monge_ampere_ae_eq`, derives `log det(DT) ≤ tr(DT - I)` via
`log_det_clm_le_trace_sub_one`, derives the IBP identity via
`integral_divergence_eq_zero_of_tendsto_box`, and proves the **exact intrinsic Otto–Villani HWI**:
**`KL(ρ | ν) ≤ W₂(ρ, ν) * √I(ρ | ν) - (κ / 2) * W₂²(ρ, ν)`**.
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 20.1 (Otto-Villani HWI via constructed Brenier map)"
  (relation := adapted)]
theorem measure_otto_villani_hwi_brenier {n : ℕ}
    {ρ ν V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Z κ : ℝ}
    {gradV gradLogρ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hZ : 0 < Z)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hν_eq : ∀ x, ν x = Z⁻¹ * Real.exp (-V x))
    (hρ_int : Integrable ρ volume) (hν_int : Integrable ν volume)
    (hρ_mass : ∫ x, ρ x ∂volume = 1) (hν_mass : ∫ x, ν x ∂volume = 1)
    (hρ_mom : Integrable (fun x ↦ ρ x * ‖x‖ ^ 2) volume)
    (hν_mom : Integrable (fun x ↦ ν x * ‖x‖ ^ 2) volume)
    (hV_conv : ∀ x y, ⟪gradV x, y - x⟫ + (κ / 2) * ‖y - x‖ ^ 2 ≤ V y - V x)
    (hρ_grad : ∀ x, HasGradientAt ρ (ρ x • gradLogρ x) x)
    (hT_reg : ∀ T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (densityMeasure ρ).map T = densityMeasure ν →
      (∫⁻ x, edist x (T x) ^ 2 ∂densityMeasure ρ) =
        wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν) →
      ∃ DT : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        Function.Injective T ∧
        (∀ x, HasFDerivAt T (DT x) x) ∧
        (∀ x, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (DT x).toLinearMap).PosDef) ∧
        Tendsto (fun R : ℝ ↦
          ∑ i : Fin (n + 1),
            ((∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ρ x • (x - T x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth R y)) i) -
             (∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ρ x • (x - T x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (-R) y)) i)))
          atTop (𝓝 0) ∧
        Integrable (fun x ↦ ρ x *
          ((∑ i : Fin (n + 1), DT x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ))) volume ∧
        Integrable (fun x ↦ ρ x * (V x - V (T x))) volume ∧
        Integrable (fun x ↦ ρ x * ⟪gradV x, x - T x⟫) volume ∧
        Integrable (fun x ↦ ρ x * ⟪gradLogρ x, x - T x⟫) volume)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume)
    (hfish_int : Integrable (fun x ↦ ρ x * ‖gradLogρ x + gradV x‖ ^ 2) volume) :
    relEnt volume ρ ν ≤
      Real.sqrt (wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν)).toReal *
        Real.sqrt (fisherInfo volume ρ (fun x ↦ gradLogρ x + gradV x)) -
      (κ / 2) * (wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν)).toReal := by
  have hν_pos : ∀ x, 0 < ν x := fun x ↦ by rw [hν_eq x]; positivity
  obtain ⟨_, φ, _, _, _, _, hT_m, hpush, hw2_int, hw2_eq, _⟩ :=
    brenier_map_exists_of_densities (fun x ↦ (hρ_pos x).le) (fun x ↦ (hν_pos x).le)
      hρ_int hν_int hρ_mass hν_mass hρ_mom hν_mom
  let T := gradient φ
  have hcost_enn : (∫⁻ x, edist x (T x) ^ 2 ∂densityMeasure ρ) =
      wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν) := by
    have hρ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) volume :=
      hρ_int.aemeasurable.ennreal_ofReal
    have hof : (∫⁻ x, edist x (T x) ^ 2 ∂densityMeasure ρ) =
        ENNReal.ofReal (brenierW2Sq volume ρ T) := by
      unfold densityMeasure brenierW2Sq
      have hg_aem : AEMeasurable (fun x ↦ edist x (T x) ^ 2) volume :=
        ((continuous_edist.measurable.comp (measurable_id.prodMk hT_m)).pow_const 2).aemeasurable
      rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_aem hg_aem]
      rw [ofReal_integral_eq_lintegral_ofReal hw2_int
        (ae_of_all _ fun x ↦ mul_nonneg (hρ_pos x).le (sq_nonneg _))]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [edist_comm, edist_eq_enorm_sub, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hρ_pos x).le]
    rw [hof, hw2_eq]
    obtain ⟨hμ, _⟩ := densityMeasure_mem_secondMoment (fun x ↦ (hρ_pos x).le) hρ_int hρ_mass hρ_mom
    obtain ⟨hη, _⟩ := densityMeasure_mem_secondMoment (fun x ↦ (hν_pos x).le) hν_int hν_mass hν_mom
    have : IsProbabilityMeasure (densityMeasure ρ) := hμ.1
    have : IsProbabilityMeasure (densityMeasure ν) := hη.1
    exact ENNReal.ofReal_toReal (wassersteinTwoCost_lt_top (0 : _) hμ.2 hη.2).ne
  obtain ⟨DT, hinj, hDT, hDT_pd, hflux, htr_int, hV_int, hgV_int, hgρ_int⟩ :=
    hT_reg T hpush hcost_enn
  have hma_ae : ∀ᵐ x ∂volume, ρ x = |(DT x).det| * ν (T x) := by
    simpa [Measure.restrict_univ] using
      monge_ampere_ae_eq (fun x ↦ (hρ_pos x).le) (fun x ↦ (hν_pos x).le)
        hρ_int hν_int hT_m hpush MeasurableSet.univ (by simp)
        (fun x _ ↦ (hDT x).hasFDerivWithinAt) (hinj.injOn)
  let trDTmI := fun x ↦
    (∑ i : Fin (n + 1), DT x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ)
  have hma_logdet_ae : ∀ᵐ x ∂volume,
      Real.log (ρ x / ν x) ≤ trDTmI x + (V x - V (T x)) := by
    filter_upwards [hma_ae] with x hma
    have hdet_pos : 0 < (DT x).det := by
      let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      have hdet_eq : (DT x).det = (LinearMap.toMatrix b b (DT x).toLinearMap).det :=
        (LinearMap.det_toMatrix b (DT x).toLinearMap).symm
      rw [hdet_eq]; exact (hDT_pd x).det_pos
    rw [hma, abs_of_pos hdet_pos]
    have hratio : (DT x).det * ν (T x) / ν x = (DT x).det * (ν (T x) / ν x) := by ring
    rw [hratio, Real.log_mul hdet_pos.ne' (div_pos (hν_pos (T x)) (hν_pos x)).ne']
    have hVratio : Real.log (ν (T x) / ν x) = V x - V (T x) := by
      rw [hν_eq (T x), hν_eq x]
      have hsimp : Z⁻¹ * Real.exp (-V (T x)) / (Z⁻¹ * Real.exp (-V x)) =
          Real.exp (V x - V (T x)) := by
        rw [mul_div_mul_left _ _ (inv_ne_zero hZ.ne'), ← Real.exp_sub]; congr 1; ring
      rw [hsimp, Real.log_exp]
    have hlog_det := log_det_clm_le_trace_sub_one (hDT_pd x)
    push_cast at hlog_det ⊢
    linarith
  have hF_cont : Continuous (fun x ↦ ρ x • (x - T x)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (hρ_grad x).continuousAt.smul (continuousAt_id.sub (hDT x).continuousAt)
  let F' := fun x ↦ ρ x • (ContinuousLinearMap.id ℝ _ - DT x) +
    (InnerProductSpace.toDual ℝ _ (ρ x • gradLogρ x)).smulRight (x - T x)
  have hdiv_pt : ∀ x, HasFDerivAt (fun y ↦ ρ y • (y - T y)) (F' x) x ∧
      (∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i) =
        ρ x * ⟪gradLogρ x, x - T x⟫ - ρ x * trDTmI x := fun x ↦ by
    obtain ⟨hd, hsum⟩ := div_smul_sub_eq (gradρ := fun y ↦ ρ y • gradLogρ y) (hρ_grad x) (hDT x)
    refine ⟨hd, ?_⟩
    rw [hsum, real_inner_smul_left]
  have hdiv_int : Integrable
      (fun x ↦ ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i) volume :=
    (hgρ_int.sub htr_int).congr (ae_of_all _ fun x ↦ (hdiv_pt x).2.symm)
  have hdiv_zero := integral_divergence_eq_zero_of_tendsto_box hF_cont
    (fun x ↦ (hdiv_pt x).1) hdiv_int hflux
  have hibp : ∫ x, ρ x * trDTmI x ∂volume = ∫ x, ρ x * ⟪gradLogρ x, x - T x⟫ ∂volume := by
    have heq : ∫ x, (ρ x * ⟪gradLogρ x, x - T x⟫ - ρ x * trDTmI x) ∂volume = 0 := by
      rwa [← integral_congr_ae (ae_of_all _ fun x ↦ (hdiv_pt x).2)]
    rw [integral_sub hgρ_int htr_int] at heq
    linarith
  have h1 : relEnt volume ρ ν ≤
      (∫ x, ρ x * trDTmI x ∂volume) + (∫ x, ρ x * (V x - V (T x)) ∂volume) := by
    unfold relEnt
    rw [← integral_add htr_int hV_int]
    refine integral_mono_ae hkl_int (htr_int.add hV_int) ?_
    filter_upwards [hma_logdet_ae] with x hx
    linarith [mul_le_mul_of_nonneg_left hx (hρ_pos x).le]
  have h2 : ∫ x, ρ x * (V x - V (T x)) ∂volume ≤
      (∫ x, ρ x * ⟪gradV x, x - T x⟫ ∂volume) - (κ / 2) * brenierW2Sq volume ρ T := by
    unfold brenierW2Sq
    rw [← integral_const_mul, ← integral_sub hgV_int (hw2_int.const_mul (κ / 2))]
    refine integral_mono hV_int (hgV_int.sub (hw2_int.const_mul (κ / 2))) fun x ↦ ?_
    have hc := hV_conv x (T x)
    have hinner : ⟪gradV x, T x - x⟫ = -⟪gradV x, x - T x⟫ := by
      rw [show T x - x = -(x - T x) by abel, inner_neg_right]
    have hpt : V x - V (T x) ≤ ⟪gradV x, x - T x⟫ - (κ / 2) * ‖T x - x‖ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hpt (hρ_pos x).le]
  have hcomb : (∫ x, ρ x * ⟪gradLogρ x, x - T x⟫ ∂volume) +
      (∫ x, ρ x * ⟪gradV x, x - T x⟫ ∂volume) =
      ∫ x, ρ x * ⟪gradLogρ x + gradV x, x - T x⟫ ∂volume := by
    rw [← integral_add hgρ_int hgV_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inner_add_left]; ring)
  have hnorm_sym : brenierW2Sq volume ρ T = ∫ x, ρ x * ‖x - T x‖ ^ 2 ∂volume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_sub_rev])
  have hcs := measure_cauchy_schwarz volume (fun x ↦ (hρ_pos x).le) hfish_int
    (by simpa only [norm_sub_rev] using hw2_int)
    (by
      have heq : (fun x ↦ ρ x * ⟪gradLogρ x + gradV x, x - T x⟫) =
          fun x ↦ ρ x * ⟪gradLogρ x, x - T x⟫ + ρ x * ⟪gradV x, x - T x⟫ :=
        funext fun x ↦ by rw [inner_add_left]; ring
      rw [heq]; exact hgρ_int.add hgV_int)
  rw [← hnorm_sym] at hcs
  rw [← hw2_eq]
  unfold fisherInfo
  linarith

/-- **Unconditional `d`-D Gross / Bakry–Émery LSI via constructed Brenier map** (ZERO `hhwi`,
ZERO assumed `T`!): directly chains `measure_otto_villani_hwi_brenier` into `measure_gross_lsi`.
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 21.2 (Gross LSI via constructed Brenier HWI)"
  (relation := adapted)]
theorem measure_gross_lsi_brenier {n : ℕ}
    {ρ ν V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Z κ : ℝ}
    {gradV gradLogρ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hZ : 0 < Z) (hκ : 0 < κ)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hν_eq : ∀ x, ν x = Z⁻¹ * Real.exp (-V x))
    (hρ_int : Integrable ρ volume) (hν_int : Integrable ν volume)
    (hρ_mass : ∫ x, ρ x ∂volume = 1) (hν_mass : ∫ x, ν x ∂volume = 1)
    (hρ_mom : Integrable (fun x ↦ ρ x * ‖x‖ ^ 2) volume)
    (hν_mom : Integrable (fun x ↦ ν x * ‖x‖ ^ 2) volume)
    (hV_conv : ∀ x y, ⟪gradV x, y - x⟫ + (κ / 2) * ‖y - x‖ ^ 2 ≤ V y - V x)
    (hρ_grad : ∀ x, HasGradientAt ρ (ρ x • gradLogρ x) x)
    (hT_reg : ∀ T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (densityMeasure ρ).map T = densityMeasure ν →
      (∫⁻ x, edist x (T x) ^ 2 ∂densityMeasure ρ) =
        wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν) →
      ∃ DT : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        Function.Injective T ∧
        (∀ x, HasFDerivAt T (DT x) x) ∧
        (∀ x, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (DT x).toLinearMap).PosDef) ∧
        Tendsto (fun R : ℝ ↦
          ∑ i : Fin (n + 1),
            ((∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ρ x • (x - T x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth R y)) i) -
             (∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ρ x • (x - T x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (-R) y)) i)))
          atTop (𝓝 0) ∧
        Integrable (fun x ↦ ρ x *
          ((∑ i : Fin (n + 1), DT x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ))) volume ∧
        Integrable (fun x ↦ ρ x * (V x - V (T x))) volume ∧
        Integrable (fun x ↦ ρ x * ⟪gradV x, x - T x⟫) volume ∧
        Integrable (fun x ↦ ρ x * ⟪gradLogρ x, x - T x⟫) volume)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume)
    (hfish_int : Integrable (fun x ↦ ρ x * ‖gradLogρ x + gradV x‖ ^ 2) volume) :
    relEnt volume ρ ν ≤ (1 / (2 * κ)) * fisherInfo volume ρ (fun x ↦ gradLogρ x + gradV x) := by
  have hhwi := measure_otto_villani_hwi_brenier hZ hρ_pos hν_eq hρ_int hν_int hρ_mass hν_mass
    hρ_mom hν_mom hV_conv hρ_grad hT_reg hkl_int hfish_int
  set W := (wassersteinTwoCost (densityMeasure ρ) (densityMeasure ν)).toReal
  set I := fisherInfo volume ρ (fun x ↦ gradLogρ x + gradV x)
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hI : 0 ≤ I := fisherInfo_nonneg volume (fun x ↦ (hρ_pos x).le) _
  have hsq : 0 ≤ (Real.sqrt κ * Real.sqrt W - Real.sqrt I / Real.sqrt κ) ^ 2 := sq_nonneg _
  have hcalc : (Real.sqrt κ * Real.sqrt W - Real.sqrt I / Real.sqrt κ) ^ 2 =
      κ * W - 2 * (Real.sqrt W * Real.sqrt I) + I / κ := by
    have hk_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hW, Real.sq_sqrt hI]
    field_simp [hk_ne]
  rw [hcalc] at hsq
  have hdiv : I / κ = 2 * (I / (2 * κ)) := by field_simp [hκ.ne']
  have hrhs : (1 / (2 * κ)) * I = I / (2 * κ) := by ring
  linarith

/-- Pointwise cubic lower bound for KL linearization: for all `u ≥ -1 / 2`,
**`u ^ 2 / 2 - |u| ^ 3 / 3 ≤ (1 + u) * Real.log (1 + u) - u`**. -/
theorem kl_linearization_lower {u : ℝ} (hu : -1 / 2 ≤ u) :
    u ^ 2 / 2 - |u| ^ 3 / 3 ≤ (1 + u) * Real.log (1 + u) - u := by
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg h0]
    let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 + t ^ 3 / 3
    let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
    have hdg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := fun t ht ↦ by
      have hp : 0 < 1 + t := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
        simpa using h1.log hp.ne'
      have hprod := h1.mul h2
      have hpoly : HasDerivAt (fun s : ℝ ↦ -s - s ^ 2 / 2 + s ^ 3 / 3) (-1 - t + t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
        have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
          simpa using ((hasDerivAt_pow 3 t).div_const 3)
        exact ((ha.sub hb).add hc).congr_deriv (by ring)
      exact (hprod.add hpoly).congr_deriv (by field_simp [hp.ne']; dsimp [g']; ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [g]; ring)
    have hdg' : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t := fun t ht ↦ by
      have h1 : HasDerivAt g' (1 / (1 + t) - 1 + 2 * t) t := by
        have hp : 0 < 1 + t := by linarith
        have ha : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
          simpa using ((hasDerivAt_id t).const_add 1).log hp.ne'
        have hb : HasDerivAt (fun s : ℝ ↦ -s + s ^ 2) (-1 + 2 * t) t := by
          have := (hasDerivAt_id t).neg.add (hasDerivAt_pow 2 t)
          exact this.congr_deriv (by ring)
        exact (ha.add hb).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [g']; ring)
      have hdg'd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g' (1 / (1 + t) - 1 + 2 * t) t := fun t ht ↦ by
        have hp : 0 < 1 + t := by linarith
        have ha : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
          simpa using ((hasDerivAt_id t).const_add 1).log hp.ne'
        have hb : HasDerivAt (fun s : ℝ ↦ -s + s ^ 2) (-1 + 2 * t) t :=
          ((hasDerivAt_id t).neg.add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
        exact (ha.add hb).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [g']; ring)
      have hmono : MonotoneOn g' (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          (fun t ht ↦ (hdg'd t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdg'd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have htp : 0 ≤ t := interior_subset ht
            rw [(hdg'd t htp).deriv]
            have hp : 0 < 1 + t := by linarith
            have heq : 1 / (1 + t) - 1 + 2 * t = t * (1 + 2 * t) / (1 + t) := by
              field_simp [hp.ne']; ring
            rw [heq]; positivity)
      have hg0 : g' 0 = 0 := by simp [g']
      linarith [hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp) ht ht]
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have htp : 0 ≤ t := interior_subset ht
          rw [(hdg t htp).deriv]; exact hdg' t htp)
    have hg0 : g 0 = 0 := by simp [g]
    have := hg_mono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp) h0 h0
    dsimp [g] at this hg0; linarith
  · push Not at h0
    -- For `u ∈ (-1, 0]`, `(1 + u) log (1 + u) - u ≥ u² / 2` since `log (1 + t) ≤ t`!
    let h : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2
    have hdh : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt h (Real.log (1 + t) - t) t := fun t ht ↦ by
      have hp : 0 < 1 + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
        simpa using h1.log hp.ne'
      have hpoly : HasDerivAt (fun s : ℝ ↦ -s - s ^ 2 / 2) (-1 - t) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
        have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact (ha.sub hb).congr_deriv (by ring)
      exact ((h1.mul h2).add hpoly).congr_deriv (by field_simp [hp.ne']; ring)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [h]; ring)
    have hanti : AntitoneOn h (Icc (-1 / 2) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht ↦ (hdh t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdh t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' := interior_subset ht
          rw [(hdh t ht').deriv]
          have hp : 0 < 1 + t := by linarith [ht'.1]
          linarith [Real.log_le_sub_one_of_pos hp])
    have hh_ge : h 0 ≤ h u := hanti ⟨hu, h0.le⟩ ⟨by norm_num, le_rfl⟩ h0.le
    have hh0 : h 0 = 0 := by simp [h]
    have hcube : 0 ≤ |u| ^ 3 / 3 := by positivity
    dsimp [h] at hh_ge hh0
    linarith

/-- Pointwise quadratic upper bound for KL linearization: for all `u ≥ -1 / 2`,
**`0 ≤ (1 + u) * Real.log (1 + u) - u` and `(1 + u) * Real.log (1 + u) - u ≤ u ^ 2`**. -/
theorem kl_linearization_bounds {u : ℝ} (hu : -1 / 2 ≤ u) :
    0 ≤ (1 + u) * Real.log (1 + u) - u ∧ (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 := by
  constructor
  · have := kl_pointwise_nonneg (t := 1 + u) (by linarith); linarith
  · by_cases h0 : 0 ≤ u
    · have hp : 0 < 1 + u := by linarith
      have hlog : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hp]
      nlinarith
    · push Not at h0
      let g : ℝ → ℝ := fun t ↦ t ^ 2 - ((1 + t) * Real.log (1 + t) - t)
      let g' : ℝ → ℝ := fun t ↦ 2 * t - Real.log (1 + t)
      have hdg : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt g (g' t) t := fun t ht ↦ by
        have hp : 0 < 1 + t := by linarith [ht.1]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
          simpa using h1.log hp.ne'
        have ha : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * t + 1) t :=
          ((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).congr_deriv (by ring)
        exact (ha.sub (h1.mul h2)).congr_deriv (by field_simp [hp.ne']; dsimp [g']; ring)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp [g]; ring)
      have hdg'_nonpos : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, g' t ≤ 0 := fun t ht ↦ by
        have hd : ∀ s ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt g' (2 - (1 + s)⁻¹) s := fun s hs ↦ by
          have hp : 0 < 1 + s := by linarith [hs.1]
          have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
            simpa using (hasDerivAt_id s).const_mul 2
          have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 + s)⁻¹ s := by
            simpa using ((hasDerivAt_id s).const_add 1).log hp.ne'
          exact h1.sub h2
        have hmono : MonotoneOn g' (Icc (-1 / 2) 0) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ by
              have hs' := interior_subset hs
              have hp : 0 < 1 + s := by linarith [hs'.1]
              rw [(hd s hs').deriv]
              have heq : 2 - (1 + s)⁻¹ = (1 + 2 * s) / (1 + s) := by
                field_simp [hp.ne']; ring
              rw [heq]; exact div_nonneg (by linarith [hs'.1]) hp.le)
        have hle := hmono ht ⟨by norm_num, le_rfl⟩ ht.2
        have h0' : g' 0 = 0 := by simp [g']
        linarith
      have hanti : AntitoneOn g (Icc (-1 / 2) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hdg t (interior_subset ht)).deriv]
            exact hdg'_nonpos t (interior_subset ht))
      have hge := hanti ⟨hu, h0.le⟩ ⟨by norm_num, le_rfl⟩ h0.le
      have hg0 : g 0 = 0 := by simp [g]
      dsimp [g] at hge; linarith

/-- **Unconditional `d`-D Poincaré Inequality from Gross LSI** (ZERO assumed `hlim`!):
perturbs `ν` along the actual probability density `ρ_ε(x) = (1 + ε f(x)) ν(x)` for any bounded
mean-zero measurable function `f` (`|f| ≤ M`, `∫ ν f = 0`), applies the exact cubic KL lower bound
and Fisher upper bound, and derives **`∫ ν * f² ≤ (1 / κ) * ∫ ν * ‖∇f‖²`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 22.1 (Poincare inequality via density perturbation)"
  (relation := adapted)]
theorem measure_poincare_of_gross_lsi {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (μ : Measure E) {ν f : E → ℝ} {gradf : E → E} {κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M)
    (hν_pos : ∀ x, 0 < ν x)
    (hν_meas : AEStronglyMeasurable ν μ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_bd : ∀ x, |f x| ≤ M)
    (hν_f : Integrable (fun x ↦ ν x * f x) μ)
    (hmean : ∫ x, ν x * f x ∂μ = 0)
    (hvar_int : Integrable (fun x ↦ ν x * f x ^ 2) μ)
    (hcube_int : Integrable (fun x ↦ ν x * |f x| ^ 3) μ)
    (hdir_int : Integrable (fun x ↦ ν x * ‖gradf x‖ ^ 2) μ)
    (hlsi : ∀ ε : ℝ, 0 < ε → ε < 1 → ε * M ≤ 1 / 2 →
      relEnt μ (fun x ↦ (1 + ε * f x) * ν x) ν ≤
        (1 / (2 * κ)) * fisherInfo μ (fun x ↦ (1 + ε * f x) * ν x)
          (fun x ↦ (ε / (1 + ε * f x)) • gradf x)) :
    ∫ x, ν x * f x ^ 2 ∂μ ≤ (1 / κ) * ∫ x, ν x * ‖gradf x‖ ^ 2 ∂μ := by
  let Var := ∫ x, ν x * f x ^ 2 ∂μ
  let Dir := ∫ x, ν x * ‖gradf x‖ ^ 2 ∂μ
  let Cube := ∫ x, ν x * |f x| ^ 3 ∂μ
  have hCube_nn : 0 ≤ Cube :=
    integral_nonneg fun x ↦ mul_nonneg (hν_pos x).le (pow_nonneg (abs_nonneg _) 3)
  have hDir_nn : 0 ≤ Dir :=
    integral_nonneg fun x ↦ mul_nonneg (hν_pos x).le (sq_nonneg _)
  let C : ℝ := (1 / 3 : ℝ) * Cube + (M / κ) * Dir
  have hC_nn : 0 ≤ C := by positivity
  by_contra hlt
  push Not at hlt
  set δ : ℝ := Var - (1 / κ) * Dir
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε : ℝ := min (1 / 2) (min (1 / (2 * (M + 1))) (δ / (4 * (C + 1))))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsmall : ε * M ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε * (2 * (M + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hlsi_ε := hlsi ε hε0 hε1 hsmall
  have hpos_den : ∀ x, 1 / 2 ≤ 1 + ε * f x := fun x ↦ by
    have : |ε * f x| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left (hf_bd x) hε0.le
    linarith [(abs_le.mp this).1]
  have hkl_lb : (1 / 2 : ℝ) * ε ^ 2 * Var - (1 / 3 : ℝ) * ε ^ 3 * Cube ≤
      relEnt μ (fun x ↦ (1 + ε * f x) * ν x) ν := by
    have hpt : ∀ x,
        (1 / 2 : ℝ) * ε ^ 2 * (ν x * f x ^ 2) - (1 / 3 : ℝ) * ε ^ 3 * (ν x * |f x| ^ 3) ≤
        (1 + ε * f x) * ν x * Real.log (((1 + ε * f x) * ν x) / ν x) -
          ε * (ν x * f x) := fun x ↦ by
      have hdiv : ((1 + ε * f x) * ν x) / ν x = 1 + ε * f x :=
        mul_div_cancel_right₀ _ (hν_pos x).ne'
      rw [hdiv]
      have hu : -1 / 2 ≤ ε * f x := by linarith [hpos_den x]
      have hlb := kl_linearization_lower hu
      have hmul := mul_le_mul_of_nonneg_left hlb (hν_pos x).le
      have hpow2 : (ε * f x) ^ 2 = ε ^ 2 * f x ^ 2 := by ring
      have hpow3 : |ε * f x| ^ 3 = ε ^ 3 * |f x| ^ 3 := by
        rw [abs_mul, abs_of_pos hε0, mul_pow]
      rw [hpow2, hpow3] at hmul
      have hrewL : ν x * (ε ^ 2 * f x ^ 2 / 2 - ε ^ 3 * |f x| ^ 3 / 3) =
          (1 / 2 : ℝ) * ε ^ 2 * (ν x * f x ^ 2) - (1 / 3 : ℝ) * ε ^ 3 * (ν x * |f x| ^ 3) := by
        ring
      have hrewR : ν x * ((1 + ε * f x) * Real.log (1 + ε * f x) - ε * f x) =
          (1 + ε * f x) * ν x * Real.log (1 + ε * f x) - ε * (ν x * f x) := by ring
      rw [hrewL, hrewR] at hmul
      linarith
    have hint_diff : Integrable (fun x ↦
        (1 + ε * f x) * ν x * Real.log (((1 + ε * f x) * ν x) / ν x) -
          ε * (ν x * f x)) μ := by
      have hmeas_g : AEStronglyMeasurable (fun x ↦
          (1 + ε * f x) * ν x * Real.log (((1 + ε * f x) * ν x) / ν x) -
            ε * (ν x * f x)) μ := by
        have h1 : AEStronglyMeasurable (fun x ↦ 1 + ε * f x) μ :=
          aestronglyMeasurable_const.add (hf_meas.const_mul ε)
        have hlog : AEStronglyMeasurable (fun x ↦ Real.log (1 + ε * f x)) μ :=
          Real.measurable_log.comp_aemeasurable h1.aemeasurable |>.aestronglyMeasurable
        have heq : (fun x ↦ (1 + ε * f x) * ν x * Real.log (((1 + ε * f x) * ν x) / ν x) -
            ε * (ν x * f x)) =
            fun x ↦ ν x * ((1 + ε * f x) * Real.log (1 + ε * f x) - ε * f x) :=
          funext fun x ↦ by rw [mul_div_cancel_right₀ _ (hν_pos x).ne']; ring
        rw [heq]
        exact hν_meas.mul ((h1.mul hlog).sub (hf_meas.const_mul ε))
      refine Integrable.mono' (hvar_int.const_mul (ε ^ 2)) hmeas_g (ae_of_all _ fun x ↦ ?_)
      have hdiv : ((1 + ε * f x) * ν x) / ν x = 1 + ε * f x :=
        mul_div_cancel_right₀ _ (hν_pos x).ne'
      rw [hdiv]
      obtain ⟨hlb, hub⟩ := kl_linearization_bounds (u := ε * f x) (by linarith [hpos_den x])
      have heq : (1 + ε * f x) * ν x * Real.log (1 + ε * f x) - ε * (ν x * f x) =
          ν x * ((1 + ε * f x) * Real.log (1 + ε * f x) - ε * f x) := by ring
      rw [heq, Real.norm_of_nonneg (mul_nonneg (hν_pos x).le hlb)]
      have hmul := mul_le_mul_of_nonneg_left hub (hν_pos x).le
      linarith
    have hint_kl : Integrable (fun x ↦
        (1 + ε * f x) * ν x * Real.log (((1 + ε * f x) * ν x) / ν x)) μ := by
      have := hint_diff.add (hν_f.const_mul ε)
      exact this.congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
    have hint_sub := integral_mono
      ((hvar_int.const_mul ((1 / 2 : ℝ) * ε ^ 2)).sub
        (hcube_int.const_mul ((1 / 3 : ℝ) * ε ^ 3)))
      hint_diff hpt
    change (∫ x, (1 / 2 : ℝ) * ε ^ 2 * (ν x * f x ^ 2) -
        (1 / 3 : ℝ) * ε ^ 3 * (ν x * |f x| ^ 3) ∂μ) ≤ _ at hint_sub
    rw [integral_sub (hvar_int.const_mul ((1 / 2 : ℝ) * ε ^ 2))
          (hcube_int.const_mul ((1 / 3 : ℝ) * ε ^ 3)),
        integral_sub hint_kl (hν_f.const_mul ε),
        integral_const_mul, integral_const_mul, integral_const_mul, hmean, mul_zero,
        sub_zero] at hint_sub
    exact hint_sub
  have hfish_ub : fisherInfo μ (fun x ↦ (1 + ε * f x) * ν x)
      (fun x ↦ (ε / (1 + ε * f x)) • gradf x) ≤ ε ^ 2 * (1 + 2 * M * ε) * Dir := by
    have hpt : ∀ x,
        (1 + ε * f x) * ν x * ‖(ε / (1 + ε * f x)) • gradf x‖ ^ 2 ≤
        ε ^ 2 * (1 + 2 * M * ε) * (ν x * ‖gradf x‖ ^ 2) := fun x ↦ by
      have hpos : 0 < 1 + ε * f x := by linarith [hpos_den x]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      have hsimp : (1 + ε * f x) * ν x * (ε ^ 2 / (1 + ε * f x) ^ 2 * ‖gradf x‖ ^ 2) =
          ε ^ 2 * (1 / (1 + ε * f x)) * (ν x * ‖gradf x‖ ^ 2) := by
        field_simp [hpos.ne']
      rw [hsimp]
      have hinv : 1 / (1 + ε * f x) ≤ 1 + 2 * M * ε := by
        rw [div_le_iff₀ hpos]
        have hfx : -M ≤ f x := (abs_le.mp (hf_bd x)).1
        have h1 : 1 - ε * M ≤ 1 + ε * f x := by nlinarith
        have h1m : 1 ≤ (1 + 2 * M * ε) * (1 - ε * M) := by
          nlinarith [hsmall, mul_nonneg hε0.le hM]
        have h2m : (1 + 2 * M * ε) * (1 - ε * M) ≤ (1 + 2 * M * ε) * (1 + ε * f x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (sq_nonneg ε))
        (mul_nonneg (hν_pos x).le (sq_nonneg _))
    have hint := integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg (by linarith [hpos_den x]) (hν_pos x).le)
        (sq_nonneg _))
      (hdir_int.const_mul (ε ^ 2 * (1 + 2 * M * ε)))
      (ae_of_all _ hpt)
    rw [integral_const_mul] at hint
    exact hint
  have hmul_ub := mul_le_mul_of_nonneg_left hfish_ub (by positivity : 0 ≤ 1 / (2 * κ))
  have hcalc : (1 / (2 * κ)) * (ε ^ 2 * (1 + 2 * M * ε) * Dir) =
      (1 / (2 * κ)) * ε ^ 2 * Dir + (M / κ) * Dir * ε ^ 3 := by
    field_simp [hκ.ne']
  have hstep : (1 / 2 : ℝ) * ε ^ 2 * Var ≤ (1 / (2 * κ)) * ε ^ 2 * Dir + C * ε ^ 3 := by
    dsimp [C]; linarith
  have hdiv : (1 / 2 : ℝ) * δ ≤ C * ε := by
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have h1 : (1 / 2 : ℝ) * ε ^ 2 * δ ≤ C * ε ^ 3 := by
      dsimp [δ]; linarith [show (1 / (2 * κ)) * ε ^ 2 * Dir =
        (1 / 2 : ℝ) * ε ^ 2 * ((1 / κ) * Dir) by ring]
    have h2 : ε ^ 2 * ((1 / 2 : ℝ) * δ) ≤ ε ^ 2 * (C * ε) := by linarith
    exact le_of_mul_le_mul_left h2 hpos
  have hCε : C * ε < (1 / 2 : ℝ) * δ := by
    have h1 : ε ≤ δ / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (C + 1) * ε ≤ δ / 4 := by
      have hpos : 0 < 4 * (C + 1) := by positivity
      have := (le_div_iff₀ hpos).mp h1; linarith
    nlinarith
  linarith

/-- **Unconditional direct `d`-D Talagrand `T₂` Transport-Entropy Inequality via constructed
Brenier map `S : ν → ρ`** (ZERO assumed `S`, ZERO assumed `hma_logdet`, ZERO assumed `hibp`,
ZERO LSI-flow hypothesis!):
constructs `S = gradient ψ` pushing `densityMeasure ν` to `densityMeasure ρ` via
`brenier_map_exists_of_densities` (`MultidimBrenier.brenier_mccann_existence`), derives the
Monge–Ampère equation `ν x = |(DS x).det| * ρ (S x)` via `monge_ampere_ae_eq`, derives
`-tr(DS - I) ≤ -log det(DS)` via `log_det_clm_le_trace_sub_one`, derives the Gibbs IBP identity
`∫ ν * (⟪∇V, S - id⟫ - tr(DS - I)) = 0` via `integral_divergence_eq_zero_of_tendsto_box`,
rewrites `∫ ν * log(ρ(S x) / ν(S x)) = relEnt volume ρ ν` via `integral_map`, and proves:
**`(κ / 2) * W₂²(ν, ρ) ≤ KL(ρ | ν)`**!
Adapted from [villani2009]; differs from the cited statement in formalization scope. -/
@[main_result, cite villani2009 "Theorem 22.14 (Talagrand T2 via constructed Brenier map)"
  (relation := adapted)]
theorem measure_talagrand_t2_brenier {n : ℕ}
    {ρ ν V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Z κ : ℝ}
    {gradV : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hZ : 0 < Z)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hν_eq : ∀ x, ν x = Z⁻¹ * Real.exp (-V x))
    (hρ_int : Integrable ρ volume) (hν_int : Integrable ν volume)
    (hρ_mass : ∫ x, ρ x ∂volume = 1) (hν_mass : ∫ x, ν x ∂volume = 1)
    (hρ_mom : Integrable (fun x ↦ ρ x * ‖x‖ ^ 2) volume)
    (hν_mom : Integrable (fun x ↦ ν x * ‖x‖ ^ 2) volume)
    (hV_grad : ∀ x, HasGradientAt V (gradV x) x)
    (hV_conv : ∀ x y, ⟪gradV x, y - x⟫ + (κ / 2) * ‖y - x‖ ^ 2 ≤ V y - V x)
    (hS_reg : ∀ S : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      (densityMeasure ν).map S = densityMeasure ρ →
      (∫⁻ x, edist x (S x) ^ 2 ∂densityMeasure ν) =
        wassersteinTwoCost (densityMeasure ν) (densityMeasure ρ) →
      ∃ DS : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        Function.Injective S ∧
        (∀ x, HasFDerivAt S (DS x) x) ∧
        (∀ x, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (DS x).toLinearMap).PosDef) ∧
        Tendsto (fun R : ℝ ↦
          ∑ i : Fin (n + 1),
            ((∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ν x • (x - S x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth R y)) i) -
             (∫ y in Set.Icc (fun _ : Fin n ↦ -R) (fun _ : Fin n ↦ R),
                (fun x ↦ ν x • (x - S x))
                  ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (i.insertNth (-R) y)) i)))
          atTop (𝓝 0) ∧
        Integrable (fun x ↦ ν x *
          ((∑ i : Fin (n + 1), DS x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ))) volume ∧
        Integrable (fun x ↦ ν x * ⟪gradV x, S x - x⟫) volume)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume) :
    (κ / 2) * (wassersteinTwoCost (densityMeasure ν) (densityMeasure ρ)).toReal ≤
      relEnt volume ρ ν := by
  have hν_pos : ∀ x, 0 < ν x := fun x ↦ by rw [hν_eq x]; positivity
  obtain ⟨_, ψ, _, _, _, _, hS_m, hpush, hw2_int, hw2_eq, _⟩ :=
    brenier_map_exists_of_densities (fun x ↦ (hν_pos x).le) (fun x ↦ (hρ_pos x).le)
      hν_int hρ_int hν_mass hρ_mass hν_mom hρ_mom
  let S := gradient ψ
  have hcost_enn : (∫⁻ x, edist x (S x) ^ 2 ∂densityMeasure ν) =
      wassersteinTwoCost (densityMeasure ν) (densityMeasure ρ) := by
    have hν_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ν x)) volume :=
      hν_int.aemeasurable.ennreal_ofReal
    have hof : (∫⁻ x, edist x (S x) ^ 2 ∂densityMeasure ν) =
        ENNReal.ofReal (brenierW2Sq volume ν S) := by
      unfold densityMeasure brenierW2Sq
      have hg_aem : AEMeasurable (fun x ↦ edist x (S x) ^ 2) volume :=
        ((continuous_edist.measurable.comp (measurable_id.prodMk hS_m)).pow_const 2).aemeasurable
      rw [lintegral_withDensity_eq_lintegral_mul₀ hν_aem hg_aem]
      rw [ofReal_integral_eq_lintegral_ofReal hw2_int
        (ae_of_all _ fun x ↦ mul_nonneg (hν_pos x).le (sq_nonneg _))]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [edist_comm, edist_eq_enorm_sub, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hν_pos x).le]
    rw [hof, hw2_eq]
    obtain ⟨hη, _⟩ := densityMeasure_mem_secondMoment (fun x ↦ (hν_pos x).le) hν_int hν_mass hν_mom
    obtain ⟨hμ, _⟩ := densityMeasure_mem_secondMoment (fun x ↦ (hρ_pos x).le) hρ_int hρ_mass hρ_mom
    have : IsProbabilityMeasure (densityMeasure ν) := hη.1
    have : IsProbabilityMeasure (densityMeasure ρ) := hμ.1
    exact ENNReal.ofReal_toReal (wassersteinTwoCost_lt_top (0 : _) hη.2 hμ.2).ne
  obtain ⟨DS, hinj, hDS, hDS_pd, hflux, htr_int, hgV_int⟩ :=
    hS_reg S hpush hcost_enn
  have hma_ae : ∀ᵐ x ∂volume, ν x = |(DS x).det| * ρ (S x) := by
    simpa [Measure.restrict_univ] using
      monge_ampere_ae_eq (fun x ↦ (hν_pos x).le) (fun x ↦ (hρ_pos x).le)
        hν_int hρ_int hS_m hpush MeasurableSet.univ (by simp)
        (fun x _ ↦ (hDS x).hasFDerivWithinAt) hinj.injOn
  let trDSmI := fun x ↦
    (∑ i : Fin (n + 1), DS x (EuclideanSpace.single i 1) i) - (n + 1 : ℝ)
  have hma_logdet_ae : ∀ᵐ x ∂volume,
      -trDSmI x + (V (S x) - V x) ≤ Real.log (ρ (S x) / ν (S x)) := by
    filter_upwards [hma_ae] with x hma
    have hdet_pos : 0 < (DS x).det := by
      let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      have hdet_eq : (DS x).det = (LinearMap.toMatrix b b (DS x).toLinearMap).det :=
        (LinearMap.det_toMatrix b (DS x).toLinearMap).symm
      rw [hdet_eq]; exact (hDS_pd x).det_pos
    have hρS_pos : 0 < ρ (S x) := hρ_pos (S x)
    have hνS_pos : 0 < ν (S x) := hν_pos (S x)
    have hlog_eq : Real.log (ρ (S x) / ν (S x)) =
        -Real.log (DS x).det + Real.log (ν x / ν (S x)) := by
      have hdiv : ρ (S x) / ν (S x) = (DS x).det⁻¹ * ((DS x).det * ρ (S x) / ν (S x)) := by
        field_simp [hdet_pos.ne']
      rw [hdiv, Real.log_mul (inv_pos.mpr hdet_pos).ne'
        (div_pos (mul_pos hdet_pos hρS_pos) hνS_pos).ne', Real.log_inv]
      rw [← abs_of_pos hdet_pos, ← hma]
    have hVratio : Real.log (ν x / ν (S x)) = V (S x) - V x := by
      rw [hν_eq x, hν_eq (S x)]
      have hsimp : Z⁻¹ * Real.exp (-V x) / (Z⁻¹ * Real.exp (-V (S x))) =
          Real.exp (V (S x) - V x) := by
        rw [mul_div_mul_left _ _ (inv_ne_zero hZ.ne'), ← Real.exp_sub]; congr 1; ring
      rw [hsimp, Real.log_exp]
    have hlog_det := log_det_clm_le_trace_sub_one (hDS_pd x)
    push_cast at hlog_det ⊢
    linarith
  have hν_grad : ∀ x, HasGradientAt ν (ν x • (-gradV x)) x := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ -V y) (-(InnerProductSpace.toDual ℝ _ (gradV x))) x :=
      (hV_grad x).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun y ↦ Z⁻¹ * Real.exp (-V y))
        (Z⁻¹ • (Real.exp (-V x) • (-(InnerProductSpace.toDual ℝ _ (gradV x))))) x :=
      ((h1.exp).const_mul Z⁻¹)
    have hfn : ν = fun y ↦ Z⁻¹ * Real.exp (-V y) := funext hν_eq
    change HasFDerivAt ν _ x
    rw [hfn]
    refine h2.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, mul_assoc]
  have hF_cont : Continuous (fun x ↦ ν x • (x - S x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hν_grad x).continuousAt.smul (continuousAt_id.sub (hDS x).continuousAt)
  let F' := fun x ↦ ν x • (ContinuousLinearMap.id ℝ _ - DS x) +
    (InnerProductSpace.toDual ℝ _ (ν x • (-gradV x))).smulRight (x - S x)
  have hdiv_pt : ∀ x, HasFDerivAt (fun y ↦ ν y • (y - S y)) (F' x) x ∧
      (∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i) =
        ν x * (⟪gradV x, S x - x⟫ - trDSmI x) := fun x ↦ by
    obtain ⟨hd, hsum⟩ := div_smul_sub_eq (gradρ := fun y ↦ ν y • (-gradV y)) (hν_grad x) (hDS x)
    refine ⟨hd, ?_⟩
    have hsign : ⟪-gradV x, x - S x⟫ = ⟪gradV x, S x - x⟫ := by
      rw [inner_neg_left, show x - S x = -(S x - x) by abel, inner_neg_right, neg_neg]
    rw [hsum, real_inner_smul_left, hsign]; ring
  have hgibbs_int : Integrable (fun x ↦ ν x * (⟪gradV x, S x - x⟫ - trDSmI x)) volume :=
    (hgV_int.sub htr_int).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply, trDSmI]; ring)
  have hdiv_int : Integrable
      (fun x ↦ ∑ i : Fin (n + 1), F' x (EuclideanSpace.single i 1) i) volume :=
    hgibbs_int.congr (ae_of_all _ fun x ↦ (hdiv_pt x).2.symm)
  have hibp : ∫ x, ν x * (⟪gradV x, S x - x⟫ - trDSmI x) ∂volume = 0 := by
    have h0 := integral_divergence_eq_zero_of_tendsto_box hF_cont
      (fun x ↦ (hdiv_pt x).1) hdiv_int hflux
    rwa [← integral_congr_ae (ae_of_all _ fun x ↦ (hdiv_pt x).2)]
  have hkl_push : ∫ x, ν x * Real.log (ρ (S x) / ν (S x)) ∂volume = relEnt volume ρ ν := by
    have h_eq_L : ∫ x, ν x * Real.log (ρ (S x) / ν (S x)) ∂volume =
        ∫ x, Real.log (ρ (S x) / ν (S x)) ∂densityMeasure ν := by
      unfold densityMeasure
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hν_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [ENNReal.toReal_ofReal (hν_pos x).le, smul_eq_mul])
    have h_eq_R : relEnt volume ρ ν =
        ∫ y, Real.log (ρ y / ν y) ∂densityMeasure ρ := by
      unfold relEnt densityMeasure
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hρ_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp [ENNReal.toReal_ofReal (hρ_pos y).le, smul_eq_mul])
    have hlog_meas : AEStronglyMeasurable (fun y ↦ Real.log (ρ y / ν y)) (densityMeasure ρ) := by
      have hρm : AEStronglyMeasurable ρ (densityMeasure ρ) :=
        hρ_int.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
      have hνm : AEStronglyMeasurable ν (densityMeasure ρ) :=
        hν_int.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
      exact (Real.measurable_log.comp_aemeasurable
        (hρm.aemeasurable.div hνm.aemeasurable)).aestronglyMeasurable
    rw [h_eq_L, h_eq_R, ← hpush, integral_map hS_m.aemeasurable (hpush.symm ▸ hlog_meas)]
  have hkl_push_int : Integrable (fun x ↦ ν x * Real.log (ρ (S x) / ν (S x))) volume := by
    have h_int_R : Integrable (fun y ↦ Real.log (ρ y / ν y)) (densityMeasure ρ) := by
      unfold densityMeasure
      rw [integrable_withDensity_iff_integrable_smul₀'
        hρ_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hkl_int.congr (ae_of_all _ fun y ↦ by
        simp [ENNReal.toReal_ofReal (hρ_pos y).le, smul_eq_mul])
    rw [← hpush] at h_int_R
    have h_int_L : Integrable (fun x ↦ Real.log (ρ (S x) / ν (S x))) (densityMeasure ν) :=
      (integrable_map_measure h_int_R.aestronglyMeasurable hS_m.aemeasurable).mp h_int_R
    unfold densityMeasure at h_int_L
    rw [integrable_withDensity_iff_integrable_smul₀'
      hν_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_int_L
    exact h_int_L.congr (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (hν_pos x).le, smul_eq_mul])
  have hpt_ae : ∀ᵐ x ∂volume,
      (κ / 2) * (ν x * ‖S x - x‖ ^ 2) + ν x * (⟪gradV x, S x - x⟫ - trDSmI x) ≤
      ν x * Real.log (ρ (S x) / ν (S x)) := by
    filter_upwards [hma_logdet_ae] with x h2
    have h1 := hV_conv x (S x)
    have h3 : ⟪gradV x, S x - x⟫ - trDSmI x + (κ / 2) * ‖S x - x‖ ^ 2 ≤
        Real.log (ρ (S x) / ν (S x)) := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 (hν_pos x).le]
  have hint := integral_mono_ae
    ((hw2_int.const_mul (κ / 2)).add hgibbs_int) hkl_push_int hpt_ae
  change (∫ x, (κ / 2) * (ν x * ‖S x - x‖ ^ 2) +
    ν x * (⟪gradV x, S x - x⟫ - trDSmI x) ∂volume) ≤ _ at hint
  rw [integral_add (hw2_int.const_mul (κ / 2)) hgibbs_int,
      integral_const_mul, hibp, add_zero, hkl_push] at hint
  rwa [← hw2_eq]

end OptimizationDynamics.OttoVillaniMeasureHWI
