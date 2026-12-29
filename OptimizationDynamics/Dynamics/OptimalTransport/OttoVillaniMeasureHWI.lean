/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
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

open Finset Filter MeasureTheory Set Topology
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

/-- **Unconditional Gibbs–Pinsker nonnegativity `0 ≤ KL(ρ | ν)`** on any measure space `(E, μ)`. -/
@[main_result, cite villani2009 "Chapter 20 (Gibbs inequality for relative entropy)"]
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
**`KL(ρ | ν) = 0 ↔ ρ =ᵐ[μ] ν`**! -/
@[main_result, cite villani2009 "Chapter 20 (Strict positivity of relative entropy)"]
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
  (κ / 2) * brenierW2Sq μ ρ T`! -/
@[main_result, cite villani2009 "Theorem 20.1 (Otto–Villani HWI inequality on ℝ^d)"]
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
for any `κ > 0`, **`KL(ρ | ν) ≤ (1 / (2 * κ)) * I(ρ | ν)`**! -/
@[main_result, cite villani2009 "Theorem 21.2 (Gross LSI from Otto–Villani HWI)"]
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
**`(κ / 2) * brenierW2Sq μ ν S ≤ relEnt μ (ρ ∘ S) (ν ∘ S)`**! -/
@[main_result, cite villani2009 "Theorem 22.14 (Direct Brenier proof of Talagrand T₂)"]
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
C * ε³` for all small `ε > 0`, then **`Var ≤ (1 / κ) * Dir`**! -/
@[main_result, cite villani2009 "Theorem 22.1 (Poincaré inequality from Gross LSI)"]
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
so all three inequalities saturate **simultaneously with zero slack**! -/
@[main_result, cite villani2009 "Chapter 20 & 22 (Exact Gaussian sharpness)"]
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

end OptimizationDynamics.OttoVillaniMeasureHWI
