/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Exact Barenblatt–Pattle Solution of the Porous Medium Equation on Inner Product Spaces

Complete, unconditional theory of the **Vázquez (2007) Ch. 4 Barenblatt–Pattle self-similar
solution** of the degenerate parabolic **porous medium equation `u_t = Δ(u^m)`** for
**every finite-dimensional real inner product space `E`** (`d := Module.finrank ℝ E : ℕ`),
**every additive Haar measure `μ : Measure E`**, **every orthonormal basis
`b : OrthonormalBasis ι ℝ E`**, and **every exponent `m > 1`**:

1. **Exact self-similar exponents & scaling identities** (`∀ d : ℕ, ∀ m > 1`):
   - `bpAlpha d m := d / (d * (m - 1) + 2)`, `bpBeta d m := 1 / (d * (m - 1) + 2)`,
     `bpK d m := (m - 1) / (2 * m * (d * (m - 1) + 2))`.
   - `bp_exponent_identities`: `α = d * β`, `(m - 1) * α + 2 * β = 1`, `2 * m * k / (m - 1) = β`.
2. **Intrinsic profile, Darcy pressure & exact classical PDEs** (`∀ x ∈ Metric.ball 0 (R t)`):
   - `bpRadius E m C t := √(C / k) * t ^ β`.
   - `barenblatt m C t x := t ^ (-α) * (max 0 (C - k * (‖x‖ ^ 2 / t ^ (2 * β)))) ^ (1 / (m - 1))`.
   - `bpPressure m C t x := (m / (m - 1)) * C * t ^ (-(m - 1) * α) - (β / (2 * t)) * ‖x‖ ^ 2`.
   - `bpPressure_matches_profile`:
     `bpPressure m C t x = (m / (m - 1)) * (barenblatt m C t x) ^ (m - 1)`.
   - `bpPressure_hasDerivAt_time`, `bpPressure_hasFDerivAt_space`, `bpPressure_laplacian`.
   - `bpPressure_solves_darcy_pde`: exact **`v_t = (m - 1) * v * Δv + ‖∇v‖²`** with genuine
     `HasDerivAt`, genuine `HasFDerivAt`, and genuine `OrthonormalBasis` Hessian trace `Δv`.
   - `bp_darcy_flux`: exact **Darcy flux law**
     `HasFDerivAt (fun y ↦ barenblatt m C t y ^ m) (-(u * (β / t)) • innerSL ℝ x) x`
     (i.e. `∇(u^m) = u • ∇v`).
   - `barenblatt_solves_pme`: **direct classical porous medium PDE**
     `HasDerivAt (fun s ↦ barenblatt m C s x) (∑ i : ι, ∂_{b i} ∂_{b i} (u(t, ·)^m)(x)) t`!
3. **Compact support, finite speed of propagation, strict positive mass & Darcy boundary speed**:
   - `barenblatt_pos_iff`: `0 < barenblatt m C t x ↔ x ∈ Metric.ball (0 : E) (bpRadius E m C t)`.
   - `barenblatt_continuous`, `barenblatt_hasCompactSupport`, `barenblatt_integrable`,
     `barenblatt_mass_pos` (`0 < ∫ x, barenblatt m C t x ∂μ`).
   - `bp_darcy_free_boundary_speed`: `R'(t) = β * R(t) / t` and for every unit vector `e : E`,
     `HasDerivAt (fun r ↦ bpPressure m C t (r • e)) (-(β * R(t) / t)) (bpRadius E m C t)`
     (i.e. **`R'(t) = -∂_r v(t, R(t) • e)`**).
4. **Self-similarity & exact Haar mass conservation**:
   - `barenblatt_scaling`: `u(λ * t, λ ^ β • x) = λ ^ (-α) * u(t, x)` for all `λ, t > 0, x : E`.
   - `barenblatt_mass_conservation`: `∫ x, barenblatt m C t x ∂μ = ∫ y, barenblatt m C 1 y ∂μ`
     for all finite-dimensional real inner product spaces `E`, all additive Haar measures `μ`,
     all `m > 1`, all `C : ℝ`, and all `t > 0`.

## References
* Existing keys in `docs/references.bib`: `evans2010`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.PDE.Parabolic.PorousMediumBarenblatt

/-! ### Part 1: Self-similar exponents & scaling identities -/

/-- Barenblatt–Pattle decay exponent `α = d / (d (m - 1) + 2)`. -/
noncomputable def bpAlpha (d : ℕ) (m : ℝ) : ℝ := (d : ℝ) / ((d : ℝ) * (m - 1) + 2)

/-- Barenblatt–Pattle spreading exponent `β = 1 / (d (m - 1) + 2)`. -/
noncomputable def bpBeta (d : ℕ) (m : ℝ) : ℝ := 1 / ((d : ℝ) * (m - 1) + 2)

/-- Barenblatt–Pattle curvature coefficient `k = (m - 1) / (2 m (d (m - 1) + 2))`. -/
noncomputable def bpK (d : ℕ) (m : ℝ) : ℝ :=
  (m - 1) / (2 * m * ((d : ℝ) * (m - 1) + 2))

theorem bpDenom_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < (d : ℝ) * (m - 1) + 2 := by
  have : 0 ≤ (d : ℝ) * (m - 1) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
  linarith

theorem bpAlpha_nonneg (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 ≤ bpAlpha d m :=
  div_nonneg (Nat.cast_nonneg d) (bpDenom_pos d hm).le

theorem bpAlpha_pos {d : ℕ} (hd : 0 < d) {m : ℝ} (hm : 1 < m) : 0 < bpAlpha d m :=
  div_pos (Nat.cast_pos.mpr hd) (bpDenom_pos d hm)

theorem bpBeta_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < bpBeta d m :=
  div_pos one_pos (bpDenom_pos d hm)

theorem bpK_pos (d : ℕ) {m : ℝ} (hm : 1 < m) : 0 < bpK d m :=
  div_pos (by linarith) (mul_pos (by linarith) (bpDenom_pos d hm))

/-- **Exact Barenblatt–Pattle scaling exponent identities** for all `d : ℕ` and `m > 1`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Barenblatt–Pattle porous-medium exponents)"]
theorem bp_exponent_identities (d : ℕ) {m : ℝ} (hm : 1 < m) :
    bpAlpha d m = (d : ℝ) * bpBeta d m ∧
    (m - 1) * bpAlpha d m + 2 * bpBeta d m = 1 ∧
    2 * m * bpK d m / (m - 1) = bpBeta d m := by
  have hD : (d : ℝ) * (m - 1) + 2 ≠ 0 := (bpDenom_pos d hm).ne'
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  unfold bpAlpha bpBeta bpK
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [hD]
    have hD' : (m - 1) * (d : ℝ) + 2 ≠ 0 := by rw [mul_comm]; exact hD
    exact div_self hD'
  · field_simp [hD, hm1, hm0]

/-! ### Part 2: Intrinsic profile, Darcy pressure & support radius on `E` -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Free-boundary support radius `R(t) = √(C / k) * t ^ β` on `E` (`d = finrank ℝ E`). -/
@[nolint unusedArguments]
noncomputable def bpRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m C t : ℝ) : ℝ :=
  Real.sqrt (C / bpK (Module.finrank ℝ E) m) * t ^ bpBeta (Module.finrank ℝ E) m

/-- Exact Barenblatt–Pattle density profile `u(t, x)` on a finite-dimensional real inner product
space `E`. -/
noncomputable def barenblatt (m C t : ℝ) (x : E) : ℝ :=
  t ^ (-bpAlpha (Module.finrank ℝ E) m) *
    (max 0 (C - bpK (Module.finrank ℝ E) m *
      (‖x‖ ^ 2 / t ^ (2 * bpBeta (Module.finrank ℝ E) m)))) ^ (1 / (m - 1))

/-- Exact Barenblatt–Pattle Darcy pressure `v(t, x)` on `E`. -/
noncomputable def bpPressure (m C t : ℝ) (x : E) : ℝ :=
  (m / (m - 1)) * C * t ^ (-(m - 1) * bpAlpha (Module.finrank ℝ E) m) -
    (bpBeta (Module.finrank ℝ E) m / (2 * t)) * ‖x‖ ^ 2

theorem bpRadius_pos {m C t : ℝ} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    0 < bpRadius E m C t :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hC (bpK_pos _ hm))) (Real.rpow_pos_of_pos ht _)

theorem bpRadius_sq {m C t : ℝ} (hm : 1 < m) (hC : 0 ≤ C) (ht : 0 < t) :
    bpRadius E m C t ^ 2 =
      (C / bpK (Module.finrank ℝ E) m) * t ^ (2 * bpBeta (Module.finrank ℝ E) m) := by
  unfold bpRadius
  rw [mul_pow, Real.sq_sqrt (div_nonneg hC (bpK_pos _ hm).le), ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
  congr 2; push_cast; ring

omit [FiniteDimensional ℝ E] in
theorem barenblatt_nonneg {m C t : ℝ} (ht : 0 < t) (x : E) :
    0 ≤ barenblatt m C t x :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (le_max_left _ _) _)

/-- **Exact compact support characterization (finite speed of propagation)**:
for every `m > 1`, `C > 0`, `t > 0`, and `x : E`,
`0 < barenblatt m C t x ↔ x ∈ Metric.ball 0 (bpRadius E m C t)`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Finite speed of propagation in PME)"]
theorem barenblatt_pos_iff {m C t : ℝ} {x : E} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    0 < barenblatt m C t x ↔ x ∈ Metric.ball (0 : E) (bpRadius E m C t) := by
  set d := Module.finrank ℝ E
  have hk := bpK_pos d hm
  have hR_pos := bpRadius_pos (E := E) hm hC ht
  have hR2 := bpRadius_sq (E := E) hm hC.le ht
  have hball : x ∈ Metric.ball (0 : E) (bpRadius E m C t) ↔
      ‖x‖ ^ 2 < (C / bpK d m) * t ^ (2 * bpBeta d m) := by
    rw [Metric.mem_ball, dist_zero_right, ← hR2]
    constructor
    · intro h; exact pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero
    · intro h; exact lt_of_pow_lt_pow_left₀ 2 hR_pos.le h
  rw [hball]
  unfold barenblatt
  have ht_pos : 0 < t ^ (-bpAlpha d m) := Real.rpow_pos_of_pos ht _
  have hp_pos : 0 < 1 / (m - 1) := div_pos one_pos (by linarith)
  constructor
  · intro h
    have hmax : 0 < max 0 (C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m))) := by
      by_contra hle; push Not at hle
      have h0 : max 0 (C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m))) = 0 :=
        le_antisymm hle (le_max_left _ _)
      rw [h0, Real.zero_rpow hp_pos.ne', mul_zero] at h
      exact lt_irrefl 0 h
    have hpos : 0 < C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m)) :=
      (lt_max_iff.mp hmax).resolve_left (lt_irrefl 0)
    have hdiv : ‖x‖ ^ 2 / t ^ (2 * bpBeta d m) < C / bpK d m := by
      rw [lt_div_iff₀ hk]; linarith
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mp hdiv
  · intro h
    have hdiv : ‖x‖ ^ 2 / t ^ (2 * bpBeta d m) < C / bpK d m :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mpr h
    have hpos : 0 < C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m)) := by
      have := mul_lt_mul_of_pos_left hdiv hk
      rw [mul_div_cancel₀ _ hk.ne'] at this; linarith
    rw [max_eq_right hpos.le]
    exact mul_pos ht_pos (Real.rpow_pos_of_pos hpos _)

theorem barenblatt_eq_zero_of_norm_ge {m C t : ℝ} {x : E}
    (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) (hx : bpRadius E m C t ≤ ‖x‖) :
    barenblatt m C t x = 0 := by
  refine le_antisymm ?_ (barenblatt_nonneg ht x)
  by_contra hpos; push Not at hpos
  have hmem := (barenblatt_pos_iff hm hC ht).mp hpos
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact not_lt_of_ge hx hmem

omit [FiniteDimensional ℝ E] in
theorem barenblatt_continuous {m C t : ℝ} (hm : 1 < m) :
    Continuous (barenblatt (E := E) m C t) := by
  unfold barenblatt
  have hp : 0 ≤ 1 / (m - 1) := div_nonneg zero_le_one (by linarith)
  refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr hp)
  exact continuous_const.max
    (continuous_const.sub (continuous_const.mul ((continuous_norm.pow 2).div_const _)))

theorem barenblatt_hasCompactSupport {m C t : ℝ} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    HasCompactSupport (barenblatt (E := E) m C t) := by
  refine (isCompact_closedBall (0 : E) (bpRadius E m C t)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  have hpos : 0 < barenblatt m C t x :=
    lt_of_le_of_ne (barenblatt_nonneg ht x) (Ne.symm (Function.mem_support.mp hx))
  have hmem := (barenblatt_pos_iff hm hC ht).mp hpos
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact hmem.le

/-- `barenblatt m C t` is integrable against every additive Haar measure (in fact every locally
finite Borel measure) on `E`. -/
theorem barenblatt_integrable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {m C t : ℝ} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    Integrable (barenblatt (E := E) m C t) μ :=
  (barenblatt_continuous hm).integrable_of_hasCompactSupport (barenblatt_hasCompactSupport hm hC ht)

/-- **Strict positivity of total mass**: for every additive Haar measure `μ` on `E`, `m > 1`,
`C > 0`, and `t > 0`, `0 < ∫ x, barenblatt m C t x ∂μ`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Strict positivity of Barenblatt–Pattle mass)"]
theorem barenblatt_mass_pos [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {m C t : ℝ} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    0 < ∫ x : E, barenblatt m C t x ∂μ := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (barenblatt_nonneg ht)
    (barenblatt_integrable μ hm hC ht)]
  have hsupp : Function.support (barenblatt (E := E) m C t) =
      Metric.ball (0 : E) (bpRadius E m C t) := by
    ext x
    simp only [Function.mem_support, ne_eq, ← barenblatt_pos_iff hm hC ht]
    exact ⟨fun h ↦ lt_of_le_of_ne (barenblatt_nonneg ht x) (Ne.symm h), fun h ↦ h.ne'⟩
  rw [hsupp]
  exact Metric.measure_ball_pos μ 0 (bpRadius_pos hm hC ht)

/-! ### Part 3: Exact Darcy pressure PDE, Darcy flux & direct PME `u_t = Δ(u^m)` -/

/-- **Exact Darcy pressure–density relation** on the open ball `Metric.ball 0 (bpRadius E m C t)`:
`bpPressure m C t x = (m / (m - 1)) * (barenblatt m C t x) ^ (m - 1)`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Porous-medium Darcy pressure)"]
theorem bpPressure_matches_profile {m C t : ℝ} {x : E}
    (hm : 1 < m) (hC : 0 < C) (ht : 0 < t)
    (hsupp : x ∈ Metric.ball (0 : E) (bpRadius E m C t)) :
    bpPressure m C t x = (m / (m - 1)) * (barenblatt m C t x) ^ (m - 1) := by
  set d := Module.finrank ℝ E
  have ⟨_, hscale, hk_eq⟩ := bp_exponent_identities d hm
  have hk := bpK_pos d hm
  have hR_pos := bpRadius_pos (E := E) hm hC ht
  have hnorm_sq : ‖x‖ ^ 2 < (C / bpK d m) * t ^ (2 * bpBeta d m) := by
    rw [Metric.mem_ball, dist_zero_right] at hsupp
    rw [← bpRadius_sq (E := E) hm hC.le ht]
    exact pow_lt_pow_left₀ hsupp (norm_nonneg x) two_ne_zero
  have hpos_arg : 0 < C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m)) := by
    have hdiv : ‖x‖ ^ 2 / t ^ (2 * bpBeta d m) < C / bpK d m :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos ht _)).mpr hnorm_sq
    have hmul : bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m)) < C := by
      have := mul_lt_mul_of_pos_left hdiv hk
      rwa [mul_div_cancel₀ _ hk.ne'] at this
    linarith
  unfold barenblatt
  rw [max_eq_right hpos_arg.le,
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (Real.rpow_pos_of_pos hpos_arg _).le,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hpos_arg.le,
      show 1 / (m - 1) * (m - 1) = 1 by field_simp [(sub_pos.mpr hm).ne'],
      Real.rpow_one,
      show -bpAlpha d m * (m - 1) = -(m - 1) * bpAlpha d m by ring]
  unfold bpPressure
  have ht_exp : t ^ (-(m - 1) * bpAlpha d m) / t ^ (2 * bpBeta d m) = t⁻¹ := by
    rw [← Real.rpow_sub ht, show -(m - 1) * bpAlpha d m - 2 * bpBeta d m = -1 by linarith,
        Real.rpow_neg_one]
  have hcoeff : m / (m - 1) * bpK d m = bpBeta d m / 2 := by
    have hm1 : m - 1 ≠ 0 := by linarith
    have := congrArg (· / 2) hk_eq
    field_simp [hm1] at this ⊢; linarith
  calc m / (m - 1) * C * t ^ (-(m - 1) * bpAlpha d m) - bpBeta d m / (2 * t) * ‖x‖ ^ 2
      = m / (m - 1) * C * t ^ (-(m - 1) * bpAlpha d m) -
        (m / (m - 1) * bpK d m) * (t ^ (-(m - 1) * bpAlpha d m) / t ^ (2 * bpBeta d m)) *
          ‖x‖ ^ 2 := by rw [hcoeff, ht_exp]; ring
    _ = m / (m - 1) *
        (t ^ (-(m - 1) * bpAlpha d m) *
          (C - bpK d m * (‖x‖ ^ 2 / t ^ (2 * bpBeta d m)))) := by ring

theorem bpPressure_pos_of_mem_ball {m C t : ℝ} {x : E}
    (hm : 1 < m) (hC : 0 < C) (ht : 0 < t)
    (hsupp : x ∈ Metric.ball (0 : E) (bpRadius E m C t)) :
    0 < bpPressure m C t x := by
  rw [bpPressure_matches_profile hm hC ht hsupp]
  exact mul_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos ((barenblatt_pos_iff hm hC ht).mpr hsupp) _)

theorem barenblatt_eq_of_pressure {m C t : ℝ} {x : E}
    (hm : 1 < m) (hC : 0 < C) (ht : 0 < t)
    (hsupp : x ∈ Metric.ball (0 : E) (bpRadius E m C t)) :
    barenblatt m C t x = ((m - 1) / m * bpPressure m C t x) ^ (1 / (m - 1)) := by
  rw [bpPressure_matches_profile hm hC ht hsupp]
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hcancel : (m - 1) / m * (m / (m - 1) * barenblatt m C t x ^ (m - 1)) =
      barenblatt m C t x ^ (m - 1) := by
    rw [← mul_assoc, show (m - 1) / m * (m / (m - 1)) = 1 by field_simp [hm1, hm0], one_mul]
  rw [hcancel, ← Real.rpow_mul (barenblatt_nonneg ht x),
      show (m - 1) * (1 / (m - 1)) = 1 by field_simp [hm1], Real.rpow_one]

omit [FiniteDimensional ℝ E] in
/-- Exact time derivative of the Darcy pressure `v(t, x)`. -/
theorem bpPressure_hasDerivAt_time {m C t : ℝ} (hm : 1 < m) (ht : 0 < t) (x : E) :
    let d := Module.finrank ℝ E
    HasDerivAt (fun s ↦ bpPressure m C s x)
      (-(m * bpAlpha d m) * C * t ^ (-(m - 1) * bpAlpha d m - 1) +
        (bpBeta d m / (2 * t ^ 2)) * ‖x‖ ^ 2) t := by
  intro d
  have hm1 : m - 1 ≠ 0 := by linarith
  unfold bpPressure
  have h1 : HasDerivAt (fun s ↦ m / (m - 1) * C * s ^ (-(m - 1) * bpAlpha d m))
      (-(m * bpAlpha d m) * C * t ^ (-(m - 1) * bpAlpha d m - 1)) t := by
    have hrp := (Real.hasDerivAt_rpow_const (p := -(m - 1) * bpAlpha d m)
      (Or.inl ht.ne')).const_mul (m / (m - 1) * C)
    refine hrp.congr_deriv ?_
    field_simp [hm1]
  have h2 : HasDerivAt (fun s ↦ bpBeta d m / (2 * s) * ‖x‖ ^ 2)
      (-(bpBeta d m / (2 * t ^ 2)) * ‖x‖ ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have heq : (fun s : ℝ ↦ bpBeta d m / (2 * s) * ‖x‖ ^ 2) =
        fun s ↦ (bpBeta d m / 2 * ‖x‖ ^ 2) * s⁻¹ := funext fun s ↦ by ring
    rw [heq]
    refine (hinv.const_mul (bpBeta d m / 2 * ‖x‖ ^ 2)).congr_deriv ?_
    field_simp [ht.ne']
  exact (h1.sub h2).congr_deriv (by ring)

omit [FiniteDimensional ℝ E] in
/-- Exact Fréchet derivative of the Darcy pressure `v(t, ·)`: `∇v(t, x) = -(β / t) • x`. -/
theorem bpPressure_hasFDerivAt_space (m C t : ℝ) (x : E) :
    HasFDerivAt (bpPressure m C t)
      (-(bpBeta (Module.finrank ℝ E) m / t) • innerSL ℝ x) x := by
  unfold bpPressure
  set c₀ : ℝ := (m / (m - 1)) * C * t ^ (-(m - 1) * bpAlpha (Module.finrank ℝ E) m)
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hsub := (hasFDerivAt_const c₀ x).sub
    (hsq.const_mul (bpBeta (Module.finrank ℝ E) m / (2 * t)))
  refine hsub.congr_fderiv ?_
  ext v
  simp only [zero_sub, smul_apply, smul_eq_mul, innerSL_apply_apply, neg_smul, neg_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- Exact Laplacian of the Darcy pressure `v(t, ·)` computed with respect to any orthonormal basis
`b : OrthonormalBasis ι ℝ E`: `Δv(t, x) = -(α / t)`. -/
theorem bpPressure_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m C t : ℝ) (x : E) :
    (∑ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ (bpPressure m C t) y (b i)) x (b i)) =
      -(bpAlpha (Module.finrank ℝ E) m / t) := by
  set β := bpBeta (Module.finrank ℝ E) m
  have hfd : ∀ i : ι, (fun y ↦ fderiv ℝ (bpPressure m C t) y (b i)) =
      fun y ↦ -(β / t) * ⟪y, b i⟫ := fun i ↦ funext fun y ↦ by
    rw [(bpPressure_hasFDerivAt_space m C t y).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply, β]
    ring
  have hterm : ∀ i : ι, fderiv ℝ (fun y ↦ -(β / t) * ⟪y, b i⟫) x (b i) = -(β / t) := fun i ↦ by
    have hin : HasFDerivAt (fun y : E ↦ ⟪y, b i⟫) (innerSL ℝ (b i)) x := by
      have heq : (fun y : E ↦ ⟪y, b i⟫) = fun y ↦ innerSL ℝ (b i) y :=
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact (innerSL ℝ (b i)).hasFDerivAt
    rw [(hin.const_mul (-(β / t))).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one]
  simp_rw [hfd, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  rw [hcard]
  unfold bpAlpha
  have : β = 1 / ((Module.finrank ℝ E : ℝ) * (m - 1) + 2) := rfl
  rw [this]; ring

omit [FiniteDimensional ℝ E] in
/-- **Exact intrinsic Darcy pressure PDE (`v_t = (m - 1) v Δv + ‖∇v‖²`)** on every
finite-dimensional real inner product space `E` and every orthonormal basis
`b : OrthonormalBasis ι ℝ E`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Exact d-D Barenblatt–Pattle PDE)"]
theorem bpPressure_solves_darcy_pde {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {m C t : ℝ} (hm : 1 < m) (ht : 0 < t) (x : E) :
    let d := Module.finrank ℝ E
    let v_t := -(m * bpAlpha d m) * C * t ^ (-(m - 1) * bpAlpha d m - 1) +
      (bpBeta d m / (2 * t ^ 2)) * ‖x‖ ^ 2
    let lap := ∑ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ (bpPressure m C t) y (b i)) x (b i)
    let gradSq := ∑ i : ι, (fderiv ℝ (bpPressure m C t) x (b i)) ^ 2
    HasDerivAt (fun s ↦ bpPressure m C s x) v_t t ∧
    v_t = (m - 1) * bpPressure m C t x * lap + gradSq := by
  intro d v_t lap gradSq
  have ⟨_, hscale, _⟩ := bp_exponent_identities d hm
  have hm1 : m - 1 ≠ 0 := by linarith
  refine ⟨bpPressure_hasDerivAt_time hm ht x, ?_⟩
  have hlap : lap = -(bpAlpha d m / t) := bpPressure_laplacian b m C t x
  have hgrad : gradSq = (bpBeta d m / t) ^ 2 * ‖x‖ ^ 2 := by
    dsimp [gradSq]
    have hpt : ∀ i : ι, (fderiv ℝ (bpPressure m C t) x (b i)) ^ 2 =
        (bpBeta d m / t) ^ 2 * ⟪x, b i⟫ ^ 2 := fun i ↦ by
      rw [(bpPressure_hasFDerivAt_space m C t x).fderiv]
      simp [smul_apply, innerSL_apply_apply]; ring
    simp_rw [hpt, ← Finset.mul_sum, b.sum_sq_inner_left x]
  rw [hlap, hgrad]
  unfold bpPressure v_t
  have ht_pow : t ^ (-(m - 1) * bpAlpha d m - 1) = t ^ (-(m - 1) * bpAlpha d m) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [ht_pow]
  have hquad : (m - 1) * bpAlpha d m * bpBeta d m + 2 * bpBeta d m ^ 2 = bpBeta d m := by
    have hmul := congrArg (fun r ↦ bpBeta d m * r) hscale
    linarith
  field_simp [ht.ne']
  have hq_mul := congrArg (fun r ↦ r * ‖x‖ ^ 2) hquad
  have hpow_eq : -(bpAlpha d m * (m - 1)) = -((m - 1) * bpAlpha d m) := by ring
  dsimp only [d] at hpow_eq hq_mul ⊢
  rw [hpow_eq]
  linarith [hq_mul]

/-- **Exact Darcy flux law `∇(u^m) = u • ∇v`** on the open support `Metric.ball 0 (R t)`:
`HasFDerivAt (fun y ↦ barenblatt m C t y ^ m) (-(barenblatt m C t x * (β / t)) • innerSL ℝ x) x`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Darcy flux law for porous medium equation)"]
theorem bp_darcy_flux {m C t : ℝ} {x : E}
    (hm : 1 < m) (hC : 0 < C) (ht : 0 < t)
    (hsupp : x ∈ Metric.ball (0 : E) (bpRadius E m C t)) :
    HasFDerivAt (fun y : E ↦ barenblatt m C t y ^ m)
      (-(barenblatt m C t x * (bpBeta (Module.finrank ℝ E) m / t)) • innerSL ℝ x) x := by
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hv_pos : 0 < bpPressure m C t x := bpPressure_pos_of_mem_ball hm hC ht hsupp
  have hc_pos : 0 < (m - 1) / m := div_pos (by linarith) (by linarith)
  have hev : (fun y : E ↦ barenblatt m C t y ^ m) =ᶠ[𝓝 x]
      fun y : E ↦ ((m - 1) / m * bpPressure m C t y) ^ (m / (m - 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hsupp] with y hy
    rw [barenblatt_eq_of_pressure hm hC ht hy,
        ← Real.rpow_mul (mul_pos hc_pos (bpPressure_pos_of_mem_ball hm hC ht hy)).le,
        show 1 / (m - 1) * m = m / (m - 1) by ring]
  have hinner : HasFDerivAt (fun y : E ↦ (m - 1) / m * bpPressure m C t y)
      (((m - 1) / m) • (-(bpBeta (Module.finrank ℝ E) m / t) • innerSL ℝ x)) x :=
    (bpPressure_hasFDerivAt_space m C t x).const_mul ((m - 1) / m)
  have hcomp : HasFDerivAt (fun y : E ↦ ((m - 1) / m * bpPressure m C t y) ^ (m / (m - 1)))
      (((m / (m - 1)) * ((m - 1) / m * bpPressure m C t x) ^ (m / (m - 1) - 1)) •
        (((m - 1) / m) • (-(bpBeta (Module.finrank ℝ E) m / t) • innerSL ℝ x))) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := m / (m - 1))
        (Or.inl (mul_pos hc_pos hv_pos).ne')).comp_hasFDerivAt x hinner
  refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
  have hexp : m / (m - 1) - 1 = 1 / (m - 1) := by field_simp [hm1]; ring
  have hu_eq : ((m - 1) / m * bpPressure m C t x) ^ (m / (m - 1) - 1) = barenblatt m C t x := by
    rw [hexp, ← barenblatt_eq_of_pressure hm hC ht hsupp]
  rw [hu_eq]
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply]
  field_simp [hm1, hm0]

/-- **Direct classical porous medium PDE `∂_t u(t, x) = Δ(u(t, ·)^m)(x)`** on the entire open
support `Metric.ball 0 (bpRadius E m C t)`, for every finite-dimensional real inner product space
`E`, every orthonormal basis `b : OrthonormalBasis ι ℝ E`, every `m > 1`, `C > 0`, and `t > 0`!
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Classical PDE verification u_t = Δ(u^m))"]
theorem barenblatt_solves_pme {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {m C t : ℝ} {x : E} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t)
    (hsupp : x ∈ Metric.ball (0 : E) (bpRadius E m C t)) :
    HasDerivAt (fun s ↦ barenblatt m C s x)
      (∑ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ barenblatt m C t z ^ m) y (b i)) x (b i))
      t := by
  set d := Module.finrank ℝ E
  set β := bpBeta d m
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm0 : m ≠ 0 := by linarith
  have hc_pos : 0 < (m - 1) / m := div_pos (by linarith) (by linarith)
  have hu_pos : 0 < barenblatt m C t x := (barenblatt_pos_iff hm hC ht).mpr hsupp
  have hv_pos : 0 < bpPressure m C t x := bpPressure_pos_of_mem_ball hm hC ht hsupp
  have ⟨hd_v, hpde⟩ := bpPressure_solves_darcy_pde b (C := C) hm ht x
  set v_t := -(m * bpAlpha d m) * C * t ^ (-(m - 1) * bpAlpha d m - 1) +
    (β / (2 * t ^ 2)) * ‖x‖ ^ 2
  have hrad_cont : ContinuousAt (bpRadius E m C) t := by
    unfold bpRadius
    exact continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht.ne'))
  have hev_t : ∀ᶠ s : ℝ in 𝓝 t, 0 < s ∧ x ∈ Metric.ball (0 : E) (bpRadius E m C s) := by
    have hnorm : ‖x‖ < bpRadius E m C t := by
      rwa [Metric.mem_ball, dist_zero_right] at hsupp
    filter_upwards [lt_mem_nhds ht, hrad_cont.eventually (lt_mem_nhds hnorm)] with s hs hsr
    exact ⟨hs, by rwa [Metric.mem_ball, dist_zero_right]⟩
  have hev_u_t : (fun s ↦ barenblatt m C s x) =ᶠ[𝓝 t]
      fun s ↦ ((m - 1) / m * bpPressure m C s x) ^ (1 / (m - 1)) := by
    filter_upwards [hev_t] with s ⟨hs, hsr⟩
    exact barenblatt_eq_of_pressure hm hC hs hsr
  have hdu_t : HasDerivAt (fun s ↦ barenblatt m C s x)
      ((1 / m) * barenblatt m C t x ^ (2 - m) * v_t) t := by
    have hin : HasDerivAt (fun s ↦ (m - 1) / m * bpPressure m C s x) ((m - 1) / m * v_t) t :=
      hd_v.const_mul ((m - 1) / m)
    have hcomp := (Real.hasDerivAt_rpow_const (p := 1 / (m - 1))
      (Or.inl (mul_pos hc_pos hv_pos).ne')).comp t hin
    refine (hcomp.congr_of_eventuallyEq hev_u_t).congr_deriv ?_
    have hpow : ((m - 1) / m * bpPressure m C t x) ^ (1 / (m - 1) - 1) =
        barenblatt m C t x ^ (2 - m) := by
      rw [barenblatt_eq_of_pressure hm hC ht hsupp,
          ← Real.rpow_mul (mul_pos hc_pos hv_pos).le]
      congr 1; field_simp [hm1]; ring
    rw [hpow]; field_simp [hm1, hm0]
  -- Spatial gradient of `u(t, ·)` on the open ball
  have hdu_x : ∀ y ∈ Metric.ball (0 : E) (bpRadius E m C t),
      HasFDerivAt (barenblatt m C t)
        (-((1 / m) * barenblatt m C t y ^ (2 - m) * (β / t)) • innerSL ℝ y) y := by
    intro y hy
    have hvy_pos := bpPressure_pos_of_mem_ball hm hC ht hy
    have hev_y : barenblatt m C t =ᶠ[𝓝 y]
        fun z : E ↦ ((m - 1) / m * bpPressure m C t z) ^ (1 / (m - 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact barenblatt_eq_of_pressure hm hC ht hz
    have hin := (bpPressure_hasFDerivAt_space m C t y).const_mul ((m - 1) / m)
    have hcomp : HasFDerivAt (fun z : E ↦ ((m - 1) / m * bpPressure m C t z) ^ (1 / (m - 1)))
        (((1 / (m - 1)) * ((m - 1) / m * bpPressure m C t y) ^ (1 / (m - 1) - 1)) •
          (((m - 1) / m) • (-(β / t) • innerSL ℝ y))) y := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := 1 / (m - 1))
          (Or.inl (mul_pos hc_pos hvy_pos).ne')).comp_hasFDerivAt y hin
    refine (hcomp.congr_of_eventuallyEq hev_y).congr_fderiv ?_
    have hpow : ((m - 1) / m * bpPressure m C t y) ^ (1 / (m - 1) - 1) =
        barenblatt m C t y ^ (2 - m) := by
      rw [barenblatt_eq_of_pressure hm hC ht hy,
          ← Real.rpow_mul (mul_pos hc_pos hvy_pos).le]
      congr 1; field_simp [hm1]; ring
    rw [hpow]
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply]
    field_simp [hm1, hm0]
  -- Compute `∂_{b i} ∂_{b i} (u(t, ·)^m)(x)` directly from `bp_darcy_flux`
  have hterm : ∀ i : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ barenblatt m C t z ^ m) y (b i)) x (b i) =
        (1 / m) * barenblatt m C t x ^ (2 - m) * ((β / t) ^ 2 * ⟪x, b i⟫ ^ 2) -
        barenblatt m C t x * (β / t) := fun i ↦ by
    have hev_fd : (fun y ↦ fderiv ℝ (fun z ↦ barenblatt m C t z ^ m) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ -(β / t) * (barenblatt m C t y * ⟪y, b i⟫) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hsupp] with y hy
      rw [(bp_darcy_flux hm hC ht hy).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply]
      ring
    have hin : HasFDerivAt (fun y : E ↦ ⟪y, b i⟫) (innerSL ℝ (b i)) x := by
      have heq : (fun y : E ↦ ⟪y, b i⟫) = fun y ↦ innerSL ℝ (b i) y :=
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact (innerSL ℝ (b i)).hasFDerivAt
    have hprod := ((hdu_x x hsupp).mul hin).const_mul (-(β / t))
    rw [(hprod.congr_of_eventuallyEq hev_fd).fderiv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    ring
  refine hdu_t.congr_deriv ?_
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) = (d : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  rw [hcard]
  have hgrad : (∑ i : ι, (fderiv ℝ (bpPressure m C t) x (b i)) ^ 2) = (β / t) ^ 2 * ‖x‖ ^ 2 := by
    have hpt : ∀ i : ι, (fderiv ℝ (bpPressure m C t) x (b i)) ^ 2 = (β / t) ^ 2 * ⟪x, b i⟫ ^ 2 :=
      fun i ↦ by
        rw [(bpPressure_hasFDerivAt_space m C t x).fderiv]
        simp [smul_apply, innerSL_apply_apply]; ring
    simp_rw [hpt, ← Finset.mul_sum, b.sum_sq_inner_left x]
  have hlap := bpPressure_laplacian b m C t x
  rw [hlap, hgrad] at hpde
  have hu_pow : barenblatt m C t x =
      (1 / m) * barenblatt m C t x ^ (2 - m) * ((m - 1) * bpPressure m C t x) := by
    rw [bpPressure_matches_profile hm hC ht hsupp]
    have h1 : (1 / m) * ((m - 1) * (m / (m - 1))) = 1 := by field_simp [hm1, hm0]
    calc barenblatt m C t x
        = barenblatt m C t x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = barenblatt m C t x ^ ((2 - m) + (m - 1)) := by congr 1; ring
      _ = barenblatt m C t x ^ (2 - m) * barenblatt m C t x ^ (m - 1) :=
          Real.rpow_add hu_pos _ _
      _ = ((1 / m) * ((m - 1) * (m / (m - 1)))) *
          (barenblatt m C t x ^ (2 - m) * barenblatt m C t x ^ (m - 1)) := by rw [h1, one_mul]
      _ = (1 / m) * barenblatt m C t x ^ (2 - m) *
          ((m - 1) * (m / (m - 1) * barenblatt m C t x ^ (m - 1))) := by ring
  have hα_eq : (d : ℝ) * (β / t) = bpAlpha d m / t := by
    rw [(bp_exponent_identities d hm).1]; ring
  rw [hα_eq, hpde]
  calc 1 / m * barenblatt m C t x ^ (2 - m) *
          ((m - 1) * bpPressure m C t x * -(bpAlpha (Module.finrank ℝ E) m / t) +
            (β / t) ^ 2 * ‖x‖ ^ 2)
      = 1 / m * barenblatt m C t x ^ (2 - m) * ((β / t) ^ 2 * ‖x‖ ^ 2) -
        (1 / m * barenblatt m C t x ^ (2 - m) * ((m - 1) * bpPressure m C t x)) *
          (bpAlpha d m / t) := by dsimp only [d]; ring
    _ = 1 / m * barenblatt m C t x ^ (2 - m) * ((β / t) ^ 2 * ‖x‖ ^ 2) -
        barenblatt m C t x * (bpAlpha d m / t) := by rw [← hu_pow]

/-! ### Part 4: Darcy free-boundary velocity, self-similarity & Haar mass conservation -/

/-- **Exact Darcy free-boundary velocity law**: `R'(t) = β * R(t) / t` and, for every unit
vector `e : E` (`‖e‖ = 1`), the radial pressure derivative at the interface equals `-R'(t)`:
`HasDerivAt (fun r ↦ bpPressure m C t (r • e)) (-(β * R(t) / t)) (bpRadius E m C t)`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Darcy interface velocity law)"]
theorem bp_darcy_free_boundary_speed {m C t : ℝ} (ht : 0 < t) :
    let d := Module.finrank ℝ E
    HasDerivAt (bpRadius E m C) (bpBeta d m * bpRadius E m C t / t) t ∧
    ∀ e : E, ‖e‖ = 1 →
      HasDerivAt (fun r : ℝ ↦ bpPressure m C t (r • e))
        (-(bpBeta d m * bpRadius E m C t / t)) (bpRadius E m C t) := by
  intro d
  constructor
  · unfold bpRadius
    have hrp := (Real.hasDerivAt_rpow_const (p := bpBeta d m) (Or.inl ht.ne')).const_mul
      (Real.sqrt (C / bpK d m))
    refine hrp.congr_deriv ?_
    rw [Real.rpow_sub ht, Real.rpow_one]; ring
  · intro e he
    have hsmul : HasDerivAt (fun r : ℝ ↦ r • e) e (bpRadius E m C t) := by
      simpa using (hasDerivAt_id (bpRadius E m C t)).smul_const e
    have hcomp := (bpPressure_hasFDerivAt_space m C t (bpRadius E m C t • e)).comp_hasDerivAt
      (bpRadius E m C t) hsmul
    refine hcomp.congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul, neg_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    ring

omit [FiniteDimensional ℝ E] in
/-- **Exact self-similar scaling invariance** on `E`:
`u(λ * t, λ ^ β • x) = λ ^ (-α) * u(t, x)` for all `λ > 0`, `t > 0`, and `x : E`. -/
theorem barenblatt_scaling {m C lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x : E) :
    barenblatt m C (lam * t) (lam ^ bpBeta (Module.finrank ℝ E) m • x) =
      lam ^ (-bpAlpha (Module.finrank ℝ E) m) * barenblatt m C t x := by
  set d := Module.finrank ℝ E
  unfold barenblatt
  have hnorm : ‖lam ^ bpBeta d m • x‖ ^ 2 = lam ^ (2 * bpBeta d m) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 2; push_cast; ring
  rw [hnorm, Real.mul_rpow hlam.le ht.le, Real.mul_rpow hlam.le ht.le,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hlam _).ne']
  ring

/-- **Exact Haar total mass conservation** on every finite-dimensional real inner product space `E`
and every additive Haar measure `μ : Measure E`:
`∫ x, barenblatt m C t x ∂μ = ∫ y, barenblatt m C 1 y ∂μ` for all `m > 1`, `C : ℝ`, `t > 0`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Mass conservation of Barenblatt–Pattle solution)"]
theorem barenblatt_mass_conservation [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {m C t : ℝ} (hm : 1 < m) (ht : 0 < t) :
    (∫ x : E, barenblatt m C t x ∂μ) = ∫ y : E, barenblatt m C 1 y ∂μ := by
  set d := Module.finrank ℝ E
  have ⟨hα, _, _⟩ := bp_exponent_identities d hm
  set c : ℝ := t ^ bpBeta d m
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
  have hpow_c : c ^ d = t ^ bpAlpha d m := by
    change (t ^ bpBeta d m) ^ d = t ^ bpAlpha d m
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, hα, mul_comm]
  have hchange := Measure.integral_comp_smul_of_nonneg (μ := μ)
    (fun x : E ↦ barenblatt m C t x) c (hR := hc_pos.le)
  have hscaled : (fun y : E ↦ barenblatt m C t (c • y)) =
      fun y ↦ t ^ (-bpAlpha d m) * barenblatt m C 1 y := funext fun y ↦ by
    simpa [one_mul, c] using barenblatt_scaling (E := E) (m := m) (C := C) ht one_pos y
  rw [hscaled, MeasureTheory.integral_const_mul, smul_eq_mul, hpow_c] at hchange
  have hmul := congrArg (t ^ bpAlpha d m * ·) hchange
  rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul] at hmul
  exact hmul.symm

end InnerProduct

end OptimizationDynamics.PDE.Parabolic.PorousMediumBarenblatt
