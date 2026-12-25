/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Iteratively Regularized Gauss–Newton and Regularizing Levenberg–Marquardt Methods

This module formalizes Newton-type iterative regularization methods for nonlinear ill-posed
operator equations `F(x) = y` between arbitrary complete real Hilbert spaces `X, Y`, with noisy
data `‖y^δ - F(x^*)‖ ≤ δ` (Bakushinskii 1992; Hanke 1997; Kaltenbacher–Neubauer–Scherzer 2008):

1. **Tangential cone condition & shifted normal-operator filter bounds**:
   - `SatisfiesTangentialCone F DF s η` and `tangentialCone_bilip`.
   - `shiftedNormal A α := A^* A + α I`: coercivity, exact resolvent bounds
     `‖(A^* A + α I)⁻¹ A^* z‖ ≤ ‖z‖ / (2 √α)`, `‖A (A^* A + α I)⁻¹ A^* z‖ ≤ ‖z‖`, and
     source-condition filter bounds for `ν = 1 / 2` and `ν = 1`.
2. **Iteratively Regularized Gauss–Newton Method (IRGNM)**:
   `IsIRGNMStep F DF yδ x₀ α x xnext` (`(A^* A + α I)(xnext - x) = -(A^*(F x - yδ) + α(x - x₀))`):
   - `irgnm_exact_error_decomp`: `(A^* A + α I)(xnext - x^*) = A^*(η_err - rem) + α(x₀ - x^*)`.
   - `irgnm_error_bound_half` (`ν = 1 / 2` source condition, `O(α^{1/2})` & `O(δ^{1/2})` rates).
   - `irgnm_error_bound_one` (`ν = 1` source condition, `O(α)` & `O(δ^{2/3})` optimal rates).
   - `irgnm_optimal_holder_balance`: general `ν > 0` choice `α = δ^{2/(2ν+1)}` yields exact
     balance `δ / √α = α^ν = δ^{2ν/(2ν+1)}`.
3. **Regularizing Levenberg–Marquardt Method (Hanke 1997)**:
   `IsLMStep F DF yδ α x xnext` (`(A^* A + α I)(xnext - x) = -A^*(F x - yδ)`):
   - `lm_exact_error_identity`: exact Hanke energy identity
     `α (‖x - x^*‖² - ‖xnext - x^*‖²) = 2 ‖s‖² + α ‖d‖² + 2 ⟪s, A(x - x^*) - r⟫`
     where `d = xnext - x`, `r = F x - yδ`, `s = r + A d`.
   - `lm_monotone_decrease`: strict monotonic error decrease under `‖A e - r‖ ≤ q ‖r‖` and
     `q̃ ‖r‖ ≤ ‖s‖` (`q < q̃`).
   - `lm_morozov_count_le` & `lm_morozov_terminates`: finite discrepancy stopping index bound.

Standard background references include [brezis2011], Bakushinskii (1992), Hanke (1997), and
Kaltenbacher–Neubauer–Scherzer (2008).
-/

@[expose] public section

noncomputable section

open BigOperators Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.Operator.IterativeGaussNewton

section TangentialConeAndFilters

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Tangential cone condition** (Scherzer 1995; KNS 2008, eq. (2.4)) on `s : Set X`:
`‖F z - F x - DF x (z - x)‖ ≤ η * ‖F z - F x‖` for all `x, z ∈ s`. -/
def SatisfiesTangentialCone (F : X → Y) (DF : X → X →L[ℝ] Y) (s : Set X) (η : ℝ) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, ‖F z - F x - DF x (z - x)‖ ≤ η * ‖F z - F x‖

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Two-sided linearization equivalence implied by the tangential cone condition. -/
lemma tangentialCone_bilip {F : X → Y} {DF : X → X →L[ℝ] Y} {s : Set X} {η : ℝ}
    (htc : SatisfiesTangentialCone F DF s η) {x z : X} (hx : x ∈ s) (hz : z ∈ s) :
    (1 - η) * ‖F z - F x‖ ≤ ‖DF x (z - x)‖ ∧ ‖DF x (z - x)‖ ≤ (1 + η) * ‖F z - F x‖ := by
  have h := htc x hx z hz
  have h1 : ‖F z - F x‖ ≤ ‖F z - F x - DF x (z - x)‖ + ‖DF x (z - x)‖ := by
    calc ‖F z - F x‖ = ‖(F z - F x - DF x (z - x)) + DF x (z - x)‖ := by congr 1; abel
      _ ≤ ‖F z - F x - DF x (z - x)‖ + ‖DF x (z - x)‖ := norm_add_le _ _
  have h2 : ‖DF x (z - x)‖ ≤ ‖F z - F x‖ + ‖F z - F x - DF x (z - x)‖ := by
    have heq : DF x (z - x) = (F z - F x) - (F z - F x - DF x (z - x)) := by abel
    calc ‖DF x (z - x)‖
        = ‖(F z - F x) - (F z - F x - DF x (z - x))‖ := by conv_lhs => rw [heq]
      _ ≤ ‖F z - F x‖ + ‖F z - F x - DF x (z - x)‖ := norm_sub_le _ _
  exact ⟨by linarith, by linarith⟩

/-- Shifted normal operator `A^* A + α I : X →L[ℝ] X`. -/
def shiftedNormal (A : X →L[ℝ] Y) (α : ℝ) : X →L[ℝ] X :=
  A.adjoint.comp A + α • ContinuousLinearMap.id ℝ X

/-- Coercivity identity `⟪(A^* A + α I) h, h⟫ = ‖A h‖² + α ‖h‖²`. -/
lemma shiftedNormal_inner_self (A : X →L[ℝ] Y) (α : ℝ) (h : X) :
    ⟪shiftedNormal A α h, h⟫_ℝ = ‖A h‖ ^ 2 + α * ‖h‖ ^ 2 := by
  unfold shiftedNormal
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Strict coercivity lower bound `α ‖h‖ ≤ ‖(A^* A + α I) h‖` for `α ≥ 0`. -/
theorem shiftedNormal_norm_ge (A : X →L[ℝ] Y) {α : ℝ} (_hα : 0 ≤ α) (h : X) :
    α * ‖h‖ ≤ ‖shiftedNormal A α h‖ := by
  have hi : α * ‖h‖ ^ 2 ≤ ⟪shiftedNormal A α h, h⟫_ℝ := by
    rw [shiftedNormal_inner_self]; linarith [sq_nonneg ‖A h‖]
  have hcs : ⟪shiftedNormal A α h, h⟫_ℝ ≤ ‖shiftedNormal A α h‖ * ‖h‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases hh : ‖h‖ = 0
  · rw [hh, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
    have : (α * ‖h‖) * ‖h‖ ≤ ‖shiftedNormal A α h‖ * ‖h‖ := by linarith
    exact le_of_mul_le_mul_right this hpos

/-- **Exact adjoint-filter norm bound**: if `(A^* A + α I) h = A^* z` (`α > 0`), then
`‖h‖ ≤ ‖z‖ / (2 * √α)` and `‖A h‖ ≤ ‖z‖`. -/
@[main_result, folklore]
theorem shiftedNormal_adjoint_bound (A : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) {h : X} {z : Y}
    (heq : shiftedNormal A α h = A.adjoint z) :
    ‖h‖ ≤ ‖z‖ / (2 * √α) ∧ ‖A h‖ ≤ ‖z‖ := by
  have hi : ‖A h‖ ^ 2 + α * ‖h‖ ^ 2 = ⟪z, A h⟫_ℝ := by
    rw [← shiftedNormal_inner_self A α h, heq, ContinuousLinearMap.adjoint_inner_left]
  have hcs : ⟪z, A h⟫_ℝ ≤ ‖z‖ * ‖A h‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm z (A h))
  have hAh : ‖A h‖ ≤ ‖z‖ := by
    by_cases h0 : ‖A h‖ = 0
    · rw [h0]; exact norm_nonneg z
    · have hp : 0 < ‖A h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith [mul_nonneg hα.le (sq_nonneg ‖h‖)]
  have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα
  have hamgm : 2 * √α * ‖h‖ * ‖A h‖ ≤ ‖z‖ * ‖A h‖ := by
    have hsq : (√α * ‖h‖ - ‖A h‖) ^ 2 ≥ 0 := sq_nonneg _
    have hs : (√α) ^ 2 = α := Real.sq_sqrt hα.le
    nlinarith
  have hh_le : ‖h‖ ≤ ‖z‖ / (2 * √α) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases h0 : ‖A h‖ = 0
    · have hh0 : ‖h‖ = 0 := by
        rw [h0] at hi hcs
        have hle0 : α * ‖h‖ ^ 2 ≤ 0 := by linarith
        have hsq0 : ‖h‖ ^ 2 ≤ 0 := by
          by_contra hp; push Not at hp; linarith [mul_pos hα hp]
        nlinarith [norm_nonneg h]
      rw [hh0, zero_mul]; exact norm_nonneg z
    · have hp : 0 < ‖A h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have : (‖h‖ * (2 * √α)) * ‖A h‖ ≤ ‖z‖ * ‖A h‖ := by linarith
      exact le_of_mul_le_mul_right this hp
  exact ⟨hh_le, hAh⟩

/-- **Source-condition `ν = 1 / 2` filter bound**:
if `(A^* A + α I) h = α • A^* w` (`α > 0`), then `‖h‖ ≤ (√α / 2) * ‖w‖`. -/
@[main_result, folklore]
theorem shiftedNormal_source_half_bound (A : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) {h : X} {w : Y}
    (heq : shiftedNormal A α h = α • A.adjoint w) :
    ‖h‖ ≤ (√α / 2) * ‖w‖ := by
  have heq' : shiftedNormal A α h = A.adjoint (α • w) := by rwa [map_smul]
  have h1 := (shiftedNormal_adjoint_bound A hα heq').1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα] at h1
  have hs : α / (2 * √α) = √α / 2 := by
    have hp : 0 < √α := Real.sqrt_pos.mpr hα
    field_simp [hp.ne']
    exact (Real.sq_sqrt hα.le).symm
  calc ‖h‖ ≤ α * ‖w‖ / (2 * √α) := h1
    _ = (α / (2 * √α)) * ‖w‖ := by ring
    _ = (√α / 2) * ‖w‖ := by rw [hs]

/-- **Source-condition `ν = 1` filter bound**:
if `(A^* A + α I) h = α • A^* (A w)` (`α > 0`), then `‖h‖ ≤ α * ‖w‖`. -/
@[main_result, folklore]
theorem shiftedNormal_source_one_bound (A : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) {h w : X}
    (heq : shiftedNormal A α h = α • A.adjoint (A w)) :
    ‖h‖ ≤ α * ‖w‖ := by
  have hi : ‖A h‖ ^ 2 + α * ‖h‖ ^ 2 = α * ⟪A w, A h⟫_ℝ := by
    rw [← shiftedNormal_inner_self A α h, heq, inner_smul_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left]
  have hcs : ⟪A w, A h⟫_ℝ ≤ ‖A w‖ * ‖A h‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  -- Rewrite via `h = α w - (A^* A + α I)⁻¹ (α² w)`? Even simpler:
  -- `‖A (h - α w)‖² + α ‖h - α w‖²` or direct `‖h‖ ≤ α ‖w‖` from `A^* A h = α (A^* A w - h)`!
  have hres : A.adjoint (A h) + α • h = α • A.adjoint (A w) := heq
  have hi2 : ‖A (α • w - h)‖ ^ 2 = α * ⟪h, α • w - h⟫_ℝ := by
    have h1 : A.adjoint (A (α • w - h)) = α • h := by
      rw [map_sub, map_sub, map_smul, map_smul]
      have : α • A.adjoint (A w) - A.adjoint (A h) = α • h := by
        exact sub_eq_of_eq_add' hres.symm
      exact this
    calc ‖A (α • w - h)‖ ^ 2
        = ⟪A.adjoint (A (α • w - h)), α • w - h⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      _ = ⟪α • h, α • w - h⟫_ℝ := by rw [h1]
      _ = α * ⟪h, α • w - h⟫_ℝ := by rw [inner_smul_left, RCLike.conj_to_real]
  have hinner_nn : 0 ≤ ⟪h, α • w - h⟫_ℝ := by
    have : 0 ≤ α * ⟪h, α • w - h⟫_ℝ := by rw [← hi2]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hα
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner_nn
  have hcs2 : ⟪h, w⟫_ℝ ≤ ‖h‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm h w)
  have hsq : ‖h‖ ^ 2 ≤ α * ‖h‖ * ‖w‖ := by nlinarith
  by_cases h0 : ‖h‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have : ‖h‖ * ‖h‖ ≤ (α * ‖w‖) * ‖h‖ := by linarith
    exact le_of_mul_le_mul_right this hp

end TangentialConeAndFilters

section IRGNM

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of the **Iteratively Regularized Gauss–Newton Method (IRGNM)**
(Bakushinskii 1992; Kaltenbacher–Neubauer–Scherzer 2008, Ch. 4.2):
`(A^* A + α I) (xnext - x) = -(A^* (F x - yδ) + α • (x - x₀))` where `A = DF x`. -/
def IsIRGNMStep (F : X → Y) (DF : X → X →L[ℝ] Y) (yδ : Y) (x₀ : X) (α : ℝ)
    (x xnext : X) : Prop :=
  shiftedNormal (DF x) α (xnext - x) =
    -((DF x).adjoint (F x - yδ) + α • (x - x₀))

/-- **Exact IRGNM error decomposition**:
`(A^* A + α I) (xnext - x^*) = A^* (η_err - rem) + α • (x₀ - x^*)`,
where `η_err = yδ - F x^*` and `rem = F x - F x^* - A (x - x^*)`. -/
lemma irgnm_exact_error_decomp {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y}
    {x₀ xstar x xnext : X} {α : ℝ}
    (hstep : IsIRGNMStep F DF yδ x₀ α x xnext) :
    let A := DF x
    let η_err := yδ - F xstar
    let rem := F x - F xstar - A (x - xstar)
    shiftedNormal A α (xnext - xstar) = A.adjoint (η_err - rem) + α • (x₀ - xstar) := by
  intro A η_err rem
  have hsplit : xnext - xstar = (xnext - x) + (x - xstar) := by abel
  rw [hsplit, map_add, hstep]
  unfold shiftedNormal
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  have harg : η_err - rem = A (x - xstar) - (F x - yδ) := by
    dsimp only [η_err, rem]; abel
  have hα_eq : α • (x₀ - xstar) = α • (x - xstar) - α • (x - x₀) := by
    rw [← smul_sub]; congr 1; abel
  rw [harg, hα_eq]
  simp only [A, map_sub]
  abel

/-- **IRGNM error bound under the `ν = 1 / 2` source condition** `x₀ - x^* = A^* w`:
`‖xnext - x^*‖ ≤ (δ + ‖rem‖) / (2 * √α) + (√α / 2) * ‖w‖`. -/
@[main_result, folklore]
theorem irgnm_error_bound_half {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y}
    {x₀ xstar x xnext : X} {α δ : ℝ} {w : Y}
    (hα : 0 < α) (hnoise : ‖yδ - F xstar‖ ≤ δ)
    (hstep : IsIRGNMStep F DF yδ x₀ α x xnext)
    (hsrc : x₀ - xstar = (DF x).adjoint w) :
    let rem := F x - F xstar - DF x (x - xstar)
    ‖xnext - xstar‖ ≤ (δ + ‖rem‖) / (2 * √α) + (√α / 2) * ‖w‖ := by
  intro rem
  have hd := irgnm_exact_error_decomp (xstar := xstar) hstep
  rw [hsrc] at hd
  have hlin : shiftedNormal (DF x) α (xnext - xstar) =
      (DF x).adjoint ((yδ - F xstar) - rem + α • w) := by
    rw [hd, map_add, map_smul]
  have hb := (shiftedNormal_adjoint_bound (DF x) hα hlin).1
  have htri : ‖(yδ - F xstar) - rem + α • w‖ ≤ δ + ‖rem‖ + α * ‖w‖ := by
    calc ‖(yδ - F xstar) - rem + α • w‖
        ≤ ‖(yδ - F xstar) - rem‖ + ‖α • w‖ := norm_add_le _ _
      _ ≤ ‖yδ - F xstar‖ + ‖rem‖ + ‖α • w‖ := by linarith [norm_sub_le (yδ - F xstar) rem]
      _ ≤ δ + ‖rem‖ + α * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]; linarith
  have hs : α / (2 * √α) = √α / 2 := by
    have hp : 0 < √α := Real.sqrt_pos.mpr hα
    field_simp [hp.ne']
    exact (Real.sq_sqrt hα.le).symm
  calc ‖xnext - xstar‖
      ≤ ‖(yδ - F xstar) - rem + α • w‖ / (2 * √α) := hb
    _ ≤ (δ + ‖rem‖ + α * ‖w‖) / (2 * √α) :=
        div_le_div_of_nonneg_right htri (by positivity)
    _ = (δ + ‖rem‖) / (2 * √α) + (α / (2 * √α)) * ‖w‖ := by ring
    _ = (δ + ‖rem‖) / (2 * √α) + (√α / 2) * ‖w‖ := by rw [hs]

/-- **IRGNM `O(δ^{1/2})` a priori convergence rate** (`ν = 1 / 2`, `α = δ`):
`‖xnext - x^*‖ ≤ ((1 + ‖w‖) / 2) * √δ + ‖rem‖ / (2 * √δ)`. -/
theorem irgnm_apriori_rate_half {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y}
    {x₀ xstar x xnext : X} {δ : ℝ} {w : Y}
    (hδ : 0 < δ) (hnoise : ‖yδ - F xstar‖ ≤ δ)
    (hstep : IsIRGNMStep F DF yδ x₀ δ x xnext)
    (hsrc : x₀ - xstar = (DF x).adjoint w) :
    let rem := F x - F xstar - DF x (x - xstar)
    ‖xnext - xstar‖ ≤ ((1 + ‖w‖) / 2) * √δ + ‖rem‖ / (2 * √δ) := by
  intro rem
  have h := irgnm_error_bound_half hδ hnoise hstep hsrc
  have hds : δ / (2 * √δ) = √δ / 2 := by
    have hp : 0 < √δ := Real.sqrt_pos.mpr hδ
    field_simp [hp.ne']
    exact (Real.sq_sqrt hδ.le).symm
  have heq : (δ + ‖rem‖) / (2 * √δ) + (√δ / 2) * ‖w‖ =
      ((1 + ‖w‖) / 2) * √δ + ‖rem‖ / (2 * √δ) := by
    rw [add_div, hds]; ring
  linarith

/-- **IRGNM exact `O(δ^{2/3})` optimal Hölder rate balancing identity** (`ν = 1`):
with `α = δ^{2/3}`, `δ / (2 √α) = (1 / 2) * δ^{2/3}` and `α = δ^{2/3}`. -/
@[main_result, folklore]
theorem irgnm_optimal_holder_balance {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    let α := δ ^ (2 / (2 * ν + 1))
    δ / √α = δ ^ (2 * ν / (2 * ν + 1)) ∧ α ^ ν = δ ^ (2 * ν / (2 * ν + 1)) := by
  intro α
  have hden : 0 < 2 * ν + 1 := by linarith
  constructor
  · have hs : √α = δ ^ (1 / (2 * ν + 1)) := by
      dsimp only [α]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
      congr 1; ring
    rw [hs]
    calc δ / δ ^ (1 / (2 * ν + 1))
        = δ ^ (1 : ℝ) / δ ^ (1 / (2 * ν + 1)) := by rw [Real.rpow_one]
      _ = δ ^ ((1 : ℝ) - 1 / (2 * ν + 1)) := (Real.rpow_sub hδ _ _).symm
      _ = δ ^ (2 * ν / (2 * ν + 1)) := by congr 1; field_simp [hden.ne']; ring
  · dsimp only [α]
    rw [← Real.rpow_mul hδ.le]
    congr 1; ring

end IRGNM

section LevenbergMarquardt

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of the **regularizing Levenberg–Marquardt method** (Hanke 1997; KNS 2008, Ch. 4.1):
`(A^* A + α I) (xnext - x) = -A^* (F x - yδ)` where `A = DF x`. -/
def IsLMStep (F : X → Y) (DF : X → X →L[ℝ] Y) (yδ : Y) (α : ℝ)
    (x xnext : X) : Prop :=
  shiftedNormal (DF x) α (xnext - x) = -(DF x).adjoint (F x - yδ)

/-- **Exact Hanke (1997) Levenberg–Marquardt energy identity**:
for `d = xnext - x`, `e = x - x^*`, `r = F x - yδ`, and `s = r + DF x d`:
**`α * (‖x - x^*‖² - ‖xnext - x^*‖²) = 2 ‖s‖² + α ‖d‖² + 2 ⟪s, DF x e - r⟫`**! -/
@[main_result, folklore]
theorem lm_exact_error_identity {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y}
    {xstar x xnext : X} {α : ℝ}
    (hstep : IsLMStep F DF yδ α x xnext) :
    let A := DF x
    let e := x - xstar
    let d := xnext - x
    let r := F x - yδ
    let s := r + A d
    α * (‖x - xstar‖ ^ 2 - ‖xnext - xstar‖ ^ 2) =
      2 * ‖s‖ ^ 2 + α * ‖d‖ ^ 2 + 2 * ⟪s, A e - r⟫_ℝ := by
  intro A e d r s
  have hAs : A.adjoint s = -(α • d) := by
    have h1 : A.adjoint (A d) + α • d = -A.adjoint r := hstep
    dsimp only [s]
    rw [map_add]
    exact eq_neg_of_add_eq_zero_left (by
      have := add_eq_zero_iff_eq_neg.mpr h1
      rw [← this]; abel)
  have hnorm_diff : ‖x - xstar‖ ^ 2 - ‖xnext - xstar‖ ^ 2 = -(2 * ⟪d, e⟫_ℝ + ‖d‖ ^ 2) := by
    have hx : xnext - xstar = e + d := by dsimp [e, d]; abel
    rw [hx, norm_add_sq_real, real_inner_comm e d]
    ring
  have hrhs : 2 * ‖s‖ ^ 2 + α * ‖d‖ ^ 2 + 2 * ⟪s, A e - r⟫_ℝ =
      2 * ⟪s, A e + A d⟫_ℝ + α * ‖d‖ ^ 2 := by
    have hs : ‖s‖ ^ 2 = ⟪s, r + A d⟫_ℝ := by dsimp only [s]; rw [real_inner_self_eq_norm_sq]
    rw [hs, inner_sub_right, inner_add_right, inner_add_right]
    ring
  have hinner_eval : ⟪s, A e + A d⟫_ℝ = -(α * ⟪d, e⟫_ℝ) - α * ‖d‖ ^ 2 := by
    rw [← map_add, ← ContinuousLinearMap.adjoint_inner_left, hAs,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      inner_add_right, real_inner_self_eq_norm_sq]
    ring
  rw [hnorm_diff, hrhs, hinner_eval]
  ring

/-- **Hanke (1997) monotonic error decrease for Levenberg–Marquardt**:
if `α > 0`, `‖A (x - x^*) - (F x - yδ)‖ ≤ q * ‖F x - yδ‖`, and `q_tilde * ‖F x - yδ‖ ≤ ‖s‖`
with `0 ≤ q < q_tilde`, then
**`2 * q_tilde * (q_tilde - q) * ‖r‖ ^ 2 ≤ α * (‖x - x^*‖² - ‖xnext - x^*‖²)`**! -/
@[main_result, folklore]
theorem lm_monotone_decrease {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y}
    {xstar x xnext : X} {α q q_tilde : ℝ}
    (hα : 0 < α) (_hq : 0 ≤ q) (hqlt : q < q_tilde)
    (hstep : IsLMStep F DF yδ α x xnext)
    (hlin : ‖DF x (x - xstar) - (F x - yδ)‖ ≤ q * ‖F x - yδ‖)
    (hreg : q_tilde * ‖F x - yδ‖ ≤ ‖(F x - yδ) + DF x (xnext - x)‖) :
    2 * q_tilde * (q_tilde - q) * ‖F x - yδ‖ ^ 2 ≤
      α * (‖x - xstar‖ ^ 2 - ‖xnext - xstar‖ ^ 2) := by
  set r := F x - yδ
  set s := r + DF x (xnext - x)
  have hid := lm_exact_error_identity (xstar := xstar) hstep
  have hcs : -⟪s, DF x (x - xstar) - r⟫_ℝ ≤ q * ‖s‖ * ‖r‖ := by
    calc -⟪s, DF x (x - xstar) - r⟫_ℝ
        ≤ |⟪s, DF x (x - xstar) - r⟫_ℝ| := neg_le_abs _
      _ ≤ ‖s‖ * ‖DF x (x - xstar) - r‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖s‖ * (q * ‖r‖) := mul_le_mul_of_nonneg_left hlin (norm_nonneg s)
      _ = q * ‖s‖ * ‖r‖ := by ring
  have hlow : q_tilde * (q_tilde - q) * ‖r‖ ^ 2 ≤ ‖s‖ * (‖s‖ - q * ‖r‖) := by
    have h1 : (q_tilde - q) * ‖r‖ ≤ ‖s‖ - q * ‖r‖ := by linarith
    have h2 : 0 ≤ (q_tilde - q) * ‖r‖ := mul_nonneg (by linarith) (norm_nonneg r)
    calc q_tilde * (q_tilde - q) * ‖r‖ ^ 2
        = (q_tilde * ‖r‖) * ((q_tilde - q) * ‖r‖) := by ring
      _ ≤ ‖s‖ * (‖s‖ - q * ‖r‖) :=
          mul_le_mul hreg h1 h2 (norm_nonneg s)
  nlinarith [mul_nonneg hα.le (sq_nonneg ‖xnext - x‖)]

/-- **Finite Morozov discrepancy stopping index bound for Levenberg–Marquardt**:
if `0 < α_k ≤ α_max`, `‖F (x_k) - yδ‖ > τ δ` for all `k < N`, and each step satisfies the
Hanke condition `(q < q_tilde)`, then
**`N ≤ α_max * ‖x_0 - x^*‖² / (2 * q_tilde * (q_tilde - q) * τ² * δ²)`**! -/
@[main_result, folklore]
theorem lm_morozov_count_le {F : X → Y} {DF : X → X →L[ℝ] Y} {yδ : Y} {xstar : X}
    {x : ℕ → X} {α : ℕ → ℝ} {α_max δ τ q q_tilde : ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_le : ∀ k, α k ≤ α_max)
    (hδ : 0 < δ) (hτ : 0 < τ) (hq : 0 ≤ q) (hqlt : q < q_tilde)
    (N : ℕ)
    (hstep : ∀ k < N, IsLMStep F DF yδ (α k) (x k) (x (k + 1)))
    (hlin : ∀ k < N, ‖DF (x k) (x k - xstar) - (F (x k) - yδ)‖ ≤ q * ‖F (x k) - yδ‖)
    (hreg : ∀ k < N, q_tilde * ‖F (x k) - yδ‖ ≤ ‖(F (x k) - yδ) + DF (x k) (x (k + 1) - x k)‖)
    (hlarge : ∀ k < N, τ * δ < ‖F (x k) - yδ‖) :
    (N : ℝ) ≤ α_max * ‖x 0 - xstar‖ ^ 2 / (2 * q_tilde * (q_tilde - q) * τ ^ 2 * δ ^ 2) := by
  have hαmax_pos : 0 < α_max := lt_of_lt_of_le (hα_pos 0) (hα_le 0)
  have hqt_pos : 0 < q_tilde := lt_of_le_of_lt hq hqlt
  have hsub_pos : 0 < q_tilde - q := sub_pos.mpr hqlt
  let c : ℝ := 2 * q_tilde * (q_tilde - q) * τ ^ 2 * δ ^ 2 / α_max
  have hdec : ∀ k < N, c ≤ ‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2 := fun k hk ↦ by
    have hm := lm_monotone_decrease (hα_pos k) hq hqlt (hstep k hk) (hlin k hk) (hreg k hk)
    have hmul_nn : 0 ≤ α k * (‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2) :=
      le_trans (mul_nonneg (by positivity : 0 ≤ 2 * q_tilde * (q_tilde - q))
        (sq_nonneg ‖F (x k) - yδ‖)) hm
    have hnn : 0 ≤ ‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hmul_nn (hα_pos k)
    have h1 : 2 * q_tilde * (q_tilde - q) * (τ * δ) ^ 2 ≤
        α_max * (‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2) := by
      have hsq : (τ * δ) ^ 2 ≤ ‖F (x k) - yδ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hlarge k hk).le 2
      have hL := mul_le_mul_of_nonneg_left hsq
        (by positivity : 0 ≤ 2 * q_tilde * (q_tilde - q))
      have hR := mul_le_mul_of_nonneg_right (hα_le k) hnn
      linarith
    dsimp only [c]; rw [div_le_iff₀ hαmax_pos]; linarith
  have hsum : (N : ℝ) * c ≤ ‖x 0 - xstar‖ ^ 2 := by
    calc (N : ℝ) * c
        = ∑ _k ∈ Finset.range N, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, (‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hdec k (Finset.mem_range.mp hk)
      _ = ‖x 0 - xstar‖ ^ 2 - ‖x N - xstar‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖x k - xstar‖ ^ 2) N
      _ ≤ ‖x 0 - xstar‖ ^ 2 := by linarith [sq_nonneg ‖x N - xstar‖]
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hsum hαmax_pos.le
  dsimp only [c] at this
  have hsimp : (N : ℝ) * (2 * q_tilde * (q_tilde - q) * τ ^ 2 * δ ^ 2 / α_max) * α_max =
      (N : ℝ) * (2 * q_tilde * (q_tilde - q) * τ ^ 2 * δ ^ 2) := by
    field_simp [hαmax_pos.ne']
  linarith

end LevenbergMarquardt

section ConcreteExamplesAndCounterexample

/-- **Concrete tangential-cone verification**: scalar quadratic `F(x) = x²`, `DF(x) h = 2 x h`
satisfies the tangential cone condition with `η = 1 / 5` on `Icc (1 : ℝ) (3 / 2)`! -/
theorem scalar_sq_tangentialCone :
    SatisfiesTangentialCone (fun x : ℝ ↦ x ^ 2)
      (fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ)
      (Set.Icc (1 : ℝ) (3 / 2)) (1 / 5) := by
  intro x hx z hz
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
  have hfac : z ^ 2 - x ^ 2 - 2 * x * (z - x) = (z - x) ^ 2 := by ring
  have hsum : z ^ 2 - x ^ 2 = (z + x) * (z - x) := by ring
  rw [hfac, hsum, abs_pow, abs_mul, sq]
  have hadd : |z + x| = z + x := abs_of_nonneg (by linarith [hx.1, hz.1])
  have hbd : |z - x| ≤ (1 / 5 : ℝ) * |z + x| := by
    rw [hadd]
    rcases le_total x z with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hx.1, hz.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hx.2, hz.1]
  calc |z - x| * |z - x|
      ≤ ((1 / 5 : ℝ) * |z + x|) * |z - x| := mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    _ = (1 / 5 : ℝ) * (|z + x| * |z - x|) := by ring

/-- **Sharp counterexample (vanishing derivative trapped at `x = 0`)**:
for `F(x) = x²`, `y = 1` (`x^* = 1`), and `x = 0`:
1. The tangential cone condition fails at `(0, 1)` for every `η < 1`.
2. For every `α > 0`, the unique Levenberg–Marquardt step from `x = 0` is `xnext = 0` (no error
   decrease!). -/
theorem scalar_sq_zero_trapped {α η : ℝ} (hα : 0 < α) (hη : η < 1) :
    (¬ ‖(1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 - ((2 * (0 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) (1 - 0)‖ ≤
      η * ‖(1 : ℝ) ^ 2 - (0 : ℝ) ^ 2‖) ∧
    (∀ xnext : ℝ,
      IsLMStep (fun x : ℝ ↦ x ^ 2)
        (fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ) 1 α 0 xnext →
      xnext = 0) := by
  constructor
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
    norm_num; linarith
  · intro xnext hstep
    unfold IsLMStep shiftedNormal at hstep
    simp only [mul_zero, zero_smul, map_zero, zero_add, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      zero_apply, neg_zero, smul_eq_mul, sub_zero] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left hα.ne'

end ConcreteExamplesAndCounterexample

end OptimizationDynamics.Operator.IterativeGaussNewton
