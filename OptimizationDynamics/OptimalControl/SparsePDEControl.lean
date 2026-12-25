/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Sparse `L¹` PDE Optimal Control and Bang-Bang Optimality

This module formalizes the composite sparse `L¹` optimal control problem (Stadler 2009;
Wachsmuth–Wachsmuth 2011) on an arbitrary finite measure space `(Ω, μ)` and real Hilbert
observation space `Y`:

`J(u) = (1 / 2) ‖S u - y_d‖_Y² + (α / 2) ‖u‖_{L²(μ)}² + β ∫ |u| dμ`

subject to box constraints `ua ≤ u ≤ ub` a.e. (`α > 0`, `β ≥ 0`, `ua ≤ 0 ≤ ub`):

- **Soft-thresholding (shrinkage) operator**: `softThresh τ z = max (z - τ) 0 + min (z + τ) 0`,
  `clampBox ua ub z = max ua (min ub z)`, and the exact scalar optimality equivalence
  `scalar_sparse_vi_iff_softThresh`.
- **Global optimality & variational inequality equivalence**: `sparse_global_min_iff_vi` and
  `sparse_global_min_unique`.
- **Exact pointwise soft-thresholding characterization**: `sparse_optimality_iff_softThresh`
  (`u*(x) = clampBox ua ub (softThresh (β / α) (-p*(x) / α))` a.e., `p* = S^*(S u* - y_d)`).
- **Stadler sparsity structural theorem**: `sparse_support_threshold`
  (`|p*(x)| ≤ β ⇒ u*(x) = 0`, `u*(x) > 0 ⇒ p*(x) ≤ -β`, `u*(x) < 0 ⇒ p*(x) ≥ β`).
- **No-control threshold**: `sparse_zero_optimal_of_small_adj`
  (`|S^* y_d| ≤ β` a.e. ⇒ `u* = 0` is the unique global minimizer).
- **Bang-bang limit (`α = 0, β = 0`)**: `bang_bang_of_nonzero_adj`
  (`p*(x) < 0 ⇒ u*(x) = ub` and `p*(x) > 0 ⇒ u*(x) = ua` a.e.).

Standard background references include [brezis2011] and [evans2010], together with Stadler (2009)
and Wachsmuth–Wachsmuth (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.Sparse

section ScalarSoftThresholding

/-- Soft-thresholding (shrinkage) operator `S_τ(z) = max (z - τ) 0 + min (z + τ) 0`. -/
def softThresh (τ z : ℝ) : ℝ :=
  max (z - τ) 0 + min (z + τ) 0

/-- Box-projection operator `P_{[ua, ub]}(z) = max ua (min ub z)`. -/
def clampBox (ua ub z : ℝ) : ℝ :=
  max ua (min ub z)

lemma softThresh_eq_of_gt {τ z : ℝ} (hτ : 0 ≤ τ) (hz : τ < z) :
    softThresh τ z = z - τ := by
  unfold softThresh
  rw [max_eq_left (by linarith), min_eq_right (by linarith), add_zero]

lemma softThresh_eq_of_lt {τ z : ℝ} (hτ : 0 ≤ τ) (hz : z < -τ) :
    softThresh τ z = z + τ := by
  unfold softThresh
  rw [max_eq_right (by linarith), min_eq_left (by linarith), zero_add]

lemma softThresh_eq_zero {τ z : ℝ} (hz : |z| ≤ τ) :
    softThresh τ z = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hz
  unfold softThresh
  rw [max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

/-- **Exact scalar soft-thresholding variational inequality characterization**:
for `α > 0`, `β ≥ 0`, and `ua ≤ 0 ≤ ub`, `z* ∈ [ua, ub]` satisfies
`∀ v ∈ [ua, ub], (α * z* + p) * (v - z*) + β * (|v| - |z*|) ≥ 0`
**iff** `z* = clampBox ua ub (softThresh (β / α) (-p / α))`. -/
@[main_result, folklore]
theorem scalar_sparse_vi_iff_softThresh {α β ua ub p z : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hua : ua ≤ 0) (hub : 0 ≤ ub)
    (hz : z ∈ Icc ua ub) :
    (∀ v ∈ Icc ua ub, 0 ≤ (α * z + p) * (v - z) + β * (|v| - |z|)) ↔
      z = clampBox ua ub (softThresh (β / α) (-p / α)) := by
  set τ := β / α
  set q := -p / α
  set s := softThresh τ q
  set c := clampBox ua ub s
  have hτ : 0 ≤ τ := div_nonneg hβ hα.le
  have hαq : α * q = -p := mul_div_cancel₀ (-p) hα.ne'
  have hατ : α * τ = β := mul_div_cancel₀ β hα.ne'
  have hvi_s : ∀ v : ℝ, 0 ≤ (α * s + p) * (v - s) + β * (|v| - |s|) := fun v ↦ by
    by_cases h1 : τ < q
    · have hs : s = q - τ := softThresh_eq_of_gt hτ h1
      have hcoef : α * s + p = -β := by rw [hs]; linarith
      rw [hcoef, abs_of_pos (by linarith : 0 < s)]
      nlinarith [le_abs_self v]
    · by_cases h2 : q < -τ
      · have hs : s = q + τ := softThresh_eq_of_lt hτ h2
        have hcoef : α * s + p = β := by rw [hs]; linarith
        rw [hcoef, abs_of_neg (by linarith : s < 0)]
        nlinarith [neg_le_abs v]
      · have hqabs : |q| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
        have hs : s = 0 := softThresh_eq_zero hqabs
        have hpabs : |p| ≤ β := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        rw [hs, mul_zero, zero_add, sub_zero, abs_zero, sub_zero]
        nlinarith [(abs_le.mp hpabs).1, (abs_le.mp hpabs).2,
          le_abs_self v, neg_le_abs v, abs_nonneg v]
  have hc_mem : c ∈ Icc ua ub := by
    dsimp only [c, clampBox]
    exact ⟨le_max_left _ _, max_le (hua.trans hub) (min_le_left _ _)⟩
  have hvi_c : ∀ v ∈ Icc ua ub, 0 ≤ (α * c + p) * (v - c) + β * (|v| - |c|) := fun v hv ↦ by
    by_cases hlo : s < ua
    · have hceq : c = ua := by
        dsimp only [c, clampBox]
        rw [min_eq_right (hlo.le.trans (hua.trans hub)), max_eq_left hlo.le]
      have hqlt : q < -τ := by
        by_contra hge
        have hs_nn : 0 ≤ s := by
          by_cases hgt : τ < q
          · rw [show s = q - τ from softThresh_eq_of_gt hτ hgt]; linarith
          · rw [show s = 0 from softThresh_eq_zero (abs_le.mpr ⟨by linarith, by linarith⟩)]
        linarith
      have hseq : s = q + τ := softThresh_eq_of_lt hτ hqlt
      have hcoef_ge : 0 ≤ α * ua + p - β := by
        have : α * s + p = β := by rw [hseq]; linarith
        nlinarith
      rw [hceq, abs_of_nonpos hua]
      by_cases hv_neg : v ≤ 0
      · rw [abs_of_nonpos hv_neg]
        have : (α * ua + p) * (v - ua) + β * (-v - -ua) = (α * ua + p - β) * (v - ua) := by ring
        rw [this]
        exact mul_nonneg hcoef_ge (by linarith [hv.1])
      · push Not at hv_neg
        rw [abs_of_pos hv_neg]
        have : (α * ua + p) * (v - ua) + β * (v - -ua) =
            (α * ua + p - β) * (v - ua) + 2 * β * v := by ring
        rw [this]
        exact add_nonneg (mul_nonneg hcoef_ge (by linarith [hv.1])) (by positivity)
    · by_cases hhi : ub < s
      · have hceq : c = ub := by
          dsimp only [c, clampBox]
          rw [min_eq_left hhi.le, max_eq_right (hua.trans hub)]
        have hqgt : τ < q := by
          by_contra hle
          have hs_np : s ≤ 0 := by
            by_cases hlt : q < -τ
            · rw [show s = q + τ from softThresh_eq_of_lt hτ hlt]; linarith
            · rw [show s = 0 from softThresh_eq_zero (abs_le.mpr ⟨by linarith, by linarith⟩)]
          linarith
        have hseq : s = q - τ := softThresh_eq_of_gt hτ hqgt
        have hcoef_le : α * ub + p + β ≤ 0 := by
          have : α * s + p = -β := by rw [hseq]; linarith
          nlinarith
        rw [hceq, abs_of_nonneg hub]
        by_cases hv_nn : 0 ≤ v
        · rw [abs_of_nonneg hv_nn]
          have : (α * ub + p) * (v - ub) + β * (v - ub) = (α * ub + p + β) * (v - ub) := by ring
          rw [this]
          exact mul_nonneg_of_nonpos_of_nonpos hcoef_le (by linarith [hv.2])
        · push Not at hv_nn
          rw [abs_of_neg hv_nn]
          have : (α * ub + p) * (v - ub) + β * (-v - ub) =
              (α * ub + p + β) * (v - ub) + 2 * β * (-v) := by ring
          rw [this]
          exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hcoef_le (by linarith [hv.2]))
            (by nlinarith)
      · have hceq : c = s := by
          dsimp only [c, clampBox]
          rw [min_eq_right (le_of_not_gt hhi), max_eq_right (le_of_not_gt hlo)]
        rw [hceq]; exact hvi_s v
  constructor
  · intro hviz
    have h1 := hviz c hc_mem
    have h2 := hvi_c z hz
    have hsq : α * (z - c) ^ 2 ≤ 0 := by linarith
    have h0 : (z - c) ^ 2 = 0 := by nlinarith [sq_nonneg (z - c)]
    nlinarith [sq_nonneg (z - c)]
  · rintro rfl; exact hvi_c

/-- **Sparsity support implication** for any point satisfying the scalar sparse VI:
if `ua ≤ 0 ≤ ub`, then `|p| ≤ β ⇒ z = 0`, `z > 0 ⇒ p ≤ -β`, and `z < 0 ⇒ p ≥ β`. -/
theorem scalar_sparse_support {α β ua ub p z : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hua : ua ≤ 0) (hub : 0 ≤ ub)
    (hz : z ∈ Icc ua ub)
    (hvi : ∀ v ∈ Icc ua ub, 0 ≤ (α * z + p) * (v - z) + β * (|v| - |z|)) :
    (|p| ≤ β → z = 0) ∧ (0 < z → p ≤ -β) ∧ (z < 0 → β ≤ p) := by
  have heq := (scalar_sparse_vi_iff_softThresh hα hβ hua hub hz).mp hvi
  refine ⟨fun hp ↦ ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hq : |-p / α| ≤ β / α := by
      rw [abs_div, abs_neg, abs_of_pos hα]
      exact div_le_div_of_nonneg_right hp hα.le
    rw [heq, softThresh_eq_zero hq]
    dsimp [clampBox]; rw [min_eq_right hub, max_eq_right hua]
  · have h0 := hvi 0 ⟨hua, hub⟩
    rw [abs_zero, zero_sub, abs_of_pos hpos] at h0
    have : 0 ≤ (-α * z - p - β) * z := by linarith
    have : 0 ≤ -α * z - p - β := nonneg_of_mul_nonneg_left this hpos
    nlinarith
  · have h0 := hvi 0 ⟨hua, hub⟩
    rw [abs_zero, zero_sub, abs_of_neg hneg] at h0
    have : 0 ≤ (α * z + p - β) * (-z) := by linarith
    have : 0 ≤ α * z + p - β := nonneg_of_mul_nonneg_left this (by linarith)
    nlinarith

end ScalarSoftThresholding

section CompositeSparseControl

variable {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Box-admissible control set `U_ad = {u ∈ L²(μ) | ua ≤ u(x) ≤ ub a.e.}`. -/
def boxAdmissible (ua ub : ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∀ᵐ x ∂μ, u x ∈ Icc ua ub}

/-- Composite sparse `L¹` optimal control objective:
`J(u) = (1 / 2) ‖S u - y_d‖_Y² + (α / 2) ‖u‖_{L²(μ)}² + β ∫ |u| dμ`. -/
def sparseObj (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) (α β : ℝ) (u : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖S u - yd‖ ^ 2 + (α / 2 : ℝ) * ‖u‖ ^ 2 + β * ∫ x, |u x| ∂μ

/-- Adjoint state `p = S^*(S u - y_d) ∈ L²(μ)`. -/
def sparseAdjoint (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  S.adjoint (S u - yd)

omit [IsFiniteMeasure μ] in
lemma sparseObj_exact_expansion (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) (α β : ℝ)
    (u v : Lp ℝ 2 μ) :
    sparseObj S yd α β v - sparseObj S yd α β u =
      ⟪sparseAdjoint S yd u, v - u⟫_ℝ + α * ⟪u, v - u⟫_ℝ +
        β * (∫ x, |v x| ∂μ - ∫ x, |u x| ∂μ) +
        (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (α / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  have h1 : ‖S v - yd‖ ^ 2 = ‖S u - yd‖ ^ 2 + 2 * ⟪S u - yd, S (v - u)⟫_ℝ + ‖S (v - u)‖ ^ 2 := by
    have hs : S v - yd = (S u - yd) + S (v - u) := by rw [map_sub]; abel
    rw [hs, norm_add_sq_real]
  have h2 : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    have h := norm_add_sq_real u (v - u)
    rwa [add_sub_cancel] at h
  have hadj : ⟪S u - yd, S (v - u)⟫_ℝ = ⟪sparseAdjoint S yd u, v - u⟫_ℝ := by
    dsimp only [sparseAdjoint]
    exact (ContinuousLinearMap.adjoint_inner_left S (v - u) (S u - yd)).symm
  unfold sparseObj
  rw [h1, h2, hadj]; ring

/-- **Global optimality ↔ variational inequality** for the convex composite sparse `L¹` control
problem (`α > 0`, `β ≥ 0`). -/
@[main_result, folklore]
theorem sparse_global_min_iff_vi (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) {α β ua ub : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) {u : Lp ℝ 2 μ} (hu : u ∈ boxAdmissible (μ := μ) ua ub) :
    (∀ v ∈ boxAdmissible (μ := μ) ua ub, sparseObj S yd α β u ≤ sparseObj S yd α β v) ↔
      (∀ v ∈ boxAdmissible (μ := μ) ua ub,
        0 ≤ ⟪sparseAdjoint S yd u, v - u⟫_ℝ + α * ⟪u, v - u⟫_ℝ +
          β * (∫ x, |v x| ∂μ - ∫ x, |u x| ∂μ)) := by
  constructor
  · intro hmin v hv
    by_contra hneg
    push Not at hneg
    set d := v - u
    set L := ⟪sparseAdjoint S yd u, d⟫_ℝ + α * ⟪u, d⟫_ℝ +
      β * (∫ x, |v x| ∂μ - ∫ x, |u x| ∂μ)
    set Q := (1 / 2 : ℝ) * ‖S d‖ ^ 2 + (α / 2 : ℝ) * ‖d‖ ^ 2
    have hQ_pos : 0 < Q := by
      have hd_ne : d ≠ 0 := fun hd0 ↦ by
        have hveq : v = u := sub_eq_zero.mp hd0
        dsimp only [L] at hneg
        simp [hd0, hveq] at hneg
      have h1 : 0 < (α / 2) * ‖d‖ ^ 2 := by positivity [norm_pos_iff.mpr hd_ne]
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖S d‖ ^ 2 := by positivity
      dsimp only [Q]; linarith
    let t : ℝ := min 1 ((-L) / (2 * Q))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let wt : Lp ℝ 2 μ := u + t • d
    have hwt_mem : wt ∈ boxAdmissible (μ := μ) ua ub := by
      filter_upwards [hu, hv, Lp.coeFn_add u (t • d), Lp.coeFn_smul t d, Lp.coeFn_sub v u] with
        x hux hvx hadd hsm hsub
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]
      exact ⟨by nlinarith [hux.1, hvx.1], by nlinarith [hux.2, hvx.2]⟩
    have hconv_abs : ∫ x, |wt x| ∂μ - ∫ x, |u x| ∂μ ≤
        t * (∫ x, |v x| ∂μ - ∫ x, |u x| ∂μ) := by
      have hint_u : Integrable (fun x ↦ |u x|) μ :=
        ((Lp.memLp u).integrable one_le_two).norm
      have hint_v : Integrable (fun x ↦ |v x|) μ :=
        ((Lp.memLp v).integrable one_le_two).norm
      have hint_wt : Integrable (fun x ↦ |wt x|) μ :=
        ((Lp.memLp wt).integrable one_le_two).norm
      have hpt : (fun x ↦ |wt x|) ≤ᵐ[μ] fun x ↦ (1 - t) * |u x| + t * |v x| := by
        filter_upwards [Lp.coeFn_add u (t • d), Lp.coeFn_smul t d, Lp.coeFn_sub v u] with
          x hadd hsm hsub
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]
        have heq : u x + t * (v x - u x) = (1 - t) * u x + t * v x := by ring
        rw [heq]
        calc |(1 - t) * u x + t * v x|
            ≤ |(1 - t) * u x| + |t * v x| := abs_add_le _ _
          _ = (1 - t) * |u x| + t * |v x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht_pos.le]
      have hmono := integral_mono_ae hint_wt
        ((hint_u.const_mul (1 - t)).add (hint_v.const_mul t)) hpt
      have hadd_eq : ∫ x, ((fun y ↦ (1 - t) * |u y|) + fun y ↦ t * |v y|) x ∂μ =
          (1 - t) * ∫ x, |u x| ∂μ + t * ∫ x, |v x| ∂μ := by
        change ∫ x, ((1 - t) * |u x| + t * |v x|) ∂μ = _
        rw [integral_add (hint_u.const_mul _) (hint_v.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hadd_eq] at hmono
      linarith
    have hdiff := sparseObj_exact_expansion S yd α β u wt
    have hwt_sub : wt - u = t • d := by dsimp [wt]; abel
    rw [hwt_sub, inner_smul_right, inner_smul_right, map_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos] at hdiff
    have hlt : sparseObj S yd α β wt < sparseObj S yd α β u := by
      have htQ : t * Q ≤ (-L) / 2 := by
        have h1 : t ≤ (-L) / (2 * Q) := min_le_right _ _
        have := mul_le_mul_of_nonneg_right h1 hQ_pos.le
        have h2 : (-L) / (2 * Q) * Q = (-L) / 2 := by field_simp [hQ_pos.ne']
        linarith
      have hquad : sparseObj S yd α β wt - sparseObj S yd α β u ≤ t * L + t ^ 2 * Q := by
        have hβle := mul_le_mul_of_nonneg_left hconv_abs hβ
        have hQ_eq : (1 / 2 : ℝ) * (t * ‖S d‖) ^ 2 + (α / 2 : ℝ) * (t * ‖d‖) ^ 2 =
            t ^ 2 * Q := by dsimp only [Q]; ring
        have hL_eq : t * ⟪sparseAdjoint S yd u, d⟫_ℝ + α * (t * ⟪u, d⟫_ℝ) +
            β * (t * (∫ x, |v x| ∂μ - ∫ x, |u x| ∂μ)) = t * L := by dsimp only [L]; ring
        linarith
      have hneg_rhs : t * L + t ^ 2 * Q < 0 := by
        have : t * (L + t * Q) ≤ t * (L / 2) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        have : t * (L / 2) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
        linarith
      linarith
    linarith [hmin wt hwt_mem]
  · intro hvi v hv
    have h := sparseObj_exact_expansion S yd α β u v
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖S (v - u)‖ ^ 2 + (α / 2 : ℝ) * ‖v - u‖ ^ 2 := by positivity
    linarith [hvi v hv]

/-- **Uniqueness** of the global minimizer of the strongly convex sparse `L¹` control objective
(`α > 0`, `β ≥ 0`). -/
@[main_result, folklore]
theorem sparse_global_min_unique (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) {α β ua ub : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) {u₁ u₂ : Lp ℝ 2 μ}
    (hu₁ : u₁ ∈ boxAdmissible (μ := μ) ua ub)
    (hu₂ : u₂ ∈ boxAdmissible (μ := μ) ua ub)
    (hmin₁ : ∀ v ∈ boxAdmissible (μ := μ) ua ub, sparseObj S yd α β u₁ ≤ sparseObj S yd α β v)
    (hmin₂ : ∀ v ∈ boxAdmissible (μ := μ) ua ub, sparseObj S yd α β u₂ ≤ sparseObj S yd α β v) :
    u₁ = u₂ := by
  have hvi₁ := (sparse_global_min_iff_vi S yd hα hβ hu₁).mp hmin₁ u₂ hu₂
  have heq := sparseObj_exact_expansion S yd α β u₁ u₂
  have hle : sparseObj S yd α β u₁ = sparseObj S yd α β u₂ :=
    le_antisymm (hmin₁ u₂ hu₂) (hmin₂ u₁ hu₁)
  have hsq : (α / 2) * ‖u₂ - u₁‖ ^ 2 ≤ 0 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖S (u₂ - u₁)‖ ^ 2 := by positivity
    linarith
  have hnsq : ‖u₂ - u₁‖ ^ 2 ≤ 0 := by
    by_contra hp; push Not at hp
    linarith [mul_pos (half_pos hα) hp]
  have h0 : ‖u₂ - u₁‖ = 0 := by nlinarith [norm_nonneg (u₂ - u₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- **No-control threshold theorem** (Stadler 2009):
if `‖S^* y_d‖_{L^∞} ≤ β` a.e., then `u* = 0` is the **unique** global minimizer of the sparse
`L¹` optimal control objective (when `ua ≤ 0 ≤ ub`). -/
@[main_result, folklore]
theorem sparse_zero_optimal_of_small_adj (S : Lp ℝ 2 μ →L[ℝ] Y) (yd : Y) {α β ua ub : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hua : ua ≤ 0) (hub : 0 ≤ ub)
    (hsmall : ∀ᵐ x ∂μ, |S.adjoint yd x| ≤ β) :
    (∀ v ∈ boxAdmissible (μ := μ) ua ub, sparseObj S yd α β 0 ≤ sparseObj S yd α β v) ∧
    (∀ u ∈ boxAdmissible (μ := μ) ua ub,
      (∀ v ∈ boxAdmissible (μ := μ) ua ub, sparseObj S yd α β u ≤ sparseObj S yd α β v) →
      u = 0) := by
  have h0_mem : (0 : Lp ℝ 2 μ) ∈ boxAdmissible (μ := μ) ua ub := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply]; exact ⟨hua, hub⟩
  have h0_min : ∀ v ∈ boxAdmissible (μ := μ) ua ub,
      sparseObj S yd α β 0 ≤ sparseObj S yd α β v := by
    refine (sparse_global_min_iff_vi S yd hα hβ h0_mem).mpr fun v _ ↦ ?_
    simp only [sparseAdjoint, map_zero, zero_sub, map_neg, sub_zero, inner_zero_left,
      mul_zero, add_zero, inner_neg_left]
    have h0i : ∫ x, |(0 : Lp ℝ 2 μ) x| ∂μ = 0 := by
      have hae : (fun x ↦ |(0 : Lp ℝ 2 μ) x|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        rw [hx, Pi.zero_apply, abs_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [h0i, sub_zero]
    have hin : ⟪S.adjoint yd, v⟫_ℝ = ∫ x, (S.adjoint yd x) * (v x) ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
    rw [hin]
    have hpt : (fun x ↦ S.adjoint yd x * v x) ≤ᵐ[μ] fun x ↦ β * |v x| := by
      filter_upwards [hsmall] with x hx
      have h1 : S.adjoint yd x * v x ≤ |S.adjoint yd x * v x| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    have hint1 : Integrable (fun x ↦ S.adjoint yd x * v x) μ :=
      (L2.integrable_inner (𝕜 := ℝ) (S.adjoint yd) v).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
    have hint2 : Integrable (fun x ↦ β * |v x|) μ :=
      ((Lp.memLp v).integrable one_le_two).norm.const_mul β
    have hle := integral_mono_ae hint1 hint2 hpt
    rw [integral_const_mul] at hle
    change 0 ≤ -(∫ x, (S.adjoint yd x) * (v x) ∂μ) + β * ∫ x, |v x| ∂μ
    linarith
  exact ⟨h0_min, fun u hu humin ↦
    sparse_global_min_unique S yd hα hβ hu h0_mem humin h0_min⟩

/-- **Pointwise bang-bang optimality principle** (`α = 0, β = 0`):
if `u* ∈ [ua, ub]` satisfies the pointwise variational inequality `p*(x) * (v - u*(x)) ≥ 0`
for all `v ∈ [ua, ub]`, then `p*(x) < 0 ⇒ u*(x) = ub` and `p*(x) > 0 ⇒ u*(x) = ua`. -/
theorem bang_bang_of_nonzero_adj {ua ub p z : ℝ} (hz : z ∈ Icc ua ub)
    (hvi : ∀ v ∈ Icc ua ub, 0 ≤ p * (v - z)) :
    (p < 0 → z = ub) ∧ (0 < p → z = ua) := by
  constructor
  · intro hp
    have h := hvi ub ⟨hz.1.trans hz.2, le_rfl⟩
    nlinarith [hz.2]
  · intro hp
    have h := hvi ua ⟨le_rfl, hz.1.trans hz.2⟩
    nlinarith [hz.1]

end CompositeSparseControl

end OptimizationDynamics.OptimalControl.Sparse
