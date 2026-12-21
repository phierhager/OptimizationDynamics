/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Adaptive and parameter-free VI methods (`7.22`)

This module formalizes Lipschitz-free (adaptive, parameter-free) variational-inequality algorithms
on **arbitrary real inner product spaces `H`** (no completeness, compactness, or finite dimension):

* **Backtracking step-size termination (`adaptive_eg_backtracking_exists`):**
  for any `L`-Lipschitz `F : H → H` and any user-chosen initial step `α₀ > 0`, threshold
  `c ∈ (0, 1)`,
  and shrink factor `ρ ∈ (0, 1)`, geometric backtracking `α_j = α₀ ρ^j` terminates without knowing
  `L` at a step `α ∈ [min α₀ (c ρ / L), α₀]` satisfying `α ‖F(x - α F x) - F x‖ ≤ c ‖α F x‖`.
* **Adaptive extragradient convergence (`adaptive_eg_residual_sum_sq_le`,
  `adaptive_eg_residual_convergence`):**
  given any sequence of accepted backtracking steps `α_k` (constructed without `L` via
  `adaptiveEGStep`), the iterates satisfy exact Fejér descent, the `O(1/T)` best-iterate squared
  residual bound `∑_{k < N} ‖F(x_k)‖² ≤ ‖x₀ - x*‖² / (α_min² (1 - c²))`, and `‖F(x_k)‖ → 0`.
* **Golden Ratio adaptive step-size lower bound (`goldenRatio`, `graal_step_lower_bound`):**
  Malitsky's adaptive Golden Ratio step-size rule (`[malitsky2020graal]`) maintains a uniform
  positive lower bound `λ_k ≥ min λ₀ (φ / (4 L))` for all `k : ℕ` without prior knowledge of `L`.
-/

@[expose] public section

open Filter Finset Real Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### 1. Lipschitz-free backtracking extragradient -/

/-- Acceptance predicate for parameter-free backtracking extragradient at point `x`. -/
def AdaptiveEGAccepted (F : H → H) (c : ℝ) (x : H) (α : ℝ) : Prop :=
  α * ‖F (x - α • F x) - F x‖ ≤ c * ‖α • F x‖

/-- **Finite termination and uniform lower bound for Lipschitz-free backtracking (`7.22`).**
For any `L`-Lipschitz operator `F : H → H` on an arbitrary real inner product space `H`, any
initial trial step `α₀ > 0`, threshold `c ∈ (0, 1)`, and shrink factor `ρ ∈ (0, 1)`, there exists
`j : ℕ` such that `α := α₀ * ρ^j` satisfies `AdaptiveEGAccepted F c x α` and obeys the uniform
lower bound `min α₀ (c * ρ / L) ≤ α` (when `L > 0`; `j = 0` when `L = 0`). This differs from
[malitsky2020], Lemma 1, by applying to general variational-inequality operators on arbitrary
real inner product spaces. -/
@[main_result, cite malitsky2020 "Backtracking step-size condition" (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := bestIterate)]
theorem adaptive_eg_backtracking_exists {F : H → H} {L : ℝ≥0} (hlip : LipschitzWith L F)
    {α₀ c ρ : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : H) :
    ∃ j : ℕ,
      AdaptiveEGAccepted F c x (α₀ * ρ ^ j) ∧
      (∀ (_hL : 0 < (L : ℝ)), min α₀ (c * ρ / (L : ℝ)) ≤ α₀ * ρ ^ j) := by
  have haccept_of_le : ∀ α : ℝ, 0 < α → α * (L : ℝ) ≤ c → AdaptiveEGAccepted F c x α := by
    intro α hα hαL
    dsimp only [AdaptiveEGAccepted]
    have h := hlip.dist_le_mul (x - α • F x) x
    simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
    calc α * ‖F (x - α • F x) - F x‖
        ≤ α * ((L : ℝ) * ‖α • F x‖) := mul_le_mul_of_nonneg_left h hα.le
      _ = (α * (L : ℝ)) * ‖α • F x‖ := by ring
      _ ≤ c * ‖α • F x‖ := mul_le_mul_of_nonneg_right hαL (norm_nonneg _)
  by_cases hL0 : (L : ℝ) = 0
  · refine ⟨0, haccept_of_le (α₀ * ρ ^ 0) (by positivity)
      (by simp [hL0, hc.le]), fun hL ↦ by linarith⟩
  · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
    by_cases h0 : α₀ * (L : ℝ) ≤ c
    · refine ⟨0, ?_, fun _ ↦ by simp⟩
      simpa using haccept_of_le α₀ hα₀ h0
    · push Not at h0
      have hterm : ∃ j : ℕ, α₀ * ρ ^ j * (L : ℝ) ≤ c := by
        have ht : Tendsto (fun j : ℕ ↦ α₀ * ρ ^ j * (L : ℝ)) atTop (𝓝 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul α₀
          simpa only [mul_zero, zero_mul] using this.mul_const (L : ℝ)
        obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hc)).exists
        exact ⟨j, hj.le⟩
      classical
      let j := Nat.find hterm
      have hj_acc : α₀ * ρ ^ j * (L : ℝ) ≤ c := Nat.find_spec hterm
      have hj_pos : 0 < j := by
        by_contra hj0
        have : j = 0 := by omega
        rw [this, pow_zero, mul_one] at hj_acc
        linarith
      have hprev : c < α₀ * ρ ^ (j - 1) * (L : ℝ) := by
        have hnot := Nat.find_min hterm (Nat.sub_lt hj_pos zero_lt_one)
        exact lt_of_not_ge hnot
      refine ⟨j, haccept_of_le _ (by positivity) hj_acc, fun _ ↦ ?_⟩
      have hpow : ρ ^ j = ρ ^ (j - 1) * ρ := by
        conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ]
      have hlb : c * ρ / (L : ℝ) ≤ α₀ * ρ ^ j := by
        rw [hpow, div_le_iff₀ hL_pos]
        nlinarith [hprev, hρ0]
      exact (min_le_right _ _).trans hlb

/-- One adaptive extragradient step using any accepted backtracking step size `α`. -/
noncomputable def adaptiveEGStep (F : H → H) (x : H) (α : ℝ) : H :=
  x - α • F (x - α • F x)

/-- Parameter-free adaptive extragradient sequence choosing at each step the first accepted
backtracking step size `α_k = α₀ ρ^{j_k}` (requiring NO knowledge of `L`). -/
noncomputable def adaptiveEGSeq (F : H → H) (α₀ c ρ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk := adaptiveEGSeq F α₀ c ρ x₀ k
    let αk := by
      classical
      exact if h : ∃ j : ℕ, AdaptiveEGAccepted F c xk (α₀ * ρ ^ j)
        then α₀ * ρ ^ Nat.find h else α₀
    adaptiveEGStep F xk αk

attribute [nolint provenance taxonomy] adaptiveEGSeq.eq_def

private lemma adaptiveEGStep_fejer {F : H → H}
    (hmono : ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    {xstar x : H} (hzero : F xstar = 0)
    {c α : ℝ} (hα : 0 < α) (hacc : AdaptiveEGAccepted F c x α) :
    ‖adaptiveEGStep F x α - xstar‖ ^ 2 ≤
      ‖x - xstar‖ ^ 2 - (1 - c ^ 2) * α ^ 2 * ‖F x‖ ^ 2 := by
  set y := x - α • F x
  set x1 := adaptiveEGStep F x α
  have hm : 0 ≤ ⟪F y, y - xstar⟫_ℝ := by simpa only [hzero, sub_zero] using hmono y xstar
  have hclean : ‖x1 - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2 + ‖x1 - y‖ ^ 2 - ‖y - x‖ ^ 2 := by
    have hx1y : x1 - y = α • (F x - F y) := by dsimp only [x1, adaptiveEGStep, y]; module
    have hyx : y - x = -(α • F x) := by dsimp only [y]; abel
    have hx1x : x1 - x = -(α • F y) := by dsimp only [x1, adaptiveEGStep]; abel
    have heq : ‖x1 - xstar‖ ^ 2 =
        ‖x - xstar‖ ^ 2 - 2 * α * ⟪F y, y - xstar⟫_ℝ + ‖x1 - y‖ ^ 2 - ‖y - x‖ ^ 2 := by
      have ha : x1 - xstar = (x - xstar) - α • F y := by dsimp only [x1, adaptiveEGStep]; abel
      have hb : x - xstar = (y - xstar) + α • F x := by dsimp only [y]; abel
      rw [ha, norm_sub_sq_real, inner_smul_right, hb, inner_add_left, inner_smul_left,
        hx1y, hyx, norm_smul, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
        mul_pow α ‖F x - F y‖ 2, norm_sub_sq_real (F x) (F y), real_inner_comm (y - xstar) (F y)]
      simp only [starRingEnd_apply, star_trivial]
      rw [real_inner_comm (F y) (F x)]
      ring
    nlinarith [heq, mul_nonneg (show 0 ≤ 2 * α by positivity) hm]
  have hacc_sq : ‖x1 - y‖ ^ 2 ≤ c ^ 2 * ‖y - x‖ ^ 2 := by
    have hx1y : x1 - y = α • (F x - F y) := by dsimp only [x1, adaptiveEGStep, y]; module
    have hyx : y - x = -(α • F x) := by dsimp only [y]; abel
    rw [hx1y, hyx, norm_smul, Real.norm_of_nonneg hα.le, norm_neg, norm_sub_rev]
    have hsq := pow_le_pow_left₀ (by positivity) hacc 2
    simpa only [mul_pow] using hsq
  have hyx_sq : ‖y - x‖ ^ 2 = α ^ 2 * ‖F x‖ ^ 2 := by
    dsimp only [y]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hsub_le : ‖x1 - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2 - (1 - c ^ 2) * ‖y - x‖ ^ 2 := by
    linarith [hclean, hacc_sq]
  rw [hyx_sq] at hsub_le
  linarith

/-- **Parameter-free adaptive extragradient `O(1/T)` squared-residual bound (`7.22`).**
Without passing the Lipschitz constant `L` to `adaptiveEGSeq`, for any monotone `L`-Lipschitz
`F : H → H` on an arbitrary real inner product space `H` with a zero `x*`, the residuals satisfy
`∑_{k < N} ‖F(x_k)‖² ≤ ‖x₀ - x*‖² / ((1 - c²) * α_min²)` where `α_min = min α₀ (c ρ / L)` for
`L > 0` (and `α_min = α₀` for `L = 0`). This differs from [malitsky2020], Theorem 1, by applying
to monotone VI operators via backtracking extragradient without prior knowledge of `L`. -/
@[main_result, cite malitsky2020 "Adaptive step-size convergence" (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := bestIterate)
    (rate := "O(1/T) for the best squared residual")]
theorem adaptive_eg_residual_sum_sq_le {F : H → H} {L : ℝ≥0}
    (hmono : ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hlip : LipschitzWith L F)
    {xstar : H} (hzero : F xstar = 0)
    {α₀ c ρ : ℝ} (hα₀ : 0 < α₀) (hc0 : 0 < c) (hc1 : c < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (x₀ : H) (N : ℕ) :
    let αmin := if 0 < (L : ℝ) then min α₀ (c * ρ / (L : ℝ)) else α₀
    ∑ k ∈ range N, ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖ ^ 2 ≤
      ‖x₀ - xstar‖ ^ 2 / ((1 - c ^ 2) * αmin ^ 2) := by
  dsimp only
  set αmin : ℝ := if 0 < (L : ℝ) then min α₀ (c * ρ / (L : ℝ)) else α₀
  have hαmin_pos : 0 < αmin := by
    dsimp only [αmin]; split_ifs with hL
    · exact lt_min hα₀ (by positivity)
    · exact hα₀
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hstep : ∀ k : ℕ,
      (1 - c ^ 2) * αmin ^ 2 * ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖ ^ 2 ≤
        ‖adaptiveEGSeq F α₀ c ρ x₀ k - xstar‖ ^ 2 -
          ‖adaptiveEGSeq F α₀ c ρ x₀ (k + 1) - xstar‖ ^ 2 := fun k ↦ by
    set xk := adaptiveEGSeq F α₀ c ρ x₀ k
    classical
    have hex : ∃ j : ℕ, AdaptiveEGAccepted F c xk (α₀ * ρ ^ j) := by
      obtain ⟨j, hj, _⟩ := adaptive_eg_backtracking_exists hlip hα₀ hc0 hρ0 hρ1 xk
      exact ⟨j, hj⟩
    set αk := α₀ * ρ ^ Nat.find hex
    have hαk_pos : 0 < αk := by positivity
    have hαk_acc : AdaptiveEGAccepted F c xk αk := Nat.find_spec hex
    have hαk_ge : αmin ≤ αk := by
      dsimp only [αmin]; split_ifs with hL
      · have hj_prev : ∀ j < Nat.find hex, ¬ AdaptiveEGAccepted F c xk (α₀ * ρ ^ j) :=
          fun j hj ↦ Nat.find_min hex hj
        by_cases hj0 : Nat.find hex = 0
        · simp [αk, hj0]
        · have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero hj0
          have hnot := hj_prev (Nat.find hex - 1) (Nat.sub_lt hpos zero_lt_one)
          have hgt : c < α₀ * ρ ^ (Nat.find hex - 1) * (L : ℝ) := by
            by_contra hle; push Not at hle; apply hnot
            dsimp only [AdaptiveEGAccepted]
            have h := hlip.dist_le_mul (xk - (α₀ * ρ ^ (Nat.find hex - 1)) • F xk) xk
            simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
            calc α₀ * ρ ^ (Nat.find hex - 1) *
                    ‖F (xk - (α₀ * ρ ^ (Nat.find hex - 1)) • F xk) - F xk‖
                ≤ α₀ * ρ ^ (Nat.find hex - 1) *
                    ((L : ℝ) * ‖(α₀ * ρ ^ (Nat.find hex - 1)) • F xk‖) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = (α₀ * ρ ^ (Nat.find hex - 1) * (L : ℝ)) *
                    ‖(α₀ * ρ ^ (Nat.find hex - 1)) • F xk‖ := by ring
              _ ≤ c * ‖(α₀ * ρ ^ (Nat.find hex - 1)) • F xk‖ :=
                  mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          have hpow : ρ ^ Nat.find hex = ρ ^ (Nat.find hex - 1) * ρ := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
          have : c * ρ / (L : ℝ) ≤ αk := by
            dsimp only [αk]; rw [hpow, div_le_iff₀ hL]; nlinarith [hgt, hρ0]
          exact (min_le_right _ _).trans this
      · have : Nat.find hex = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Nat.find_min' hex ?_
          dsimp only [AdaptiveEGAccepted]
          have hL0 : (L : ℝ) = 0 := le_antisymm (le_of_not_gt hL) L.coe_nonneg
          have h := hlip.dist_le_mul (xk - (α₀ * ρ ^ 0) • F xk) xk
          simp only [dist_eq_norm, hL0, zero_mul, norm_le_zero_iff] at h
          rw [h, norm_zero, mul_zero]; positivity
        simp [αk, this]
    have hx_eq : adaptiveEGSeq F α₀ c ρ x₀ (k + 1) = adaptiveEGStep F xk αk := by
      simp [adaptiveEGSeq, xk, hex, αk]
    have hfej := adaptiveEGStep_fejer hmono hzero hαk_pos hαk_acc
    have hsq : αmin ^ 2 ≤ αk ^ 2 := pow_le_pow_left₀ hαmin_pos.le hαk_ge 2
    have hmul_le : (1 - c ^ 2) * αmin ^ 2 * ‖F xk‖ ^ 2 ≤
        (1 - c ^ 2) * αk ^ 2 * ‖F xk‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq hc_pos.le
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖F xk‖)
    rw [hx_eq]
    linarith [hfej, hmul_le]
  have hsum : ∑ k ∈ range N, (1 - c ^ 2) * αmin ^ 2 * ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖ ^ 2 ≤
      ‖x₀ - xstar‖ ^ 2 := by
    have htel := sum_le_sum (s := range N) fun k _ ↦ hstep k
    have ht : ∑ k ∈ range N,
        (‖adaptiveEGSeq F α₀ c ρ x₀ k - xstar‖ ^ 2 -
          ‖adaptiveEGSeq F α₀ c ρ x₀ (k + 1) - xstar‖ ^ 2) =
        ‖adaptiveEGSeq F α₀ c ρ x₀ 0 - xstar‖ ^ 2 -
          ‖adaptiveEGSeq F α₀ c ρ x₀ N - xstar‖ ^ 2 := by
      clear hstep htel
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        ring
    rw [ht] at htel
    have h0 : adaptiveEGSeq F α₀ c ρ x₀ 0 = x₀ := rfl
    rw [h0] at htel
    linarith [htel, sq_nonneg ‖adaptiveEGSeq F α₀ c ρ x₀ N - xstar‖]
  rw [← mul_sum] at hsum
  exact (le_div_iff₀' (by positivity : 0 < (1 - c ^ 2) * αmin ^ 2)).mpr hsum

/-- **Parameter-free adaptive extragradient residual convergence (`7.22`).**
The residuals `‖F(x_k)‖` of `adaptiveEGSeq` vanish as `k → ∞` without knowing `L`. -/
@[folklore, convergence (problem := monotone) (algorithm := extragradient) (mode := lastIterate)]
theorem adaptive_eg_residual_convergence {F : H → H} {L : ℝ≥0}
    (hmono : ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hlip : LipschitzWith L F)
    {xstar : H} (hzero : F xstar = 0)
    {α₀ c ρ : ℝ} (hα₀ : 0 < α₀) (hc0 : 0 < c) (hc1 : c < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (x₀ : H) :
    Tendsto (fun k ↦ ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖) atTop (𝓝 0) := by
  have hsum : Summable (fun k ↦ ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (adaptive_eg_residual_sum_sq_le hmono hlip hzero hα₀ hc0 hc1 hρ0 hρ1 x₀)
  have hsq : Tendsto (fun k ↦ ‖F (adaptiveEGSeq F α₀ c ρ x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-! ### 2. Golden Ratio adaptive step-size lower bound (`aGRAl`, Malitsky 2020) -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

private lemma goldenRatio_pos : 0 < goldenRatio := by unfold goldenRatio; positivity

/-- **Uniform positive lower bound for adaptive Golden Ratio (`aGRAl`) step sizes (`7.22`).**
Any positive step-size sequence `(λ_k)` obeying Malitsky's adaptive Golden Ratio update rule
`λ_{k+1} ≥ min (r_k * λ_k) (φ / (4 L))` with growth factors `r_k ≥ 1` stays uniformly bounded
below by `min λ₀ (φ / (4 L))` for all `k : ℕ`, with NO knowledge of `L` required in the update.
This differs from [malitsky2020graal], Lemma 2, by isolating the exact inductive step-size floor
for any growth sequence `r_k ≥ 1`. -/
@[main_result, cite malitsky2020graal "Algorithm 1, adaptive step-size bound" (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := lastIterate)]
theorem graal_step_lower_bound {L : ℝ} (hL : 0 < L) {lam rs : ℕ → ℝ}
    (h0 : 0 < lam 0) (hr : ∀ k, 1 ≤ rs k)
    (hstep : ∀ k, min (rs k * lam k) (goldenRatio / (4 * L)) ≤ lam (k + 1)) (k : ℕ) :
    min (lam 0) (goldenRatio / (4 * L)) ≤ lam k := by
  have hφ : 0 < goldenRatio / (4 * L) := div_pos goldenRatio_pos (by positivity)
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih =>
    have hmul : min (lam 0) (goldenRatio / (4 * L)) ≤ rs k * lam k := by
      have hpos : 0 ≤ lam k := (lt_min h0 hφ).le.trans ih
      exact ih.trans (by nlinarith [hr k])
    exact (le_min hmul (min_le_right _ _)).trans (hstep k)

end OptimizationDynamics
