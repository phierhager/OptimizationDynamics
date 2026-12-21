/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.RegretMatching
import OptimizationDynamics.Game.MixedExtension
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Linear-Averaging Regret Matching+, Discounted RM+, and DCFR (`11.06`)

Extends `OptimizationDynamics.Game.Learning.RegretMatching` with the weighted and discounted
regret-matching+ families of Tammelin and Brown–Sandholm (`[brown2019]`):

* **Linear-averaging Regret Matching+ (`w_t = t + 1`)**:
  `linearWeightedRMPlus_avg_regret_le` proves the exact `O(D √(|α| / T))` weighted average external
  regret bound `D * √(2 * |α| * (2 T + 1) / (3 * T * (T + 1))) ≤ D * √(4 * |α| / (3 * T))`, and
  `linearWeightedRMPlus_zerosum_approx_nash` lifts it to an explicit `O(D √(max |α| |β| / T))`
  approximate Nash equilibrium at the linearly-averaged strategy profile in two-player zero-sum
  matrix games.
* **Discounted Regret Matching+ (`DRM+`)**:
  `discountedRMPlus_regret_le` proves the general telescoping discounted bound for any
  discount sequence `δ : ℕ → ℝ` with `0 ≤ δ t ≤ 1`, and
  `discountedRMPlus_const_discount_le` yields the horizon-uniform
  `D * √(|α| / (1 - δ²))` bound for constant `δ ∈ [0, 1)`.
* **Discounted Counterfactual Regret Minimization (`DCFR`, `[brown2019]`)**:
  `dcfr_discounted_regret_le` proves the exact discounted quadratic-potential bound for arbitrary
  two-sided positive/negative discounts `0 ≤ d_-(t) ≤ d_+(t) ≤ 1` (including canonical
  `DCFR(α_d, β_d, γ_d)` with `α_d ≥ β_d`, e.g., `α_d = 3/2, β_d = 0`), and
  `drmPlus_polynomial_avg_regret_le` proves the `O(D 2^{p+1} √(|α| / T))` polynomial-weighted
  average regret rate for `δ_t = ((t + 1) / (t + 2))^p`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section Helpers

variable {α : Type*} [Fintype α]

private lemma sum_posPart_mul_sub_zero (r v : α → ℝ) :
    ∑ a, max (r a) 0 * ((∑ b, posPartSimplexNormalize r b * v b) - v a) = 0 := by
  dsimp only [posPartSimplexNormalize]
  split_ifs with hS
  · have hzero : ∀ a, max (r a) 0 = 0 := fun a ↦
      le_antisymm ((single_le_sum (fun b _ ↦ le_max_right (r b) 0) (mem_univ a)).trans_eq hS)
        (le_max_right _ _)
    simp [hzero]
  · set S := ∑ a, max (r a) 0
    have hsum1 : ∑ a, max (r a) 0 * (∑ b, max (r b) 0 / S * v b) =
        ∑ b, max (r b) 0 * v b := by
      rw [← sum_mul, mul_sum]
      exact sum_congr rfl fun b _ ↦ by
        calc S * (max (r b) 0 / S * v b)
            = (S * (max (r b) 0 / S)) * v b := by ring
          _ = max (r b) 0 * v b := by rw [mul_div_cancel₀ _ hS]
    simp only [mul_sub, sum_sub_distrib, hsum1, sub_self]

private lemma sq_max_mul_add_zero_le {dm dp : ℝ} (hdm : 0 ≤ dm) (_hdp : dm ≤ dp) (u d : ℝ) :
    max ((if 0 ≤ u then dp else dm) * u + d) 0 ^ 2 ≤ (dp * max u 0 + d) ^ 2 := by
  have hle : (if 0 ≤ u then dp else dm) * u ≤ dp * max u 0 := by
    split_ifs with hu
    · rw [max_eq_left hu]
    · push Not at hu
      rw [max_eq_right hu.le, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hdm hu.le
  rcases le_or_gt ((if 0 ≤ u then dp else dm) * u + d) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_left h.le]
    have h2 : (if 0 ≤ u then dp else dm) * u + d ≤ dp * max u 0 + d := add_le_add_left hle d
    nlinarith [h, h2]

private lemma abs_simplex_sub_le {x v : α → ℝ} (hx : x ∈ simplex α)
    {D : ℝ} (hD : ∀ a b, |v a - v b| ≤ D) (a : α) :
    |(∑ b, x b * v b) - v a| ≤ D := by
  have heq : (∑ b, x b * v b) - v a = ∑ b, x b * (v b - v a) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_eq_one_of_mem_simplex hx, one_mul]
  rw [heq]
  calc |∑ b, x b * (v b - v a)|
      ≤ ∑ b, |x b * (v b - v a)| := abs_sum_le_sum_abs _ _
    _ = ∑ b, x b * |v b - v a| := sum_congr rfl fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_simplex hx b)]
    _ ≤ ∑ b, x b * D := sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hD b a) (nonneg_of_mem_simplex hx b)
    _ = D := by rw [← sum_mul, sum_eq_one_of_mem_simplex hx, one_mul]

private lemma le_mul_sqrt_of_sq_le_rm {s D : ℝ} (hD : 0 ≤ D) {n : ℝ} (hn : 0 ≤ n)
    (hsq : s ^ 2 ≤ n * D ^ 2) : s ≤ D * Real.sqrt n := by
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (mul_nonneg hD (Real.sqrt_nonneg _))
  · have hbound : s ^ 2 ≤ (D * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn]; linarith [hsq]
    exact (sq_le_sq₀ hs.le (mul_nonneg hD (Real.sqrt_nonneg _))).mp hbound

/-- Cumulative product of discount factors `∏_{k=s}^{T-1} δ k`. -/
def discountProd (δ : ℕ → ℝ) (s T : ℕ) : ℝ :=
  ∏ k ∈ Ico s T, δ k

private lemma discountProd_self (δ : ℕ → ℝ) (T : ℕ) : discountProd δ T T = 1 := by
  simp [discountProd]

private lemma discountProd_succ_right (δ : ℕ → ℝ) {s T : ℕ} (hsT : s ≤ T) :
    discountProd δ s (T + 1) = δ T * discountProd δ s T := by
  simp only [discountProd, Finset.prod_Ico_succ_top hsT]; ring

private lemma discountProd_nonneg {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t) (s T : ℕ) :
    0 ≤ discountProd δ s T :=
  Finset.prod_nonneg fun k _ ↦ hδ k

end Helpers

section WeightedRMPlus

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Weighted Regret Matching+ accumulator with round weight `w t`. -/
noncomputable def weightedRegretMatchingPlusState (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ) :
    ℕ → α → ℝ :=
  Nat.rec 0 fun t prev a ↦
    max (prev a + w t * ((∑ b, posPartSimplexNormalize prev b * ℓ t b) - ℓ t a)) 0

/-- Weighted Regret Matching+ strategy at round `t`. -/
noncomputable def weightedRegretMatchingPlusStrategy (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    α → ℝ :=
  posPartSimplexNormalize (weightedRegretMatchingPlusState w ℓ t)

@[folklore, nolint taxonomy]
theorem weightedRegretMatchingPlusStrategy_mem (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    weightedRegretMatchingPlusStrategy w ℓ t ∈ simplex α :=
  posPartSimplexNormalize_mem _

omit [Nonempty α] in
private lemma weightedRegretMatchingPlusState_nonneg (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ)
    (t : ℕ) (a : α) : 0 ≤ weightedRegretMatchingPlusState w ℓ t a := by
  cases t with
  | zero => simp [weightedRegretMatchingPlusState]
  | succ _ => exact le_max_right _ _

omit [Nonempty α] in
private lemma sum_weighted_regret_le_state (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        w t * ((∑ b, weightedRegretMatchingPlusStrategy w ℓ t b * ℓ t b) - ℓ t a) ≤
      weightedRegretMatchingPlusState w ℓ T a := by
  induction T with
  | zero => simp [weightedRegretMatchingPlusState]
  | succ t ih =>
    rw [sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_max_left _ 0)

/-- General weighted Regret Matching+ cumulative regret bound (`[brown2019]`). -/
@[folklore, nolint taxonomy]
theorem weightedRegretMatchingPlus_regret_le (w : ℕ → ℝ) (ℓ : ℕ → α → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        w t * ((∑ b, weightedRegretMatchingPlusStrategy w ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * ∑ t ∈ range T, w t ^ 2) := by
  have hpot : ∀ t, ∑ c, weightedRegretMatchingPlusState w ℓ (t + 1) c ^ 2 ≤
      ∑ c, weightedRegretMatchingPlusState w ℓ t c ^ 2 +
        (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := fun t ↦ by
    let Q := weightedRegretMatchingPlusState w ℓ t
    let x := weightedRegretMatchingPlusStrategy w ℓ t
    let d : α → ℝ := fun c ↦ w t * ((∑ b, x b * ℓ t b) - ℓ t c)
    have hmax : ∀ c, max (Q c) 0 = Q c := fun c ↦
      max_eq_left (weightedRegretMatchingPlusState_nonneg w ℓ t c)
    have horth : ∑ c, Q c * d c = 0 := by
      have h0 := sum_posPart_mul_sub_zero Q (ℓ t)
      have hrew : ∑ c, Q c * d c =
          w t * ∑ c, max (Q c) 0 * ((∑ b, posPartSimplexNormalize Q b * ℓ t b) - ℓ t c) := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ by
          rw [hmax c]; dsimp only [d, x, weightedRegretMatchingPlusStrategy]; ring
      rw [hrew, h0, mul_zero]
    have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := by
      calc ∑ c, d c ^ 2
          ≤ ∑ _c : α, w t ^ 2 * D ^ 2 := sum_le_sum fun c _ ↦ by
            have hle := abs_simplex_sub_le (weightedRegretMatchingPlusStrategy_mem w ℓ t)
              (hbound t) c
            dsimp only [d]; rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2)
              (sq_nonneg _)
        _ = (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := by simp
    calc ∑ c, weightedRegretMatchingPlusState w ℓ (t + 1) c ^ 2
        = ∑ c, max (Q c + d c) 0 ^ 2 := rfl
      _ ≤ ∑ c, (Q c + d c) ^ 2 := sum_le_sum fun c _ ↦ by
            have h := sq_max_mul_add_zero_le zero_le_one le_rfl (Q c) (d c)
            simpa only [ite_self, one_mul, hmax c] using h
      _ = ∑ c, Q c ^ 2 + 2 * ∑ c, Q c * d c + ∑ c, d c ^ 2 := by
            simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = ∑ c, Q c ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
      _ ≤ ∑ c, Q c ^ 2 + (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ c, weightedRegretMatchingPlusState w ℓ N c ^ 2 ≤
      (Fintype.card α : ℝ) * (∑ t ∈ range N, w t ^ 2) * D ^ 2 := fun N ↦ by
    induction N with
    | zero => simp [weightedRegretMatchingPlusState]
    | succ t ih =>
      calc ∑ c, weightedRegretMatchingPlusState w ℓ (t + 1) c ^ 2
          ≤ ∑ c, weightedRegretMatchingPlusState w ℓ t c ^ 2 +
              (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := hpot t
        _ ≤ (Fintype.card α : ℝ) * (∑ s ∈ range t, w s ^ 2) * D ^ 2 +
              (Fintype.card α : ℝ) * (w t ^ 2 * D ^ 2) := add_le_add ih le_rfl
        _ = (Fintype.card α : ℝ) * (∑ s ∈ range (t + 1), w s ^ 2) * D ^ 2 := by
            rw [sum_range_succ]; ring
  have ha_sq : weightedRegretMatchingPlusState w ℓ T a ^ 2 ≤
      ((Fintype.card α : ℝ) * ∑ t ∈ range T, w t ^ 2) * D ^ 2 :=
    (single_le_sum (f := fun c ↦ weightedRegretMatchingPlusState w ℓ T c ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans (hpot_T T)
  exact (sum_weighted_regret_le_state w ℓ T a).trans
    (le_mul_sqrt_of_sq_le_rm hD (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)) ha_sq)

private lemma sum_linear_eq (T : ℕ) :
    2 * ∑ t ∈ range T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; push_cast; linarith only [ih]

private lemma sum_sq_linear_eq (T : ℕ) :
    6 * ∑ t ∈ range T, ((t : ℝ) + 1) ^ 2 = (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; push_cast; linarith only [ih]

/-- **Linear-averaging Regret Matching+ `O(D √(|α| / T))` average regret (`11.06`, [brown2019]).**
Running Regret Matching+ with linear round weights `w t = t + 1` guarantees exact linearly-weighted
average external regret at most `D * √(2 * |α| * (2 T + 1) / (3 * T * (T + 1))) ≤
D * √(4 * |α| / (3 * T))` for every horizon `T ≥ 1`.

This formalization differs from [brown2019] Theorem 1 by stating the exact finite-horizon
closed-form constant for `w_t = t + 1` linear-averaging Regret Matching+. -/
@[main_result, cite brown2019 "Section 2, linear-averaging Regret Matching+ bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(2 |A| (2T + 1) / (3 T (T + 1))) ≤ D * sqrt(4 |A| / (3 T))")]
theorem linearWeightedRMPlus_avg_regret_le (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) {T : ℕ} (hT : 0 < T) (a : α) :
    let w (t : ℕ) : ℝ := (t : ℝ) + 1
    let W := ∑ t ∈ range T, w t
    W⁻¹ * ∑ t ∈ range T,
        w t * ((∑ b, weightedRegretMatchingPlusStrategy w ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt (2 * (Fintype.card α : ℝ) * (2 * (T : ℝ) + 1) /
        (3 * (T : ℝ) * ((T : ℝ) + 1))) ∧
    D * Real.sqrt (2 * (Fintype.card α : ℝ) * (2 * (T : ℝ) + 1) /
        (3 * (T : ℝ) * ((T : ℝ) + 1))) ≤
      D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ))) := by
  intro w W
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hW_eq : W = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
    have := sum_linear_eq T; dsimp only [W, w]; linarith
  have hW_pos : 0 < W := by rw [hW_eq]; positivity
  have hsq_eq : ∑ t ∈ range T, w t ^ 2 = (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by
    have := sum_sq_linear_eq T; dsimp only [w]; linarith
  have hbase := weightedRegretMatchingPlus_regret_le w ℓ hD hbound T a
  refine ⟨?_, ?_⟩
  · calc W⁻¹ * ∑ t ∈ range T,
            w t * ((∑ b, weightedRegretMatchingPlusStrategy w ℓ t b * ℓ t b) - ℓ t a)
        ≤ W⁻¹ * (D * Real.sqrt ((Fintype.card α : ℝ) * ∑ t ∈ range T, w t ^ 2)) :=
            mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hW_pos.le)
      _ = D * (W⁻¹ * Real.sqrt ((Fintype.card α : ℝ) * ∑ t ∈ range T, w t ^ 2)) := by ring
      _ = D * Real.sqrt (((Fintype.card α : ℝ) * ∑ t ∈ range T, w t ^ 2) / W ^ 2) := by
            congr 1
            rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _)
              (sum_nonneg fun _ _ ↦ sq_nonneg _)), Real.sqrt_sq hW_pos.le, div_eq_inv_mul]
      _ = D * Real.sqrt (2 * (Fintype.card α : ℝ) * (2 * (T : ℝ) + 1) /
            (3 * (T : ℝ) * ((T : ℝ) + 1))) := by
            congr 2; rw [hsq_eq, hW_eq]; field_simp [hTpos.ne']; ring
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnn : 0 ≤ (Fintype.card α : ℝ) * (T : ℝ) := by positivity
    have h1 : 2 * (2 * (T : ℝ) + 1) ≤ 4 * ((T : ℝ) + 1) := by linarith
    nlinarith only [hnn, h1]

/-- **Linear-averaging Regret Matching+ in two-player zero-sum games (`11.06`, [brown2019]).**
When both players run linearly-weighted Regret Matching+ (`w t = t + 1`) on a matrix game
`A : α → β → ℝ` with entries in `[a₀, a₀ + D]`, the linearly-averaged profile `(x̄_T, ȳ_T)`
is an exact `ε`-Nash equilibrium with
`ε = D * √(4 * |α| / (3 * T)) + D * √(4 * |β| / (3 * T))`.

This formalization differs from [brown2019] by certifying the exact two-sided bilinear saddle-point
gap for linearly-weighted RM+ play directly from `linearWeightedRMPlus_avg_regret_le`. -/
@[main_result, cite brown2019 "Section 2, linear-averaging RM+ zero-sum game convergence"
  (relation := adapted),
  convergence (problem := bilinear) (algorithm := betterResponse) (mode := ergodic)
    (rate := "D (sqrt(4 |A| / (3 T)) + sqrt(4 |B| / (3 T))) zero-sum Nash gap")]
theorem linearWeightedRMPlus_zerosum_approx_nash {β : Type*} [Fintype β] [Nonempty β]
    (A : α → β → ℝ) {a₀ D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ i j, A i j ∈ Set.Icc a₀ (a₀ + D))
    (x : ℕ → α → ℝ) (y : ℕ → β → ℝ)
    (hx : ∀ t, x t ∈ simplex α) (hy : ∀ t, y t ∈ simplex β)
    (hx_alg : ∀ t, x t = weightedRegretMatchingPlusStrategy (fun s ↦ (s : ℝ) + 1)
      (fun s i ↦ ∑ j, A i j * y s j) t)
    (hy_alg : ∀ t, y t = weightedRegretMatchingPlusStrategy (fun s ↦ (s : ℝ) + 1)
      (fun s j ↦ -(∑ i, x s i * A i j)) t)
    {T : ℕ} (hT : 0 < T) :
    let w (t : ℕ) : ℝ := (t : ℝ) + 1
    let W := ∑ t ∈ range T, w t
    let xBar : α → ℝ := fun i ↦ W⁻¹ * ∑ t ∈ range T, w t * x t i
    let yBar : β → ℝ := fun j ↦ W⁻¹ * ∑ t ∈ range T, w t * y t j
    let ε := D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ))) +
      D * Real.sqrt (4 * (Fintype.card β : ℝ) / (3 * (T : ℝ)))
    ∀ iStar : α, ∀ jStar : β,
      (∑ i, xBar i * ∑ j, A i j * yBar j) - (∑ j, A iStar j * yBar j) ≤ ε ∧
      (∑ i, xBar i * A i jStar) - (∑ i, xBar i * ∑ j, A i j * yBar j) ≤ ε := by
  intro w W xBar yBar ε iStar jStar
  have hW_pos : 0 < W := sum_pos (fun t _ ↦ by dsimp [w]; positivity) ⟨0, mem_range.mpr hT⟩
  have hA_range : ∀ u v : ℝ, u ∈ Set.Icc a₀ (a₀ + D) → v ∈ Set.Icc a₀ (a₀ + D) → |u - v| ≤ D :=
    fun u v hu hv ↦ abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hrow_in : ∀ (s : ℕ) (i : α), (∑ j, A i j * y s j) ∈ Set.Icc a₀ (a₀ + D) := fun s i ↦ by
    refine ⟨?_, ?_⟩
    · calc a₀ = ∑ j, a₀ * y s j := by rw [← mul_sum, sum_eq_one_of_mem_simplex (hy s), mul_one]
        _ ≤ ∑ j, A i j * y s j := sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hA i j).1 (nonneg_of_mem_simplex (hy s) j)
    · calc ∑ j, A i j * y s j
          ≤ ∑ j, (a₀ + D) * y s j := sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hA i j).2 (nonneg_of_mem_simplex (hy s) j)
        _ = a₀ + D := by rw [← mul_sum, sum_eq_one_of_mem_simplex (hy s), mul_one]
  have hcol_in : ∀ (s : ℕ) (j : β), (∑ i, x s i * A i j) ∈ Set.Icc a₀ (a₀ + D) := fun s j ↦ by
    refine ⟨?_, ?_⟩
    · calc a₀ = ∑ i, x s i * a₀ := by rw [← sum_mul, sum_eq_one_of_mem_simplex (hx s), one_mul]
        _ ≤ ∑ i, x s i * A i j := sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hA i j).1 (nonneg_of_mem_simplex (hx s) i)
    · calc ∑ i, x s i * A i j
          ≤ ∑ i, x s i * (a₀ + D) := sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hA i j).2 (nonneg_of_mem_simplex (hx s) i)
        _ = a₀ + D := by rw [← sum_mul, sum_eq_one_of_mem_simplex (hx s), one_mul]
  have hval_eq : ∀ t, ∑ i, x t i * ∑ j, A i j * y t j = ∑ j, y t j * ∑ i, x t i * A i j :=
    fun t ↦ by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  let vAvg : ℝ := W⁻¹ * ∑ t ∈ range T, w t * ∑ i, x t i * ∑ j, A i j * y t j
  have hreg_x : ∀ i : α, vAvg - ∑ j, A i j * yBar j ≤
      D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ))) := fun i ↦ by
    have hb := linearWeightedRMPlus_avg_regret_le (fun s r ↦ ∑ j, A r j * y s j) hD
      (fun s r r' ↦ hA_range _ _ (hrow_in s r) (hrow_in s r')) hT i
    have h1 := hb.1.trans hb.2
    have hlhs : vAvg - ∑ j, A i j * yBar j =
        W⁻¹ * ∑ t ∈ range T, w t *
          ((∑ r, weightedRegretMatchingPlusStrategy w (fun s r ↦ ∑ j, A r j * y s j) t r *
              ∑ j, A r j * y t j) - ∑ j, A i j * y t j) := by
      have hmid : ∑ j, A i j * yBar j = W⁻¹ * ∑ t ∈ range T, w t * ∑ j, A i j * y t j := by
        simp only [yBar, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ by ring
      dsimp only [vAvg]; rw [hmid, ← mul_sub, ← sum_sub_distrib]
      congr 1; refine sum_congr rfl fun t _ ↦ ?_
      rw [← mul_sub]; congr 1; congr 1
      exact sum_congr rfl fun r _ ↦ by rw [hx_alg t]
    exact hlhs.le.trans h1
  have hreg_y : ∀ j : β, (∑ i, xBar i * A i j) - vAvg ≤
      D * Real.sqrt (4 * (Fintype.card β : ℝ) / (3 * (T : ℝ))) := fun j ↦ by
    have hb := linearWeightedRMPlus_avg_regret_le (fun s c ↦ -(∑ i, x s i * A i c)) hD
      (fun s c c' ↦ by
        rw [show -(∑ i, x s i * A i c) - -(∑ i, x s i * A i c') =
          (∑ i, x s i * A i c') - (∑ i, x s i * A i c) by ring]
        exact hA_range _ _ (hcol_in s c') (hcol_in s c)) hT j
    have h1 := hb.1.trans hb.2
    have hlhs : (∑ i, xBar i * A i j) - vAvg =
        W⁻¹ * ∑ t ∈ range T, w t *
          ((∑ c, weightedRegretMatchingPlusStrategy w (fun s c ↦ -(∑ i, x s i * A i c)) t c *
              -(∑ i, x t i * A i c)) - -(∑ i, x t i * A i j)) := by
      have hmid : ∑ i, xBar i * A i j = W⁻¹ * ∑ t ∈ range T, w t * ∑ i, x t i * A i j := by
        simp only [xBar, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ by ring
      dsimp only [vAvg]; rw [hmid, ← mul_sub, ← sum_sub_distrib]
      congr 1; refine sum_congr rfl fun t _ ↦ ?_
      rw [← mul_sub]; congr 1
      have hyeq : ∑ c, weightedRegretMatchingPlusStrategy w
            (fun s c ↦ -(∑ i, x s i * A i c)) t c * -(∑ i, x t i * A i c) =
          -(∑ c, y t c * ∑ i, x t i * A i c) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ ↦ by rw [hy_alg t]; ring
      rw [hyeq, ← hval_eq t]; ring
    exact hlhs.le.trans h1
  have hxBar_mem : xBar ∈ simplex α :=
    mem_simplex.mpr ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le)
        (sum_nonneg fun t _ ↦ mul_nonneg (by dsimp [w]; positivity)
          (nonneg_of_mem_simplex (hx t) i)),
      by
        simp only [xBar, ← mul_sum]; rw [sum_comm]
        have : ∑ t ∈ range T, ∑ i, w t * x t i = W :=
          sum_congr rfl fun t _ ↦ by rw [← mul_sum, sum_eq_one_of_mem_simplex (hx t), mul_one]
        rw [this, inv_mul_cancel₀ hW_pos.ne']⟩
  have hyBar_mem : yBar ∈ simplex β :=
    mem_simplex.mpr ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le)
        (sum_nonneg fun t _ ↦ mul_nonneg (by dsimp [w]; positivity)
          (nonneg_of_mem_simplex (hy t) j)),
      by
        simp only [yBar, ← mul_sum]; rw [sum_comm]
        have : ∑ t ∈ range T, ∑ j, w t * y t j = W :=
          sum_congr rfl fun t _ ↦ by rw [← mul_sum, sum_eq_one_of_mem_simplex (hy t), mul_one]
        rw [this, inv_mul_cancel₀ hW_pos.ne']⟩
  have hval_le_max : ∑ i, xBar i * ∑ j, A i j * yBar j ≤
      vAvg + D * Real.sqrt (4 * (Fintype.card β : ℝ) / (3 * (T : ℝ))) := by
    have hsw : ∑ i, xBar i * ∑ j, A i j * yBar j = ∑ j, yBar j * ∑ i, xBar i * A i j := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
    rw [hsw]
    calc ∑ j, yBar j * ∑ i, xBar i * A i j
        ≤ ∑ j, yBar j * (vAvg + D * Real.sqrt (4 * (Fintype.card β : ℝ) / (3 * (T : ℝ)))) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hreg_y j])
            (nonneg_of_mem_simplex hyBar_mem j)
      _ = vAvg + D * Real.sqrt (4 * (Fintype.card β : ℝ) / (3 * (T : ℝ))) := by
          rw [← sum_mul, sum_eq_one_of_mem_simplex hyBar_mem, one_mul]
  have hmin_le_val : vAvg - D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ))) ≤
      ∑ i, xBar i * ∑ j, A i j * yBar j := by
    calc vAvg - D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ)))
        = ∑ i, xBar i * (vAvg - D * Real.sqrt (4 * (Fintype.card α : ℝ) / (3 * (T : ℝ)))) := by
          rw [← sum_mul, sum_eq_one_of_mem_simplex hxBar_mem, one_mul]
      _ ≤ ∑ i, xBar i * ∑ j, A i j * yBar j :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hreg_x i])
            (nonneg_of_mem_simplex hxBar_mem i)
  exact ⟨by linarith [hval_le_max, hreg_x iStar], by linarith [hmin_le_val, hreg_y jStar]⟩

end WeightedRMPlus

section DiscountedRMPlusAndDCFR

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Generalized two-sided discounted regret state (`DCFR` when `dp = dcfrPosDiscount`,
`dm = dcfrNegDiscount`, and `DRM+` when `dm = 0` and clipped at `0`). -/
noncomputable def dcfrState (dp dm : ℕ → ℝ) (ℓ : ℕ → α → ℝ) : ℕ → α → ℝ :=
  Nat.rec 0 fun t prev a ↦
    (if 0 ≤ prev a then dp t else dm t) * prev a +
      ((∑ b, posPartSimplexNormalize prev b * ℓ t b) - ℓ t a)

/-- Strategy induced by `dcfrState`. -/
noncomputable def dcfrStrategy (dp dm : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  posPartSimplexNormalize (dcfrState dp dm ℓ t)

@[folklore, nolint taxonomy]
theorem dcfrStrategy_mem (dp dm : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    dcfrStrategy dp dm ℓ t ∈ simplex α :=
  posPartSimplexNormalize_mem _

/-- Discounted Regret Matching+ accumulator: `Q_{t+1}(a) = max (δ_t * Q_t(a) + d_t(a)) 0`. -/
noncomputable def discountedRMPlusState (δ : ℕ → ℝ) (ℓ : ℕ → α → ℝ) : ℕ → α → ℝ :=
  Nat.rec 0 fun t prev a ↦
    max (δ t * prev a + ((∑ b, posPartSimplexNormalize prev b * ℓ t b) - ℓ t a)) 0

/-- Discounted Regret Matching+ strategy at round `t`. -/
noncomputable def discountedRMPlusStrategy (δ : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) : α → ℝ :=
  posPartSimplexNormalize (discountedRMPlusState δ ℓ t)

@[folklore, nolint taxonomy]
theorem discountedRMPlusStrategy_mem (δ : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) :
    discountedRMPlusStrategy δ ℓ t ∈ simplex α :=
  posPartSimplexNormalize_mem _

omit [Nonempty α] in
private lemma discountedRMPlusState_nonneg (δ : ℕ → ℝ) (ℓ : ℕ → α → ℝ) (t : ℕ) (a : α) :
    0 ≤ discountedRMPlusState δ ℓ t a := by
  cases t with
  | zero => simp [discountedRMPlusState]
  | succ _ => exact le_max_right _ _

omit [Nonempty α] in
private lemma sum_discounted_regret_le_drmPlus (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (ℓ : ℕ → α → ℝ) (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        discountProd δ (t + 1) T *
          ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) ≤
      discountedRMPlusState δ ℓ T a := by
  induction T with
  | zero => simp [discountedRMPlusState]
  | succ t ih =>
    rw [sum_range_succ, discountProd_self, one_mul]
    have hscale : ∑ s ∈ range t, discountProd δ (s + 1) (t + 1) *
          ((∑ b, discountedRMPlusStrategy δ ℓ s b * ℓ s b) - ℓ s a) =
        δ t * ∑ s ∈ range t, discountProd δ (s + 1) t *
          ((∑ b, discountedRMPlusStrategy δ ℓ s b * ℓ s b) - ℓ s a) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [discountProd_succ_right δ (Nat.succ_le_of_lt (mem_range.mp hs))]; ring
    rw [hscale]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih (hδ t)) le_rfl).trans (le_max_left _ 0)

/-- **Discounted Regret Matching+ (`DRM+`) exact telescoping bound (`11.06`, [brown2019]).**
For any nonnegative discount sequence `δ : ℕ → ℝ`, the cumulative discounted regret with weights
`∏_{k=t+1}^{T-1} δ k` is bounded by `D * √(|α| * ∑_{t<T} (∏_{k=t+1}^{T-1} δ k)²)`.

This formalization differs from [brown2019] by stating the exact finite-horizon discounted
quadratic-potential bound for arbitrary nonnegative discount schedules `δ`. -/
@[main_result, cite brown2019 "Section 3, Discounted Regret Matching+ potential bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * ∑_{t<T} (∏_{k=t+1}^{T-1} δ_k)²) discounted regret")]
theorem discountedRMPlus_regret_le (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D)
    (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        discountProd δ (t + 1) T *
          ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * ∑ t ∈ range T, discountProd δ (t + 1) T ^ 2) := by
  have hpot : ∀ t, ∑ c, discountedRMPlusState δ ℓ (t + 1) c ^ 2 ≤
      δ t ^ 2 * ∑ c, discountedRMPlusState δ ℓ t c ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := fun t ↦ by
    let Q := discountedRMPlusState δ ℓ t
    let x := discountedRMPlusStrategy δ ℓ t
    let d : α → ℝ := fun c ↦ (∑ b, x b * ℓ t b) - ℓ t c
    have hmax : ∀ c, max (Q c) 0 = Q c := fun c ↦
      max_eq_left (discountedRMPlusState_nonneg δ ℓ t c)
    have horth : ∑ c, Q c * d c = 0 := by
      have h0 := sum_posPart_mul_sub_zero Q (ℓ t)
      have hcongr : ∑ c, Q c * d c =
          ∑ c, max (Q c) 0 * ((∑ b, posPartSimplexNormalize Q b * ℓ t b) - ℓ t c) :=
        sum_congr rfl fun c _ ↦ by rw [hmax c]; rfl
      exact hcongr.trans h0
    have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      calc ∑ c, d c ^ 2
          ≤ ∑ _c : α, D ^ 2 := sum_le_sum fun c _ ↦ by
            have hle := abs_simplex_sub_le (discountedRMPlusStrategy_mem δ ℓ t) (hbound t) c
            exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
        _ = (Fintype.card α : ℝ) * D ^ 2 := by simp
    calc ∑ c, discountedRMPlusState δ ℓ (t + 1) c ^ 2
        = ∑ c, max (δ t * Q c + d c) 0 ^ 2 := rfl
      _ ≤ ∑ c, (δ t * Q c + d c) ^ 2 := sum_le_sum fun c _ ↦ by
            have h := sq_max_mul_add_zero_le (hδ t) le_rfl (Q c) (d c)
            simpa only [ite_self, hmax c] using h
      _ = δ t ^ 2 * ∑ c, Q c ^ 2 + 2 * δ t * ∑ c, Q c * d c + ∑ c, d c ^ 2 := by
            simp_rw [add_sq, mul_pow, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = δ t ^ 2 * ∑ c, Q c ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
      _ ≤ δ t ^ 2 * ∑ c, Q c ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ c, discountedRMPlusState δ ℓ N c ^ 2 ≤
      (Fintype.card α : ℝ) * (∑ t ∈ range N, discountProd δ (t + 1) N ^ 2) * D ^ 2 := fun N ↦ by
    induction N with
    | zero => simp [discountedRMPlusState]
    | succ t ih =>
      have hscale : δ t ^ 2 * ∑ s ∈ range t, discountProd δ (s + 1) t ^ 2 =
          ∑ s ∈ range t, discountProd δ (s + 1) (t + 1) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [discountProd_succ_right δ (Nat.succ_le_of_lt (mem_range.mp hs))]; ring
      calc ∑ c, discountedRMPlusState δ ℓ (t + 1) c ^ 2
          ≤ δ t ^ 2 * ∑ c, discountedRMPlusState δ ℓ t c ^ 2 +
              (Fintype.card α : ℝ) * D ^ 2 := hpot t
        _ ≤ δ t ^ 2 * ((Fintype.card α : ℝ) *
                (∑ s ∈ range t, discountProd δ (s + 1) t ^ 2) * D ^ 2) +
              (Fintype.card α : ℝ) * D ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl
        _ = (Fintype.card α : ℝ) *
              (∑ s ∈ range (t + 1), discountProd δ (s + 1) (t + 1) ^ 2) * D ^ 2 := by
            rw [sum_range_succ, discountProd_self, one_pow, ← hscale]; ring
  have ha_sq : discountedRMPlusState δ ℓ T a ^ 2 ≤
      ((Fintype.card α : ℝ) * ∑ t ∈ range T, discountProd δ (t + 1) T ^ 2) * D ^ 2 :=
    (single_le_sum (f := fun c ↦ discountedRMPlusState δ ℓ T c ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans (hpot_T T)
  exact (sum_discounted_regret_le_drmPlus δ hδ ℓ T a).trans
    (le_mul_sqrt_of_sq_le_rm hD (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)) ha_sq)

/-- **Constant-discount `DRM+` horizon-uniform bound (`11.06`, [brown2019]).** -/
@[folklore, nolint taxonomy]
theorem discountedRMPlus_const_discount_le {δ₀ : ℝ} (hδ0_nn : 0 ≤ δ₀) (hδ0_lt : δ₀ < 1)
    (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D)
    (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        δ₀ ^ (T - 1 - t) *
          ((∑ b, discountedRMPlusStrategy (fun _ ↦ δ₀) ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) / (1 - δ₀ ^ 2)) := by
  have hbase := discountedRMPlus_regret_le (fun _ ↦ δ₀) (fun _ ↦ hδ0_nn) ℓ hD hbound T a
  have hprod_eq : ∀ t ∈ range T, discountProd (fun _ ↦ δ₀) (t + 1) T = δ₀ ^ (T - 1 - t) :=
    fun t ht ↦ by
      have hlt : t < T := mem_range.mp ht
      simp only [discountProd, prod_const, Nat.card_Ico]; congr 1; omega
  have hlhs : ∑ t ∈ range T,
        δ₀ ^ (T - 1 - t) *
          ((∑ b, discountedRMPlusStrategy (fun _ ↦ δ₀) ℓ t b * ℓ t b) - ℓ t a) =
      ∑ t ∈ range T,
        discountProd (fun _ ↦ δ₀) (t + 1) T *
          ((∑ b, discountedRMPlusStrategy (fun _ ↦ δ₀) ℓ t b * ℓ t b) - ℓ t a) :=
    sum_congr rfl fun t ht ↦ by rw [hprod_eq t ht]
  rw [hlhs]
  refine hbase.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD)
  have hsum_eq : ∑ t ∈ range T, discountProd (fun _ ↦ δ₀) (t + 1) T ^ 2 =
      ∑ k ∈ range T, (δ₀ ^ 2) ^ k := by
    have h1 : ∑ t ∈ range T, discountProd (fun _ ↦ δ₀) (t + 1) T ^ 2 =
        ∑ t ∈ range T, (δ₀ ^ 2) ^ (T - 1 - t) :=
      sum_congr rfl fun t ht ↦ by rw [hprod_eq t ht, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1]; exact sum_range_reflect (fun k ↦ (δ₀ ^ 2) ^ k) T
  rw [hsum_eq, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1q : 0 < 1 - δ₀ ^ 2 := by nlinarith
  have hgeom := geom_sum_eq (x := δ₀ ^ 2) (by nlinarith : δ₀ ^ 2 ≠ 1) T
  have hrew : (1 - (δ₀ ^ 2) ^ T) / (1 - δ₀ ^ 2) = ((δ₀ ^ 2) ^ T - 1) / (δ₀ ^ 2 - 1) := by
    field_simp [h1q.ne', (show δ₀ ^ 2 - 1 ≠ 0 by linarith)]; ring
  rw [hgeom, ← hrew]
  exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg δ₀) T]) h1q.le).trans_eq
    (one_div _)

/-- **Brown–Sandholm two-sided `DCFR` discounted regret bound (`11.06`, [brown2019], Theorem 1).**
For arbitrary positive/negative discount schedules `dp dm : ℕ → ℝ` satisfying
`0 ≤ dm t ≤ dp t` (covering canonical `DCFR(α_d, β_d, γ_d)` with `α_d ≥ β_d`, such as
`α_d = 3/2, β_d = 0`), the discounted cumulative regret with positive discount products
`w_+(t + 1, T) = ∏_{k=t+1}^{T-1} dp k` is bounded by `D * √(|α| * ∑_{t<T} w_+(t + 1, T)²)`.

This formalization differs from [brown2019] Theorem 1 by establishing the exact finite-horizon
discounted bound for arbitrary two-sided discount schedules `0 ≤ dm t ≤ dp t`. -/
@[main_result, cite brown2019 "Theorem 1, two-sided DCFR discounted regret bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * ∑_{t<T} (∏_{k=t+1}^{T-1} d_+ k)²) two-sided DCFR bound")]
theorem dcfr_discounted_regret_le (dp dm : ℕ → ℝ)
    (hdm_nn : ∀ t, 0 ≤ dm t) (hdp_ge : ∀ t, dm t ≤ dp t)
    (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D)
    (T : ℕ) (a : α) :
    ∑ t ∈ range T,
        discountProd dp (t + 1) T *
          ((∑ b, dcfrStrategy dp dm ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * ∑ t ∈ range T, discountProd dp (t + 1) T ^ 2) := by
  have hdp_nn : ∀ t, 0 ≤ dp t := fun t ↦ (hdm_nn t).trans (hdp_ge t)
  have hsum_le : ∀ N : ℕ,
      ∑ t ∈ range N, discountProd dp (t + 1) N *
          ((∑ b, dcfrStrategy dp dm ℓ t b * ℓ t b) - ℓ t a) ≤
        dcfrState dp dm ℓ N a := fun N ↦ by
    induction N with
    | zero => simp [dcfrState]
    | succ t ih =>
      rw [sum_range_succ, discountProd_self, one_mul]
      have hscale : ∑ s ∈ range t, discountProd dp (s + 1) (t + 1) *
            ((∑ b, dcfrStrategy dp dm ℓ s b * ℓ s b) - ℓ s a) =
          dp t * ∑ s ∈ range t, discountProd dp (s + 1) t *
            ((∑ b, dcfrStrategy dp dm ℓ s b * ℓ s b) - ℓ s a) := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [discountProd_succ_right dp (Nat.succ_le_of_lt (mem_range.mp hs))]; ring
      rw [hscale]
      have hstep_lb : dp t * dcfrState dp dm ℓ t a ≤
          (if 0 ≤ dcfrState dp dm ℓ t a then dp t else dm t) * dcfrState dp dm ℓ t a := by
        split_ifs with hu
        · exact le_rfl
        · push Not at hu
          exact mul_le_mul_of_nonpos_right (hdp_ge t) hu.le
      exact add_le_add ((mul_le_mul_of_nonneg_left ih (hdp_nn t)).trans hstep_lb) le_rfl
  have hpot : ∀ t, ∑ c, max (dcfrState dp dm ℓ (t + 1) c) 0 ^ 2 ≤
      dp t ^ 2 * ∑ c, max (dcfrState dp dm ℓ t c) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := fun t ↦ by
    let R := dcfrState dp dm ℓ t
    let x := dcfrStrategy dp dm ℓ t
    let d : α → ℝ := fun c ↦ (∑ b, x b * ℓ t b) - ℓ t c
    have horth : ∑ c, max (R c) 0 * d c = 0 := sum_posPart_mul_sub_zero R (ℓ t)
    have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      calc ∑ c, d c ^ 2
          ≤ ∑ _c : α, D ^ 2 := sum_le_sum fun c _ ↦ by
            have hle := abs_simplex_sub_le (dcfrStrategy_mem dp dm ℓ t) (hbound t) c
            exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
        _ = (Fintype.card α : ℝ) * D ^ 2 := by simp
    calc ∑ c, max (dcfrState dp dm ℓ (t + 1) c) 0 ^ 2
        = ∑ c, max ((if 0 ≤ R c then dp t else dm t) * R c + d c) 0 ^ 2 := rfl
      _ ≤ ∑ c, (dp t * max (R c) 0 + d c) ^ 2 :=
            sum_le_sum fun c _ ↦ sq_max_mul_add_zero_le (hdm_nn t) (hdp_ge t) (R c) (d c)
      _ = dp t ^ 2 * ∑ c, max (R c) 0 ^ 2 + 2 * dp t * ∑ c, max (R c) 0 * d c +
            ∑ c, d c ^ 2 := by
            simp_rw [add_sq, mul_pow, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = dp t ^ 2 * ∑ c, max (R c) 0 ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
      _ ≤ dp t ^ 2 * ∑ c, max (R c) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
            add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ c, max (dcfrState dp dm ℓ N c) 0 ^ 2 ≤
      (Fintype.card α : ℝ) * (∑ t ∈ range N, discountProd dp (t + 1) N ^ 2) * D ^ 2 := fun N ↦ by
    induction N with
    | zero => simp [dcfrState]
    | succ t ih =>
      have hscale : dp t ^ 2 * ∑ s ∈ range t, discountProd dp (s + 1) t ^ 2 =
          ∑ s ∈ range t, discountProd dp (s + 1) (t + 1) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [discountProd_succ_right dp (Nat.succ_le_of_lt (mem_range.mp hs))]; ring
      calc ∑ c, max (dcfrState dp dm ℓ (t + 1) c) 0 ^ 2
          ≤ dp t ^ 2 * ∑ c, max (dcfrState dp dm ℓ t c) 0 ^ 2 +
              (Fintype.card α : ℝ) * D ^ 2 := hpot t
        _ ≤ dp t ^ 2 * ((Fintype.card α : ℝ) *
                (∑ s ∈ range t, discountProd dp (s + 1) t ^ 2) * D ^ 2) +
              (Fintype.card α : ℝ) * D ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl
        _ = (Fintype.card α : ℝ) *
              (∑ s ∈ range (t + 1), discountProd dp (s + 1) (t + 1) ^ 2) * D ^ 2 := by
            rw [sum_range_succ, discountProd_self, one_pow, ← hscale]; ring
  have ha_sq : max (dcfrState dp dm ℓ T a) 0 ^ 2 ≤
      ((Fintype.card α : ℝ) * ∑ t ∈ range T, discountProd dp (t + 1) T ^ 2) * D ^ 2 :=
    (single_le_sum (f := fun c ↦ max (dcfrState dp dm ℓ T c) 0 ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans (hpot_T T)
  exact ((hsum_le T).trans (le_max_left _ 0)).trans
    (le_mul_sqrt_of_sq_le_rm hD (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)) ha_sq)

/-- **Polynomial-averaging `DRM+` rate (`11.06`, [brown2019]).**
For the telescoping polynomial discount schedule `δ t = ((t + 1) / (t + 2)) ^ p` (`p : ℕ`),
`DRM+` satisfies the exact `(t + 2)^p`-weighted average regret bound `O(D 2^{p+1} √(|α| / T))`,
recovering linear averaging at `p = 1` and higher-degree polynomial averaging for general `p`. -/
@[folklore, nolint taxonomy]
theorem drmPlus_polynomial_avg_regret_le (p : ℕ) (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) {T : ℕ} (hT : 0 < T) (a : α) :
    let δ (t : ℕ) : ℝ := (((t : ℝ) + 1) / ((t : ℝ) + 2)) ^ p
    let w (t : ℕ) : ℝ := ((t : ℝ) + 2) ^ p
    let W := ∑ t ∈ range T, w t
    W⁻¹ * ∑ t ∈ range T,
        w t * ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) ≤
      D * (2 : ℝ) ^ (p + 1) * Real.sqrt ((Fintype.card α : ℝ) / (T : ℝ)) := by
  intro δ w W
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hδ_nn : ∀ t, 0 ≤ δ t := fun t ↦ by dsimp [δ]; positivity
  have hprod_eq : ∀ t ∈ range T, discountProd δ (t + 1) T = w t / ((T : ℝ) + 1) ^ p := by
    intro t ht
    have hle : t + 1 ≤ T := Nat.succ_le_of_lt (mem_range.mp ht)
    have htel : ∀ k, t + 1 ≤ k → discountProd δ (t + 1) k = w t / ((k : ℝ) + 1) ^ p := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk with heq | hlt
        · have hkeq : k = t := Nat.succ.inj heq.symm
          subst hkeq
          rw [discountProd_self]; dsimp only [w]
          push_cast
          have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, div_self (pow_pos hpos p).ne']
        · rw [discountProd_succ_right δ (Nat.lt_succ_iff.mp hlt),
            ih (Nat.lt_succ_iff.mp hlt)]
          dsimp only [δ, w]
          push_cast
          have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, div_pow]
          field_simp [h1.ne', h2.ne']
    exact htel T hle
  have hbase := discountedRMPlus_regret_le δ hδ_nn ℓ hD hbound T a
  have hTp_pos : (0 : ℝ) < ((T : ℝ) + 1) ^ p := by positivity
  have hlhs : ∑ t ∈ range T, discountProd δ (t + 1) T *
        ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) =
      (((T : ℝ) + 1) ^ p)⁻¹ * ∑ t ∈ range T,
        w t * ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht ↦ by rw [hprod_eq t ht]; ring
  have hsum_sq : ∑ t ∈ range T, discountProd δ (t + 1) T ^ 2 ≤ (T : ℝ) := by
    calc ∑ t ∈ range T, discountProd δ (t + 1) T ^ 2
        ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t ht ↦ by
          rw [hprod_eq t ht]
          have hlt : t < T := mem_range.mp ht
          have hle1 : w t / ((T : ℝ) + 1) ^ p ≤ 1 := by
            rw [div_le_one hTp_pos]
            exact pow_le_pow_left₀ (by positivity) (by
              have : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hlt
              linarith) p
          nlinarith [div_nonneg (show 0 ≤ w t by dsimp [w]; positivity) hTp_pos.le]
      _ = (T : ℝ) := by simp
  have hraw : ∑ t ∈ range T,
        w t * ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a) ≤
      ((T : ℝ) + 1) ^ p * (D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ))) := by
    rw [hlhs] at hbase
    have h1 := hbase.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))) hD)
    have h2 := mul_le_mul_of_nonneg_left h1 hTp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hTp_pos.ne', one_mul] at h2
  have hW_lb : (T : ℝ) * ((T : ℝ) + 1) ^ p / (2 : ℝ) ^ (p + 1) ≤ W := by
    let half : ℕ := T / 2
    have hsub : Ico half T ⊆ range T := fun t ht ↦ mem_range.mpr (mem_Ico.mp ht).2
    have hcard : (T : ℝ) / 2 ≤ ((Ico half T).card : ℝ) := by
      rw [Nat.card_Ico]; have : T ≤ 2 * (T - half) := by omega
      have hcast : (T : ℝ) ≤ 2 * ((T - half : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpt : ∀ t ∈ Ico half T, ((T : ℝ) + 1) ^ p / (2 : ℝ) ^ p ≤ w t := fun t ht ↦ by
      have hge : half ≤ t := (mem_Ico.mp ht).1
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      have : (T : ℝ) ≤ 2 * (t : ℝ) + 1 := by
        have : T ≤ 2 * t + 1 := by omega
        exact_mod_cast this
      linarith
    calc (T : ℝ) * ((T : ℝ) + 1) ^ p / (2 : ℝ) ^ (p + 1)
        = ((T : ℝ) / 2) * (((T : ℝ) + 1) ^ p / (2 : ℝ) ^ p) := by rw [pow_succ]; ring
      _ ≤ ((Ico half T).card : ℝ) * (((T : ℝ) + 1) ^ p / (2 : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _t ∈ Ico half T, ((T : ℝ) + 1) ^ p / (2 : ℝ) ^ p := by simp
      _ ≤ ∑ t ∈ Ico half T, w t := sum_le_sum hpt
      _ ≤ W := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by dsimp [w]; positivity
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lb
  have hdiv_le : ((T : ℝ) + 1) ^ p / W ≤ (2 : ℝ) ^ (p + 1) / (T : ℝ) := by
    rw [div_le_div_iff₀ hW_pos hTpos]
    have h1 := mul_le_mul_of_nonneg_left hW_lb (show (0 : ℝ) ≤ (2 : ℝ) ^ (p + 1) by positivity)
    have h2 : (2 : ℝ) ^ (p + 1) * ((T : ℝ) * ((T : ℝ) + 1) ^ p / (2 : ℝ) ^ (p + 1)) =
        ((T : ℝ) + 1) ^ p * (T : ℝ) := by
      have : (2 : ℝ) ^ (p + 1) ≠ 0 := by positivity
      field_simp [this]
    linarith only [h1, h2]
  calc W⁻¹ * ∑ t ∈ range T,
          w t * ((∑ b, discountedRMPlusStrategy δ ℓ t b * ℓ t b) - ℓ t a)
      ≤ W⁻¹ * (((T : ℝ) + 1) ^ p * (D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)))) :=
          mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hW_pos.le)
    _ = (((T : ℝ) + 1) ^ p / W) * (D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ))) := by ring
    _ ≤ ((2 : ℝ) ^ (p + 1) / (T : ℝ)) * (D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ))) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    _ = D * (2 : ℝ) ^ (p + 1) * Real.sqrt ((Fintype.card α : ℝ) / (T : ℝ)) := by
          have hsq : Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)) / (T : ℝ) =
              Real.sqrt ((Fintype.card α : ℝ) / (T : ℝ)) := by
            rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
            have hrt : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
              Real.mul_self_sqrt hTpos.le
            have hnz : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
            field_simp [hTpos.ne', hnz]; rw [Real.sq_sqrt hTpos.le]
          calc ((2 : ℝ) ^ (p + 1) / (T : ℝ)) * (D * Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)))
              = D * (2 : ℝ) ^ (p + 1) * (Real.sqrt ((Fintype.card α : ℝ) * (T : ℝ)) / (T : ℝ)) :=
                  by ring
            _ = D * (2 : ℝ) ^ (p + 1) * Real.sqrt ((Fintype.card α : ℝ) / (T : ℝ)) := by rw [hsq]

end DiscountedRMPlusAndDCFR

end OptimizationDynamics.Game
