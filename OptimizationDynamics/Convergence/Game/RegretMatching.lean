/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.RegretMatching
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.CorrelatedEquilibrium

/-!
# Convergence of regret matching, RM+, Blum–Mansour, and internal regret (`11.05`–`11.08`)

This module proves finite-horizon regret bounds and correlated/coarse correlated equilibrium
convergence rates for:
* Regret matching (`11.05`, Hart–Mas-Colell): `D * √(|A| * T)` external regret.
* Regret Matching+ (`11.06`, Tammelin): `D * √(|A| * T)` external regret.
* Blum–Mansour swap regret (`11.07`): exact base-learner sum reduction and `|A| * D * √T` rate.
* Hart–Mas-Colell internal regret (`11.08`): `D * √(|A| * T)` internal and `|A| * D * √T` swap
  regret, plus `O(|A| / √T)` convergence to correlated equilibria.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.Game

section Helpers

variable {α : Type*} [Fintype α]

private lemma sum_posPart_mul_sub_eq_zero (r v : α → ℝ) :
    ∑ a, max (r a) 0 * ((∑ b, posPartSimplexNormalize r b * v b) - v a) = 0 := by
  dsimp only [posPartSimplexNormalize]
  split_ifs with hS
  · have hzero : ∀ a, max (r a) 0 = 0 := fun a ↦ by
      have hle : max (r a) 0 ≤ ∑ b, max (r b) 0 :=
        single_le_sum (fun b _ ↦ le_max_right (r b) 0) (mem_univ a)
      exact le_antisymm (hle.trans_eq hS) (le_max_right _ _)
    simp [hzero]
  · set S := ∑ a, max (r a) 0
    have hsum1 : ∑ a, max (r a) 0 * (∑ b, max (r b) 0 / S * v b) =
        ∑ b, max (r b) 0 * v b := by
      rw [← sum_mul]
      calc S * ∑ b, max (r b) 0 / S * v b
          = ∑ b, S * (max (r b) 0 / S * v b) := by rw [mul_sum]
        _ = ∑ b, max (r b) 0 * v b := by
            refine sum_congr rfl fun b _ ↦ ?_
            field_simp [hS]
    simp only [mul_sub, sum_sub_distrib, hsum1, sub_self]

private lemma sq_max_add_zero_le (u d : ℝ) :
    (max (u + d) 0) ^ 2 ≤ (max u 0 + d) ^ 2 := by
  rcases le_or_gt (u + d) 0 with hud | hud
  · rw [max_eq_right hud, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [max_eq_left hud.le]
    rcases le_or_gt u 0 with hu | hu
    · rw [max_eq_right hu, zero_add]
      have hlt : u + d ≤ d := by linarith
      nlinarith [hud, hlt]
    · rw [max_eq_left hu.le]

private lemma abs_sum_simplex_sub_le {x v : α → ℝ} (hx : x ∈ simplex α)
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

private lemma le_mul_sqrt_of_sq_le {s D : ℝ} (hD : 0 ≤ D) {n : ℝ} (hn : 0 ≤ n)
    (hsq : s ^ 2 ≤ n * D ^ 2) : s ≤ D * Real.sqrt n := by
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (mul_nonneg hD (Real.sqrt_nonneg _))
  · have hbound : s ^ 2 ≤ (D * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn]
      linarith [hsq]
    exact (sq_le_sq₀ hs.le (mul_nonneg hD (Real.sqrt_nonneg _))).mp hbound

private lemma sq_sum_le_card_mul_sum_sq_local [Nonempty α] (f : α → ℝ) :
    (∑ i : α, f i) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i : α, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i : α, ((Fintype.card α : ℝ) * f i - ∑ j, f j) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ i : α, ((Fintype.card α : ℝ) * f i - ∑ j, f j) ^ 2 =
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * ∑ i, f i ^ 2 - (∑ i, f i) ^ 2) := by
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hexp] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn hcard_pos]

end Helpers

section RegretMatching

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
private lemma regretMatchingState_eq_sum (ℓ : ℕ → α → ℝ) (T : ℕ) (a : α) :
    regretMatchingState ℓ T a =
      ∑ t ∈ range T, ((∑ b, regretMatchingStrategy ℓ t b * ℓ t b) - ℓ t a) := by
  induction T with
  | zero => simp [regretMatchingState]
  | succ t ih =>
      rw [sum_range_succ, ← ih]
      rfl

/-- **Hart–Mas-Colell regret matching external regret bound (`11.05`).**
If round losses have range at most `D` (`∀ t a b, |ℓ t a - ℓ t b| ≤ D`), then cumulative
external regret of regret matching at horizon `T` is at most `D * √(|α| * T)`. This differs from
[hart2000] by proving the external-regret polynomial-potential bound directly on arbitrary action
loss sequences. -/
@[main_result, cite hart2000 "Section 4, Blackwell potential regret bound" (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * T)")]
theorem regretMatching_external_regret_le (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) (T : ℕ) (a : α) :
    ∑ t ∈ range T, ((∑ b, regretMatchingStrategy ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * T) := by
  have hpot : ∀ t, ∑ c, max (regretMatchingState ℓ (t + 1) c) 0 ^ 2 ≤
      ∑ c, max (regretMatchingState ℓ t c) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := by
    intro t
    let x := regretMatchingStrategy ℓ t
    let R := regretMatchingState ℓ t
    let d : α → ℝ := fun c ↦ (∑ b, x b * ℓ t b) - ℓ t c
    have horth : ∑ c, max (R c) 0 * d c = 0 := sum_posPart_mul_sub_eq_zero R (ℓ t)
    have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      calc ∑ c, d c ^ 2
          ≤ ∑ _c : α, D ^ 2 := sum_le_sum fun c _ ↦ by
              have hle := abs_sum_simplex_sub_le (regretMatchingStrategy_mem ℓ t) (hbound t) c
              exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
        _ = (Fintype.card α : ℝ) * D ^ 2 := by simp
    calc ∑ c, max (regretMatchingState ℓ (t + 1) c) 0 ^ 2
        = ∑ c, max (R c + d c) 0 ^ 2 := rfl
      _ ≤ ∑ c, (max (R c) 0 + d c) ^ 2 := sum_le_sum fun c _ ↦ sq_max_add_zero_le (R c) (d c)
      _ = ∑ c, max (R c) 0 ^ 2 + 2 * ∑ c, max (R c) 0 * d c + ∑ c, d c ^ 2 := by
            simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = ∑ c, max (R c) 0 ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
      _ ≤ ∑ c, max (R c) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ c, max (regretMatchingState ℓ N c) 0 ^ 2 ≤
      (Fintype.card α : ℝ) * N * D ^ 2 := by
    intro N
    induction N with
    | zero => simp [regretMatchingState]
    | succ t ih =>
        calc ∑ c, max (regretMatchingState ℓ (t + 1) c) 0 ^ 2
            ≤ ∑ c, max (regretMatchingState ℓ t c) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := hpot t
          _ ≤ (Fintype.card α : ℝ) * t * D ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
              add_le_add ih le_rfl
          _ = (Fintype.card α : ℝ) * (t + 1 : ℕ) * D ^ 2 := by
              push_cast; ring
  have hpos_sq : max (regretMatchingState ℓ T a) 0 ^ 2 ≤
      ((Fintype.card α : ℝ) * T) * D ^ 2 := by
    have hsingle : max (regretMatchingState ℓ T a) 0 ^ 2 ≤
        ∑ c, max (regretMatchingState ℓ T c) 0 ^ 2 :=
      single_le_sum (f := fun c ↦ max (regretMatchingState ℓ T c) 0 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ a)
    exact hsingle.trans (by simpa [mul_assoc] using hpot_T T)
  rw [← regretMatchingState_eq_sum]
  exact (le_max_left _ 0).trans
    (le_mul_sqrt_of_sq_le hD (by positivity) hpos_sq)

end RegretMatching

section RegretMatchingPlus

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
private lemma regretMatchingPlusState_nonneg (ℓ : ℕ → α → ℝ) (t : ℕ) (a : α) :
    0 ≤ regretMatchingPlusState ℓ t a := by
  cases t with
  | zero => simp [regretMatchingPlusState]
  | succ t => exact le_max_right _ _

omit [Nonempty α] in
private lemma sum_regret_le_regretMatchingPlusState (ℓ : ℕ → α → ℝ) (T : ℕ) (a : α) :
    ∑ t ∈ range T, ((∑ b, regretMatchingPlusStrategy ℓ t b * ℓ t b) - ℓ t a) ≤
      regretMatchingPlusState ℓ T a := by
  induction T with
  | zero => simp [regretMatchingPlusState]
  | succ t ih =>
      rw [sum_range_succ]
      exact (add_le_add ih le_rfl).trans (le_max_left _ 0)

/-- **Regret Matching+ external regret bound (`11.06`).**
Clipping cumulative regrets below zero at every round preserves nonnegativity of the accumulator
and achieves the `D * √(|α| * T)` cumulative external regret bound when losses vary by at most
`D`. -/
@[main_result, folklore,
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * T)")]
theorem regretMatchingPlus_external_regret_le (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) (T : ℕ) (a : α) :
    ∑ t ∈ range T, ((∑ b, regretMatchingPlusStrategy ℓ t b * ℓ t b) - ℓ t a) ≤
      D * Real.sqrt ((Fintype.card α : ℝ) * T) := by
  have hpot : ∀ t, ∑ c, regretMatchingPlusState ℓ (t + 1) c ^ 2 ≤
      ∑ c, regretMatchingPlusState ℓ t c ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := by
    intro t
    let x := regretMatchingPlusStrategy ℓ t
    let Q := regretMatchingPlusState ℓ t
    let d : α → ℝ := fun c ↦ (∑ b, x b * ℓ t b) - ℓ t c
    have hmax_eq : ∀ c, max (Q c) 0 = Q c := fun c ↦
      max_eq_left (regretMatchingPlusState_nonneg ℓ t c)
    have horth : ∑ c, Q c * d c = 0 := by
      have h0 := sum_posPart_mul_sub_eq_zero Q (ℓ t)
      have hcongr : ∑ c, Q c * d c =
          ∑ c, max (Q c) 0 * ((∑ b, posPartSimplexNormalize Q b * ℓ t b) - ℓ t c) :=
        sum_congr rfl fun c _ ↦ by rw [hmax_eq c]; rfl
      exact hcongr.trans h0
    have hd_sq : ∑ c, d c ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      calc ∑ c, d c ^ 2
          ≤ ∑ _c : α, D ^ 2 := sum_le_sum fun c _ ↦ by
              have hle := abs_sum_simplex_sub_le (regretMatchingPlusStrategy_mem ℓ t) (hbound t) c
              exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
        _ = (Fintype.card α : ℝ) * D ^ 2 := by simp
    calc ∑ c, regretMatchingPlusState ℓ (t + 1) c ^ 2
        = ∑ c, max (Q c + d c) 0 ^ 2 := rfl
      _ ≤ ∑ c, (Q c + d c) ^ 2 := sum_le_sum fun c _ ↦ by
            simpa [hmax_eq c] using sq_max_add_zero_le (Q c) (d c)
      _ = ∑ c, Q c ^ 2 + 2 * ∑ c, Q c * d c + ∑ c, d c ^ 2 := by
            simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = ∑ c, Q c ^ 2 + ∑ c, d c ^ 2 := by rw [horth, mul_zero, add_zero]
      _ ≤ ∑ c, Q c ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ c, regretMatchingPlusState ℓ N c ^ 2 ≤
      (Fintype.card α : ℝ) * N * D ^ 2 := by
    intro N
    induction N with
    | zero => simp [regretMatchingPlusState]
    | succ t ih =>
        calc ∑ c, regretMatchingPlusState ℓ (t + 1) c ^ 2
            ≤ ∑ c, regretMatchingPlusState ℓ t c ^ 2 + (Fintype.card α : ℝ) * D ^ 2 := hpot t
          _ ≤ (Fintype.card α : ℝ) * t * D ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
              add_le_add ih le_rfl
          _ = (Fintype.card α : ℝ) * (t + 1 : ℕ) * D ^ 2 := by
              push_cast; ring
  have ha_sq : regretMatchingPlusState ℓ T a ^ 2 ≤ ((Fintype.card α : ℝ) * T) * D ^ 2 := by
    have hsingle : regretMatchingPlusState ℓ T a ^ 2 ≤
        ∑ c, regretMatchingPlusState ℓ T c ^ 2 :=
      single_le_sum (f := fun c ↦ regretMatchingPlusState ℓ T c ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ a)
    exact hsingle.trans (by simpa [mul_assoc] using hpot_T T)
  exact (sum_regret_le_regretMatchingPlusState ℓ T a).trans
    (le_mul_sqrt_of_sq_le hD (by positivity) ha_sq)

end RegretMatchingPlus

section SwapAndInternalRegret

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- **Blum–Mansour swap-regret identity (`11.07`).** Whenever `x t` is a stationary distribution of
row-stochastic transitions `q t : α → α → ℝ` (`∀ t j, ∑ i, x t i * q t i j = x t j`), the swap
regret against any map `φ : α → α` equals the sum over `i` of external regrets of row learners
`q t i` on weighted losses `j ↦ x t i * ℓ t j`. -/
@[main_result, folklore,
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)]
theorem blumMansour_swap_regret_eq_sum (ℓ : ℕ → α → ℝ) (x : ℕ → α → ℝ) (q : ℕ → α → α → ℝ)
    (hstat : ∀ t j, ∑ i, x t i * q t i j = x t j) (T : ℕ) (φ : α → α) :
    swapRegret ℓ x T φ =
      ∑ i : α, ∑ t ∈ range T, ((∑ j, q t i j * (x t i * ℓ t j)) - x t i * ℓ t (φ i)) := by
  simp only [swapRegret, sum_sub_distrib, mul_sub]
  have hL : ∑ t ∈ range T, ∑ j, x t j * ℓ t j =
      ∑ i : α, ∑ t ∈ range T, ∑ j, q t i j * (x t i * ℓ t j) := by
    rw [sum_comm]
    calc ∑ j : α, ∑ t ∈ range T, x t j * ℓ t j
        = ∑ j : α, ∑ t ∈ range T, (∑ i, x t i * q t i j) * ℓ t j := by
            refine sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ ?_
            rw [hstat t j]
      _ = ∑ t ∈ range T, ∑ j, ∑ i, q t i j * (x t i * ℓ t j) := by
            rw [sum_comm]
            refine sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun i _ ↦ by ring
      _ = ∑ t ∈ range T, ∑ i, ∑ j, q t i j * (x t i * ℓ t j) :=
            sum_congr rfl fun t _ ↦ sum_comm
      _ = ∑ i : α, ∑ t ∈ range T, ∑ j, q t i j * (x t i * ℓ t j) := sum_comm
  have hR : ∑ t ∈ range T, ∑ i, x t i * ℓ t (φ i) =
      ∑ i : α, ∑ t ∈ range T, x t i * ℓ t (φ i) := sum_comm
  rw [hL, hR, ← sum_sub_distrib]

private lemma blumMansourRMState_eq_sum (ℓ : ℕ → α → ℝ) (T : ℕ) (i j : α) :
    blumMansourRMState ℓ T i j =
      ∑ t ∈ range T,
        ((∑ b, posPartSimplexNormalize (blumMansourRMState ℓ t i) b *
            (blumMansourRMStrategy ℓ t i * ℓ t b)) -
          blumMansourRMStrategy ℓ t i * ℓ t j) := by
  induction T with
  | zero => simp [blumMansourRMState]
  | succ t ih =>
      rw [sum_range_succ, ← ih]
      change blumMansourRMState ℓ t i j +
          blumMansourRMStrategy ℓ t i *
            ((∑ b, posPartSimplexNormalize (blumMansourRMState ℓ t i) b * ℓ t b) - ℓ t j) = _
      simp only [mul_sub, mul_sum]
      refine congrArg (blumMansourRMState ℓ t i j + ·) ?_
      congr 1
      refine sum_congr rfl fun b _ ↦ by ring

/-- **Blum–Mansour with Regret Matching achieves `|α| * D * √T` swap regret (`11.07`).** -/
@[main_result, folklore,
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "|A| * D * sqrt(T) swap regret")]
theorem blumMansourRM_swap_regret_le (ℓ : ℕ → α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) (T : ℕ) (φ : α → α) :
    swapRegret ℓ (blumMansourRMStrategy ℓ) T φ ≤ (Fintype.card α : ℝ) * D * Real.sqrt T := by
  let q : ℕ → α → α → ℝ := fun t i ↦ posPartSimplexNormalize (blumMansourRMState ℓ t i)
  have hq_mem : ∀ t i, q t i ∈ simplex α := fun t i ↦ posPartSimplexNormalize_mem _
  have hstat : ∀ t j, ∑ i, blumMansourRMStrategy ℓ t i * q t i j =
      blumMansourRMStrategy ℓ t j :=
    fun t j ↦ stationarySimplex_eq (q t) (hq_mem t) j
  rw [blumMansour_swap_regret_eq_sum ℓ (blumMansourRMStrategy ℓ) q hstat T φ]
  have heq_sum :
      ∑ i : α, ∑ t ∈ range T,
          ((∑ j, q t i j * (blumMansourRMStrategy ℓ t i * ℓ t j)) -
            blumMansourRMStrategy ℓ t i * ℓ t (φ i)) =
        ∑ i : α, blumMansourRMState ℓ T i (φ i) :=
    sum_congr rfl fun i _ ↦ (blumMansourRMState_eq_sum ℓ T i (φ i)).symm
  rw [heq_sum]
  have hpot : ∀ t, ∑ p : α × α, max (blumMansourRMState ℓ (t + 1) p.1 p.2) 0 ^ 2 ≤
      ∑ p : α × α, max (blumMansourRMState ℓ t p.1 p.2) 0 ^ 2 +
        (Fintype.card α : ℝ) * D ^ 2 := by
    intro t
    let x := blumMansourRMStrategy ℓ t
    let R := blumMansourRMState ℓ t
    let d : α → α → ℝ := fun i j ↦ x i * ((∑ b, q t i b * ℓ t b) - ℓ t j)
    have horth : ∀ i, ∑ j, max (R i j) 0 * d i j = 0 := fun i ↦ by
      have h0 := sum_posPart_mul_sub_eq_zero (R i) (ℓ t)
      calc ∑ j, max (R i j) 0 * (x i * ((∑ b, q t i b * ℓ t b) - ℓ t j))
          = x i * ∑ j, max (R i j) 0 * ((∑ b, posPartSimplexNormalize (R i) b * ℓ t b) -
              ℓ t j) := by
                rw [mul_sum]
                exact sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [h0, mul_zero]
    have hx_mem := blumMansourRMStrategy_mem ℓ t
    have hx_sq_sum : ∑ i : α, x i ^ 2 ≤ 1 := by
      calc ∑ i : α, x i ^ 2 ≤ ∑ i : α, x i := sum_le_sum fun i _ ↦ by
              have h0 := nonneg_of_mem_simplex hx_mem i
              have h1 := le_one_of_mem_simplex hx_mem i
              nlinarith
        _ = 1 := sum_eq_one_of_mem_simplex hx_mem
    have hd_sq : ∑ i : α, ∑ j : α, d i j ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      calc ∑ i : α, ∑ j : α, d i j ^ 2
          ≤ ∑ i : α, ∑ _j : α, (x i ^ 2 * D ^ 2) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
              have hle := abs_sum_simplex_sub_le (hq_mem t i) (hbound t) j
              have hsq : ((∑ b, q t i b * ℓ t b) - ℓ t j) ^ 2 ≤ D ^ 2 :=
                sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
              dsimp only [d]
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (Fintype.card α : ℝ) * D ^ 2 * ∑ i : α, x i ^ 2 := by
            simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
            ring
        _ ≤ (Fintype.card α : ℝ) * D ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hx_sq_sum (by positivity)
        _ = (Fintype.card α : ℝ) * D ^ 2 := mul_one _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ i : α, ∑ j : α, max (blumMansourRMState ℓ (t + 1) i j) 0 ^ 2
        = ∑ i : α, ∑ j : α, max (R i j + d i j) 0 ^ 2 := rfl
      _ ≤ ∑ i : α, ∑ j : α, (max (R i j) 0 + d i j) ^ 2 :=
            sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sq_max_add_zero_le (R i j) (d i j)
      _ = ∑ i : α, ∑ j : α, max (R i j) 0 ^ 2 + 2 * ∑ i : α, ∑ j : α, max (R i j) 0 * d i j +
            ∑ i : α, ∑ j : α, d i j ^ 2 := by
            simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = ∑ i : α, ∑ j : α, max (R i j) 0 ^ 2 + ∑ i : α, ∑ j : α, d i j ^ 2 := by
            have hz : ∑ i : α, ∑ j : α, max (R i j) 0 * d i j = 0 :=
              sum_eq_zero fun i _ ↦ horth i
            rw [hz, mul_zero, add_zero]
      _ ≤ ∑ i : α, ∑ j : α, max (R i j) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
            add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ p : α × α, max (blumMansourRMState ℓ N p.1 p.2) 0 ^ 2 ≤
      (Fintype.card α : ℝ) * N * D ^ 2 := by
    intro N
    induction N with
    | zero => simp [blumMansourRMState]
    | succ t ih =>
        calc ∑ p : α × α, max (blumMansourRMState ℓ (t + 1) p.1 p.2) 0 ^ 2
            ≤ ∑ p : α × α, max (blumMansourRMState ℓ t p.1 p.2) 0 ^ 2 +
                (Fintype.card α : ℝ) * D ^ 2 := hpot t
          _ ≤ (Fintype.card α : ℝ) * t * D ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
                add_le_add ih le_rfl
          _ = (Fintype.card α : ℝ) * (t + 1 : ℕ) * D ^ 2 := by push_cast; ring
  have hcs := sq_sum_le_card_mul_sum_sq_local fun i : α ↦ max (blumMansourRMState ℓ T i (φ i)) 0
  have hsub : ∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0 ^ 2 ≤
      ∑ p : α × α, max (blumMansourRMState ℓ T p.1 p.2) 0 ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ ↦ ?_
    exact single_le_sum (f := fun j ↦ max (blumMansourRMState ℓ T i j) 0 ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ (φ i))
  have htot_sq : (∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0) ^ 2 ≤
      (Fintype.card α : ℝ) ^ 2 * T * D ^ 2 := by
    calc (∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0) ^ 2
        ≤ (Fintype.card α : ℝ) * ∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0 ^ 2 := hcs
      _ ≤ (Fintype.card α : ℝ) * ∑ p : α × α, max (blumMansourRMState ℓ T p.1 p.2) 0 ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * T * D ^ 2) :=
          mul_le_mul_of_nonneg_left (hpot_T T) (Nat.cast_nonneg _)
      _ = (Fintype.card α : ℝ) ^ 2 * T * D ^ 2 := by ring
  have hpos_sum : ∑ i : α, blumMansourRMState ℓ T i (φ i) ≤
      ∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0 :=
    sum_le_sum fun i _ ↦ le_max_left _ 0
  have hsqrt : ∑ i : α, max (blumMansourRMState ℓ T i (φ i)) 0 ≤
      ((Fintype.card α : ℝ) * D) * Real.sqrt T := by
    refine le_mul_sqrt_of_sq_le (mul_nonneg (Nat.cast_nonneg _) hD) (Nat.cast_nonneg _) ?_
    rw [mul_pow]
    linarith [htot_sq]
  exact hpos_sum.trans (by simpa [mul_assoc] using hsqrt)

private lemma hartMasColellState_eq_internalRegret [DecidableEq α] (ℓ : ℕ → α → ℝ)
    (T : ℕ) (i j : α) :
    hartMasColellState ℓ T i j = internalRegret ℓ (hartMasColellStrategy ℓ) T i j := by
  induction T with
  | zero => simp [hartMasColellState, internalRegret]
  | succ t ih =>
      rw [internalRegret, sum_range_succ]
      change hartMasColellState ℓ t i j + hartMasColellStrategy ℓ t i * (ℓ t i - ℓ t j) =
        internalRegret ℓ (hartMasColellStrategy ℓ) t i j +
          hartMasColellStrategy ℓ t i * (ℓ t i - ℓ t j)
      rw [ih]

private lemma hartMasColell_orthogonality [DecidableEq α] (R : α → α → ℝ) (v : α → ℝ) :
    let x := stationarySimplex (hartMasColellRowKernel R)
    ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * (v i - v j)) = 0 := by
  intro x
  let μ := (∑ p : α × α, max (R p.1 p.2) 0) + 1
  have hμ_pos : 0 < μ := by
    have : 0 ≤ ∑ p : α × α, max (R p.1 p.2) 0 := sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hbal : ∀ j : α, ∑ i : α, x i * max (R i j) 0 = x j * ∑ k : α, max (R j k) 0 := by
    intro j
    have hstat := stationarySimplex_eq (hartMasColellRowKernel R) (hartMasColellRowKernel_mem R) j
    change ∑ i : α, x i * (if j = i then 1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ
      else max (R i j) 0 / μ) = x j at hstat
    have hrew : ∑ i : α, x i * (if j = i then 1 - (∑ k ∈ univ.erase i, max (R i k) 0) / μ
          else max (R i j) 0 / μ) =
        x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
          ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      simp only [↓reduceIte]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      simp [(ne_of_mem_erase hi).symm]
    rw [hrew] at hstat
    have hmul := congr_arg (fun z ↦ (z - x j) * μ) hstat
    have hcancel : (x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
          ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) - x j) * μ =
        (∑ i ∈ univ.erase j, x i * max (R i j) 0) -
          x j * ∑ k ∈ univ.erase j, max (R j k) 0 := by
      calc (x j * (1 - (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
              ∑ i ∈ univ.erase j, x i * (max (R i j) 0 / μ) - x j) * μ
          = (-(x j * (∑ k ∈ univ.erase j, max (R j k) 0) / μ) +
              ∑ i ∈ univ.erase j, x i * max (R i j) 0 / μ) * μ := by
                simp_rw [← mul_div_assoc]; ring
        _ = (∑ i ∈ univ.erase j, x i * max (R i j) 0) -
              x j * ∑ k ∈ univ.erase j, max (R j k) 0 := by
                rw [add_mul, neg_mul, sum_mul]
                have hdiv1 : x j * (∑ k ∈ univ.erase j, max (R j k) 0) / μ * μ =
                    x j * ∑ k ∈ univ.erase j, max (R j k) 0 := div_mul_cancel₀ _ hμ_pos.ne'
                have hdiv2 : ∑ i ∈ univ.erase j, x i * max (R i j) 0 / μ * μ =
                    ∑ i ∈ univ.erase j, x i * max (R i j) 0 := by
                  refine sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hμ_pos.ne'
                rw [hdiv1, hdiv2]; ring
    simp only [sub_self, zero_mul] at hmul
    rw [hcancel] at hmul
    have hadd := congr_arg (fun z ↦ z + x j * max (R j j) 0) (sub_eq_zero.mp hmul)
    have hl : (∑ i ∈ univ.erase j, x i * max (R i j) 0) + x j * max (R j j) 0 =
        ∑ i : α, x i * max (R i j) 0 := by
      rw [add_comm, add_sum_erase univ (fun i ↦ x i * max (R i j) 0) (mem_univ j)]
    have hr : (x j * ∑ k ∈ univ.erase j, max (R j k) 0) + x j * max (R j j) 0 =
        x j * ∑ k : α, max (R j k) 0 := by
      rw [← mul_add, add_comm (∑ k ∈ univ.erase j, _),
        add_sum_erase univ (fun k ↦ max (R j k) 0) (mem_univ j)]
    rwa [hl, hr] at hadd
  have h1 : ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * v i) =
      ∑ i : α, (x i * ∑ j : α, max (R i j) 0) * v i := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_mul]
    ring
  have h2 : ∑ i : α, ∑ j : α, max (R i j) 0 * (x i * v j) =
      ∑ j : α, (x j * ∑ k : α, max (R j k) 0) * v j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hbal j, sum_mul]
    refine sum_congr rfl fun i _ ↦ by ring
  simp only [mul_sub, sum_sub_distrib, h1, h2, sub_self]

/-- **Hart–Mas-Colell internal and swap regret bounds (`11.08`).**
When round losses vary by at most `D`, the pairwise regret-matching procedure achieves per-pair
internal regret at most `D * √(|α| * T)` and total swap regret at most `|α| * D * √T`. This
differs from [hart2000] by using an explicit normalizing denominator `1 + ∑ max R^+ 0` and deriving
the `|α| * D * √T` per-swap bound via Cauchy–Schwarz. -/
@[main_result, cite hart2000 "Theorem A, internal regret bound" (relation := adapted),
  convergence (problem := general) (algorithm := betterResponse) (mode := regret)
    (rate := "D * sqrt(|A| * T) internal regret; |A| * D * sqrt(T) swap regret")]
theorem hartMasColell_internal_and_swap_regret_le [DecidableEq α] (ℓ : ℕ → α → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ t a b, |ℓ t a - ℓ t b| ≤ D) (T : ℕ) :
    (∀ i j, internalRegret ℓ (hartMasColellStrategy ℓ) T i j ≤
        D * Real.sqrt ((Fintype.card α : ℝ) * T)) ∧
      (∀ φ : α → α, swapRegret ℓ (hartMasColellStrategy ℓ) T φ ≤
        (Fintype.card α : ℝ) * D * Real.sqrt T) := by
  have hpot : ∀ t, ∑ p : α × α, max (hartMasColellState ℓ (t + 1) p.1 p.2) 0 ^ 2 ≤
      ∑ p : α × α, max (hartMasColellState ℓ t p.1 p.2) 0 ^ 2 +
        (Fintype.card α : ℝ) * D ^ 2 := by
    intro t
    let x := hartMasColellStrategy ℓ t
    let R := hartMasColellState ℓ t
    let d : α × α → ℝ := fun p ↦ x p.1 * (ℓ t p.1 - ℓ t p.2)
    have horth : ∑ p : α × α, max (R p.1 p.2) 0 * d p = 0 := by
      rw [Fintype.sum_prod_type]
      exact hartMasColell_orthogonality R (ℓ t)
    have hx_mem := hartMasColellStrategy_mem ℓ t
    have hx_sq_sum : ∑ i : α, x i ^ 2 ≤ 1 := by
      calc ∑ i : α, x i ^ 2 ≤ ∑ i : α, x i := sum_le_sum fun i _ ↦ by
              have h0 := nonneg_of_mem_simplex hx_mem i
              have h1 := le_one_of_mem_simplex hx_mem i
              nlinarith
        _ = 1 := sum_eq_one_of_mem_simplex hx_mem
    have hd_sq : ∑ p : α × α, d p ^ 2 ≤ (Fintype.card α : ℝ) * D ^ 2 := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : α, ∑ j : α, (x i * (ℓ t i - ℓ t j)) ^ 2
          ≤ ∑ i : α, ∑ _j : α, (x i ^ 2 * D ^ 2) :=
            sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left
                (sq_le_sq' (abs_le.mp (hbound t i j)).1 (abs_le.mp (hbound t i j)).2)
                (sq_nonneg _)
        _ = (Fintype.card α : ℝ) * D ^ 2 * ∑ i : α, x i ^ 2 := by
            simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
            ring
        _ ≤ (Fintype.card α : ℝ) * D ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hx_sq_sum (by positivity)
        _ = (Fintype.card α : ℝ) * D ^ 2 := mul_one _
    calc ∑ p : α × α, max (hartMasColellState ℓ (t + 1) p.1 p.2) 0 ^ 2
        = ∑ p : α × α, max (R p.1 p.2 + d p) 0 ^ 2 := rfl
      _ ≤ ∑ p : α × α, (max (R p.1 p.2) 0 + d p) ^ 2 :=
            sum_le_sum fun p _ ↦ sq_max_add_zero_le (R p.1 p.2) (d p)
      _ = ∑ p : α × α, max (R p.1 p.2) 0 ^ 2 +
            2 * ∑ p : α × α, max (R p.1 p.2) 0 * d p + ∑ p : α × α, d p ^ 2 := by
            simp_rw [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
      _ = ∑ p : α × α, max (R p.1 p.2) 0 ^ 2 + ∑ p : α × α, d p ^ 2 := by
            rw [horth, mul_zero, add_zero]
      _ ≤ ∑ p : α × α, max (R p.1 p.2) 0 ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
            add_le_add le_rfl hd_sq
  have hpot_T : ∀ N : ℕ, ∑ p : α × α, max (hartMasColellState ℓ N p.1 p.2) 0 ^ 2 ≤
      (Fintype.card α : ℝ) * N * D ^ 2 := by
    intro N
    induction N with
    | zero => simp [hartMasColellState]
    | succ t ih =>
        calc ∑ p : α × α, max (hartMasColellState ℓ (t + 1) p.1 p.2) 0 ^ 2
            ≤ ∑ p : α × α, max (hartMasColellState ℓ t p.1 p.2) 0 ^ 2 +
                (Fintype.card α : ℝ) * D ^ 2 := hpot t
          _ ≤ (Fintype.card α : ℝ) * t * D ^ 2 + (Fintype.card α : ℝ) * D ^ 2 :=
                add_le_add ih le_rfl
          _ = (Fintype.card α : ℝ) * (t + 1 : ℕ) * D ^ 2 := by push_cast; ring
  refine ⟨fun i j ↦ ?_, fun φ ↦ ?_⟩
  · have hij_sq : max (hartMasColellState ℓ T i j) 0 ^ 2 ≤
        ((Fintype.card α : ℝ) * T) * D ^ 2 := by
      have hsingle : max (hartMasColellState ℓ T i j) 0 ^ 2 ≤
          ∑ p : α × α, max (hartMasColellState ℓ T p.1 p.2) 0 ^ 2 :=
        single_le_sum (f := fun p : α × α ↦ max (hartMasColellState ℓ T p.1 p.2) 0 ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ (i, j))
      exact hsingle.trans (by simpa [mul_assoc] using hpot_T T)
    rw [← hartMasColellState_eq_internalRegret]
    exact (le_max_left _ 0).trans (le_mul_sqrt_of_sq_le hD (by positivity) hij_sq)
  · have hswap_eq : swapRegret ℓ (hartMasColellStrategy ℓ) T φ =
        ∑ i : α, hartMasColellState ℓ T i (φ i) := by
      simp only [swapRegret, hartMasColellState_eq_internalRegret, internalRegret]
      rw [sum_comm]
    rw [hswap_eq]
    have hcs := sq_sum_le_card_mul_sum_sq_local fun i : α ↦ max (hartMasColellState ℓ T i (φ i)) 0
    have hsub : ∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0 ^ 2 ≤
        ∑ p : α × α, max (hartMasColellState ℓ T p.1 p.2) 0 ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun i _ ↦ ?_
      exact single_le_sum (f := fun j ↦ max (hartMasColellState ℓ T i j) 0 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ (φ i))
    have htot_sq : (∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0) ^ 2 ≤
        (Fintype.card α : ℝ) ^ 2 * T * D ^ 2 := by
      calc (∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0) ^ 2
          ≤ (Fintype.card α : ℝ) * ∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0 ^ 2 := hcs
        _ ≤ (Fintype.card α : ℝ) * ∑ p : α × α, max (hartMasColellState ℓ T p.1 p.2) 0 ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
        _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * T * D ^ 2) :=
            mul_le_mul_of_nonneg_left (hpot_T T) (Nat.cast_nonneg _)
        _ = (Fintype.card α : ℝ) ^ 2 * T * D ^ 2 := by ring
    have hpos_sum : ∑ i : α, hartMasColellState ℓ T i (φ i) ≤
        ∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0 :=
      sum_le_sum fun i _ ↦ le_max_left _ 0
    have hsqrt : ∑ i : α, max (hartMasColellState ℓ T i (φ i)) 0 ≤
        ((Fintype.card α : ℝ) * D) * Real.sqrt T := by
      refine le_mul_sqrt_of_sq_le (mul_nonneg (Nat.cast_nonneg _) hD) (Nat.cast_nonneg _) ?_
      rw [mul_pow]
      linarith [htot_sq]
    exact hpos_sum.trans (by simpa [mul_assoc] using hsqrt)

end SwapAndInternalRegret

section GameEquilibriumRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

omit [∀ i, Nonempty (A i)] in
/-- **No-regret matching implies `O(1/√T)` coarse correlated equilibrium (`11.05`, `11.06`).**
In any finite game whose players all achieve regret at most `D * √(|A i| * T)` against their
expected loss vectors, the average joint product distribution is an `(D * √(N / T))`-coarse
correlated equilibrium, where `N = sup_i |A i|`. -/
@[main_result, folklore,
  convergence (problem := finiteNormalForm) (algorithm := betterResponse) (mode := ergodic)
    (rate := "D * sqrt(max_i |A_i| / T) coarse correlated equilibrium")]
theorem regretMatching_approx_coarse_correlated_equilibrium [∀ i, DecidableEq (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (x : ℕ → ∀ i, A i → ℝ) (hx : ∀ t i, x t i ∈ simplex (A i))
    (N : ℕ) (hN : ∀ i, Fintype.card (A i) ≤ N)
    (hreg : ∀ i (T : ℕ) (b : A i),
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) ≤
        D * Real.sqrt ((Fintype.card (A i) : ℝ) * T))
    {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium ℓ (D * Real.sqrt ((N : ℝ) / T))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) := by
  have hprod : ∀ t, productDistribution (x t) ∈ simplex (∀ j, A j) :=
    fun t ↦ productDistribution_mem (hx t)
  rw [isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff hprod hT]
  intro i b
  have hcongr : ∑ t ∈ range T, ∑ a, productDistribution (x t) a *
        (ℓ i a - ℓ i (deviate a i b)) =
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, sum_sub_distrib, sum_productDistribution_mul]
    have hdev := sum_productDistribution_mul_deviate (ℓ := ℓ) (x t) i (fun _ ↦ b)
    rw [hdev, ← sum_mul, sum_eq_one_of_mem_simplex (hx t i), one_mul]
  rw [hcongr]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hle_N : D * Real.sqrt ((Fintype.card (A i) : ℝ) * T) ≤
      (D * Real.sqrt ((N : ℝ) / T)) * T := by
    have h1 : Real.sqrt ((Fintype.card (A i) : ℝ) * T) ≤ Real.sqrt ((N : ℝ) * T) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN i)) hTpos.le)
    have h2 : Real.sqrt ((N : ℝ) * T) = Real.sqrt ((N : ℝ) / T) * T := by
      calc Real.sqrt ((N : ℝ) * T)
          = Real.sqrt (((N : ℝ) / T) * T ^ 2) := by
              congr 1; field_simp [hTpos.ne']
        _ = Real.sqrt ((N : ℝ) / T) * Real.sqrt (T ^ 2) :=
              Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hTpos.le) _
        _ = Real.sqrt ((N : ℝ) / T) * T := by rw [Real.sqrt_sq hTpos.le]
    calc D * Real.sqrt ((Fintype.card (A i) : ℝ) * T)
        ≤ D * Real.sqrt ((N : ℝ) * T) := mul_le_mul_of_nonneg_left h1 hD
      _ = (D * Real.sqrt ((N : ℝ) / T)) * T := by rw [h2]; ring
  exact (hreg i T b).trans hle_N

omit [∀ i, Nonempty (A i)] in
/-- **Hart–Mas-Colell swap regret implies `O(1/√T)` correlated equilibrium (`11.07`, `11.08`).**
When every player's sequence of strategies achieves swap regret at most `|A i| * D * √T` against
the induced expected loss vectors, the average product distribution is an `(N * D / √T)`-correlated
equilibrium. This differs from [hart2000] by expressing the finite-horizon per-swap slack
explicitly for uncoupled product-law play. -/
@[main_result, cite hart2000 "Theorem A, convergence to correlated equilibria"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := betterResponse) (mode := ergodic)
    (rate := "(max_i |A_i|) * D / sqrt(T) correlated equilibrium")]
theorem swapRegret_approx_correlated_equilibrium [∀ i, DecidableEq (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (x : ℕ → ∀ i, A i → ℝ) (hx : ∀ t i, x t i ∈ simplex (A i))
    (N : ℕ) (hN : ∀ i, Fintype.card (A i) ≤ N)
    (hswap : ∀ i (T : ℕ) (φ : A i → A i),
      swapRegret (fun t ↦ lossVector ℓ i (x t)) (fun t ↦ x t i) T φ ≤
        (Fintype.card (A i) : ℝ) * D * Real.sqrt T)
    {T : ℕ} (hT : 0 < T) :
    IsApproxCorrelatedEquilibrium ℓ ((N : ℝ) * D / Real.sqrt T)
      (averageDistribution (fun t ↦ productDistribution (x t)) T) := by
  have hprod : ∀ t, productDistribution (x t) ∈ simplex (∀ j, A j) :=
    fun t ↦ productDistribution_mem (hx t)
  rw [isApproxCorrelatedEquilibrium_averageDistribution_iff hprod hT]
  intro i φ
  have hcongr : ∑ t ∈ range T, ∑ a, productDistribution (x t) a *
        (ℓ i a - ℓ i (deviate a i (φ (a i)))) =
      swapRegret (fun t ↦ lossVector ℓ i (x t)) (fun t ↦ x t i) T φ := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, sum_sub_distrib, sum_productDistribution_mul,
      sum_productDistribution_mul_deviate, expectedLoss_eq_sum_mul_lossVector]
  rw [hcongr]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  calc swapRegret (fun t ↦ lossVector ℓ i (x t)) (fun t ↦ x t i) T φ
      ≤ (Fintype.card (A i) : ℝ) * D * Real.sqrt T := hswap i T φ
    _ ≤ (N : ℝ) * D * Real.sqrt T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN i)) hD) hsqrt_pos.le
    _ = ((N : ℝ) * D / Real.sqrt T) * T := by
        rw [div_mul_eq_mul_div, eq_div_iff hsqrt_pos.ne']
        calc (N : ℝ) * D * Real.sqrt T * Real.sqrt T
            = (N : ℝ) * D * (Real.sqrt T * Real.sqrt T) := by ring
          _ = (N : ℝ) * D * T := by rw [Real.mul_self_sqrt hTpos.le]

end GameEquilibriumRates

end OptimizationDynamics.Game
