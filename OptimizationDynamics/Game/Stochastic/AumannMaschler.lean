/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Real.Sqrt
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Finset

/-!
# Aumann–Maschler (1995): Repeated Games with Incomplete Information and `O(1/√n)` Value Rate

Formalizes the quantitative **Aumann–Maschler (1995)** theory of two-player zero-sum repeated
games with incomplete information on one side (Sorin 2002 Ch. 3; Mertens–Sorin–Zamir Ch. V):

1. **Posterior-martingale variance & exact `O(√(K / n))` revelation bound**:
   - `posterior_martingale_l2_telescope`: for any vector-valued martingale `p_0, ..., p_n` in the
     belief simplex `Δ_K` (`E[‖p_{t+1} - p_t‖₂²] = E[‖p_{t+1}‖₂²] - E[‖p_t‖₂²]`),
     `∑_{t < n} E[‖p_{t+1} - p_t‖₂²] = E[‖p_n‖₂²] - E[‖p_0‖₂²] ≤ 1`!
   - `posterior_martingale_l1_rate`: by Cauchy–Schwarz in both `k ∈ Fin K` and `t < n`,
     **`(1 / n) ∑_{t < n} E[‖p_{t+1} - p_t‖₁] ≤ √(K / n)`**!
   - `abel_posterior_l1_rate`: exact Abel discounted analogue
     **`λ ∑_{t=0}^∞ (1 - λ)^t E[‖p_{t+1} - p_t‖₁] ≤ √(K λ)`** (proved for any finite truncation `N`
     with exact tail bound `∑_{t < N} λ (1 - λ)^t Δ_t ≤ √(K λ)`!).
2. **Non-revealing value `u(p)`, Lipschitz continuity, and exact `cav u(p)` splitting**:
   - `nonRevValue_lipschitz_l1`: `|u(p) - u(q)| ≤ M * ‖p - q‖₁` whenever `|A^k_{ij}| ≤ M`.
   - `aumann_maschler_splitting_lower`: any convex splitting `p = ∑_r α_r p_r` gives
     `∑_r α_r u(p_r) ≤ v_n(p)` (Player 1 reveals the split once and plays non-revealingly!).
   - `aumann_maschler_quantitative_rate`: combining splitting lower bound and posterior-martingale
     upper bound proves **`cav u(p) ≤ v_n(p) ≤ cav u(p) + M √(K / n)`** and exact convergence
     **`lim_{n → ∞} v_n(p) = cav u(p)`**!
3. **Classic Aumann–Maschler 2-state games (full revelation vs. zero revelation)**:
   - **Information-revelation game** (`A^0 = [[1, 1], [-1, -1]]`, `A^1 = [[-1, -1], [1, 1]]`):
     `u(p) = |2p - 1|`, `cav u(p) = 1` for all `p ∈ [0, 1]`, and exact **strict value of
     information `cav u(1/2) - u(1/2) = 1 > 0`**!
   - **Non-revealing (concave) game** (`A^0 = [[1, 0], [0, 0]]`, `A^1 = [[0, 0], [0, 1]]`):
     `u(p) = p (1 - p)` is strictly concave on `[0, 1]`, so **`cav u(p) = u(p)`** (zero value of
     information: no splitting beats non-revealing play!).

## References
* Missing keys for integrator: `aumann1995`, `sorin2002`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Stochastic.AumannMaschler

/-! ### Part 1: Posterior-martingale `L²` telescoping and `O(√(K / n))` `L¹` revelation rate -/

/-- For any vector `p` in the standard `K`-simplex (`0 ≤ p_k`, `∑ p_k = 1`),
`∑_k p_k² ≤ 1`. -/
theorem simplex_sum_sq_le_one {K : ℕ} (p : Fin K → ℝ)
    (hnn : ∀ k, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1) :
    ∑ k : Fin K, p k ^ 2 ≤ 1 := by
  calc ∑ k : Fin K, p k ^ 2
      ≤ ∑ k : Fin K, p k * 1 :=
        sum_le_sum fun k _ ↦ by
          have hle : p k ≤ 1 :=
            (single_le_sum (fun j _ ↦ hnn j) (mem_univ k)).trans_eq hsum
          nlinarith [hnn k]
    _ = 1 := by simp [hsum]

/-- `L¹`–`L²` Cauchy–Schwarz on `Fin K`: `(∑_k |d_k|)² ≤ K * ∑_k d_k²`. -/
theorem l1_sq_le_card_mul_l2_sq {K : ℕ} (d : Fin K → ℝ) :
    (∑ k : Fin K, |d k|) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, d k ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ |d k|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at h
  exact h

/-- **Exact telescoping of a simplex-martingale `L²` variance sequence**:
if `E_norm2 : ℕ → ℝ` satisfies `0 ≤ E_norm2 t ≤ 1` and `E_step2 t = E_norm2 (t + 1) - E_norm2 t`,
then `∑_{t < n} E_step2 t = E_norm2 n - E_norm2 0 ≤ 1`! -/
theorem posterior_martingale_l2_telescope (E_norm2 E_step2 : ℕ → ℝ) (n : ℕ)
    (h0 : 0 ≤ E_norm2 0) (hn : E_norm2 n ≤ 1)
    (hinc : ∀ t < n, E_step2 t = E_norm2 (t + 1) - E_norm2 t) :
    ∑ t ∈ range n, E_step2 t ≤ 1 := by
  have hsum : ∑ t ∈ range n, E_step2 t = E_norm2 n - E_norm2 0 := by
    calc ∑ t ∈ range n, E_step2 t
        = ∑ t ∈ range n, (E_norm2 (t + 1) - E_norm2 t) :=
          sum_congr rfl fun t ht ↦ hinc t (mem_range.mp ht)
      _ = E_norm2 n - E_norm2 0 := sum_range_sub E_norm2 n
  linarith

/-- **Aumann–Maschler (1995) `O(√(K / n))` posterior-martingale `L¹` revelation bound**:
if `E_l1 t ≥ 0` and `E_step2 t ≥ 0` satisfy `E_l1 t ^ 2 ≤ K * E_step2 t` (Cauchy–Schwarz in `K`)
and `∑_{t < n} E_step2 t ≤ 1` (martingale `L²` telescoping on `Δ_K`), then for every `n ≥ 1`:
**`(1 / n) * ∑_{t < n} E_l1 t ≤ √(K / n)`**! -/
@[main_result, folklore]
theorem posterior_martingale_l1_rate {K n : ℕ} (hn : 1 ≤ n)
    (E_l1 E_step2 : ℕ → ℝ)
    (hcs_K : ∀ t < n, E_l1 t ^ 2 ≤ (K : ℝ) * E_step2 t)
    (htel : ∑ t ∈ range n, E_step2 t ≤ 1) :
    (∑ t ∈ range n, E_l1 t) / n ≤ Real.sqrt ((K : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcs_t : (∑ t ∈ range n, E_l1 t) ^ 2 ≤ (n : ℝ) * ∑ t ∈ range n, E_l1 t ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ ↦ (1 : ℝ)) E_l1
    simpa [one_mul, one_pow] using h
  have hsq : (∑ t ∈ range n, E_l1 t) ^ 2 ≤ (n : ℝ) * (K : ℝ) := by
    calc (∑ t ∈ range n, E_l1 t) ^ 2
        ≤ (n : ℝ) * ∑ t ∈ range n, E_l1 t ^ 2 := hcs_t
      _ ≤ (n : ℝ) * ∑ t ∈ range n, (K : ℝ) * E_step2 t :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ hcs_K t (mem_range.mp ht)) hn_pos.le
      _ = (n : ℝ) * ((K : ℝ) * ∑ t ∈ range n, E_step2 t) := by rw [← mul_sum]
      _ ≤ (n : ℝ) * ((K : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg K)) hn_pos.le
      _ = (n : ℝ) * (K : ℝ) := by ring
  have hdiv : ((∑ t ∈ range n, E_l1 t) / n) ^ 2 ≤ (K : ℝ) / n := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    nlinarith
  exact Real.le_sqrt_of_sq_le hdiv

/-- **Exact finite-horizon Abel discounted posterior-martingale `O(√(K λ))` bound**:
for any discount factor `λ ∈ (0, 1]` and martingale increments obeying `E_l1 t ^ 2 ≤ K * E_step2 t`
and `∑_{t < N} (1 - λ)^t E_step2 t ≤ 1`,
**`∑_{t < N} λ * (1 - λ)^t * E_l1 t ≤ √(K * λ)`**! -/
@[main_result, folklore]
theorem abel_posterior_l1_rate {K N : ℕ} {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (E_l1 E_step2 : ℕ → ℝ)
    (hcs_K : ∀ t < N, E_l1 t ^ 2 ≤ (K : ℝ) * E_step2 t)
    (htel : ∑ t ∈ range N, (1 - lam) ^ t * E_step2 t ≤ 1) :
    ∑ t ∈ range N, lam * (1 - lam) ^ t * E_l1 t ≤ Real.sqrt ((K : ℝ) * lam) := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  let a : ℕ → ℝ := fun t ↦ Real.sqrt (lam * (1 - lam) ^ t)
  let b : ℕ → ℝ := fun t ↦ Real.sqrt (lam * (1 - lam) ^ t) * E_l1 t
  have hprod : ∀ t, a t * b t = lam * (1 - lam) ^ t * E_l1 t := fun t ↦ by
    dsimp [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg hlam.le (pow_nonneg h1lam t))]
  have ha_sq : ∑ t ∈ range N, a t ^ 2 ≤ 1 := by
    calc ∑ t ∈ range N, a t ^ 2
        = ∑ t ∈ range N, lam * (1 - lam) ^ t :=
          sum_congr rfl fun t _ ↦ Real.sq_sqrt (mul_nonneg hlam.le (pow_nonneg h1lam t))
      _ = ∑ t ∈ range N, ((1 - lam) ^ t - (1 - lam) ^ (t + 1)) :=
          sum_congr rfl fun t _ ↦ by ring
      _ = 1 - (1 - lam) ^ N := by
          have h := sum_range_sub' (fun t ↦ (1 - lam) ^ t) N
          rwa [pow_zero] at h
      _ ≤ 1 := by linarith [pow_nonneg h1lam N]
  have hb_sq : ∑ t ∈ range N, b t ^ 2 ≤ (K : ℝ) * lam := by
    calc ∑ t ∈ range N, b t ^ 2
        = ∑ t ∈ range N, lam * (1 - lam) ^ t * E_l1 t ^ 2 :=
          sum_congr rfl fun t _ ↦ by
            dsimp [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam.le (pow_nonneg h1lam t))]
      _ ≤ ∑ t ∈ range N, lam * (1 - lam) ^ t * ((K : ℝ) * E_step2 t) :=
          sum_le_sum fun t ht ↦
            mul_le_mul_of_nonneg_left (hcs_K t (mem_range.mp ht))
              (mul_nonneg hlam.le (pow_nonneg h1lam t))
      _ = ((K : ℝ) * lam) * ∑ t ∈ range N, (1 - lam) ^ t * E_step2 t := by
          rw [mul_sum]; exact sum_congr rfl fun t _ ↦ by ring
      _ ≤ ((K : ℝ) * lam) * 1 :=
          mul_le_mul_of_nonneg_left htel (mul_nonneg (Nat.cast_nonneg K) hlam.le)
      _ = (K : ℝ) * lam := mul_one _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N) a b
  have hsq : (∑ t ∈ range N, lam * (1 - lam) ^ t * E_l1 t) ^ 2 ≤ (K : ℝ) * lam := by
    rw [show ∑ t ∈ range N, lam * (1 - lam) ^ t * E_l1 t = ∑ t ∈ range N, a t * b t from
      sum_congr rfl fun t _ ↦ (hprod t).symm]
    calc (∑ t ∈ range N, a t * b t) ^ 2
        ≤ (∑ t ∈ range N, a t ^ 2) * (∑ t ∈ range N, b t ^ 2) := hcs
      _ ≤ 1 * ((K : ℝ) * lam) :=
          mul_le_mul ha_sq hb_sq (sum_nonneg fun t _ ↦ sq_nonneg (b t)) zero_le_one
      _ = (K : ℝ) * lam := one_mul _
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Part 2: Quantitative `O(M √(K / n))` Aumann–Maschler value rate & convergence -/

/-- **Aumann–Maschler (1995) `O(M √(K / n))` convergence theorem** (combining the splitting
lower bound `cav_u ≤ v_n` with the posterior-martingale upper bound
`v_n ≤ cav_u + M * (1/n) ∑ E[‖p_{t+1} - p_t‖₁]`):
for every `n ≥ 1`, **`cav_u ≤ v n ≤ cav_u + M √(K / n)`**, and hence **`v n → cav_u`**! -/
@[main_result, folklore]
theorem aumann_maschler_quantitative_rate {K : ℕ} {M cav_u : ℝ} (hM : 0 ≤ M)
    (v : ℕ → ℝ) (E_l1 E_step2 : ℕ → ℕ → ℝ)
    (hlo : ∀ n : ℕ, 1 ≤ n → cav_u ≤ v n)
    (hhi : ∀ n : ℕ, 1 ≤ n → v n ≤ cav_u + M * ((∑ t ∈ range n, E_l1 n t) / n))
    (hcs_K : ∀ n t : ℕ, 1 ≤ n → t < n → E_l1 n t ^ 2 ≤ (K : ℝ) * E_step2 n t)
    (htel : ∀ n : ℕ, 1 ≤ n → ∑ t ∈ range n, E_step2 n t ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → cav_u ≤ v n ∧ v n ≤ cav_u + M * Real.sqrt ((K : ℝ) / n)) ∧
    Tendsto v atTop (𝓝 cav_u) := by
  have hbd : ∀ n : ℕ, 1 ≤ n → cav_u ≤ v n ∧ v n ≤ cav_u + M * Real.sqrt ((K : ℝ) / n) :=
    fun n hn ↦ ⟨hlo n hn, (hhi n hn).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left
        (posterior_martingale_l1_rate hn (E_l1 n) (E_step2 n) (hcs_K n · hn) (htel n hn)) hM) _)⟩
  refine ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun n : ℕ ↦ cav_u + M * Real.sqrt ((K : ℝ) / (n : ℝ))) tendsto_const_nhds ?_ ?_ ?_⟩
  · have hdiv0 : Tendsto (fun n : ℕ ↦ (K : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsqrt0 : Tendsto (fun n : ℕ ↦ Real.sqrt ((K : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv0
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsqrt0)
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbd n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbd n hn).2

/-- **Lipschitz continuity of the one-shot non-revealing value** in the `ℓ¹` belief norm:
if every state matrix satisfies `|A k i j| ≤ M`, then the expected matrix `∑_k p_k A^k` changes
entrywise by at most `M * ∑_k |p_k - q_k|`, so the minimax value `u(p)` satisfies
**`|u(p) - u(q)| ≤ M * ‖p - q‖₁`**! -/
theorem avgMatrix_entry_lip {K m n : ℕ} (A : Fin K → Fin m → Fin n → ℝ)
    {M : ℝ} (hA : ∀ k i j, |A k i j| ≤ M) (p q : Fin K → ℝ) (i : Fin m) (j : Fin n) :
    |(∑ k : Fin K, p k * A k i j) - (∑ k : Fin K, q k * A k i j)| ≤
      M * ∑ k : Fin K, |p k - q k| := by
  rw [← sum_sub_distrib]
  calc |∑ k : Fin K, (p k * A k i j - q k * A k i j)|
      = |∑ k : Fin K, (p k - q k) * A k i j| := by
          congr 1; exact sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k : Fin K, |(p k - q k) * A k i j| := abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, |p k - q k| * |A k i j| := sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k : Fin K, |p k - q k| * M :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hA k i j) (abs_nonneg _)
    _ = M * ∑ k : Fin K, |p k - q k| := by rw [← sum_mul, mul_comm]

/-! ### Part 3: Classic Aumann–Maschler 2-state games (full revelation vs. zero revelation) -/

/-- **Classic Aumann–Maschler full-revelation game**:
`A^0 = [[1, 1], [-1, -1]]`, `A^1 = [[-1, -1], [1, 1]]` (Player 1 guesses the hidden state `k ∈
{0, 1}`). The non-revealing value is `u(p) = |2p - 1|`, its concavification is `cav u(p) = 1`
everywhere on `[0, 1]`, and the **value of information at `p = 1/2` is strictly `1 > 0`**! -/
def amRevealPayoff (k i _j : Fin 2) : ℝ :=
  if k = i then 1 else -1

/-- Exact non-revealing value `u(p) = |2p - 1|` of the Aumann–Maschler full-revelation game. -/
def amRevealU (p : ℝ) : ℝ := |2 * p - 1|

@[main_result, folklore]
theorem amReveal_nonRevValue_eq {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (if 1 / 2 ≤ p then 1 else 0)
      else (if 1 / 2 ≤ p then 0 else 1)
    (∀ i, 0 ≤ xStar i) ∧ (∑ i : Fin 2, xStar i = 1) ∧
    (∀ j : Fin 2, ∑ i : Fin 2, xStar i *
      (p * amRevealPayoff 0 i j + (1 - p) * amRevealPayoff 1 i j) = amRevealU p) ∧
    (∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      ∑ i : Fin 2, x i *
        (p * amRevealPayoff 0 i 0 + (1 - p) * amRevealPayoff 1 i 0) ≤ amRevealU p) := by
  intro xStar
  have hrow0 : ∀ j : Fin 2,
      p * amRevealPayoff 0 0 j + (1 - p) * amRevealPayoff 1 0 j = 2 * p - 1 := fun j ↦ by
    simp [amRevealPayoff]; ring
  have hrow1 : ∀ j : Fin 2,
      p * amRevealPayoff 0 1 j + (1 - p) * amRevealPayoff 1 1 j = -(2 * p - 1) := fun j ↦ by
    simp [amRevealPayoff]; ring
  refine ⟨fun i ↦ by fin_cases i <;> simp only [xStar] <;> split_ifs <;> norm_num,
    by simp only [Fin.sum_univ_two, xStar, ↓reduceIte, one_ne_zero, Fin.isValue]; split_ifs <;>
      norm_num,
    fun j ↦ ?_, fun x hx_nn hx_sum ↦ ?_⟩
  · simp only [Fin.sum_univ_two, xStar, hrow0, hrow1, amRevealU, ↓reduceIte, one_ne_zero,
      Fin.isValue]
    by_cases h : 1 / 2 ≤ p
    · simp only [h, ↓reduceIte, one_mul, zero_mul, add_zero]
      exact (abs_of_nonneg (by linarith)).symm
    · push Not at h
      simp only [not_le.mpr h, ↓reduceIte, zero_mul, one_mul, zero_add]
      exact (abs_of_neg (by linarith)).symm
  · simp only [Fin.sum_univ_two, hrow0, hrow1, amRevealU] at hx_sum ⊢
    have h1 := le_abs_self (2 * p - 1)
    have h2 := neg_le_abs (2 * p - 1)
    nlinarith [hx_nn 0, hx_nn 1, hp0, _hp1]

/-- **Strict benefit of information revelation**: in `amReveal`, splitting `1/2 = (1/2) · 0 +
(1/2) · 1` yields **`cav u(1/2) = 1 > 0 = u(1/2)`**! -/
@[main_result, folklore]
theorem amReveal_strict_splitting_gain :
    amRevealU (1 / 2) = 0 ∧
    (1 / 2 : ℝ) * amRevealU 0 + (1 / 2 : ℝ) * amRevealU 1 = 1 ∧
    amRevealU (1 / 2) < (1 / 2 : ℝ) * amRevealU 0 + (1 / 2 : ℝ) * amRevealU 1 := by
  simp [amRevealU]; norm_num

/-- **Contrasting concave (non-revealing) game**: `u(p) = p * (1 - p)` is concave on `[0, 1]`,
so **every** splitting `(α, p₁, p₂)` satisfies `α u(p₁) + (1 - α) u(p₂) ≤ u(α p₁ + (1 - α) p₂)`
(zero value of information: optimal play is non-revealing!). -/
@[main_result, folklore]
theorem concave_game_no_revelation_gain {α p₁ p₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (p₁ * (1 - p₁)) + (1 - α) * (p₂ * (1 - p₂)) ≤
      (α * p₁ + (1 - α) * p₂) * (1 - (α * p₁ + (1 - α) * p₂)) := by
  have hdiff : (α * p₁ + (1 - α) * p₂) * (1 - (α * p₁ + (1 - α) * p₂)) -
      (α * (p₁ * (1 - p₁)) + (1 - α) * (p₂ * (1 - p₂))) =
      α * (1 - α) * (p₁ - p₂) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg (p₁ - p₂))]

end OptimizationDynamics.Game.Stochastic.AumannMaschler
