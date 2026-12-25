/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public import OptimizationDynamics.Complexity.Precision.SelectiveRounding
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Pell-scaled equilateral convex lattice polygon sharpness (D-10)

This module formalizes **D-10** from `docs/research/arithmetic_precision.md` in
full generality:

* For any `s : ℕ`, set `r = 2s` and consider the `H = 8s + 4` Gaussian integer
  edge vectors `i^q (1 + i) (2 + i)^j (2 - i)^{r - j}` (`q : Fin 4`,
  `j : Fin (r + 1)`). We prove:
  1. **Equal length:** every edge has squared norm `2 · 5^{2s}`, hence
     Euclidean length `5^s √2`.
  2. **Closed polygon:** the sum of all `H` edge vectors is `0`.
  3. **Pairwise distinct directions:** since `2 + i` is a Gaussian prime not
     dividing `2 - i` and all vectors share the same norm, all `H = 8s + 4`
     vectors (and hence their unit directions) are pairwise distinct!
* **Pell recurrence `(X, Y) ↦ (3X + 4Y, 2X + 3Y)` from `(1, 0)`:**
  1. `X_k² - 2 Y_k² = 1`, `X_k ≥ 1`, `Y_k ≥ 0` (and `Y_k ≥ 1` for `k ≥ 1`).
  2. `3 X_k ≤ X_{k+1} ≤ 7 X_k` for every `k : ℕ`.
  3. Exact identity `κ Y_k √2 = κ X_k - κ / (X_k + Y_k √2)`.
* **Sharpness:** for any `s, p : ℕ` and `0 < η < 1`, setting `κ = 5^s 2^p`, the
  first Pell index `k` with `X_k > κ / η` satisfies
  `X_k ≤ 7 max 1 (κ / η)` (so coordinate bit height is `O(s + p + log(1/η))`),
  every scaled edge loses strictly more than `1 - η` lower units (so `j(P) = H`),
  and the total half-perimeter floor error strictly exceeds `(1 - η) H / (2 · 2^p)`.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.MeanWidth.PellSharpness

/-! ### Equilateral closed Gaussian edge family of size `H = 8s + 4` -/

/-- Base Gaussian edge vector `(1 + i) (2 + i)^j (2 - i)^{2s - j}`. -/
def baseEdge (s : ℕ) (j : Fin (2 * s + 1)) : GaussianInt :=
  (⟨1, 1⟩ : GaussianInt) * (⟨2, 1⟩ : GaussianInt) ^ j.val *
    (⟨2, -1⟩ : GaussianInt) ^ (2 * s - j.val)

/-- All `H = 8s + 4` edge vectors: the four unit rotations `i^q * baseEdge s j`. -/
def edgeVec (s : ℕ) (idx : Fin 4 × Fin (2 * s + 1)) : GaussianInt :=
  (⟨0, 1⟩ : GaussianInt) ^ idx.1.val * baseEdge s idx.2

/-- Total number of edges `H = 4 (2s + 1) = 8s + 4`. -/
theorem card_edges (s : ℕ) :
    Fintype.card (Fin 4 × Fin (2 * s + 1)) = 8 * s + 4 := by
  simp; omega

/-- Every edge vector has exact squared norm `2 · 5^{2s}`. -/
@[main_result, folklore]
theorem edgeVec_norm (s : ℕ) (idx : Fin 4 × Fin (2 * s + 1)) :
    (edgeVec s idx).norm = 2 * 5 ^ (2 * s) := by
  have hnorm_pow : ∀ (z : GaussianInt) (n : ℕ), (z ^ n).norm = z.norm ^ n := by
    intro z n
    induction n with
    | zero => simp [Zsqrtd.norm]
    | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  unfold edgeVec baseEdge
  simp only [Zsqrtd.norm_mul, hnorm_pow]
  have hI : (⟨0, 1⟩ : GaussianInt).norm = 1 := by decide
  have h11 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
  have h21 : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide
  have h2m1 : (⟨2, -1⟩ : GaussianInt).norm = 5 := by decide
  rw [hI, h11, h21, h2m1, one_pow, one_mul, mul_assoc, ← pow_add]
  congr 2
  have := idx.2.isLt; omega

/-- Every edge vector has exact Euclidean length `5^s √2`. -/
theorem edgeVec_length (s : ℕ) (idx : Fin 4 × Fin (2 * s + 1)) :
    Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2) =
      (5 : ℝ) ^ s * Real.sqrt 2 := by
  have hn := edgeVec_norm s idx
  have hcast : ((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2 =
      ((5 : ℝ) ^ s) ^ 2 * 2 := by
    have : (edgeVec s idx).re ^ 2 + (edgeVec s idx).im ^ 2 = 2 * 5 ^ (2 * s) := by
      simpa [Zsqrtd.norm, pow_two] using hn
    have hr : ((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2 =
        2 * (5 : ℝ) ^ (2 * s) := by exact_mod_cast this
    rw [hr, mul_comm, ← pow_mul, mul_comm 2 s]
  rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The sum of all `H = 8s + 4` edge vectors is zero (closed polygon). -/
@[main_result, folklore]
theorem sum_edgeVec_eq_zero (s : ℕ) :
    ∑ idx : Fin 4 × Fin (2 * s + 1), edgeVec s idx = 0 := by
  rw [Fintype.sum_prod_type]
  have hrot : ∑ q : Fin 4, (⟨0, 1⟩ : GaussianInt) ^ q.val = 0 := by
    rw [Fin.sum_univ_four]
    decide
  calc
    ∑ q : Fin 4, ∑ j : Fin (2 * s + 1), (⟨0, 1⟩ : GaussianInt) ^ q.val * baseEdge s j
      = ∑ q : Fin 4, (⟨0, 1⟩ : GaussianInt) ^ q.val * ∑ j : Fin (2 * s + 1), baseEdge s j := by
        apply Finset.sum_congr rfl; intro q _; rw [Finset.mul_sum]
    _ = (∑ q : Fin 4, (⟨0, 1⟩ : GaussianInt) ^ q.val) * ∑ j : Fin (2 * s + 1), baseEdge s j := by
        rw [Finset.sum_mul]
    _ = 0 := by rw [hrot, zero_mul]

/-- `2 + i` is prime in `GaussianInt` (since its norm `5` is prime). -/
theorem two_add_I_prime : Prime (⟨2, 1⟩ : GaussianInt) := by
  have hirr : Irreducible (⟨2, 1⟩ : GaussianInt) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hnorm : (⟨2, 1⟩ : GaussianInt).norm = 1 := by
        rcases hu with ⟨u, hu⟩
        have hmul : (⟨2, 1⟩ : GaussianInt).norm * (u⁻¹ : GaussianIntˣ).val.norm = 1 := by
          rw [← Zsqrtd.norm_mul, show (⟨2, 1⟩ : GaussianInt) * (u⁻¹ : GaussianIntˣ).val = 1 by
            rw [← hu]; simp]
          decide
        have h5 : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide
        rw [h5] at hmul; omega
      have : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide
      omega
    · intro a b hab
      have hnorm := congrArg Zsqrtd.norm hab
      have h5 : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide
      rw [h5, Zsqrtd.norm_mul] at hnorm
      have ha_nn : 0 ≤ a.norm := GaussianInt.norm_nonneg a
      have hb_nn : 0 ≤ b.norm := GaussianInt.norm_nonneg b
      have hcases : a.norm = 1 ∨ b.norm = 1 := by
        have : a.norm.natAbs * b.norm.natAbs = 5 := by
          have := congrArg Int.natAbs hnorm; simpa [Int.natAbs_mul] using this.symm
        have hd : a.norm.natAbs ∣ 5 := ⟨b.norm.natAbs, this.symm⟩
        rcases (Nat.prime_five.eq_one_or_self_of_dvd _ hd) with h1 | h5'
        · left; omega
        · right; rw [h5'] at this; omega
      have unit_of_norm_one : ∀ z : GaussianInt, z.norm = 1 → IsUnit z := by
        intro z hz
        exact isUnit_iff_exists_inv.mpr ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, hz]; rfl⟩
      exact hcases.elim (Or.inl ∘ unit_of_norm_one a) (Or.inr ∘ unit_of_norm_one b)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- `2 + i` does not divide `2 - i` in `GaussianInt`. -/
theorem two_add_I_not_dvd_two_sub_I :
    ¬ ((⟨2, 1⟩ : GaussianInt) ∣ (⟨2, -1⟩ : GaussianInt)) := by
  rintro ⟨w, hw⟩
  have hre : 2 = 2 * w.re + -w.im := by
    have := congrArg Zsqrtd.re hw; simpa [Zsqrtd.re_mul] using this
  have him : -1 = 2 * w.im + w.re := by
    have := congrArg Zsqrtd.im hw; simpa [Zsqrtd.im_mul] using this
  omega

/-- **Pairwise distinctness of all `H = 8s + 4` edge vectors** (and hence all
`H` unit directions, since they all share the exact norm `5^s √2`). -/
@[main_result, folklore]
theorem edgeVec_injective (s : ℕ) : Function.Injective (edgeVec s) := by
  rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ heq
  unfold edgeVec baseEdge at heq
  have h11_ne : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
  have hI_ne : (⟨0, 1⟩ : GaussianInt) ≠ 0 := by decide
  have h21_ne : (⟨2, 1⟩ : GaussianInt) ≠ 0 := by decide
  have h2m1_ne : (⟨2, -1⟩ : GaussianInt) ≠ 0 := by decide
  have hcancel : (⟨0, 1⟩ : GaussianInt) ^ q₁.val *
      (⟨2, 1⟩ : GaussianInt) ^ j₁.val * (⟨2, -1⟩ : GaussianInt) ^ (2 * s - j₁.val) =
      (⟨0, 1⟩ : GaussianInt) ^ q₂.val *
      (⟨2, 1⟩ : GaussianInt) ^ j₂.val * (⟨2, -1⟩ : GaussianInt) ^ (2 * s - j₂.val) := by
    apply mul_left_cancel₀ h11_ne
    linear_combination heq
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := by
      have : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h); omega
    have hcontra : ∀ (a b : Fin (2 * s + 1)) (qa qb : Fin 4), a.val < b.val →
        (⟨0, 1⟩ : GaussianInt) ^ qa.val * (⟨2, 1⟩ : GaussianInt) ^ a.val *
          (⟨2, -1⟩ : GaussianInt) ^ (2 * s - a.val) =
        (⟨0, 1⟩ : GaussianInt) ^ qb.val * (⟨2, 1⟩ : GaussianInt) ^ b.val *
          (⟨2, -1⟩ : GaussianInt) ^ (2 * s - b.val) → False := by
      intro a b qa qb hab h
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have h1 : (⟨2, 1⟩ : GaussianInt) ^ b.val =
          (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, 1⟩ : GaussianInt) ^ d := by
        rw [← pow_add]; congr 1; omega
      have h2 : (⟨2, -1⟩ : GaussianInt) ^ (2 * s - a.val) =
          (⟨2, -1⟩ : GaussianInt) ^ (2 * s - b.val) * (⟨2, -1⟩ : GaussianInt) ^ d := by
        rw [← pow_add]; congr 1; have := b.isLt; omega
      rw [h1, h2] at h
      have hred : (⟨0, 1⟩ : GaussianInt) ^ qa.val * (⟨2, -1⟩ : GaussianInt) ^ d =
          (⟨0, 1⟩ : GaussianInt) ^ qb.val * (⟨2, 1⟩ : GaussianInt) ^ d := by
        apply mul_left_cancel₀ (a := (⟨2, 1⟩ : GaussianInt) ^ a.val *
          (⟨2, -1⟩ : GaussianInt) ^ (2 * s - b.val))
          (mul_ne_zero (pow_ne_zero _ h21_ne) (pow_ne_zero _ h2m1_ne))
        linear_combination h
      have hdvd : (⟨2, 1⟩ : GaussianInt) ∣
          (⟨0, 1⟩ : GaussianInt) ^ qa.val * (⟨2, -1⟩ : GaussianInt) ^ d := by
        refine ⟨(⟨0, 1⟩ : GaussianInt) ^ qb.val * (⟨2, 1⟩ : GaussianInt) ^ (d - 1), ?_⟩
        rw [hred]
        have : (⟨2, 1⟩ : GaussianInt) ^ d =
            (⟨2, 1⟩ : GaussianInt) * (⟨2, 1⟩ : GaussianInt) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        rw [this]; ring
      have hdvd_pow : (⟨2, 1⟩ : GaussianInt) ∣ (⟨2, -1⟩ : GaussianInt) ^ d := by
        rcases two_add_I_prime.dvd_or_dvd hdvd with hI | hp
        · exfalso
          obtain ⟨w, hw⟩ := two_add_I_prime.dvd_of_dvd_pow hI
          have hn := congrArg Zsqrtd.norm hw
          have h1 : (⟨0, 1⟩ : GaussianInt).norm = 1 := by decide
          have h5 : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide
          rw [Zsqrtd.norm_mul, h1, h5] at hn
          omega
        · exact hp
      exact two_add_I_not_dvd_two_sub_I (two_add_I_prime.dvd_of_dvd_pow hdvd_pow)
    rcases hlt_or with h | h
    · exact hcontra j₁ j₂ q₁ q₂ h hcancel
    · exact hcontra j₂ j₁ q₂ q₁ h hcancel.symm
  subst hj_eq
  have hI_eq : (⟨0, 1⟩ : GaussianInt) ^ q₁.val = (⟨0, 1⟩ : GaussianInt) ^ q₂.val := by
    apply mul_right_cancel₀ (b := (⟨2, 1⟩ : GaussianInt) ^ j₁.val *
      (⟨2, -1⟩ : GaussianInt) ^ (2 * s - j₁.val))
      (mul_ne_zero (pow_ne_zero _ h21_ne) (pow_ne_zero _ h2m1_ne))
    linear_combination hcancel
  have hq_eq : q₁ = q₂ := by
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | (exfalso; revert hI_eq; decide)
  exact Prod.ext hq_eq rfl

/-! ### Pell recurrence `(X, Y) ↦ (3X + 4Y, 2X + 3Y)` -/

/-- Pell solution sequence starting from `(1, 0)`. -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (3 * (pell k).1 + 4 * (pell k).2, 2 * (pell k).1 + 3 * (pell k).2)

/-- Every iterate satisfies the Pell equation `X_k² - 2 Y_k² = 1`. -/
@[folklore]
theorem pell_eq (k : ℕ) : (pell k).1 ^ 2 - 2 * (pell k).2 ^ 2 = 1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    simp only [pell]
    nlinarith

/-- Positivity bounds: `1 ≤ X_k` and `0 ≤ Y_k` (and `1 ≤ Y_k` for `k ≥ 1`). -/
theorem pell_bounds (k : ℕ) : 1 ≤ (pell k).1 ∧ 0 ≤ (pell k).2 ∧ (1 ≤ k → 1 ≤ (pell k).2) := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    simp only [pell]
    exact ⟨by omega, by omega, fun _ ↦ by omega⟩

/-- Growth factor bounds: `3 X_k ≤ X_{k+1} ≤ 7 X_k`. -/
@[folklore]
theorem pell_growth (k : ℕ) :
    3 * (pell k).1 ≤ (pell (k + 1)).1 ∧ (pell (k + 1)).1 ≤ 7 * (pell k).1 := by
  obtain ⟨hX, hY, _⟩ := pell_bounds k
  have heq := pell_eq k
  have hY_le_X : (pell k).2 ≤ (pell k).1 := by nlinarith
  simp only [pell]
  omega

/-- Exponential lower bound `3^k ≤ X_k`, guaranteeing `X_k` exceeds any threshold. -/
theorem pell_X_ge_three_pow (k : ℕ) : (3 : ℤ) ^ k ≤ (pell k).1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    have hg := (pell_growth k).1
    rw [pow_succ']
    omega

/-- Exact algebraic rounding identity:
`κ Y_k √2 = κ X_k - κ / (X_k + Y_k √2)`. -/
@[main_result, folklore]
theorem pell_scaled_sqrt2_eq (k : ℕ) (κ : ℝ) :
    κ * ((pell k).2 : ℝ) * Real.sqrt 2 =
      κ * ((pell k).1 : ℝ) - κ / (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2) := by
  obtain ⟨hX, hY, _⟩ := pell_bounds k
  have hXr : (1 : ℝ) ≤ (pell k).1 := by exact_mod_cast hX
  have hYr : (0 : ℝ) ≤ (pell k).2 := by exact_mod_cast hY
  have hden : 0 < ((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2 := by positivity
  have hp : ((pell k).1 : ℝ) ^ 2 - 2 * ((pell k).2 : ℝ) ^ 2 = 1 := by
    exact_mod_cast pell_eq k
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hden.ne']
  have hid : κ * ((pell k).1 : ℝ) * (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2) - κ -
      κ * ((pell k).2 : ℝ) * Real.sqrt 2 * (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2) =
      κ * (((pell k).1 : ℝ) ^ 2 - (pell k).2 ^ 2 * Real.sqrt 2 ^ 2 - 1) := by ring
  rw [hsq2] at hid
  have hzero : ((pell k).1 : ℝ) ^ 2 - ((pell k).2 : ℝ) ^ 2 * 2 - 1 = 0 := by linarith
  linarith [show κ * (((pell k).1 : ℝ) ^ 2 - ((pell k).2 : ℝ) ^ 2 * 2 - 1) = 0 by
    rw [hzero, mul_zero]]

/-- **D-10 Pell-scaled equilateral lattice polygon sharpness**:
For any `s, p : ℕ` and `0 < η < 1`, setting `H = 8s + 4` and `κ = 5^s 2^p`:
there exists a first Pell index `k ≥ 1` with `X_k > κ / η` such that:
1. `X_k ≤ 7 * max 1 (κ / η)` (hence coordinate bit height is `O(s + p + log(1/η))`).
2. Scaling all `H` distinct equal-length edges by `Y_k ≥ 1` yields a closed
   equilateral lattice edge system whose every edge loses strictly more than
   `1 - η` lower units under `2^p`-scaled flooring (hence every edge is nonexact,
   `j(P) = H`).
3. The total half-perimeter floor loss strictly exceeds `(1 - η) H / (2 · 2^p)`. -/
@[main_result, folklore]
theorem pell_polygon_floor_sharpness (s p : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let H : ℕ := 8 * s + 4
    let κ : ℝ := (5 : ℝ) ^ s * (2 : ℝ) ^ p
    ∃ k : ℕ, 1 ≤ k ∧
      κ / η < ((pell k).1 : ℝ) ∧
      ((pell k).1 : ℝ) ≤ 7 * max 1 (κ / η) ∧
      (∀ idx : Fin 4 × Fin (2 * s + 1),
        let len := ((pell k).2 : ℝ) *
          Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2)
        1 - η < Int.fract ((2 : ℝ) ^ p * len) ∧
        ⌊(2 : ℝ) ^ p * len⌋ ^ 2 < ((2 : ℝ) ^ p * len) ^ 2) ∧
      (1 - η) * (H : ℝ) / (2 * (2 : ℝ) ^ p) <
        (∑ idx : Fin 4 × Fin (2 * s + 1),
          ((pell k).2 : ℝ) *
            Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2)) / 2 -
        (∑ idx : Fin 4 × Fin (2 * s + 1),
          (⌊(2 : ℝ) ^ p * (((pell k).2 : ℝ) *
            Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2))⌋ : ℝ)) /
          (2 * (2 : ℝ) ^ p) := by
  dsimp only
  set κ : ℝ := (5 : ℝ) ^ s * (2 : ℝ) ^ p
  have hκ_ge1 : 1 ≤ κ := by
    have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    nlinarith
  have hthr_gt1 : 1 < κ / η := by
    rw [one_lt_div hη0]; linarith
  have hexists : ∃ k : ℕ, κ / η < ((pell k).1 : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (κ / η)
    refine ⟨k, hk.trans_le ?_⟩
    have h3 : k ≤ 3 ^ k := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by
      clear hk
      induction k with
      | zero => norm_num
      | succ k ih =>
        have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        rw [pow_succ']; omega) |>.le
    have h3r : (k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast h3
    have hX := pell_X_ge_three_pow k
    have hXr : (3 : ℝ) ^ k ≤ ((pell k).1 : ℝ) := by exact_mod_cast hX
    exact h3r.trans hXr
  classical
  let k := Nat.find hexists
  have hk_spec : κ / η < ((pell k).1 : ℝ) := Nat.find_spec hexists
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hk_spec
    simp [pell] at hk_spec
    linarith
  have hk_le : ((pell k).1 : ℝ) ≤ 7 * max 1 (κ / η) := by
    have hprev : ((pell (k - 1)).1 : ℝ) ≤ κ / η :=
      le_of_not_gt (Nat.find_min hexists (by omega : k - 1 < k))
    have hg := (pell_growth (k - 1)).2
    have hgr : ((pell k).1 : ℝ) ≤ 7 * ((pell (k - 1)).1 : ℝ) := by
      have : pell ((k - 1) + 1) = pell k := by congr 1; omega
      rw [this] at hg
      exact_mod_cast hg
    have hmax : κ / η ≤ max 1 (κ / η) := le_max_right _ _
    linarith
  have hloss : 0 < κ / (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2) ∧
      κ / (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2) < η := by
    obtain ⟨hX, hY, _⟩ := pell_bounds k
    have hYr : (0 : ℝ) ≤ (pell k).2 := by exact_mod_cast hY
    have hden_ge : ((pell k).1 : ℝ) ≤ ((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have hden_pos : 0 < ((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2 := by
      linarith [show (0 : ℝ) < κ / η by positivity]
    refine ⟨div_pos (by positivity) hden_pos, ?_⟩
    rw [div_lt_iff₀ hden_pos]
    have : κ < η * ((pell k).1 : ℝ) := by
      have := (div_lt_iff₀ hη0).mp hk_spec; linarith
    nlinarith
  have hedge_info : ∀ idx : Fin 4 × Fin (2 * s + 1),
      let len := ((pell k).2 : ℝ) *
        Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2)
      1 - η < Int.fract ((2 : ℝ) ^ p * len) ∧
      ⌊(2 : ℝ) ^ p * len⌋ ^ 2 < ((2 : ℝ) ^ p * len) ^ 2 := by
    intro idx
    dsimp only
    rw [edgeVec_length]
    have hscale : (2 : ℝ) ^ p * (((pell k).2 : ℝ) * ((5 : ℝ) ^ s * Real.sqrt 2)) =
        κ * ((pell k).2 : ℝ) * Real.sqrt 2 := by unfold κ; ring
    rw [hscale, pell_scaled_sqrt2_eq k κ]
    set err := κ / (((pell k).1 : ℝ) + ((pell k).2 : ℝ) * Real.sqrt 2)
    have hκX_int : κ * ((pell k).1 : ℝ) = ((5 ^ s * 2 ^ p * (pell k).1 : ℤ) : ℝ) := by
      unfold κ; push_cast; ring
    have hfl : ⌊κ * ((pell k).1 : ℝ) - err⌋ = 5 ^ s * 2 ^ p * (pell k).1 - 1 := by
      rw [hκX_int]
      apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith [hloss.1, hloss.2]
    have hfract : Int.fract (κ * ((pell k).1 : ℝ) - err) = 1 - err := by
      unfold Int.fract
      rw [hfl, hκX_int]; push_cast; ring
    refine ⟨by rw [hfract]; linarith [hloss.2], ?_⟩
    rw [hfl]
    have hval_gt : ((5 ^ s * 2 ^ p * (pell k).1 - 1 : ℤ) : ℝ) <
        κ * ((pell k).1 : ℝ) - err := by
      rw [hκX_int]; push_cast; linarith [hloss.2]
    have hfl_nn : (0 : ℝ) ≤ ((5 ^ s * 2 ^ p * (pell k).1 - 1 : ℤ) : ℝ) := by
      have hX1 : (1 : ℤ) ≤ (pell k).1 := (pell_bounds k).1
      have h5 : (1 : ℤ) ≤ 5 ^ s := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℤ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
      have h52 : (1 : ℤ) ≤ 5 ^ s * 2 ^ p := one_le_mul_of_one_le_of_one_le h5 h2
      have hprod : (1 : ℤ) ≤ 5 ^ s * 2 ^ p * (pell k).1 :=
        one_le_mul_of_one_le_of_one_le h52 hX1
      exact_mod_cast (by omega : 0 ≤ 5 ^ s * 2 ^ p * (pell k).1 - 1)
    nlinarith
  refine ⟨k, hk_pos, hk_spec, hk_le, hedge_info, ?_⟩
  have hdiff : (∑ idx : Fin 4 × Fin (2 * s + 1),
        ((pell k).2 : ℝ) *
          Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2)) / 2 -
      (∑ idx : Fin 4 × Fin (2 * s + 1),
        (⌊(2 : ℝ) ^ p * (((pell k).2 : ℝ) *
          Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2))⌋ : ℝ)) /
        (2 * (2 : ℝ) ^ p) =
      (∑ idx : Fin 4 × Fin (2 * s + 1),
        Int.fract ((2 : ℝ) ^ p * (((pell k).2 : ℝ) *
          Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2)))) /
        (2 * (2 : ℝ) ^ p) := by
    simp_rw [Int.fract]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    rw [← Finset.mul_sum]
    ring
  rw [hdiff]
  apply div_lt_div_of_pos_right _ (by positivity)
  calc
    (1 - η) * ((8 * s + 4 : ℕ) : ℝ)
      = ∑ _idx : Fin 4 × Fin (2 * s + 1), (1 - η) := by
        simp; ring
    _ < ∑ idx : Fin 4 × Fin (2 * s + 1),
        Int.fract ((2 : ℝ) ^ p * (((pell k).2 : ℝ) *
          Real.sqrt (((edgeVec s idx).re : ℝ) ^ 2 + ((edgeVec s idx).im : ℝ) ^ 2))) := by
        apply Finset.sum_lt_sum_of_nonempty
          ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
        intro idx _
        exact (hedge_info idx).1

end OptimizationDynamics.MeanWidth.PellSharpness
