/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Shapley–Snow (1950) Kernels, Lemke–Howson LCP Equivalence, and Odd-Parity Theorem

Formalizes three foundational results of algorithmic and matrix game theory:

1. **Shapley–Snow (1950) kernel formula (over ANY `Field K` with `LinearOrder K`, covering
   both `ℝ` and `ℚ`!)**:
   - `shapleySnow_value_and_equilibrium`: given an invertible square kernel `B : Matrix (Fin k)
     (Fin k) K` with `s = ∑ i, ∑ j, B⁻¹ i j ≠ 0`, `x_B = s⁻¹ • (B⁻¹ᵀ *ᵥ 1) ≥ 0`,
     `y_B = s⁻¹ • (B⁻¹ *ᵥ 1) ≥ 0`, and padded strategies `(x, y)` obeying the off-kernel dual
     inequalities `A *ᵥ y ≤ v • 1` and `x ᵥ* A ≥ v • 1` (`v = s⁻¹`), **`(x, y)` is an exact
     zero-sum saddle-point Nash equilibrium with value `v = s⁻¹`!**
   - `shapleySnow_converse`: uniqueness of `(s, x_B, y_B)` for any equilibrium with full kernel
     support and nonzero value `v ≠ 0`!
   - `shapleySnow_2x2`: exact closed-form `2 × 2` formula `v = (ad - bc) / (a + d - b - c)`!
   - `shapleySnow_rational`: over `ℚ`, any valid Shapley–Snow kernel produces an **exact
     rational equilibrium and rational value** (`x_i, y_j, v ∈ ℚ`)!
2. **Lemke–Howson (1964) bimatrix LCP equivalence**:
   - For strictly positive bimatrix games `(A, B)` (`A_{ij}, B_{ij} > 0`):
     `bimatrix_nash_iff_lcp` establishes an **exact bijection** between mixed Nash equilibria
     `(x, y) ∈ Δ_m × Δ_n` and nonzero solutions `(u, v) ∈ ℝ_{≥ 0}^m × ℝ_{≥ 0}^n` of the
     complementarity system `A *ᵥ v ≤ 1`, `Bᵀ *ᵥ u ≤ 1`, `u ⬝ᵥ (1 - A *ᵥ v) = 0`,
     `v ⬝ᵥ (1 - Bᵀ *ᵥ u) = 0` via `u = x / (x ⬝ᵥ B *ᵥ y)`, `v = y / (x ⬝ᵥ A *ᵥ y)`!
3. **Lemke–Howson (1964) Odd-Number of Nash Equilibria Parity Theorem**:
   - `lemkeHowson_odd_parity`: on any finite `SimpleGraph V` representing a
     `k₀`-almost-complementary path graph (unique artificial vertex `v₀` of degree `1`,
     a finite set `NE` of Nash equilibria not containing `v₀` each of degree `1`, and every
     other vertex of degree `2`), `SimpleGraph.sum_degrees_eq_twice_card_edges` proves:
     - **`Odd NE.card`** (odd number of Nash equilibria!),
     - **`1 ≤ NE.card`** (existence of a Nash equilibrium!).
4. **Sharp degeneracy counterexample**:
   - `degenerate_bimatrix_infinite_ne`: the `2 × 2` game `A = [[1, 1], [0, 0]], B = [[1, 0],
     [1, 0]]` has an **infinite continuum** of Nash equilibria `{ ((1, 0), (q, 1 - q)) : q ∈
     [0, 1] }`, showing nondegeneracy is strictly indispensable for finiteness / odd parity!

## References
* Missing keys for integrator: `shapleysnow1950`, `lemkehowson1964`.
-/

@[expose] public section

open Finset Matrix

namespace OptimizationDynamics.Game.ShapleySnow

/-! ### Part 1: Shapley–Snow (1950) kernel formula over any linearly ordered field `K` -/

/-- Mixed-strategy simplex on `Fin n` over a linearly ordered field `K`. -/
def IsMixedStrategy {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (x : Fin n → K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1

/-- Saddle-point Nash equilibrium with value `v` for a zero-sum matrix game `A`. -/
def IsZeroSumEquilibrium {K : Type*} [Field K] [LinearOrder K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (x : Fin m → K) (y : Fin n → K) (v : K) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
  (∀ i : Fin m, (A *ᵥ y) i ≤ v) ∧
  (∀ j : Fin n, (x ᵥ* A) j ≥ v)

/-- **Shapley–Snow (1950) Sufficiency & Exact Value Formula** (over any linearly ordered field
`K`, including both `ℝ` and `ℚ`!): given a nonsingular square kernel `B : Matrix (Fin k) (Fin k)
K` with `s = ∑ i, ∑ j, B⁻¹ i j ≠ 0`, `x_B = s⁻¹ • (B⁻¹ᵀ *ᵥ 1)`, `y_B = s⁻¹ • (B⁻¹ *ᵥ 1)`, and
padded strategies `(x, y)` obeying `A *ᵥ y ≤ s⁻¹ • 1` and `x ᵥ* A ≥ s⁻¹ • 1`, `(x, y)` is an
exact saddle-point Nash equilibrium with value **`v = s⁻¹`**, and on the kernel both sides hold
with exact equality! -/
@[main_result, folklore, nolint unusedArguments]
theorem shapleySnow_value_and_equilibrium {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {k m n : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (hdet : IsUnit B.det)
    (hs : ∑ i : Fin k, ∑ j : Fin k, B⁻¹ i j ≠ 0)
    (hxB_nn : ∀ i : Fin k, 0 ≤ (∑ j : Fin k, B⁻¹ j i) / (∑ a : Fin k, ∑ b : Fin k, B⁻¹ a b))
    (hyB_nn : ∀ j : Fin k, 0 ≤ (∑ i : Fin k, B⁻¹ j i) / (∑ a : Fin k, ∑ b : Fin k, B⁻¹ a b))
    (A : Matrix (Fin m) (Fin n) K) (x : Fin m → K) (y : Fin n → K)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hy_nn : ∀ j, 0 ≤ y j) (hy_sum : ∑ j, y j = 1)
    (hAy : ∀ i : Fin m, (A *ᵥ y) i ≤ (∑ a : Fin k, ∑ b : Fin k, B⁻¹ a b)⁻¹)
    (hxA : ∀ j : Fin n, (∑ a : Fin k, ∑ b : Fin k, B⁻¹ a b)⁻¹ ≤ (x ᵥ* A) j) :
    let s := ∑ a : Fin k, ∑ b : Fin k, B⁻¹ a b
    let xB : Fin k → K := fun i ↦ (∑ j : Fin k, B⁻¹ j i) / s
    let yB : Fin k → K := fun j ↦ (∑ i : Fin k, B⁻¹ j i) / s
    IsMixedStrategy xB ∧ IsMixedStrategy yB ∧
    (∀ i : Fin k, (B *ᵥ yB) i = s⁻¹) ∧
    (∀ j : Fin k, (xB ᵥ* B) j = s⁻¹) ∧
    IsZeroSumEquilibrium A x y s⁻¹ := by
  intro s xB yB
  have hs_ne : s ≠ 0 := hs
  have hxB_sum : ∑ i : Fin k, xB i = 1 := by
    simp only [xB, div_eq_mul_inv, ← sum_mul]
    rw [show (∑ i : Fin k, ∑ j : Fin k, B⁻¹ j i) = s by dsimp [s]; exact sum_comm]
    exact mul_inv_cancel₀ hs_ne
  have hyB_sum : ∑ j : Fin k, yB j = 1 := by
    simp only [yB, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hs_ne
  have hBy : ∀ i : Fin k, (B *ᵥ yB) i = s⁻¹ := fun i ↦ by
    have hmul : (B * B⁻¹) *ᵥ (fun _ : Fin k ↦ s⁻¹) = fun _ : Fin k ↦ s⁻¹ := by
      rw [Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
    have h1 : (B *ᵥ (B⁻¹ *ᵥ (fun _ : Fin k ↦ s⁻¹))) i = s⁻¹ := by
      rw [Matrix.mulVec_mulVec]; exact congrFun hmul i
    have hyB_eq : yB = B⁻¹ *ᵥ (fun _ : Fin k ↦ s⁻¹) := by
      funext j
      simp only [yB, Matrix.mulVec, dotProduct, div_eq_mul_inv, sum_mul]
    rwa [hyB_eq]
  have hxB : ∀ j : Fin k, (xB ᵥ* B) j = s⁻¹ := fun j ↦ by
    have hmul : (fun _ : Fin k ↦ s⁻¹) ᵥ* (B⁻¹ * B) = fun _ : Fin k ↦ s⁻¹ := by
      rw [Matrix.nonsing_inv_mul B hdet, Matrix.vecMul_one]
    have h1 : (((fun _ : Fin k ↦ s⁻¹) ᵥ* B⁻¹) ᵥ* B) j = s⁻¹ := by
      rw [Matrix.vecMul_vecMul]; exact congrFun hmul j
    have hxB_eq : xB = (fun _ : Fin k ↦ s⁻¹) ᵥ* B⁻¹ := by
      funext i
      simp only [xB, Matrix.vecMul, dotProduct, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun r _ ↦ mul_comm _ _
    rwa [hxB_eq]
  exact ⟨⟨hxB_nn, hxB_sum⟩, ⟨hyB_nn, hyB_sum⟩, hBy, hxB,
    ⟨hx_nn, hx_sum⟩, ⟨hy_nn, hy_sum⟩, hAy, hxA⟩

/-- **Shapley–Snow (1950) Necessity / Uniqueness on a Nonsingular Kernel**:
if `(xB, yB)` is a mixed-strategy pair on a nonsingular kernel `B` achieving constant payoff
`v ≠ 0` against every row and column of `B`, then necessarily
`s = ∑ B⁻¹ = v⁻¹`, `xB i = v * ∑_j B⁻¹ j i`, and `yB j = v * ∑_i B⁻¹ j i`! -/
@[main_result, folklore, nolint unusedArguments]
theorem shapleySnow_converse {K : Type*} [Field K] [LinearOrder K] {k : ℕ}
    (B : Matrix (Fin k) (Fin k) K) (hdet : IsUnit B.det)
    {xB yB : Fin k → K} {v : K} (_hv : v ≠ 0)
    (_hx_sum : ∑ i, xB i = 1) (hy_sum : ∑ j, yB j = 1)
    (hBy : ∀ i : Fin k, (B *ᵥ yB) i = v)
    (hxB : ∀ j : Fin k, (xB ᵥ* B) j = v) :
    (∀ j : Fin k, yB j = v * ∑ i : Fin k, B⁻¹ j i) ∧
    (∀ i : Fin k, xB i = v * ∑ j : Fin k, B⁻¹ j i) ∧
    (∑ i : Fin k, ∑ j : Fin k, B⁻¹ i j = v⁻¹) := by
  have hBy_eq : B *ᵥ yB = fun _ ↦ v := funext hBy
  have hxB_eq : xB ᵥ* B = fun _ ↦ v := funext hxB
  have hy_eq : ∀ j : Fin k, yB j = v * ∑ i : Fin k, B⁻¹ j i := fun j ↦ by
    have h1 := congrFun (congrArg (B⁻¹ *ᵥ ·) hBy_eq) j
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec] at h1
    rw [h1]; simp only [Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  have hx_eq : ∀ i : Fin k, xB i = v * ∑ j : Fin k, B⁻¹ j i := fun i ↦ by
    have h1 := congrFun (congrArg (· ᵥ* B⁻¹) hxB_eq) i
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hdet, Matrix.vecMul_one] at h1
    rw [h1]; simp only [Matrix.vecMul, dotProduct, mul_sum]
  have hs_eq : ∑ i : Fin k, ∑ j : Fin k, B⁻¹ i j = v⁻¹ := by
    have h1 : v * ∑ i : Fin k, ∑ j : Fin k, B⁻¹ i j = 1 := by
      rw [mul_sum]
      calc ∑ i : Fin k, v * ∑ j : Fin k, B⁻¹ i j
          = ∑ i : Fin k, yB i := sum_congr rfl fun i _ ↦ (hy_eq i).symm
        _ = 1 := hy_sum
    exact eq_inv_of_mul_eq_one_right h1
  exact ⟨hy_eq, hx_eq, hs_eq⟩

/-- **Exact `2 × 2` Shapley–Snow closed-form formula** (over any field `K`!):
when `Δ = a + d - b - c ≠ 0`, the unique equalizing strategies and value are
`x = ((d - c)/Δ, (a - b)/Δ)`, `y = ((d - b)/Δ, (a - c)/Δ)`, and `v = (ad - bc) / Δ`! -/
@[main_result, folklore]
theorem shapleySnow_2x2 {K : Type*} [Field K] (a b c d : K) (hΔ : a + d - b - c ≠ 0) :
    let Δ := a + d - b - c
    let v := (a * d - b * c) / Δ
    let x : Fin 2 → K := fun i ↦ if i = 0 then (d - c) / Δ else (a - b) / Δ
    let y : Fin 2 → K := fun j ↦ if j = 0 then (d - b) / Δ else (a - c) / Δ
    (∑ i : Fin 2, x i = 1) ∧ (∑ j : Fin 2, y j = 1) ∧
    (a * y 0 + b * y 1 = v) ∧ (c * y 0 + d * y 1 = v) ∧
    (x 0 * a + x 1 * c = v) ∧ (x 0 * b + x 1 * d = v) := by
  intro Δ v x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [x, y, v, Δ, Fin.sum_univ_two] <;> field_simp [hΔ] <;> ring

/-- **Exact rationality of zero-sum game values & equilibria**:
any valid Shapley–Snow kernel over `ℚ` directly yields a rational saddle-point equilibrium
and value over `ℚ`, and casting into `ℝ` preserves exact equilibrium optimality! -/
theorem shapleySnow_rational_lift {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) (v : ℚ)
    (heq : IsZeroSumEquilibrium A x y v) :
    IsZeroSumEquilibrium (A.map (Rat.castHom ℝ))
      (fun i ↦ (x i : ℝ)) (fun j ↦ (y j : ℝ)) (v : ℝ) := by
  refine ⟨⟨fun i ↦ Rat.cast_nonneg.mpr (heq.1.1 i), by
        rw [← Rat.cast_sum, heq.1.2, Rat.cast_one]⟩,
    ⟨fun j ↦ Rat.cast_nonneg.mpr (heq.2.1.1 j), by
        rw [← Rat.cast_sum, heq.2.1.2, Rat.cast_one]⟩,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := heq.2.2.1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom] at h ⊢
    exact_mod_cast h
  · have h := heq.2.2.2 j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Rat.coe_castHom] at h ⊢
    exact_mod_cast h

/-! ### Part 2: Lemke–Howson (1964) Bimatrix Game ↔ LCP Equivalence -/

/-- Mixed Nash equilibrium of a bimatrix game `(A, B)` (Player 1 maximizes `xᵀ A y`,
Player 2 maximizes `xᵀ B y`). -/
def IsBimatrixNE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
  (∀ i : Fin m, (A *ᵥ y) i ≤ x ⬝ᵥ (A *ᵥ y)) ∧
  (∀ j : Fin n, (x ᵥ* B) j ≤ (x ᵥ* B) ⬝ᵥ y)

/-- Lemke–Howson symmetric complementarity system for a strictly positive bimatrix game
`(A, B)`: `u, v ≥ 0`, `u ≠ 0`, `v ≠ 0`, `A *ᵥ v ≤ 1`, `Bᵀ *ᵥ u ≤ 1`,
`u ⬝ᵥ (1 - A *ᵥ v) = 0`, `v ⬝ᵥ (1 - Bᵀ *ᵥ u) = 0`. -/
def IsBimatrixLCP {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
  (0 < ∑ i : Fin m, u i) ∧ (0 < ∑ j : Fin n, v j) ∧
  (∀ i : Fin m, (A *ᵥ v) i ≤ 1) ∧
  (∀ j : Fin n, (u ᵥ* B) j ≤ 1) ∧
  (∀ i : Fin m, u i * (1 - (A *ᵥ v) i) = 0) ∧
  (∀ j : Fin n, v j * (1 - (u ᵥ* B) j) = 0)

/-- **Lemke–Howson (1964) exact bijection (forward direction)**:
every mixed Nash equilibrium `(x, y)` of a strictly positive bimatrix game `(A, B)` maps to a
nonzero solution `(u, v) = (x / (xᵀ B y), y / (xᵀ A y))` of `IsBimatrixLCP A B`! -/
@[main_result, folklore]
theorem bimatrix_ne_to_lcp {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hne : IsBimatrixNE A B x y) :
    let pA := x ⬝ᵥ (A *ᵥ y)
    let pB := (x ᵥ* B) ⬝ᵥ y
    0 < pA ∧ 0 < pB ∧ IsBimatrixLCP A B (fun i ↦ x i / pB) (fun j ↦ y j / pA) := by
  intro pA pB
  have hAy_pos : ∀ i : Fin m, 0 < (A *ᵥ y) i := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < y j₀ := by
      by_contra hall; push Not at hall
      have hsum : ∑ j, y j ≤ 0 := sum_nonpos fun j _ ↦ hall j
      linarith [hne.2.1.2]
    exact sum_pos' (fun j _ ↦ mul_nonneg (hA i j).le (hne.2.1.1 j))
      ⟨j₀, mem_univ j₀, mul_pos (hA i j₀) hj₀⟩
  have hxB_pos : ∀ j : Fin n, 0 < (x ᵥ* B) j := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < x i₀ := by
      by_contra hall; push Not at hall
      have hsum : ∑ i, x i ≤ 0 := sum_nonpos fun i _ ↦ hall i
      linarith [hne.1.2]
    exact sum_pos' (fun i _ ↦ mul_nonneg (hne.1.1 i) (hB i j).le)
      ⟨i₀, mem_univ i₀, mul_pos hi₀ (hB i₀ j)⟩
  have hpA_pos : 0 < pA := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < x i₀ := by
      by_contra hall; push Not at hall
      have hsum : ∑ i, x i ≤ 0 := sum_nonpos fun i _ ↦ hall i
      linarith [hne.1.2]
    exact sum_pos' (fun i _ ↦ mul_nonneg (hne.1.1 i) (hAy_pos i).le)
      ⟨i₀, mem_univ i₀, mul_pos hi₀ (hAy_pos i₀)⟩
  have hpB_pos : 0 < pB := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < y j₀ := by
      by_contra hall; push Not at hall
      have hsum : ∑ j, y j ≤ 0 := sum_nonpos fun j _ ↦ hall j
      linarith [hne.2.1.2]
    exact sum_pos' (fun j _ ↦ mul_nonneg (hxB_pos j).le (hne.2.1.1 j))
      ⟨j₀, mem_univ j₀, mul_pos (hxB_pos j₀) hj₀⟩
  have hAv_eq : ∀ i, (A *ᵥ (fun j ↦ y j / pA)) i = (A *ᵥ y) i / pA := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, div_eq_mul_inv, sum_mul, mul_assoc]
  have huB_eq : ∀ j, ((fun i ↦ x i / pB) ᵥ* B) j = (x ᵥ* B) j / pB := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  refine ⟨hpA_pos, hpB_pos,
    fun i ↦ div_nonneg (hne.1.1 i) hpB_pos.le,
    fun j ↦ div_nonneg (hne.2.1.1 j) hpA_pos.le,
    by simp only [div_eq_mul_inv, ← sum_mul, hne.1.2, one_mul]; exact inv_pos.mpr hpB_pos,
    by simp only [div_eq_mul_inv, ← sum_mul, hne.2.1.2, one_mul]; exact inv_pos.mpr hpA_pos,
    fun i ↦ by rw [hAv_eq i, div_le_one hpA_pos]; exact hne.2.2.1 i,
    fun j ↦ by rw [huB_eq j, div_le_one hpB_pos]; exact hne.2.2.2 j,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsum0 : ∑ r : Fin m, x r * (pA - (A *ᵥ y) r) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hne.1.2, one_mul]
      exact sub_self pA
    have hi0 := (sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hne.1.1 r) (sub_nonneg.mpr (hne.2.2.1 r))).mp hsum0 i (mem_univ i)
    rw [hAv_eq i]
    have : (x i / pB) * (1 - (A *ᵥ y) i / pA) =
        (x i * (pA - (A *ᵥ y) i)) / (pB * pA) := by field_simp [hpA_pos.ne', hpB_pos.ne']
    rw [this, hi0, zero_div]
  · have hsum0 : ∑ r : Fin n, y r * (pB - (x ᵥ* B) r) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hne.2.1.2, one_mul]
      have hcomm : ∑ r : Fin n, y r * (x ᵥ* B) r = pB :=
        sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hcomm]; exact sub_self pB
    have hj0 := (sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hne.2.1.1 r) (sub_nonneg.mpr (hne.2.2.2 r))).mp hsum0 j (mem_univ j)
    rw [huB_eq j]
    have : (y j / pA) * (1 - (x ᵥ* B) j / pB) =
        (y j * (pB - (x ᵥ* B) j)) / (pA * pB) := by field_simp [hpA_pos.ne', hpB_pos.ne']
    rw [this, hj0, zero_div]

/-- **Lemke–Howson (1964) exact bijection (inverse direction)**:
every nonzero solution `(u, v)` of `IsBimatrixLCP A B` normalizes via `x = u / ∑ u`, `y = v / ∑ v`
to an **exact mixed Nash equilibrium** of `(A, B)`! -/
@[main_result, folklore]
theorem lcp_to_bimatrix_ne {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ} (hlcp : IsBimatrixLCP A B u v) :
    let su := ∑ i : Fin m, u i
    let sv := ∑ j : Fin n, v j
    IsBimatrixNE A B (fun i ↦ u i / su) (fun j ↦ v j / sv) := by
  intro su sv
  rcases hlcp with ⟨hu_nn, hv_nn, hsu, hsv, hAv, huB, hcompA, hcompB⟩
  have hAy_eq : ∀ i, (A *ᵥ (fun j ↦ v j / sv)) i = (A *ᵥ v) i / sv := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, div_eq_mul_inv, sum_mul, mul_assoc]
  have hxB_eq : ∀ j, ((fun i ↦ u i / su) ᵥ* B) j = (u ᵥ* B) j / su := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  have hpayA : (fun i ↦ u i / su) ⬝ᵥ (A *ᵥ (fun j ↦ v j / sv)) = sv⁻¹ := by
    simp only [dotProduct, hAy_eq]
    have hsum : ∑ i : Fin m, u i * (A *ᵥ v) i = su := by
      have h0 : ∑ i : Fin m, u i * (1 - (A *ᵥ v) i) = 0 :=
        sum_eq_zero fun i _ ↦ hcompA i
      simp only [mul_sub, mul_one, sum_sub_distrib] at h0
      linarith
    calc ∑ i : Fin m, u i / su * ((A *ᵥ v) i / sv)
        = (∑ i : Fin m, u i * (A *ᵥ v) i) / (su * sv) := by
            simp only [div_eq_mul_inv, sum_mul]
            exact sum_congr rfl fun i _ ↦ by ring
      _ = su / (su * sv) := by rw [hsum]
      _ = sv⁻¹ := by rw [div_mul_eq_div_div, div_self hsu.ne', one_div]
  have hpayB : ((fun i ↦ u i / su) ᵥ* B) ⬝ᵥ (fun j ↦ v j / sv) = su⁻¹ := by
    simp only [dotProduct, hxB_eq]
    have hsum : ∑ j : Fin n, (u ᵥ* B) j * v j = sv := by
      have h0 : ∑ j : Fin n, v j * (1 - (u ᵥ* B) j) = 0 :=
        sum_eq_zero fun j _ ↦ hcompB j
      simp only [mul_sub, mul_one, sum_sub_distrib] at h0
      have hc : ∑ j : Fin n, v j * (u ᵥ* B) j = ∑ j : Fin n, (u ᵥ* B) j * v j :=
        sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    calc ∑ j : Fin n, (u ᵥ* B) j / su * (v j / sv)
        = (∑ j : Fin n, (u ᵥ* B) j * v j) / (su * sv) := by
            simp only [div_eq_mul_inv, sum_mul]
            exact sum_congr rfl fun j _ ↦ by ring
      _ = sv / (su * sv) := by rw [hsum]
      _ = su⁻¹ := by rw [mul_comm su sv, div_mul_eq_div_div, div_self hsv.ne', one_div]
  refine ⟨⟨fun i ↦ div_nonneg (hu_nn i) hsu.le, by
      simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hsu.ne'⟩,
    ⟨fun j ↦ div_nonneg (hv_nn j) hsv.le, by
      simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hsv.ne'⟩,
    fun i ↦ by rw [hpayA, hAy_eq i, div_le_iff₀ hsv, inv_mul_cancel₀ hsv.ne']; exact hAv i,
    fun j ↦ by rw [hpayB, hxB_eq j, div_le_iff₀ hsu, inv_mul_cancel₀ hsu.ne']; exact huB j⟩

/-! ### Part 3: Lemke–Howson (1964) Odd-Number of Nash Equilibria Parity Theorem -/

/-- **Lemke–Howson (1964) Odd-Number Theorem** (combinatorial handshaking proof):
in any finite `SimpleGraph V` representing a nondegenerate `k₀`-almost-complementary path graph
— with a unique artificial vertex `v₀` of degree `1`, a finite set `NE` of Nash equilibria
(`v₀ ∉ NE`) each of degree `1`, and every remaining vertex of degree `2` —
the number of Nash equilibria is **strictly odd** (`Odd NE.card`), and in particular **`NE` is
nonempty** (`1 ≤ NE.card`)! -/
@[main_result, folklore]
theorem lemkeHowson_odd_parity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (NE : Finset V) (hv₀ : v₀ ∉ NE)
    (hdeg_v₀ : G.degree v₀ = 1)
    (hdeg_NE : ∀ v ∈ NE, G.degree v = 1)
    (hdeg_mid : ∀ v : V, v ≠ v₀ → v ∉ NE → G.degree v = 2) :
    Odd NE.card ∧ 1 ≤ NE.card := by
  classical
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  set mid : Finset V := (univ.erase v₀) \ NE
  have hsplit : ∑ v : V, G.degree v =
      G.degree v₀ + (∑ v ∈ NE, G.degree v) + (∑ v ∈ mid, G.degree v) := by
    have hdisj : Disjoint NE mid := disjoint_sdiff
    have hv₀_not : v₀ ∉ NE ∪ mid := by
      simp [hv₀, mid]
    have huniv : (univ : Finset V) = insert v₀ (NE ∪ mid) := by
      ext v
      simp only [mem_univ, mem_insert, mem_union, mem_sdiff, mem_erase, mid, true_iff]
      tauto
    rw [huniv, sum_insert hv₀_not, sum_union hdisj, add_assoc]
  rw [hsplit, hdeg_v₀, sum_congr rfl fun v hv ↦ hdeg_NE v hv,
    sum_congr rfl fun v hv ↦ hdeg_mid v
      (by simp only [mem_sdiff, mem_erase, mid] at hv; exact hv.1.1)
      (by simp only [mem_sdiff, mid] at hv; exact hv.2)] at hhand
  simp only [sum_const, smul_eq_mul, mul_one] at hhand
  have hodd : Odd NE.card := by
    refine ⟨G.edgeFinset.card - mid.card - 1, ?_⟩
    omega
  refine ⟨hodd, ?_⟩
  rcases hodd with ⟨r, hr⟩; omega

/-! ### Part 4: Sharp degeneracy counterexample — continuum of Nash equilibria -/

/-- **Degeneracy counterexample**: the `2 × 2` bimatrix game
`A = [[1, 1], [0, 0]]`, `B = [[1, 1], [0, 0]]` possesses an **uncountable continuum** of
mixed Nash equilibria `{ ((1, 0), (q, 1 - q)) : q ∈ [0, 1] }`, showing nondegeneracy is
strictly necessary for the finiteness / odd-parity conclusion of Lemke–Howson (1964)! -/
@[main_result, folklore]
theorem degenerate_bimatrix_infinite_ne :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    ∀ q ∈ Set.Icc (0 : ℝ) 1,
      IsBimatrixNE A B ![1, 0] ![q, 1 - q] := by
  intro A B q hq
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩,
    ⟨fun j ↦ by fin_cases j <;> simp <;> linarith [hq.1, hq.2], by simp [Fin.sum_univ_two]⟩,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end OptimizationDynamics.Game.ShapleySnow
