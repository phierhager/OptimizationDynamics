/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import OptimizationDynamics.Geometry.MeanWidth.ApproximationBudget
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Rational `4N`-gon zonotope oracle (D-01) and collinear precision obstruction (D-03)

This module formalizes two results from `docs/research/mean_width_selection.md`:

1. **Rational `4N`-gon / zonotope `P_N` (D-01).** For every `N ≥ 1`, rotating the
   rational quarter-circle vertices `v_i = ((N² - i²)/(N² + i²), 2Ni/(N² + i²))`
   through all four quadrants gives a centrally symmetric `4N`-gon on the unit
   circle with half-edge generators `g_j = (v_{j+1} - v_j)/2` (`j < 2N`) and
   inradius factor `c_N = 2N²/(2N² + 1)`. Using purely algebraic cone and
   monotonicity arguments (zero trigonometry), we prove:
   * `∑_j |⟨u, g_j⟩| = max_k ⟨u, v_k⟩` (exact zonotope support identity),
   * `c_N ‖u‖ ≤ h_{P_N}(u) ≤ ‖u‖` for every `u ∈ ℝ²`,
   * `c_N B_2 ⊆ conv{v_k} ⊆ Z(g) ⊆ B_2`,
   * `c_N W(A) ≤ w_N(A) ≤ W(A)` for the directional price `w_N(A)` and any
     polygonal hull edge list (including degenerate segments counted twice).
2. **Dyadic collinear capacity-precision obstruction (D-03).** Using `m = 2N` and
   `a_j = -(g_j)_x`, for any common positive denominator `D` and quantum
   `Q = 2^{-p}`, the collinear family `x_i = (i (D - 1) Q, 0)` (`i = 1, …, n`)
   with rewards `(D - m + 1) Q` has exact directional geometry, exact dual gap
   `n (2N - 1) 2^{-p}`, and (for `N ≥ 2`) unique rounded minimizer `univ`,
   unique true minimizer `∅`, and true error `n (2N - 2) 2^{-p}`.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.MeanWidth.ZonotopeOracle

/-! ### Planar inner product, cross product, and squared norm -/

/-- Planar dot product on `ℝ × ℝ`. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar cross product (determinant) on `ℝ × ℝ`. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Planar squared Euclidean norm on `ℝ × ℝ`. -/
def normSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Planar Euclidean norm on `ℝ × ℝ`. -/
noncomputable def eucNorm (u : ℝ × ℝ) : ℝ := Real.sqrt (normSq u)

theorem normSq_nonneg (u : ℝ × ℝ) : 0 ≤ normSq u := by
  unfold normSq; positivity

theorem eucNorm_nonneg (u : ℝ × ℝ) : 0 ≤ eucNorm u :=
  Real.sqrt_nonneg _

theorem eucNorm_sq (u : ℝ × ℝ) : eucNorm u ^ 2 = normSq u :=
  Real.sq_sqrt (normSq_nonneg u)

theorem cauchy_schwarz_sq (u v : ℝ × ℝ) : dot u v ^ 2 ≤ normSq u * normSq v := by
  unfold dot normSq
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

theorem dot_le_eucNorm_mul (u v : ℝ × ℝ) : dot u v ≤ eucNorm u * eucNorm v := by
  have hsq : dot u v ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [mul_pow, eucNorm_sq, eucNorm_sq]
    exact cauchy_schwarz_sq u v
  have hnn : 0 ≤ eucNorm u * eucNorm v := mul_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v)
  nlinarith

/-! ### Rational `4N`-gon vertices and zonotope generators -/

/-- Quarter-turn rotation of a rational planar point by `q` right angles. -/
def rotQ (q : ℕ) (p : ℚ × ℚ) : ℚ × ℚ :=
  match q % 4 with
  | 0 => p
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | _ => (p.2, -p.1)

/-- Quarter-circle rational vertex `((N² - i²)/(N² + i²), 2Ni/(N² + i²))`. -/
def qVertexQ (N i : ℕ) : ℚ × ℚ :=
  let d : ℚ := (N : ℚ) ^ 2 + (i : ℚ) ^ 2
  (((N : ℚ) ^ 2 - (i : ℚ) ^ 2) / d, (2 * (N : ℚ) * (i : ℚ)) / d)

/-- The `k`-th vertex of the rational `4N`-gon `P_N` (extended periodically). -/
def vertexQ (N k : ℕ) : ℚ × ℚ :=
  rotQ (k / N) (qVertexQ N (k % N))

/-- The `j`-th rational half-edge generator `g_j = (v_{j+1} - v_j) / 2`. -/
def genQ (N j : ℕ) : ℚ × ℚ :=
  (((vertexQ N (j + 1)).1 - (vertexQ N j).1) / 2,
   ((vertexQ N (j + 1)).2 - (vertexQ N j).2) / 2)

/-- Real cast of a rational planar point. -/
def toReal (p : ℚ × ℚ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Real `k`-th vertex of `P_N`. -/
def vertexR (N k : ℕ) : ℝ × ℝ := toReal (vertexQ N k)

/-- Real `j`-th half-edge generator of `P_N`. -/
def genR (N j : ℕ) : ℝ × ℝ := toReal (genQ N j)

theorem qVertexQ_norm_sq {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (qVertexQ N i).1 ^ 2 + (qVertexQ N i).2 ^ 2 = 1 := by
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  unfold qVertexQ
  dsimp only
  have hd : (N : ℚ) ^ 2 + (i : ℚ) ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem rotQ_norm_sq (q : ℕ) (p : ℚ × ℚ) :
    (rotQ q p).1 ^ 2 + (rotQ q p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  unfold rotQ
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h] <;> ring

/-- Every vertex of `P_N` lies on the unit circle. -/
@[folklore]
theorem vertexQ_norm_sq {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (vertexQ N k).1 ^ 2 + (vertexQ N k).2 ^ 2 = 1 := by
  unfold vertexQ
  rw [rotQ_norm_sq, qVertexQ_norm_sq hN]

theorem vertexR_normSq {N : ℕ} (hN : 0 < N) (k : ℕ) :
    normSq (vertexR N k) = 1 := by
  have h : ((vertexQ N k).1 : ℝ) ^ 2 + ((vertexQ N k).2 : ℝ) ^ 2 = 1 := by
    exact_mod_cast vertexQ_norm_sq hN k
  exact h

theorem rotQ_add_two (q : ℕ) (p : ℚ × ℚ) :
    rotQ (q + 2) p = (-(rotQ q p).1, -(rotQ q p).2) := by
  unfold rotQ
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have : (q + 2) % 4 = 2 := by omega
    simp [h, this]
  · have : (q + 2) % 4 = 3 := by omega
    simp [h, this]
  · have : (q + 2) % 4 = 0 := by omega
    simp [h, this]
  · have : (q + 2) % 4 = 1 := by omega
    simp [h, this]

/-- Central symmetry: `v_{k + 2N} = -v_k`. -/
@[folklore]
theorem vertexQ_add_two_mul {N : ℕ} (hN : 0 < N) (k : ℕ) :
    vertexQ N (k + 2 * N) = (-(vertexQ N k).1, -(vertexQ N k).2) := by
  unfold vertexQ
  rw [Nat.add_mul_div_right k 2 hN, Nat.add_mul_mod_self_right k 2 N, rotQ_add_two]

private theorem vertexQ_second_quad {N t : ℕ} (hN : 0 < N) (hlo : N ≤ t) (hhi : t < 2 * N) :
    vertexQ N t = (-(qVertexQ N (t - N)).2, (qVertexQ N (t - N)).1) := by
  unfold vertexQ
  have hsub : t - N < N := by omega
  have hdiv : t / N = 1 := by
    rw [show t = (t - N) + 1 * N by omega, Nat.add_mul_div_right _ 1 hN,
      Nat.div_eq_of_lt hsub, zero_add]
  have hmod : t % N = t - N := by
    have ht : t = N + (t - N) := by omega
    conv_lhs => rw [ht]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
  rw [hdiv, hmod]; rfl

theorem vertexQ_zero {N : ℕ} (hN : 0 < N) : vertexQ N 0 = (1, 0) := by
  have hNp : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [vertexQ, rotQ, qVertexQ, hNp]

theorem vertexQ_two_mul {N : ℕ} (hN : 0 < N) : vertexQ N (2 * N) = (-1, 0) := by
  have h := vertexQ_add_two_mul hN 0
  rw [zero_add, vertexQ_zero hN] at h
  exact h

theorem vertexQ_succ_eq_qVertexQ {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    vertexQ N i = qVertexQ N i ∧ vertexQ N (i + 1) = qVertexQ N (i + 1) := by
  have hdiv : i / N = 0 := Nat.div_eq_of_lt hi
  have hmod : i % N = i := Nat.mod_eq_of_lt hi
  refine ⟨by simp [vertexQ, hdiv, hmod, rotQ], ?_⟩
  by_cases hlt : i + 1 < N
  · simp [vertexQ, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, rotQ]
  · have heq : i + 1 = N := by omega
    rw [heq]
    have hNp : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [vertexQ, Nat.div_self hN, Nat.mod_self, rotQ, qVertexQ]
    ext <;> field_simp [hNp] <;> ring

/-- Exact vertex-to-generator telescoping identity: for `k ≤ 2N`,
`v_k = ∑_{j < k} g_j - ∑_{j ≥ k} g_j`. -/
@[folklore]
theorem vertexQ_eq_signed_sum_genQ {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ 2 * N) :
    vertexQ N k =
      (∑ j : Fin (2 * N), (if j.val < k then (1 : ℚ) else -1) * (genQ N j).1,
       ∑ j : Fin (2 * N), (if j.val < k then (1 : ℚ) else -1) * (genQ N j).2) := by
  have htele : ∀ (f : ℕ → ℚ) (a b : ℕ), a ≤ b →
      ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
    intro f a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) = a + d + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        ih (by omega)]
      ring
  have hcoord : ∀ (f : ℕ → ℚ), f 0 = 1 → f (2 * N) = -1 →
      ∑ j : Fin (2 * N), (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) = f k := by
    intro f h0 h2
    have hsum : ∑ j : Fin (2 * N),
        (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) =
        ((∑ j ∈ Finset.Ico 0 k, (f (j + 1) - f j)) -
         (∑ j ∈ Finset.Ico k (2 * N), (f (j + 1) - f j))) / 2 := by
      have hl : ∑ j : Fin (2 * N),
          (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) =
          (∑ j ∈ Finset.range (2 * N),
            if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) / 2 := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ (if j < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2))]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hl]
      congr 1
      have hsplit : Finset.range (2 * N) = Finset.Ico 0 k ∪ Finset.Ico k (2 * N) := by
        ext j; simp; omega
      have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Ico k (2 * N)) := by
        simp [Finset.disjoint_left]; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ j ∈ Finset.Ico 0 k,
          (if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) =
          ∑ j ∈ Finset.Ico 0 k, (f (j + 1) - f j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]
      have h2' : ∑ j ∈ Finset.Ico k (2 * N),
          (if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) =
          -∑ j ∈ Finset.Ico k (2 * N), (f (j + 1) - f j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have : ¬ j < k := by have := (Finset.mem_Ico.mp hj).1; omega
          simp [this]
      rw [h1, h2']; ring
    rw [hsum, htele f 0 k (Nat.zero_le _), htele f k (2 * N) hk, h0, h2]
    ring
  ext
  · exact (hcoord (fun j ↦ (vertexQ N j).1)
      (by simp [vertexQ_zero hN]) (by simp [vertexQ_two_mul hN])).symm
  · have hcoord0 : ∀ (f : ℕ → ℚ), f 0 = 0 → f (2 * N) = 0 →
        ∑ j : Fin (2 * N), (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) = f k := by
      intro f h0 h2
      have hsum : ∑ j : Fin (2 * N),
          (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) =
          ((∑ j ∈ Finset.Ico 0 k, (f (j + 1) - f j)) -
           (∑ j ∈ Finset.Ico k (2 * N), (f (j + 1) - f j))) / 2 := by
        have hl : ∑ j : Fin (2 * N),
            (if j.val < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2) =
            (∑ j ∈ Finset.range (2 * N),
              if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) / 2 := by
          rw [Fin.sum_univ_eq_sum_range
            (fun j ↦ (if j < k then (1 : ℚ) else -1) * ((f (j + 1) - f j) / 2))]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        rw [hl]; congr 1
        have hsplit : Finset.range (2 * N) = Finset.Ico 0 k ∪ Finset.Ico k (2 * N) := by
          ext j; simp; omega
        have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Ico k (2 * N)) := by
          simp [Finset.disjoint_left]; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ j ∈ Finset.Ico 0 k,
            (if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) =
            ∑ j ∈ Finset.Ico 0 k, (f (j + 1) - f j) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]
        have h2' : ∑ j ∈ Finset.Ico k (2 * N),
            (if j < k then (f (j + 1) - f j) else -(f (j + 1) - f j)) =
            -∑ j ∈ Finset.Ico k (2 * N), (f (j + 1) - f j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by
            have : ¬ j < k := by have := (Finset.mem_Ico.mp hj).1; omega
            simp [this]
        rw [h1, h2']; ring
      rw [hsum, htele f 0 k (Nat.zero_le _), htele f k (2 * N) hk, h0, h2]
      ring
    exact (hcoord0 (fun j ↦ (vertexQ N j).2)
      (by simp [vertexQ_zero hN]) (by simp [vertexQ_two_mul hN])).symm

/-- Exact first-coordinate generator sum `∑_j (-(g_j)_x) = 1`. -/
@[folklore]
theorem sum_neg_genQ_x {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin (2 * N), (-(genQ N j).1) = 1 := by
  have h := congrArg Prod.fst (vertexQ_eq_signed_sum_genQ hN (k := 0) (Nat.zero_le _))
  simp only [vertexQ_zero hN, Nat.not_lt_zero, ↓reduceIte, neg_mul, one_mul,
    Finset.sum_neg_distrib] at h
  rw [Finset.sum_neg_distrib]
  exact h.symm

/-- Explicit positive-first-coordinate formula for `-(g_j)_x` in both quadrants. -/
theorem neg_genQ_x_pos {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j < 2 * N) :
    0 < -(genQ N j).1 := by
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  unfold genQ
  dsimp only
  by_cases hlt : j < N
  · obtain ⟨h1, h2⟩ := vertexQ_succ_eq_qVertexQ hN hlt
    rw [h1, h2]
    unfold qVertexQ
    dsimp only
    have hd1 : (0 : ℚ) < (N : ℚ) ^ 2 + (j : ℚ) ^ 2 := by positivity
    have hd2 : (0 : ℚ) < (N : ℚ) ^ 2 + ((j + 1 : ℕ) : ℚ) ^ 2 := by positivity
    have hdiff : ((N : ℚ) ^ 2 - ((j + 1 : ℕ) : ℚ) ^ 2) / ((N : ℚ) ^ 2 + ((j + 1 : ℕ) : ℚ) ^ 2) <
        ((N : ℚ) ^ 2 - (j : ℚ) ^ 2) / ((N : ℚ) ^ 2 + (j : ℚ) ^ 2) := by
      rw [div_lt_div_iff₀ hd2 hd1]
      push_cast
      have hj_nn : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      nlinarith
    linarith
  · have h1 := vertexQ_second_quad hN (by omega : N ≤ j) hj
    have h2 : vertexQ N (j + 1) = (-(qVertexQ N (j - N + 1)).2, (qVertexQ N (j - N + 1)).1) := by
      by_cases hlt' : j + 1 < 2 * N
      · rw [vertexQ_second_quad hN (by omega) hlt', show j + 1 - N = j - N + 1 by omega]
      · have heq : j + 1 = 2 * N := by omega
        have hiN : j - N + 1 = N := by omega
        rw [heq, hiN, vertexQ_two_mul hN]
        unfold qVertexQ; dsimp only
        have hNne : (N : ℚ) ≠ 0 := hNp.ne'
        ext <;> field_simp [hNne] <;> ring
    rw [h1, h2]
    set i := j - N
    have hi : i < N := by omega
    unfold qVertexQ
    dsimp only
    have hd1 : (0 : ℚ) < (N : ℚ) ^ 2 + (i : ℚ) ^ 2 := by positivity
    have hd2 : (0 : ℚ) < (N : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2 := by positivity
    have hdiff : 2 * (N : ℚ) * (i : ℚ) / ((N : ℚ) ^ 2 + (i : ℚ) ^ 2) <
        2 * (N : ℚ) * ((i + 1 : ℕ) : ℚ) / ((N : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      push_cast
      have hsq : (i : ℚ) * ((i : ℚ) + 1) < (N : ℚ) ^ 2 := by
        have h1' : (i : ℚ) < N := by exact_mod_cast hi
        have h2' : (i : ℚ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
        nlinarith
      nlinarith
    linarith

/-- Strict upper bound `-(g_j)_x < 1` for every `N ≥ 1` and `j < 2N`. -/
theorem neg_genQ_x_lt_one {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j < 2 * N) :
    -(genQ N j).1 < 1 := by
  let j0 : Fin (2 * N) := ⟨j, hj⟩
  let other : Fin (2 * N) := ⟨(j + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
  have hne : other ≠ j0 := by
    intro heq
    have hv : (j + 1) % (2 * N) = j := congrArg Fin.val heq
    by_cases hlast : j + 1 < 2 * N
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : j + 1 = 2 * N := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hsum := sum_neg_genQ_x hN
  have hpos_other : 0 < -(genQ N other.val).1 := neg_genQ_x_pos hN other.isLt
  have hsub : -(genQ N j0.val).1 + -(genQ N other.val).1 ≤
      ∑ t : Fin (2 * N), -(genQ N t.val).1 := by
    have hpair : ({j0, other} : Finset (Fin (2 * N))) ⊆ Finset.univ := Finset.subset_univ _
    calc
      -(genQ N j0.val).1 + -(genQ N other.val).1
        = ∑ t ∈ ({j0, other} : Finset (Fin (2 * N))), -(genQ N t.val).1 := by
          rw [Finset.sum_pair hne.symm]
      _ ≤ ∑ t : Fin (2 * N), -(genQ N t.val).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair fun t _ _ ↦
            (neg_genQ_x_pos hN t.isLt).le
  linarith

/-- Helper: `v_t.2 + v_{t+1}.2 > 0` for all `t < 2N`. -/
private theorem mid_y_pos {N : ℕ} (hN : 0 < N) {t : ℕ} (ht : t < 2 * N) :
    0 < (vertexQ N t).2 + (vertexQ N (t + 1)).2 := by
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  by_cases hlt : t < N
  · obtain ⟨h1, h2⟩ := vertexQ_succ_eq_qVertexQ hN hlt
    rw [h1, h2]; unfold qVertexQ; dsimp only; positivity
  · have h1 := vertexQ_second_quad hN (by omega : N ≤ t) ht
    have h2 : vertexQ N (t + 1) = (-(qVertexQ N (t - N + 1)).2, (qVertexQ N (t - N + 1)).1) := by
      by_cases hlt' : t + 1 < 2 * N
      · rw [vertexQ_second_quad hN (by omega) hlt', show t + 1 - N = t - N + 1 by omega]
      · have heq : t + 1 = 2 * N := by omega
        have hiN : t - N + 1 = N := by omega
        rw [heq, hiN, vertexQ_two_mul hN]
        unfold qVertexQ; dsimp only
        have hNne : (N : ℚ) ≠ 0 := hNp.ne'
        ext <;> field_simp [hNne] <;> ring
    rw [h1, h2]; dsimp only
    set i := t - N
    have hi : i < N := by omega
    unfold qVertexQ; dsimp only
    have hi_lt : (i : ℚ) < N := by exact_mod_cast hi
    have h1pos : 0 < ((N : ℚ) ^ 2 - (i : ℚ) ^ 2) / ((N : ℚ) ^ 2 + (i : ℚ) ^ 2) :=
      div_pos (by nlinarith) (by positivity)
    have h2nn : 0 ≤ ((N : ℚ) ^ 2 - ((i + 1 : ℕ) : ℚ) ^ 2) /
        ((N : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2) := by
      apply div_nonneg _ (by positivity)
      have : (i : ℚ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
      push_cast; nlinarith
    linarith

/-- Monotonicity of generator slopes: for `0 ≤ j < l < 2N`,
`g_j.2 / (-g_j.1) > g_l.2 / (-g_l.1)`. -/
theorem genQ_slope_strictAnti {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j + 1 < 2 * N) :
    (genQ N (j + 1)).2 / (-(genQ N (j + 1)).1) <
      (genQ N j).2 / (-(genQ N j).1) := by
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  have hratio : ∀ t : ℕ, t < 2 * N →
      (genQ N t).2 / (-(genQ N t).1) =
        ((vertexQ N t).1 + (vertexQ N (t + 1)).1) /
        ((vertexQ N t).2 + (vertexQ N (t + 1)).2) := by
    intro t ht
    have hgpos : 0 < -(genQ N t).1 := neg_genQ_x_pos hN ht
    have hn1 := vertexQ_norm_sq hN t
    have hn2 := vertexQ_norm_sq hN (t + 1)
    have horth : (genQ N t).1 * ((vertexQ N t).1 + (vertexQ N (t + 1)).1) +
        (genQ N t).2 * ((vertexQ N t).2 + (vertexQ N (t + 1)).2) = 0 := by
      unfold genQ; dsimp only; linarith
    have hm2_pos := mid_y_pos hN ht
    rw [div_eq_div_iff hgpos.ne' hm2_pos.ne']
    linarith
  rw [hratio j (by omega), hratio (j + 1) hj]
  have hd1 := mid_y_pos hN (t := j + 1) hj
  have hd2 := mid_y_pos hN (t := j) (by omega)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcross_pair : ∀ t : ℕ, t + 1 ≤ 2 * N →
      0 < (vertexQ N t).1 * (vertexQ N (t + 1)).2 - (vertexQ N t).2 * (vertexQ N (t + 1)).1 := by
    intro t ht
    by_cases hlt : t < N
    · obtain ⟨h1, h2⟩ := vertexQ_succ_eq_qVertexQ hN hlt
      rw [h1, h2]; unfold qVertexQ; dsimp only
      have hda : (0 : ℚ) < (N : ℚ) ^ 2 + (t : ℚ) ^ 2 := by positivity
      have hdb : (0 : ℚ) < (N : ℚ) ^ 2 + ((t + 1 : ℕ) : ℚ) ^ 2 := by positivity
      field_simp [hda.ne', hdb.ne']
      push_cast
      nlinarith
    · have h1 := vertexQ_second_quad hN (by omega : N ≤ t) (by omega)
      have h2 : vertexQ N (t + 1) = (-(qVertexQ N (t - N + 1)).2, (qVertexQ N (t - N + 1)).1) := by
        by_cases hlt' : t + 1 < 2 * N
        · rw [vertexQ_second_quad hN (by omega) hlt']
          have hsub_eq : t + 1 - N = t - N + 1 := by omega
          rw [hsub_eq]
        · have heq : t + 1 = 2 * N := by omega
          have hiN : t - N + 1 = N := by omega
          rw [heq, hiN, vertexQ_two_mul hN]; unfold qVertexQ; dsimp only
          have hNne : (N : ℚ) ≠ 0 := hNp.ne'
          ext <;> field_simp [hNne] <;> ring
      rw [h1, h2]; dsimp only
      set i := t - N
      unfold qVertexQ; dsimp only
      have hda : (0 : ℚ) < (N : ℚ) ^ 2 + (i : ℚ) ^ 2 := by positivity
      have hdb : (0 : ℚ) < (N : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2 := by positivity
      field_simp [hda.ne', hdb.ne']
      push_cast
      nlinarith
  have hcross_step : ∀ t : ℕ, t + 1 < 2 * N →
      0 ≤ (vertexQ N t).1 * (vertexQ N (t + 2)).2 - (vertexQ N t).2 * (vertexQ N (t + 2)).1 := by
    intro t ht
    by_cases hlt : t + 1 < N
    · have h1 : vertexQ N t = qVertexQ N t := (vertexQ_succ_eq_qVertexQ hN (by omega)).1
      have h2 : vertexQ N (t + 2) = qVertexQ N (t + 2) := (vertexQ_succ_eq_qVertexQ hN hlt).2
      rw [h1, h2]; unfold qVertexQ; dsimp only
      have hda : (0 : ℚ) < (N : ℚ) ^ 2 + (t : ℚ) ^ 2 := by positivity
      have hdb : (0 : ℚ) < (N : ℚ) ^ 2 + ((t + 2 : ℕ) : ℚ) ^ 2 := by positivity
      field_simp [hda.ne', hdb.ne']
      push_cast
      nlinarith
    · by_cases heq : t + 1 = N
      · have h1 : vertexQ N t = qVertexQ N t := (vertexQ_succ_eq_qVertexQ hN (by omega)).1
        have h2 : vertexQ N (t + 2) = (-(qVertexQ N 1).2, (qVertexQ N 1).1) := by
          by_cases hN1 : N = 1
          · subst hN1
            have : t = 0 := by omega
            subst this
            rw [show 0 + 2 = 2 * 1 by omega, vertexQ_two_mul hN]
            unfold qVertexQ; dsimp only; norm_num
          · rw [vertexQ_second_quad hN (by omega) (by omega), show t + 2 - N = 1 by omega]
        rw [h1, h2]; dsimp only; unfold qVertexQ; dsimp only
        have hda : (0 : ℚ) < (N : ℚ) ^ 2 + (t : ℚ) ^ 2 := by positivity
        have hdb : (0 : ℚ) < (N : ℚ) ^ 2 + (1 : ℚ) ^ 2 := by positivity
        field_simp [hda.ne', hdb.ne']
        have htN : (t : ℚ) = (N : ℚ) - 1 := by
          have : (t : ℤ) = (N : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [htN]; push_cast
        have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
        have hid : ((N : ℚ) ^ 2 - ((N : ℚ) - 1) ^ 2) * ((N : ℚ) ^ 2 - 1) -
            -((N : ℚ) ^ 2 * ((N : ℚ) - 1) * 4) =
            (2 * (N : ℚ) - 1) * ((N : ℚ) ^ 2 - 1) + 4 * (N : ℚ) ^ 2 * ((N : ℚ) - 1) := by ring
        have hp1 : 0 ≤ (2 * (N : ℚ) - 1) * ((N : ℚ) ^ 2 - 1) :=
          mul_nonneg (by linarith) (by nlinarith)
        have hp2 : 0 ≤ 4 * (N : ℚ) ^ 2 * ((N : ℚ) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith
      · have h1 := vertexQ_second_quad hN (by omega : N ≤ t) (by omega)
        have h2 : vertexQ N (t + 2) =
            (-(qVertexQ N (t - N + 2)).2, (qVertexQ N (t - N + 2)).1) := by
          by_cases hlt' : t + 2 < 2 * N
          · rw [vertexQ_second_quad hN (by omega) hlt', show t + 2 - N = t - N + 2 by omega]
          · have heq2 : t + 2 = 2 * N := by omega
            have hiN : t - N + 2 = N := by omega
            rw [heq2, hiN, vertexQ_two_mul hN]; unfold qVertexQ; dsimp only
            have hNne : (N : ℚ) ≠ 0 := hNp.ne'
            ext <;> field_simp [hNne] <;> ring
        rw [h1, h2]; dsimp only
        set i := t - N
        unfold qVertexQ; dsimp only
        have hda : (0 : ℚ) < (N : ℚ) ^ 2 + (i : ℚ) ^ 2 := by positivity
        have hdb : (0 : ℚ) < (N : ℚ) ^ 2 + ((i + 2 : ℕ) : ℚ) ^ 2 := by positivity
        field_simp [hda.ne', hdb.ne']
        push_cast
        nlinarith
  have hc1 := hcross_pair j (by omega)
  have hc2 := hcross_pair (j + 1) (by omega)
  have hc3 := hcross_step j hj
  linarith

/-- Strict antitone slope for any `j < l < 2N`. -/
theorem genQ_slope_lt_of_lt {N : ℕ} (hN : 0 < N) {j l : ℕ} (hjl : j < l) (hl : l < 2 * N) :
    (genQ N l).2 / (-(genQ N l).1) < (genQ N j).2 / (-(genQ N j).1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjl
  induction d with
  | zero => exact genQ_slope_strictAnti hN hl
  | succ d ih =>
    have hstep := genQ_slope_strictAnti hN (j := j + d + 1) (by omega)
    exact hstep.trans (ih (by omega) (by omega))

/-- **Exact zonotope support identity**:
`∑_{j < 2N} |⟨u, g_j⟩| = max_{k < 4N} ⟨u, v_k⟩` for every planar vector `u`. -/
@[main_result, folklore]
theorem zonotope_support_eq_max_vertex {N : ℕ} (hN : 0 < N) (u : ℝ × ℝ) :
    ∑ j : Fin (2 * N), |dot u (genR N j)| =
      (Finset.univ : Finset (Fin (4 * N))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ dot u (vertexR N k)) := by
  apply le_antisymm
  · -- Find a vertex `k₀ < 4N` whose sign pattern matches `sign (dot u (genR N j))`
    have hpos_slope : ∀ j : Fin (2 * N), 0 < -(genR N j).1 := fun j ↦ by
      unfold genR toReal; dsimp only; exact_mod_cast neg_genQ_x_pos hN j.isLt
    have hdec : ∀ j l : Fin (2 * N), j < l →
        (genR N l).2 / (-(genR N l).1) < (genR N j).2 / (-(genR N j).1) := fun j l hjl ↦ by
      unfold genR toReal; dsimp only; exact_mod_cast genQ_slope_lt_of_lt hN hjl l.isLt
    have hprefix : ∀ (w : ℝ × ℝ), 0 ≤ w.2 →
        ∃ k : ℕ, k ≤ 2 * N ∧ ∀ j : Fin (2 * N),
          (j.val < k → 0 ≤ dot w (genR N j)) ∧ (k ≤ j.val → dot w (genR N j) ≤ 0) := by
      intro w hw
      let posSet := Finset.univ.filter (fun j : Fin (2 * N) ↦ 0 ≤ dot w (genR N j))
      by_cases hne : posSet.Nonempty
      · let jm := posSet.max' hne
        refine ⟨jm.val + 1, by omega, fun j ↦ ⟨?_, ?_⟩⟩
        · intro hlt
          by_cases heq : j = jm
          · rw [heq]; exact (Finset.mem_filter.mp (posSet.max'_mem hne)).2
          · have hjl : j < jm := Fin.lt_def.mpr (by omega)
            have hjm_pos : 0 ≤ dot w (genR N jm) :=
              (Finset.mem_filter.mp (posSet.max'_mem hne)).2
            have hsj := hpos_slope j
            have hsjm := hpos_slope jm
            have hlt_sl := hdec j jm hjl
            have hfac_jm : dot w (genR N jm) =
                (-(genR N jm).1) * (-w.1 + w.2 * ((genR N jm).2 / (-(genR N jm).1))) := by
              have hne' : (genR N jm).1 ≠ 0 := by linarith
              unfold dot; field_simp [hne']; ring
            have hfac_j : dot w (genR N j) =
                (-(genR N j).1) * (-w.1 + w.2 * ((genR N j).2 / (-(genR N j).1))) := by
              have hne' : (genR N j).1 ≠ 0 := by linarith
              unfold dot; field_simp [hne']; ring
            rw [hfac_jm] at hjm_pos
            have : 0 ≤ -w.1 + w.2 * ((genR N jm).2 / (-(genR N jm).1)) :=
              nonneg_of_mul_nonneg_right hjm_pos hsjm
            rw [hfac_j]
            exact mul_nonneg hsj.le (by nlinarith)
        · intro hge
          by_contra hneg
          push Not at hneg
          have hmem : j ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg.le⟩
          have hle := posSet.le_max' j hmem
          omega
      · refine ⟨0, Nat.zero_le _, fun j ↦ ⟨fun h ↦ by omega, fun _ ↦ ?_⟩⟩
        by_contra hpos; push Not at hpos
        exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.le⟩⟩
    have hmatch : ∃ k : Fin (4 * N),
        ∑ j : Fin (2 * N), |dot u (genR N j)| = dot u (vertexR N k) := by
      by_cases hu : 0 ≤ u.2
      · obtain ⟨k, hk, hsign⟩ := hprefix u hu
        have hk_lt : k < 4 * N := by omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        have hv := vertexQ_eq_signed_sum_genQ hN hk
        have hdot : dot u (vertexR N k) =
            ∑ j : Fin (2 * N), (if j.val < k then (1 : ℝ) else -1) * dot u (genR N j) := by
          unfold dot vertexR genR toReal
          rw [hv]; push_cast
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        rw [hdot]
        apply Finset.sum_congr rfl; intro j _
        by_cases hlt : j.val < k
        · simp [hlt, abs_of_nonneg ((hsign j).1 hlt)]
        · simp [hlt, abs_of_nonpos ((hsign j).2 (by omega))]
      · push Not at hu
        obtain ⟨k, hk, hsign⟩ := hprefix (-u.1, -u.2) (by linarith)
        have hper : vertexR N ((k + 2 * N) % (4 * N)) = vertexR N (k + 2 * N) := by
          by_cases hk2 : k < 2 * N
          · rw [Nat.mod_eq_of_lt (by omega)]
          · have heq : k = 2 * N := by omega
            subst heq
            rw [show 2 * N + 2 * N = 4 * N by omega, Nat.mod_self]
            have hsym := vertexQ_add_two_mul hN (2 * N)
            rw [show 2 * N + 2 * N = 4 * N by omega] at hsym
            unfold vertexR toReal
            rw [hsym, vertexQ_two_mul hN, vertexQ_zero hN]; norm_num
        refine ⟨⟨(k + 2 * N) % (4 * N), Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [hper]
        have hsym := vertexQ_add_two_mul hN k
        have hv := vertexQ_eq_signed_sum_genQ hN hk
        have hdot : dot u (vertexR N (k + 2 * N)) =
            ∑ j : Fin (2 * N),
              (if j.val < k then (1 : ℝ) else -1) * dot (-u.1, -u.2) (genR N j) := by
          unfold dot vertexR genR toReal
          rw [hsym, hv]; push_cast
          rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        rw [hdot]
        apply Finset.sum_congr rfl; intro j _
        have hneg : dot (-u.1, -u.2) (genR N j) = -dot u (genR N j) := by unfold dot; ring
        have habs : |dot u (genR N j)| = |dot (-u.1, -u.2) (genR N j)| := by
          rw [hneg, abs_neg]
        rw [habs]
        by_cases hlt : j.val < k
        · simp [hlt, abs_of_nonneg ((hsign j).1 hlt)]
        · simp [hlt, abs_of_nonpos ((hsign j).2 (by omega))]
    obtain ⟨k, hk⟩ := hmatch
    rw [hk]
    exact Finset.le_sup' (f := fun t : Fin (4 * N) ↦ dot u (vertexR N t)) (Finset.mem_univ k)
  · apply Finset.sup'_le
    intro k _
    by_cases hlt : k.val < 2 * N
    · have hv := vertexQ_eq_signed_sum_genQ hN (k := k.val) (by omega)
      have hdot : dot u (vertexR N k.val) =
          ∑ j : Fin (2 * N), (if j.val < k.val then (1 : ℝ) else -1) * dot u (genR N j) := by
        unfold dot vertexR genR toReal
        rw [hv]; push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [hdot]
      apply Finset.sum_le_sum; intro j _
      split_ifs <;> simp [le_abs_self, neg_le_abs]
    · let k' := k.val - 2 * N
      have hsym : vertexQ N k.val = (-(vertexQ N k').1, -(vertexQ N k').2) := by
        rw [show k.val = k' + 2 * N by omega, vertexQ_add_two_mul hN k']
      have hv := vertexQ_eq_signed_sum_genQ hN (k := k') (by omega)
      have hdot : dot u (vertexR N k.val) =
          ∑ j : Fin (2 * N), (if j.val < k' then (-1 : ℝ) else 1) * dot u (genR N j) := by
        unfold dot vertexR genR toReal
        rw [hsym, hv]; push_cast
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hdot]
      apply Finset.sum_le_sum; intro j _
      split_ifs <;> simp [le_abs_self, neg_le_abs]

/-! ### Exact facet distance and cone lower bound -/

/-- Exact midpoint squared distance between adjacent quarter-circle vertices. -/
@[folklore]
theorem facet_midpoint_normSq {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    let m : ℝ × ℝ := (((vertexR N i).1 + (vertexR N (i + 1)).1) / 2,
                      ((vertexR N i).2 + (vertexR N (i + 1)).2) / 2)
    normSq m = 1 - (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
      ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) := by
  dsimp only
  obtain ⟨h1, h2⟩ := vertexQ_succ_eq_qVertexQ hN hi
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold normSq vertexR toReal
  rw [h1, h2]; unfold qVertexQ; push_cast
  have hd1 : (N : ℝ) ^ 2 + (i : ℝ) ^ 2 ≠ 0 := by positivity
  have hd2 : (N : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- Every facet midpoint squared distance is at least `c_N²`. -/
@[main_result, folklore]
theorem factor_sq_le_facet_midpoint_normSq {N i : ℕ} (hN : 0 < N) (_hi : i < N) :
    MeanWidthBudget.factor N ^ 2 ≤
      1 - (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) := by
  have h1 := MeanWidthBudget.factor_sq_le N
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1) ≤
      1 - (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) := by
    have hdenom : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 + 1) ≤
        ((N : ℝ) ^ 2 + (i : ℝ) ^ 2) * ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2) := by
      have hi1 : (0 : ℝ) ≤ (i : ℝ) ^ 2 := sq_nonneg _
      have hi2 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i
        nlinarith
      nlinarith
    have hsub : (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / ((N : ℝ) ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have heq : (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1) = 1 - 1 / ((N : ℝ) ^ 2 + 1) := by
      field_simp; ring
    linarith
  exact h1.trans h2

/-- Any vector in the first quadrant lies in the nonnegative cone of two
adjacent quarter-circle vertices `v_i, v_{i+1}`. -/
theorem exists_quadrant_cone {N : ℕ} (hN : 0 < N) {u : ℝ × ℝ}
    (h1 : 0 ≤ u.1) (h2 : 0 ≤ u.2) :
    ∃ (i : ℕ) (_hi : i < N) (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧
      u.1 = α * (vertexR N i).1 + β * (vertexR N (i + 1)).1 ∧
      u.2 = α * (vertexR N i).2 + β * (vertexR N (i + 1)).2 := by
  classical
  let s := Finset.univ.filter (fun i : Fin N ↦ 0 ≤ cross (vertexR N i.val) u)
  have h0_mem : (⟨0, hN⟩ : Fin N) ∈ s := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change 0 ≤ (vertexR N 0).1 * u.2 - (vertexR N 0).2 * u.1
    rw [show vertexR N 0 = (1, 0) by unfold vertexR toReal; rw [vertexQ_zero hN]; norm_num]
    dsimp only; linarith
  let im := s.max' ⟨⟨0, hN⟩, h0_mem⟩
  have hcr_pos : ∀ i : ℕ, i < N → 0 < cross (vertexR N i) (vertexR N (i + 1)) := by
    intro i hi
    obtain ⟨ha, hb⟩ := vertexQ_succ_eq_qVertexQ hN hi
    unfold cross vertexR toReal
    rw [ha, hb]; unfold qVertexQ; push_cast
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have hd1 : (0 : ℝ) < (N : ℝ) ^ 2 + (i : ℝ) ^ 2 := by positivity
    have hd2 : (0 : ℝ) < (N : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 := by positivity
    field_simp [hd1.ne', hd2.ne']
    nlinarith
  have hcr_left : 0 ≤ cross (vertexR N im.val) u :=
    (Finset.mem_filter.mp (s.max'_mem _)).2
  have hcr_right : 0 ≤ cross u (vertexR N (im.val + 1)) := by
    by_cases hlt : im.val + 1 < N
    · by_contra hneg; push Not at hneg
      have hmem : (⟨im.val + 1, hlt⟩ : Fin N) ∈ s := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold cross at hneg ⊢; linarith
      have hle : im.val + 1 ≤ im.val := Fin.le_def.mp (s.le_max' ⟨im.val + 1, hlt⟩ hmem)
      omega
    · have heq : im.val + 1 = N := by omega
      rw [heq]
      have hvN : vertexR N N = (0, 1) := by
        have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
        have hq : vertexQ N N = (0, 1) := by
          simp only [vertexQ, Nat.div_self hN, Nat.mod_self, rotQ, qVertexQ]
          ext <;> field_simp [hNQ] <;> ring
        unfold vertexR toReal; rw [hq]; norm_num
      rw [hvN]; unfold cross; dsimp only; linarith
  have hdet := hcr_pos im.val im.isLt
  refine ⟨im.val, im.isLt,
    cross u (vertexR N (im.val + 1)) / cross (vertexR N im.val) (vertexR N (im.val + 1)),
    cross (vertexR N im.val) u / cross (vertexR N im.val) (vertexR N (im.val + 1)),
    div_nonneg hcr_right hdet.le, div_nonneg hcr_left hdet.le, ?_, ?_⟩
  · field_simp [hdet.ne']; unfold cross; ring
  · field_simp [hdet.ne']; unfold cross; ring

/-- Real quarter-turn rotation. -/
def rotR (q : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  match q % 4 with
  | 0 => p
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | _ => (p.2, -p.1)

theorem rotQ_add (q₁ q₂ : ℕ) (p : ℚ × ℚ) :
    rotQ q₁ (rotQ q₂ p) = rotQ (q₁ + q₂) p := by
  unfold rotQ
  have h1 : q₁ % 4 = 0 ∨ q₁ % 4 = 1 ∨ q₁ % 4 = 2 ∨ q₁ % 4 = 3 := by omega
  have h2 : q₂ % 4 = 0 ∨ q₂ % 4 = 1 ∨ q₂ % 4 = 2 ∨ q₂ % 4 = 3 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2, show (q₁ + q₂) % 4 = (q₁ % 4 + q₂ % 4) % 4 by omega]

theorem rotR_add (q₁ q₂ : ℕ) (p : ℝ × ℝ) :
    rotR q₁ (rotR q₂ p) = rotR (q₁ + q₂) p := by
  unfold rotR
  have h1 : q₁ % 4 = 0 ∨ q₁ % 4 = 1 ∨ q₁ % 4 = 2 ∨ q₁ % 4 = 3 := by omega
  have h2 : q₂ % 4 = 0 ∨ q₂ % 4 = 1 ∨ q₂ % 4 = 2 ∨ q₂ % 4 = 3 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2, show (q₁ + q₂) % 4 = (q₁ % 4 + q₂ % 4) % 4 by omega]

theorem rotR_zero (p : ℝ × ℝ) : rotR 0 p = p := rfl

theorem rotR_four (p : ℝ × ℝ) : rotR 4 p = p := rfl

theorem rotR_dot (q : ℕ) (u v : ℝ × ℝ) : dot (rotR q u) (rotR q v) = dot u v := by
  unfold rotR dot
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h] <;> ring

theorem rotR_normSq (q : ℕ) (u : ℝ × ℝ) : normSq (rotR q u) = normSq u := by
  unfold rotR normSq
  have h : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h] <;> ring

theorem rotR_vertexR {N : ℕ} (hN : 0 < N) (q k : ℕ) :
    rotR q (vertexR N k) = vertexR N ((k + q * N) % (4 * N)) := by
  unfold vertexR toReal vertexQ
  have htoR : ∀ (a : ℕ) (p : ℚ × ℚ),
      rotR a ((p.1 : ℝ), (p.2 : ℝ)) = (((rotQ a p).1 : ℝ), ((rotQ a p).2 : ℝ)) := by
    intro a p; unfold rotR rotQ
    have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [h]
  rw [htoR, rotQ_add]
  have hmodN : ((k + q * N) % (4 * N)) % N = k % N := by
    rw [Nat.mod_mod_of_dvd _ (⟨4, by ring⟩ : N ∣ 4 * N)]
    simp [Nat.add_mul_mod_self_right]
  have hdiv : ((k + q * N) % (4 * N)) / N % 4 = (q + k / N) % 4 := by
    have h1 : (k + q * N) / N = k / N + q := Nat.add_mul_div_right k q hN
    have h2 : ((k + q * N) % (4 * N)) / N = ((k + q * N) / N) % 4 := by
      have : 4 * N = N * 4 := by ring
      rw [this, Nat.mod_mul_right_div_self]
    rw [h2, h1]; omega
  rw [hmodN]
  have hrot_mod : ∀ a b : ℕ, a % 4 = b % 4 → ∀ p : ℚ × ℚ, rotQ a p = rotQ b p := by
    intro a b hab p; unfold rotQ; rw [hab]
  rw [hrot_mod ((q + k / N)) (((k + q * N) % (4 * N)) / N) hdiv.symm]

/-- Any planar vector `u` lies in the nonnegative cone of two cyclically
adjacent vertices `v_{k₁}, v_{k₂}` of `P_N` with the exact same cone
geometry as a first-quadrant pair `(v_i, v_{i+1})`. -/
theorem exists_rotated_cone {N : ℕ} (hN : 0 < N) (u : ℝ × ℝ) :
    ∃ (i : ℕ) (_hi : i < N) (q : ℕ) (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧
      let k1 := (i + q * N) % (4 * N)
      let k2 := (i + 1 + q * N) % (4 * N)
      u.1 = α * (vertexR N k1).1 + β * (vertexR N k2).1 ∧
      u.2 = α * (vertexR N k1).2 + β * (vertexR N k2).2 ∧
      dot (vertexR N k1) (vertexR N k2) = dot (vertexR N i) (vertexR N (i + 1)) := by
  have hquad : ∃ r : ℕ, 0 ≤ (rotR r u).1 ∧ 0 ≤ (rotR r u).2 := by
    by_cases h1 : 0 ≤ u.1 <;> by_cases h2 : 0 ≤ u.2
    · exact ⟨0, h1, h2⟩
    · exact ⟨1, by simp [rotR]; linarith, by simp [rotR]; linarith⟩
    · exact ⟨3, by simp [rotR]; linarith, by simp [rotR]; linarith⟩
    · exact ⟨2, by simp [rotR]; linarith, by simp [rotR]; linarith⟩
  obtain ⟨r, hr1, hr2⟩ := hquad
  obtain ⟨i, hi, α, β, hα, hβ, hx, hy⟩ := exists_quadrant_cone hN hr1 hr2
  let q := 4 - r % 4
  have hinv : rotR q (rotR r u) = u := by
    rw [rotR_add]
    have h0 : (q + r) % 4 = 0 := by omega
    unfold rotR; simp [h0]
  have hrot_lin : ∀ (s : ℕ) (a b : ℝ) (v w : ℝ × ℝ),
      rotR s (a * v.1 + b * w.1, a * v.2 + b * w.2) =
        (a * (rotR s v).1 + b * (rotR s w).1, a * (rotR s v).2 + b * (rotR s w).2) := by
    intro s a b v w; unfold rotR
    have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
    rcases h with h | h | h | h
    · simp [h]
    · simp [h]; ring
    · simp [h]; constructor <;> ring
    · simp [h]; ring
  have hu_eq : u = (α * (rotR q (vertexR N i)).1 + β * (rotR q (vertexR N (i + 1))).1,
      α * (rotR q (vertexR N i)).2 + β * (rotR q (vertexR N (i + 1))).2) := by
    rw [← hinv]
    have hru : rotR r u = (α * (vertexR N i).1 + β * (vertexR N (i + 1)).1,
        α * (vertexR N i).2 + β * (vertexR N (i + 1)).2) := Prod.ext hx hy
    rw [hru, hrot_lin]
  refine ⟨i, hi, q, α, β, hα, hβ, ?_, ?_, ?_⟩
  · have h := congrArg Prod.fst hu_eq
    simpa [rotR_vertexR hN] using h
  · have h := congrArg Prod.snd hu_eq
    simpa [rotR_vertexR hN] using h
  · rw [← rotR_vertexR hN q i, ← rotR_vertexR hN q (i + 1), rotR_dot]

/-- Exact cone lower bound: if `u = α v_{k₁} + β v_{k₂}` (`α, β ≥ 0`) with
`‖v_{k₁}‖ = ‖v_{k₂}‖ = 1` and `c = ⟨v_{k₁}, v_{k₂}⟩ ≥ 0`, then
`max(⟨u, v_{k₁}⟩, ⟨u, v_{k₂}⟩)² ≥ ((1 + c)/2) ‖u‖²`. -/
theorem cone_max_dot_sq {u v1 v2 : ℝ × ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : u.1 = α * v1.1 + β * v2.1) (hy : u.2 = α * v1.2 + β * v2.2)
    (hn1 : normSq v1 = 1) (hn2 : normSq v2 = 1) (hcnn : 0 ≤ dot v1 v2) :
    ((1 + dot v1 v2) / 2) * normSq u ≤ max (dot u v1) (dot u v2) ^ 2 ∧
    0 ≤ max (dot u v1) (dot u v2) := by
  set c := dot v1 v2
  have hcle1 : c ≤ 1 := by
    have := cauchy_schwarz_sq v1 v2; rw [hn1, hn2] at this; nlinarith
  have hn1' : v1.1 ^ 2 + v1.2 ^ 2 = 1 := hn1
  have hn2' : v2.1 ^ 2 + v2.2 ^ 2 = 1 := hn2
  have hc' : v1.1 * v2.1 + v1.2 * v2.2 = c := rfl
  have hu_sq : normSq u = α ^ 2 + β ^ 2 + 2 * α * β * c := by
    unfold normSq; rw [hx, hy]
    calc (α * v1.1 + β * v2.1) ^ 2 + (α * v1.2 + β * v2.2) ^ 2
        = α ^ 2 * (v1.1 ^ 2 + v1.2 ^ 2) + β ^ 2 * (v2.1 ^ 2 + v2.2 ^ 2) +
            2 * α * β * (v1.1 * v2.1 + v1.2 * v2.2) := by ring
      _ = α ^ 2 + β ^ 2 + 2 * α * β * c := by rw [hn1', hn2', hc']; ring
  have hd1 : dot u v1 = α + β * c := by
    unfold dot; rw [hx, hy]
    calc (α * v1.1 + β * v2.1) * v1.1 + (α * v1.2 + β * v2.2) * v1.2
        = α * (v1.1 ^ 2 + v1.2 ^ 2) + β * (v1.1 * v2.1 + v1.2 * v2.2) := by ring
      _ = α + β * c := by rw [hn1', hc']; ring
  have hd2 : dot u v2 = α * c + β := by
    unfold dot; rw [hx, hy]
    calc (α * v1.1 + β * v2.1) * v2.1 + (α * v1.2 + β * v2.2) * v2.2
        = α * (v1.1 * v2.1 + v1.2 * v2.2) + β * (v2.1 ^ 2 + v2.2 ^ 2) := by ring
      _ = α * c + β := by rw [hn2', hc']; ring
  refine ⟨?_, le_trans (by nlinarith : 0 ≤ α + β * c) (by rw [← hd1]; exact le_max_left _ _)⟩
  rw [hu_sq, hd1, hd2]
  rcases le_total α β with hab | hab
  · rw [max_eq_right (by nlinarith)]
    have hfac : (α * c + β) ^ 2 - (1 + c) / 2 * (α ^ 2 + β ^ 2 + 2 * α * β * c) =
        (1 - c) / 2 * (β - α) * (β + (1 + 2 * c) * α) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ (1 - c) / 2)
      (by linarith : 0 ≤ β - α)) (by nlinarith : 0 ≤ β + (1 + 2 * c) * α)]
  · rw [max_eq_left (by nlinarith)]
    have hfac : (α + β * c) ^ 2 - (1 + c) / 2 * (α ^ 2 + β ^ 2 + 2 * α * β * c) =
        (1 - c) / 2 * (α - β) * (α + (1 + 2 * c) * β) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ (1 - c) / 2)
      (by linarith : 0 ≤ α - β)) (by nlinarith : 0 ≤ α + (1 + 2 * c) * β)]

theorem qVertex_dot_succ_nonneg {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    0 ≤ dot (vertexR N i) (vertexR N (i + 1)) := by
  obtain ⟨ha, hb⟩ := vertexQ_succ_eq_qVertexQ hN hi
  unfold dot vertexR toReal; rw [ha, hb]; unfold qVertexQ; push_cast
  have h1 : (0 : ℝ) ≤ (N : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
    have : (i : ℝ) ≤ N := by exact_mod_cast hi.le
    nlinarith
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 - ((i : ℝ) + 1) ^ 2 := by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have h3 : (0 : ℝ) ≤ 2 * (N : ℝ) * i * (2 * (N : ℝ) * (i + 1)) := by positivity
  have hd1 : (0 : ℝ) < (N : ℝ) ^ 2 + (i : ℝ) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (N : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 := by positivity
  exact add_nonneg (mul_nonneg (div_nonneg h1 hd1.le) (div_nonneg h2 hd2.le))
    (mul_nonneg (div_nonneg (by positivity) hd1.le) (div_nonneg (by positivity) hd2.le))

private theorem le_max_vertex {N : ℕ} (hN : 0 < N) (u : ℝ × ℝ) (k : Fin (4 * N)) :
    dot u (vertexR N k) ≤
      (Finset.univ : Finset (Fin (4 * N))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun t ↦ dot u (vertexR N t)) :=
  Finset.le_sup' (f := fun t : Fin (4 * N) ↦ dot u (vertexR N t)) (Finset.mem_univ k)

/-- **D-01 Support-function sandwich**: for every `N ≥ 1` and every `u ∈ ℝ²`,
`c_N ‖u‖ ≤ h_{P_N}(u) ≤ ‖u‖`, where `h_{P_N}(u) = ∑_{j < 2N} |⟨u, g_j⟩|`. -/
@[main_result, folklore]
theorem zonotope_support_sandwich {N : ℕ} (hN : 0 < N) (u : ℝ × ℝ) :
    MeanWidthBudget.factor N * eucNorm u ≤ ∑ j : Fin (2 * N), |dot u (genR N j)| ∧
    ∑ j : Fin (2 * N), |dot u (genR N j)| ≤ eucNorm u := by
  rw [zonotope_support_eq_max_vertex hN u]
  constructor
  · obtain ⟨i, hi, q, α, β, hα, hβ, hx, hy, hdot_eq⟩ := exists_rotated_cone hN u
    set k1 := (i + q * N) % (4 * N)
    set k2 := (i + 1 + q * N) % (4 * N)
    have hnv1 := vertexR_normSq hN k1
    have hnv2 := vertexR_normSq hN k2
    have hcnn : 0 ≤ dot (vertexR N k1) (vertexR N k2) := by
      rw [hdot_eq]; exact qVertex_dot_succ_nonneg hN hi
    obtain ⟨hmax_sq, hmax_nn⟩ := cone_max_dot_sq hα hβ hx hy hnv1 hnv2 hcnn
    have hm_sq : (1 + dot (vertexR N k1) (vertexR N k2)) / 2 =
        1 - (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
          ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [hdot_eq]
      have hm := facet_midpoint_normSq hN hi
      dsimp only at hm
      rw [← hm]
      have hv1 := vertexR_normSq hN i
      have hv2 := vertexR_normSq hN (i + 1)
      unfold dot normSq at hv1 hv2 ⊢; linarith
    have hcN_le : MeanWidthBudget.factor N ^ 2 ≤ (1 + dot (vertexR N k1) (vertexR N k2)) / 2 := by
      rw [hm_sq]; exact factor_sq_le_facet_midpoint_normSq hN hi
    have hcf := (MeanWidthBudget.factor_pos hN).le
    have hsq : (MeanWidthBudget.factor N * eucNorm u) ^ 2 ≤
        max (dot u (vertexR N k1)) (dot u (vertexR N k2)) ^ 2 := by
      rw [mul_pow, eucNorm_sq]
      exact (mul_le_mul_of_nonneg_right hcN_le (normSq_nonneg u)).trans hmax_sq
    have hlb : MeanWidthBudget.factor N * eucNorm u ≤
        max (dot u (vertexR N k1)) (dot u (vertexR N k2)) := by
      nlinarith [mul_nonneg hcf (eucNorm_nonneg u)]
    exact hlb.trans (max_le
      (le_max_vertex hN u ⟨k1, Nat.mod_lt _ (by omega)⟩)
      (le_max_vertex hN u ⟨k2, Nat.mod_lt _ (by omega)⟩))
  · apply Finset.sup'_le
    intro k _
    have h := dot_le_eucNorm_mul u (vertexR N k)
    have hv : eucNorm (vertexR N k) = 1 := by
      unfold eucNorm; rw [vertexR_normSq hN]; simp
    simpa [hv] using h

/-- The zonotope `Z(g) = { ∑_{j < 2N} t_j g_j | ∀ j, |t_j| ≤ 1 }`. -/
def zonotope (N : ℕ) : Set (ℝ × ℝ) :=
  { x | ∃ t : Fin (2 * N) → ℝ, (∀ j, |t j| ≤ 1) ∧
      x = (∑ j : Fin (2 * N), t j * (genR N j).1,
           ∑ j : Fin (2 * N), t j * (genR N j).2) }

/-- **D-01 Geometric sandwich**: `c_N B_2 ⊆ conv{v_k} ⊆ Z(g) ⊆ B_2`. -/
@[main_result, folklore]
theorem zonotope_ball_sandwich {N : ℕ} (hN : 0 < N) :
    (∀ x : ℝ × ℝ, eucNorm x ≤ MeanWidthBudget.factor N → x ∈ zonotope N) ∧
    (∀ x : ℝ × ℝ, x ∈ zonotope N → eucNorm x ≤ 1) := by
  constructor
  · intro x hx
    have hconv : Convex ℝ (zonotope N) := by
      rintro a ⟨ta, hta, rfl⟩ b ⟨tb, htb, rfl⟩ α β hα hβ hab
      refine ⟨fun j ↦ α * ta j + β * tb j, fun j ↦ ?_, ?_⟩
      · calc |α * ta j + β * tb j|
            ≤ |α * ta j| + |β * tb j| := abs_add_le _ _
          _ = α * |ta j| + β * |tb j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left (hta j) hα)
              (mul_le_mul_of_nonneg_left (htb j) hβ)
          _ = 1 := by linarith
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
    have hv_mem : ∀ k : ℕ, k < 4 * N → vertexR N k ∈ zonotope N := by
      intro k hk
      by_cases hlt : k < 2 * N
      · refine ⟨fun j ↦ if j.val < k then (1 : ℝ) else -1, fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> norm_num
        · unfold vertexR genR toReal
          rw [vertexQ_eq_signed_sum_genQ hN (by omega)]; push_cast
          apply Prod.ext
          · dsimp only; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
          · dsimp only; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
      · let k' := k - 2 * N
        refine ⟨fun j ↦ if j.val < k' then (-1 : ℝ) else 1, fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> norm_num
        · have hsym : vertexQ N k = (-(vertexQ N k').1, -(vertexQ N k').2) := by
            rw [show k = k' + 2 * N by omega, vertexQ_add_two_mul hN k']
          unfold vertexR genR toReal
          rw [hsym, vertexQ_eq_signed_sum_genQ hN (k := k') (by omega)]; push_cast
          apply Prod.ext
          · dsimp only; rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
          · dsimp only; rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    have h0_mem : (0 : ℝ × ℝ) ∈ zonotope N :=
      ⟨fun _ ↦ 0, fun _ ↦ by norm_num, by ext <;> simp⟩
    obtain ⟨i, hi, q, α, β, hα, hβ, hx1, hx2, hdot_eq⟩ := exists_rotated_cone hN x
    set k1 := (i + q * N) % (4 * N)
    set k2 := (i + 1 + q * N) % (4 * N)
    have hnv1 : (vertexR N k1).1 ^ 2 + (vertexR N k1).2 ^ 2 = 1 := vertexR_normSq hN k1
    have hnv2 : (vertexR N k2).1 ^ 2 + (vertexR N k2).2 ^ 2 = 1 := vertexR_normSq hN k2
    let m : ℝ × ℝ := (((vertexR N k1).1 + (vertexR N k2).1) / 2,
                      ((vertexR N k1).2 + (vertexR N k2).2) / 2)
    have hm_sq : normSq m = (1 + dot (vertexR N k1) (vertexR N k2)) / 2 := by
      change (((vertexR N k1).1 + (vertexR N k2).1) / 2) ^ 2 +
        (((vertexR N k1).2 + (vertexR N k2).2) / 2) ^ 2 =
        (1 + ((vertexR N k1).1 * (vertexR N k2).1 + (vertexR N k1).2 * (vertexR N k2).2)) / 2
      linarith
    have hm_ge : MeanWidthBudget.factor N ^ 2 ≤ normSq m := by
      rw [hm_sq, hdot_eq]
      have hm := facet_midpoint_normSq hN hi
      dsimp only at hm
      have hv1 := vertexR_normSq hN i
      have hv2 := vertexR_normSq hN (i + 1)
      have heq : (1 + dot (vertexR N i) (vertexR N (i + 1))) / 2 =
          1 - (N : ℝ) ^ 2 / (((N : ℝ) ^ 2 + (i : ℝ) ^ 2) *
            ((N : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← hm]; unfold dot normSq at hv1 hv2 ⊢; linarith
      rw [heq]; exact factor_sq_le_facet_midpoint_normSq hN hi
    have hcf := MeanWidthBudget.factor_pos hN
    have hm_norm_ge : MeanWidthBudget.factor N ≤ eucNorm m := by
      have : MeanWidthBudget.factor N ^ 2 ≤ eucNorm m ^ 2 := by rwa [eucNorm_sq]
      nlinarith [eucNorm_nonneg m]
    have hm_pos : 0 < eucNorm m := hcf.trans_le hm_norm_ge
    have hxm_eq : dot x m = (α + β) * normSq m := by
      unfold m dot normSq; rw [hx1, hx2]; nlinarith
    have hxm_le : dot x m ≤ normSq m := by
      calc dot x m
          ≤ eucNorm x * eucNorm m := dot_le_eucNorm_mul x m
        _ ≤ MeanWidthBudget.factor N * eucNorm m := mul_le_mul_of_nonneg_right hx hm_pos.le
        _ ≤ eucNorm m * eucNorm m := mul_le_mul_of_nonneg_right hm_norm_ge hm_pos.le
        _ = normSq m := by rw [← pow_two, eucNorm_sq]
    have hab_le : α + β ≤ 1 := by
      have hm_sq_pos : 0 < normSq m := by rw [← eucNorm_sq]; positivity
      nlinarith
    have hx_eq : x = α • vertexR N k1 + β • vertexR N k2 + (1 - α - β) • (0 : ℝ × ℝ) := by
      ext <;> simp [hx1, hx2]
    rw [hx_eq]
    have hk1_mem := hv_mem k1 (Nat.mod_lt _ (by omega))
    have hk2_mem := hv_mem k2 (Nat.mod_lt _ (by omega))
    by_cases hsum : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      simpa [hα0, hβ0] using h0_mem
    · have hsp : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hsum)
      have hmid : (α / (α + β)) • vertexR N k1 + (β / (α + β)) • vertexR N k2 ∈ zonotope N :=
        hconv hk1_mem hk2_mem (div_nonneg hα hsp.le) (div_nonneg hβ hsp.le)
          (by field_simp [hsp.ne'])
      have hcomb := hconv hmid h0_mem hsp.le (by linarith : 0 ≤ 1 - (α + β)) (by ring)
      convert hcomb using 1
      ext <;> simp [smul_add, smul_smul] <;> field_simp [hsp.ne']
  · rintro y ⟨t, ht, rfl⟩
    set x : ℝ × ℝ := (∑ j : Fin (2 * N), t j * (genR N j).1,
                      ∑ j : Fin (2 * N), t j * (genR N j).2)
    have hsup := (zonotope_support_sandwich hN x).2
    have hdot_le : dot x x ≤ ∑ j : Fin (2 * N), |dot x (genR N j)| := by
      have hdx : dot x x = ∑ j : Fin (2 * N), t j * dot x (genR N j) := by
        unfold dot
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hdx]
      apply Finset.sum_le_sum; intro j _
      calc t j * dot x (genR N j)
          ≤ |t j * dot x (genR N j)| := le_abs_self _
        _ = |t j| * |dot x (genR N j)| := abs_mul _ _
        _ ≤ 1 * |dot x (genR N j)| := mul_le_mul_of_nonneg_right (ht j) (abs_nonneg _)
        _ = |dot x (genR N j)| := one_mul _
    have hsq : eucNorm x ^ 2 ≤ eucNorm x := by
      rw [eucNorm_sq]
      have : dot x x = normSq x := by unfold dot normSq; ring
      linarith
    nlinarith [eucNorm_nonneg x]

/-- Rational directional price `w_N(A) = ∑_{j < 2N} (max_{x ∈ A} g_j·x - min_{x ∈ A} g_j·x)`. -/
def dirPrice (N : ℕ) (A : Finset (ℝ × ℝ)) : ℝ :=
  if hA : A.Nonempty then
    ∑ j : Fin (2 * N),
      (A.sup' hA (fun x ↦ dot (genR N j) x) - A.inf' hA (fun x ↦ dot (genR N j) x))
  else 0

/-- **D-01 Directional price approximation**: for any finite set `A` with
polygonal hull edge list `edges` (counting a segment twice and a singleton empty)
such that `dirWidth A g_j = (1/2) ∑_e |⟨g_j, e⟩|`, the directional price equals
`(1/2) ∑_e h_{P_N}(e)` and satisfies `c_N W(A) ≤ w_N(A) ≤ W(A)`. -/
@[main_result, folklore]
theorem dirPrice_sandwich {N : ℕ} (hN : 0 < N) (A : Finset (ℝ × ℝ))
    (edges : List (ℝ × ℝ))
    (hproj : ∀ j : Fin (2 * N),
      (if hA : A.Nonempty then
        A.sup' hA (fun x ↦ dot (genR N j) x) - A.inf' hA (fun x ↦ dot (genR N j) x)
      else 0) = (edges.map fun e ↦ |dot (genR N j) e|).sum / 2) :
    let W := (edges.map eucNorm).sum / 2
    dirPrice N A = (edges.map fun e ↦ ∑ j : Fin (2 * N), |dot e (genR N j)|).sum / 2 ∧
    MeanWidthBudget.factor N * W ≤ dirPrice N A ∧
    dirPrice N A ≤ W := by
  dsimp only
  have hsum_swap : ∀ (es : List (ℝ × ℝ)),
      ∑ j : Fin (2 * N), (es.map fun e ↦ |dot (genR N j) e|).sum =
        (es.map fun e ↦ ∑ j : Fin (2 * N), |dot e (genR N j)|).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      have : dot (genR N j) e = dot e (genR N j) := by unfold dot; ring
      rw [this]
  have heq : dirPrice N A = (edges.map fun e ↦ ∑ j : Fin (2 * N), |dot e (genR N j)|).sum / 2 := by
    have hl : dirPrice N A = ∑ j : Fin (2 * N), (edges.map fun e ↦ |dot (genR N j) e|).sum / 2 := by
      unfold dirPrice
      by_cases hA : A.Nonempty
      · simp only [hA, ↓reduceDIte]
        exact Finset.sum_congr rfl fun j _ ↦ by simpa [hA] using hproj j
      · simp only [hA, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero; intro j _
        simpa [hA] using (hproj j).symm
    rw [hl, ← Finset.sum_div, hsum_swap]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hlist : ∀ es : List (ℝ × ℝ),
        MeanWidthBudget.factor N * (es.map eucNorm).sum ≤
          (es.map fun e ↦ ∑ j : Fin (2 * N), |dot e (genR N j)|).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (zonotope_support_sandwich hN e).1 ih
    linarith [hlist edges]
  · rw [heq]
    have hlist : ∀ es : List (ℝ × ℝ),
        (es.map fun e ↦ ∑ j : Fin (2 * N), |dot e (genR N j)|).sum ≤ (es.map eucNorm).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (zonotope_support_sandwich hN e).2 ih
    linarith [hlist edges]

/-! ### D-03: General dyadic collinear capacity-precision obstruction family -/

/-- The `m = 2N` positive weights `a_j = -(g_j)_x` summing to `1`. -/
def collinWeight (N : ℕ) (j : Fin (2 * N)) : ℚ := -(genQ N j).1

/-- Exact floor identity for the collinear family: whenever `D * a_j` is an
integer and `0 < a_j < 1`, `⌊(D - 1) * a_j⌋ = D * a_j - 1`. -/
theorem floor_collin_weight {N D : ℕ} (hN : 0 < N) (j : Fin (2 * N))
    (hint : ∃ t : ℤ, (D : ℚ) * collinWeight N j = t) :
    (⌊((D : ℚ) - 1) * collinWeight N j⌋ : ℚ) = (D : ℚ) * collinWeight N j - 1 := by
  obtain ⟨t, ht⟩ := hint
  have hpos : 0 < collinWeight N j := neg_genQ_x_pos hN j.isLt
  have hlt1 : collinWeight N j < 1 := neg_genQ_x_lt_one hN j.isLt
  have heq : ((D : ℚ) - 1) * collinWeight N j = (t : ℚ) - collinWeight N j := by
    rw [sub_mul, one_mul, ht]
  have hfl : ⌊((D : ℚ) - 1) * collinWeight N j⌋ = t - 1 := by
    rw [heq]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, Int.cast_sub, Int.cast_one, ← ht]

/-- Summing the floored directional step penalties over all `2N` generators
gives exactly `D - 2N`. -/
@[main_result, folklore]
theorem sum_floor_collin_weight {N D : ℕ} (hN : 0 < N)
    (hint : ∀ j : Fin (2 * N), ∃ t : ℤ, (D : ℚ) * collinWeight N j = t) :
    ∑ j : Fin (2 * N), (⌊((D : ℚ) - 1) * collinWeight N j⌋ : ℚ) = (D : ℚ) - (2 * N : ℚ) := by
  calc
    ∑ j : Fin (2 * N), (⌊((D : ℚ) - 1) * collinWeight N j⌋ : ℚ)
      = ∑ j : Fin (2 * N), ((D : ℚ) * collinWeight N j - 1) :=
        Finset.sum_congr rfl fun j _ ↦ floor_collin_weight hN j (hint j)
    _ = (D : ℚ) * (∑ j : Fin (2 * N), collinWeight N j) - (2 * N : ℚ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    _ = (D : ℚ) - (2 * N : ℚ) := by
        rw [show (∑ j : Fin (2 * N), collinWeight N j) = 1 from sum_neg_genQ_x hN, mul_one]

/-- Maximum 1-indexed coordinate of a subset of `Fin n` (`0` for `∅`). -/
def maxIdx {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  if hS : S.Nonempty then (S.max' hS).val + 1 else 0

theorem card_le_maxIdx {n : ℕ} (S : Finset (Fin n)) : S.card ≤ maxIdx S := by
  unfold maxIdx
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]
    have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ (S.max' hS).val) :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.le_max' i hi⟩
    calc S.card
        ≤ (Finset.univ.filter (fun i : Fin n ↦ i.val ≤ (S.max' hS).val)).card :=
          Finset.card_le_card hsub
      _ = (Finset.range ((S.max' hS).val + 1)).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]; omega
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; simp only [Finset.mem_range] at hm
            exact ⟨⟨m, by have := (S.max' hS).isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm⟩, rfl⟩
      _ = (S.max' hS).val + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

theorem maxIdx_le {n : ℕ} (S : Finset (Fin n)) : maxIdx S ≤ n := by
  unfold maxIdx
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]; have := (S.max' hS).isLt; omega
  · simp [hS]

/-- **D-03 General dyadic collinear capacity-precision obstruction**:
For any `N ≥ 1`, `n ≥ 1`, common positive denominator `D` of the `2N` weights
`a_j = -(g_j)_x`, and quantum `Q > 0` (in particular `Q = 2^{-p}`):
* The rounded objective is uniquely minimized by `S = univ` with value `-n Q`.
* For `N ≥ 2`, the true (and directional) objective is uniquely minimized by
  `S = ∅` with value `0`.
* The exact dual gap is `n (2N - 1) Q`, and the true error of the rounded
  minimizer is `n (2N - 2) Q`.
* For `Q = 2^{-p}`, achieving dual gap `≤ ε` requires `2^p ≥ n (2N - 1) / ε`. -/
@[main_result, folklore]
theorem collinear_precision_obstruction {N n D : ℕ} (hN : 0 < N) (hn : 0 < n) (hD : 0 < D)
    {Q : ℚ} (hQ : 0 < Q)
    (hint : ∀ j : Fin (2 * N), ∃ t : ℤ, (D : ℚ) * collinWeight N j = t) :
    let m : ℚ := 2 * N
    let reward : ℚ := ((D : ℚ) - m + 1) * Q
    let trueObj (S : Finset (Fin n)) : ℚ :=
      (maxIdx S : ℚ) * ((D : ℚ) - 1) * Q - (S.card : ℚ) * reward
    let roundedObj (S : Finset (Fin n)) : ℚ :=
      (maxIdx S : ℚ) * (∑ j : Fin (2 * N), (⌊((D : ℚ) - 1) * collinWeight N j⌋ : ℚ)) * Q -
        (S.card : ℚ) * reward
    (roundedObj Finset.univ = -(n : ℚ) * Q) ∧
    (∀ S : Finset (Fin n), S ≠ Finset.univ → roundedObj Finset.univ < roundedObj S) ∧
    (trueObj Finset.univ - roundedObj Finset.univ = (n : ℚ) * (2 * N - 1) * Q) ∧
    (2 ≤ N →
      trueObj ∅ = 0 ∧
      (∀ S : Finset (Fin n), S ≠ ∅ → trueObj ∅ < trueObj S) ∧
      trueObj Finset.univ - trueObj ∅ = (n : ℚ) * (2 * N - 2) * Q) := by
  dsimp only
  have hsum := sum_floor_collin_weight hN hint
  have hD_ge : 2 * N ≤ D := by
    have hge1 : ∀ j : Fin (2 * N), (1 : ℚ) ≤ (D : ℚ) * collinWeight N j := by
      intro j
      obtain ⟨t, ht⟩ := hint j
      have hpos : (0 : ℚ) < (D : ℚ) * collinWeight N j :=
        mul_pos (by exact_mod_cast hD) (neg_genQ_x_pos hN j.isLt)
      rw [ht] at hpos ⊢
      have htpos : (0 : ℤ) < t := by exact_mod_cast hpos
      exact_mod_cast htpos
    have hsum_ge : (2 * N : ℚ) ≤ ∑ j : Fin (2 * N), (D : ℚ) * collinWeight N j := by
      calc (2 * N : ℚ) = ∑ _j : Fin (2 * N), (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hge1 j
    rw [← Finset.mul_sum, show (∑ j : Fin (2 * N), collinWeight N j) = 1 from sum_neg_genQ_x hN,
      mul_one] at hsum_ge
    exact_mod_cast hsum_ge
  have hmax_univ : maxIdx (Finset.univ : Finset (Fin n)) = n := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    unfold maxIdx; simp only [hne, ↓reduceDIte]
    have hle : ((Finset.univ : Finset (Fin n)).max' hne).val ≤ n - 1 := by
      have := ((Finset.univ : Finset (Fin n)).max' hne).isLt; omega
    have hge : n - 1 ≤ ((Finset.univ : Finset (Fin n)).max' hne).val :=
      Finset.le_max' (Finset.univ : Finset (Fin n)) ⟨n - 1, by omega⟩ (Finset.mem_univ _)
    omega
  have hrew_nn : (0 : ℚ) ≤ ((D : ℚ) - 2 * N + 1) * Q := by
    have : (2 * N : ℚ) ≤ D := by exact_mod_cast hD_ge
    nlinarith
  have hrew_pos : (0 : ℚ) < ((D : ℚ) - 2 * N + 1) * Q := by
    have : (2 * N : ℚ) ≤ D := by exact_mod_cast hD_ge
    nlinarith
  have hru : (maxIdx (Finset.univ : Finset (Fin n)) : ℚ) *
      (∑ j : Fin (2 * N), (⌊((D : ℚ) - 1) * collinWeight N j⌋ : ℚ)) * Q -
      ((Finset.univ : Finset (Fin n)).card : ℚ) * (((D : ℚ) - 2 * N + 1) * Q) =
      -(n : ℚ) * Q := by
    rw [hsum, hmax_univ, Finset.card_univ, Fintype.card_fin]; ring
  refine ⟨hru, ?_, ?_, ?_⟩
  · intro S hne
    rw [hru, hsum]
    have hcard_le : (S.card : ℚ) ≤ (maxIdx S : ℚ) := by exact_mod_cast card_le_maxIdx S
    have hmax_le : (maxIdx S : ℚ) ≤ (n : ℚ) := by exact_mod_cast maxIdx_le S
    have hcard_lt : S.card < n := by
      have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
      simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    have hrewrite : (maxIdx S : ℚ) * ((D : ℚ) - 2 * N) * Q -
        (S.card : ℚ) * (((D : ℚ) - 2 * N + 1) * Q) =
        ((maxIdx S : ℚ) - (S.card : ℚ)) * (((D : ℚ) - 2 * N + 1) * Q) -
        (maxIdx S : ℚ) * Q := by ring
    rw [hrewrite]
    by_cases hcm : S.card < maxIdx S
    · have hdiff : (0 : ℚ) < (maxIdx S : ℚ) - (S.card : ℚ) := by
        have : (S.card : ℚ) < (maxIdx S : ℚ) := by exact_mod_cast hcm
        linarith
      nlinarith [mul_pos hdiff hrew_pos]
    · have hce : (S.card : ℚ) = (maxIdx S : ℚ) := by
        exact_mod_cast (le_antisymm (card_le_maxIdx S) (not_lt.mp hcm))
      have hm_lt : (maxIdx S : ℚ) < (n : ℚ) := by
        rw [← hce]; exact_mod_cast hcard_lt
      nlinarith
  · rw [hru, hmax_univ, Finset.card_univ, Fintype.card_fin]; ring
  · intro hN2
    have h0 : (maxIdx (∅ : Finset (Fin n)) : ℚ) * ((D : ℚ) - 1) * Q -
        ((∅ : Finset (Fin n)).card : ℚ) * (((D : ℚ) - 2 * N + 1) * Q) = 0 := by
      simp [maxIdx]
    refine ⟨h0, ?_, ?_⟩
    · intro S hne
      rw [h0]
      have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hm_pos : (1 : ℚ) ≤ (maxIdx S : ℚ) := by
        unfold maxIdx; simp only [hS, ↓reduceDIte]
        exact_mod_cast Nat.succ_pos _
      have hcard_le : (S.card : ℚ) ≤ (maxIdx S : ℚ) := by exact_mod_cast card_le_maxIdx S
      have hN2q : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN2
      have hrewrite : (maxIdx S : ℚ) * ((D : ℚ) - 1) * Q -
          (S.card : ℚ) * (((D : ℚ) - 2 * N + 1) * Q) =
          ((maxIdx S : ℚ) - (S.card : ℚ)) * (((D : ℚ) - 2 * N + 1) * Q) +
          (maxIdx S : ℚ) * (2 * (N : ℚ) - 2) * Q := by ring
      rw [hrewrite]
      have ht1 : 0 ≤ ((maxIdx S : ℚ) - (S.card : ℚ)) * (((D : ℚ) - 2 * N + 1) * Q) :=
        mul_nonneg (by linarith) hrew_nn
      have ht2 : 0 < (maxIdx S : ℚ) * (2 * (N : ℚ) - 2) * Q :=
        mul_pos (mul_pos (by linarith) (by linarith)) hQ
      linarith
    · rw [h0, hmax_univ, Finset.card_univ, Fintype.card_fin]; ring

/-- Dyadic specialization (`Q = 2^{-p}`): any floored-capacity certificate with
width `≤ ε` on the collinear family must satisfy `n (2N - 1) / ε ≤ 2^p`. -/
@[main_result, folklore]
theorem collinear_precision_lower_bound {N n p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hwidth : (n : ℝ) * (2 * (N : ℝ) - 1) / (2 : ℝ) ^ p ≤ ε) :
    (n : ℝ) * (2 * (N : ℝ) - 1) / ε ≤ (2 : ℝ) ^ p := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  rw [div_le_iff₀ hε]
  have := (div_le_iff₀ h2p).mp hwidth
  linarith

end OptimizationDynamics.MeanWidth.ZonotopeOracle
