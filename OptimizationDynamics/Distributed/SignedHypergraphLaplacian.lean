/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef
import OptimizationDynamics.Distributed.DirectedWeightBalanced

/-!
# Signed graph Laplacians and hypergraph Laplacians

This module formalizes two generalizations of the simple graph Laplacian (`21.02`, `[chung1997]`):

* **Signed graph Laplacian** (`signedLapMatrix`): positive semidefiniteness, mirror quadratic
  form, and the Harary/Altafini structural balance characterization: on a connected signed graph,
  `signedLapMatrix w` is positive definite if and only if the signed graph is unbalanced.
* **Hypergraph Laplacian** (`hypergraphLapMatrix`): clique-expansion Laplacian for weighted
  hypergraphs, quadratic form, positive semidefiniteness, and algebraic connectivity positivity
  characterizing hypergraph connectedness.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Distributed

section SignedAndHypergraphLaplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signed graph Laplacian `L_σ = D_{|w|} - w` for a symmetric signed weight matrix `w`. -/
def signedLapMatrix (w : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ ∑ j : V, |w i j|) - w

/-- Structural balance of a signed graph: there exists a `±1` gauge `s` such that
`s i * s j = sgn(w i j)` along every nonzero edge. -/
def IsStructurallyBalanced (w : Matrix V V ℝ) : Prop :=
  ∃ s : V → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i j, w i j ≠ 0 → s i * s j = if 0 < w i j then 1 else -1

/-- Support simple graph of a symmetric weight matrix `w` (loopless, edge iff `w i j ≠ 0`). -/
def signedSupportGraph (w : Matrix V V ℝ) (hw : w.IsSymm) : SimpleGraph V where
  Adj i j := i ≠ j ∧ w i j ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [← hw.apply]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem signedLapMatrix_isHermitian {w : Matrix V V ℝ} (hw : w.IsSymm) :
    (signedLapMatrix w).IsHermitian := by
  ext i j
  simp only [signedLapMatrix, Matrix.sub_apply, conjTranspose_apply, star_trivial, diagonal_apply]
  have h := hw.apply j i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, h]

/-- Quadratic form of the signed graph Laplacian:
`xᵀ L_σ x = (1 / 2) ∑_{i,j} (if 0 ≤ w_{ij} then w_{ij} (x_i - x_j)² else (-w_{ij}) (x_i + x_j)²)`.
-/
theorem signedLapMatrix_quadForm {w : Matrix V V ℝ} (hw : w.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (signedLapMatrix w *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if 0 ≤ w i j then w i j * (x i - x j) ^ 2 else (-w i j) * (x i + x j) ^ 2 := by
  have hLHS : x ⬝ᵥ (signedLapMatrix w *ᵥ x) =
      ∑ i : V, (∑ j : V, |w i j|) * x i ^ 2 - ∑ i : V, ∑ j : V, w i j * x i * x j := by
    simp only [signedLapMatrix, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ↓reduceIte]
      refine sum_congr rfl fun i _ ↦ by ring
    · simp only [dotProduct, mulVec]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have hRHS : ∑ i : V, ∑ j : V,
        (if 0 ≤ w i j then w i j * (x i - x j) ^ 2 else (-w i j) * (x i + x j) ^ 2) =
      2 * ∑ i : V, (∑ j : V, |w i j|) * x i ^ 2 - 2 * ∑ i : V, ∑ j : V, w i j * x i * x j := by
    have hexp (i j : V) :
        (if 0 ≤ w i j then w i j * (x i - x j) ^ 2 else (-w i j) * (x i + x j) ^ 2) =
          |w i j| * x i ^ 2 + |w i j| * x j ^ 2 - 2 * (w i j * x i * x j) := by
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have h1 (i : V) : ∑ j : V, |w i j| * x i ^ 2 = (∑ j : V, |w i j|) * x i ^ 2 :=
      (sum_mul _ _ _).symm
    have h2 : ∑ i : V, ∑ j : V, |w i j| * x j ^ 2 =
        ∑ j : V, (∑ i : V, |w j i|) * x j ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul]
      congr 1; exact sum_congr rfl fun i _ ↦ by rw [hw.apply i j]
    simp_rw [h1]; rw [h2]; ring
  rw [hLHS, hRHS]; ring

theorem signedLapMatrix_posSemidef {w : Matrix V V ℝ} (hw : w.IsSymm) :
    (signedLapMatrix w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨signedLapMatrix_isHermitian hw, fun x ↦ ?_⟩
  rw [star_trivial, signedLapMatrix_quadForm hw x]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  split_ifs with h <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]

/-- **Signed graph Laplacian definiteness theorem (`[chung1997]`).** On a connected symmetric
signed graph, `signedLapMatrix w` is strictly positive definite if and only if the signed graph is
structurally unbalanced. This differs from `[chung1997]` by extending Laplacian definiteness from
unsigned simple graphs to arbitrary symmetric signed weight matrices. -/
@[main_result, cite chung1997 "Chapter 1, signed Laplacian definiteness" (relation := adapted)]
theorem signed_lap_matrix_pos_def_iff_not_balanced [Nonempty V] {w : Matrix V V ℝ}
    (hw : w.IsSymm) (hconn : (signedSupportGraph w hw).Connected) :
    (signedLapMatrix w).PosDef ↔ ¬ IsStructurallyBalanced w := by
  have hzero_iff (x : V → ℝ) :
      x ⬝ᵥ (signedLapMatrix w *ᵥ x) = 0 ↔
        ∀ i j : V, w i j ≠ 0 → x i = if 0 < w i j then x j else -x j := by
    rw [signedLapMatrix_quadForm hw x]
    constructor
    · intro h0 i j hne
      have hsum0 : ∑ a : V, ∑ b : V,
          (if 0 ≤ w a b then w a b * (x a - x b) ^ 2 else (-w a b) * (x a + x b) ^ 2) = 0 :=
        by linarith
      have hnn (a b : V) : 0 ≤
          (if 0 ≤ w a b then w a b * (x a - x b) ^ 2 else (-w a b) * (x a + x b) ^ 2) := by
        split_ifs with h <;> nlinarith [sq_nonneg (x a - x b), sq_nonneg (x a + x b)]
      have hrow := (sum_eq_zero_iff_of_nonneg fun a _ ↦
        sum_nonneg fun b _ ↦ hnn a b).mp hsum0 i (mem_univ i)
      have hterm := (sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn i b).mp hrow j (mem_univ j)
      by_cases hpos : 0 < w i j
      · simp only [hpos.le, ↓reduceIte, hpos] at hterm ⊢
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hne))
      · have hneg : w i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        simp only [not_le.mpr hneg, ↓reduceIte, hpos] at hterm ⊢
        linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (by linarith))]
    · intro h
      have ht (i j : V) :
          (if 0 ≤ w i j then w i j * (x i - x j) ^ 2 else (-w i j) * (x i + x j) ^ 2) = 0 := by
        by_cases hne : w i j = 0
        · simp [hne]
        · have hij := h i j hne
          by_cases hpos : 0 < w i j
          · simp only [hpos, ↓reduceIte] at hij; simp [hpos.le, hij]
          · have hneg : w i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
            simp only [hpos, ↓reduceIte] at hij
            simp only [not_le.mpr hneg, ↓reduceIte, hij]; ring
      refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ht i j)
  constructor
  · intro hpd ⟨s, hs, hbal⟩
    have hs_ne : s ≠ 0 := by
      intro h0; obtain ⟨v0⟩ := ‹Nonempty V›
      have hv : s v0 = 0 := congrFun h0 v0
      rcases hs v0 with h | h <;> linarith
    have hq0 : s ⬝ᵥ (signedLapMatrix w *ᵥ s) = 0 := (hzero_iff s).mpr fun i j hne ↦ by
      have hb := hbal i j hne
      rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> by_cases hp : 0 < w i j
      · simp [hi, hj, hp]
      · simp [hi, hj, hp] at hb; norm_num at hb
      · simp [hi, hj, hp] at hb; norm_num at hb
      · simp [hi, hj, hp]
      · simp [hi, hj, hp] at hb; norm_num at hb
      · simp [hi, hj, hp]
      · simp [hi, hj, hp]
      · simp [hi, hj, hp] at hb; norm_num at hb
    have hpos : 0 < s ⬝ᵥ (signedLapMatrix w *ᵥ s) := by
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hs_ne
      simpa [star_trivial] using this
    linarith
  · intro hnot_bal
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨signedLapMatrix_isHermitian hw, fun x hx ↦ ?_⟩
    have hnn : 0 ≤ x ⬝ᵥ (signedLapMatrix w *ᵥ x) := by
      have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (signedLapMatrix_posSemidef hw)).2 x
      simpa [star_trivial] using this
    rw [star_trivial]
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hnot_bal ?_)
    have hedge := (hzero_iff x).mp h0
    have habs_const : ∀ i j : V, |x i| = |x j| := by
      have hwalk : ∀ {i j : V}, (signedSupportGraph w hw).Walk i j → |x i| = |x j| := by
        intro i j p
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih =>
          have hstep := hedge a b hab.2
          have habs : |x a| = |x b| := by
            split_ifs at hstep
            · rw [hstep]
            · rw [hstep, abs_neg]
          exact habs.trans ih
      intro i j; exact hwalk (hconn.preconnected i j).some
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hv0_ne : x v0 ≠ 0 := by
      intro h; apply hx; ext i
      exact abs_eq_zero.mp ((habs_const i v0).trans (by simp [h]))
    let s : V → ℝ := fun i ↦ x i / |x v0|
    refine ⟨s, fun i ↦ ?_, fun i j hne ↦ ?_⟩
    · have habs : |x i| = |x v0| := habs_const i v0
      have hpos : 0 < |x v0| := abs_pos.mpr hv0_ne
      rcases abs_cases (x i) with ⟨_, _⟩ | ⟨_, _⟩
      · left; dsimp [s]; field_simp [ne_of_gt hpos]; linarith
      · right; dsimp [s]; field_simp [ne_of_gt hpos]; linarith
    · have hij := hedge i j hne
      have hpos : 0 < |x v0| := abs_pos.mpr hv0_ne
      have hsj_sq : s j ^ 2 = 1 := by
        have habs : |x j| = |x v0| := habs_const j v0
        dsimp [s]; rw [div_pow, ← sq_abs (x j), habs]; field_simp [ne_of_gt hpos]
      split_ifs at hij ⊢
      · dsimp [s] at hsj_sq ⊢
        calc
          x i / |x v0| * (x j / |x v0|) = (x j / |x v0|) ^ 2 := by rw [hij]; ring
          _ = 1 := hsj_sq
      · dsimp [s] at hsj_sq ⊢
        calc
          x i / |x v0| * (x j / |x v0|) = -((x j / |x v0|) ^ 2) := by rw [hij]; ring
          _ = -1 := by rw [hsj_sq]

/-- Clique-expansion hypergraph Laplacian for hyperedges `E : ι → Finset V` with weights `w`. -/
noncomputable def hypergraphLapMatrix {ι : Type*} [Fintype ι] (E : ι → Finset V)
    (w : ι → ℝ) : Matrix V V ℝ :=
  fun u v ↦
    (if u = v then ∑ e : ι, if u ∈ E e then w e else 0 else 0) -
      ∑ e : ι, if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0

/-- Underlying clique-expansion simple graph of a weighted hypergraph. -/
def hypergraphCliqueGraph {ι : Type*} (E : ι → Finset V) (w : ι → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : ι, 0 < w e ∧ u ∈ E e ∧ v ∈ E e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, hw, hu, hv⟩ := h.2; ⟨e, hw, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype V] in
theorem hypergraphLapMatrix_isHermitian {ι : Type*} [Fintype ι] (E : ι → Finset V)
    (w : ι → ℝ) : (hypergraphLapMatrix E w).IsHermitian := by
  ext u v
  simp only [hypergraphLapMatrix, conjTranspose_apply, star_trivial]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv, and_comm]

theorem hypergraphLapMatrix_mulVec_one {ι : Type*} [Fintype ι] (E : ι → Finset V)
    (w : ι → ℝ) : hypergraphLapMatrix E w *ᵥ (1 : V → ℝ) = 0 := by
  ext u
  simp only [hypergraphLapMatrix, mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm]
  have hinner (e : ι) :
      ∑ v : V, (if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0) =
        if u ∈ E e then w e else 0 := by
    by_cases hu : u ∈ E e
    · simp only [hu, true_and, ↓reduceIte]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      have hcard_ne : ((E e).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨u, hu⟩).ne'
      field_simp [hcard_ne]
    · simp [hu]
  simp_rw [hinner, sub_self]

/-- Quadratic form of the hypergraph Laplacian:
`xᵀ L_H x = (1 / 2) ∑_e (w e / |E e|) ∑_{u ∈ E e} ∑_{v ∈ E e} (x u - x v)²`. -/
theorem hypergraphLapMatrix_quadForm {ι : Type*} [Fintype ι] (E : ι → Finset V)
    (w : ι → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLapMatrix E w *ᵥ x) =
      (1 / 2 : ℝ) * ∑ e : ι, (w e / (E e).card) *
        ∑ u ∈ E e, ∑ v ∈ E e, (x u - x v) ^ 2 := by
  have hLHS : x ⬝ᵥ (hypergraphLapMatrix E w *ᵥ x) =
      ∑ e : ι, (∑ u ∈ E e, w e * x u ^ 2 -
        (w e / (E e).card) * ∑ u ∈ E e, ∑ v ∈ E e, x u * x v) := by
    simp only [hypergraphLapMatrix, dotProduct, mulVec, sub_mul, sum_sub_distrib, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    have h1 : ∑ u : V, x u * (∑ e : ι, if u ∈ E e then w e else 0) * x u =
        ∑ e : ι, ∑ u ∈ E e, w e * x u ^ 2 := by
      calc
        ∑ u : V, x u * (∑ e : ι, if u ∈ E e then w e else 0) * x u
          = ∑ u : V, ∑ e : ι, if u ∈ E e then w e * x u ^ 2 else 0 := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [mul_sum, sum_mul]
            exact sum_congr rfl fun e _ ↦ by split_ifs <;> ring
        _ = ∑ e : ι, ∑ u : V, if u ∈ E e then w e * x u ^ 2 else 0 := sum_comm
        _ = ∑ e : ι, ∑ u ∈ E e, w e * x u ^ 2 := by
            refine sum_congr rfl fun e _ ↦ by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have h2 : ∑ u : V, x u * ∑ v : V,
          (∑ e : ι, if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0) * x v =
        ∑ e : ι, (w e / (E e).card) * ∑ u ∈ E e, ∑ v ∈ E e, x u * x v := by
      have ha : ∑ u : V, x u * ∑ v : V,
            (∑ e : ι, if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0) * x v =
          ∑ u : V, ∑ v : V, ∑ e : ι,
            if u ∈ E e ∧ v ∈ E e then (w e / (E e).card) * (x u * x v) else 0 := by
        refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
        rw [sum_mul, mul_sum]; exact sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      rw [ha]
      have hswap : ∑ u : V, ∑ v : V, ∑ e : ι,
            (if u ∈ E e ∧ v ∈ E e then (w e / (E e).card) * (x u * x v) else 0) =
          ∑ e : ι, ∑ u : V, ∑ v : V,
            if u ∈ E e ∧ v ∈ E e then (w e / (E e).card) * (x u * x v) else 0 := by
        rw [sum_comm]
        calc
          ∑ v : V, ∑ u : V, ∑ e : ι, _ = ∑ v : V, ∑ e : ι, ∑ u : V, _ :=
            sum_congr rfl fun _ _ ↦ sum_comm
          _ = ∑ e : ι, ∑ v : V, ∑ u : V, _ := sum_comm
          _ = ∑ e : ι, ∑ u : V, ∑ v : V, _ := sum_congr rfl fun _ _ ↦ sum_comm
      rw [hswap]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [mul_sum]
      have hu : ∑ u : V, ∑ v : V,
            (if u ∈ E e ∧ v ∈ E e then (w e / (E e).card) * (x u * x v) else 0) =
          ∑ u : V, if u ∈ E e then
            (w e / (E e).card) * ∑ v ∈ E e, x u * x v else 0 := by
        refine sum_congr rfl fun u _ ↦ ?_
        by_cases hmem : u ∈ E e
        · simp only [hmem, true_and, ↓reduceIte]
          rw [mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
        · simp [hmem]
      rw [hu, ← sum_filter, filter_mem_eq_inter, univ_inter]
    have hLHS_eq :
        ∑ u : V, x u *
          ((∑ e : ι, if u ∈ E e then w e else 0) * x u -
            ∑ v : V, (∑ e : ι, if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0) * x v) =
        (∑ u : V, x u * (∑ e : ι, if u ∈ E e then w e else 0) * x u) -
          (∑ u : V, x u * ∑ v : V,
            (∑ e : ι, if u ∈ E e ∧ v ∈ E e then w e / (E e).card else 0) * x v) := by
      simp_rw [mul_sub, sum_sub_distrib, mul_assoc]
    rw [hLHS_eq, h1, h2, ← sum_sub_distrib]
  rw [hLHS, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hempty : E e = ∅
  · simp [hempty]
  · have hpos : 0 < (E e).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hc_ne : ((E e).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hsq : ∑ u ∈ E e, ∑ v ∈ E e, (x u - x v) ^ 2 =
        2 * (E e).card * ∑ u ∈ E e, x u ^ 2 - 2 * ∑ u ∈ E e, ∑ v ∈ E e, x u * x v := by
      have hexp (u v : V) : (x u - x v) ^ 2 = x u ^ 2 + x v ^ 2 - 2 * (x u * x v) := by ring
      have hcu : ∑ u ∈ E e, ∑ _v ∈ E e, x u ^ 2 = (E e).card * ∑ u ∈ E e, x u ^ 2 := by
        simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]
      have hcv : ∑ _u ∈ E e, ∑ v ∈ E e, x v ^ 2 = (E e).card * ∑ v ∈ E e, x v ^ 2 := by
        simp [sum_const, nsmul_eq_mul]
      simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [hcu, hcv]
      ring
    rw [hsq]
    have h1 : ∑ u ∈ E e, w e * x u ^ 2 = w e * ∑ u ∈ E e, x u ^ 2 := (mul_sum _ _ _).symm
    rw [h1]
    field_simp [hc_ne]

set_option linter.unusedFintypeInType false in
-- `Matrix.PosSemidef` uses `Fintype V` in its definition and `posSemidef_iff_dotProduct_mulVec`.
theorem hypergraphLapMatrix_posSemidef {ι : Type*} [Fintype ι] (E : ι → Finset V)
    {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) : (hypergraphLapMatrix E w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hypergraphLapMatrix_isHermitian E w, fun x ↦ ?_⟩
  rw [star_trivial, hypergraphLapMatrix_quadForm]
  refine mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ mul_nonneg
    (div_nonneg (hw e) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Second smallest eigenvalue `λ₂(L_H)` of the hypergraph Laplacian. -/
noncomputable def hypergraphAlgebraicConnectivity {ι : Type*} [Fintype ι]
    (E : ι → Finset V) (w : ι → ℝ) : ℝ :=
  if h : 1 < Fintype.card V then
    (hypergraphLapMatrix_isHermitian E w).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- **Hypergraph algebraic connectivity theorem (`[chung1997]`).** For a weighted hypergraph
with nonnegative hyperedge weights `w e ≥ 0` and `|V| ≥ 2`, `0 < λ₂(L_H)` if and only if the
clique-expansion graph of positive-weight hyperedges is connected. This differs from `[chung1997]`
by generalizing Fiedler's connectivity theorem from simple graphs to weighted hypergraphs. -/
@[main_result, cite chung1997 "Chapter 1, Fiedler connectivity characterization"
  (relation := adapted)]
theorem hypergraph_algebraic_connectivity_pos_iff_connected [Nonempty V] {ι : Type*} [Fintype ι]
    (E : ι → Finset V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hcard : 1 < Fintype.card V) :
    0 < hypergraphAlgebraicConnectivity E w ↔ (hypergraphCliqueGraph E w).Connected := by
  classical
  let L := hypergraphLapMatrix E w
  let hs := hypergraphLapMatrix_isHermitian E w
  let e := hs.eigenvalues
  let b := hs.eigenvectorBasis
  let ef := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx (k : Fin (Fintype.card V)) : V := ef ⟨Fintype.card V - 1 - k.1, by omega⟩
  have he_idx (k : Fin (Fintype.card V)) :
      e (idx k) = hs.eigenvalues₀ ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
    simp [e, idx, IsHermitian.eigenvalues, ef]
  let invIdx (a : V) : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1 - (ef.symm a).1, by omega⟩
  have hidx_inv (a : V) : idx (invIdx a) = a := by
    have h1 : Fintype.card V - 1 - (Fintype.card V - 1 - (ef.symm a).1) = (ef.symm a).1 := by omega
    simp [idx, invIdx, h1]
  have hmono : Monotone (fun k ↦ e (idx k)) := fun i j hij ↦ by
    dsimp only; rw [he_idx i, he_idx j]
    exact hs.eigenvalues₀_antitone (show Fintype.card V - 1 - j.1 ≤ Fintype.card V - 1 - i.1
      by omega)
  have hlam2_eq : hypergraphAlgebraicConnectivity E w = e (idx ⟨1, hcard⟩) := by
    rw [he_idx ⟨1, hcard⟩]
    simp only [hypergraphAlgebraicConnectivity, hcard, ↓reduceDIte]
    exact congrArg hs.eigenvalues₀ (Fin.ext (by dsimp; omega))
  have hnorm_ba (a : V) : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
    have hn := b.orthonormal.1 a
    rw [EuclideanSpace.norm_eq] at hn
    have h1 := congrArg (· ^ 2) hn
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h1
    rwa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
  have hquad_ba (a : V) : (b a).ofLp ⬝ᵥ (L *ᵥ (b a).ofLp) = e a := by
    have heig := hs.mulVec_eigenvectorBasis a
    change L *ᵥ (b a).ofLp = e a • (b a).ofLp at heig
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hdot : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by simpa [dotProduct, sq] using hnorm_ba a
    rw [hdot, mul_one]
  have hnn (a : V) : 0 ≤ e a := by
    rw [← hquad_ba a]
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (hypergraphLapMatrix_posSemidef E hw)).2 (b a).ofLp
    simpa [star_trivial] using this
  have hker_iff (x : V → ℝ) :
      x ⬝ᵥ (L *ᵥ x) = 0 ↔
        ∀ e : ι, 0 < w e → ∀ u ∈ E e, ∀ v ∈ E e, x u = x v := by
    rw [hypergraphLapMatrix_quadForm]
    constructor
    · intro h0 f hf u hu v hv
      have hsum0 : ∑ g : ι, (w g / (E g).card) *
          ∑ a ∈ E g, ∑ b ∈ E g, (x a - x b) ^ 2 = 0 := by linarith
      have hg0 := (sum_eq_zero_iff_of_nonneg fun g _ ↦ mul_nonneg
        (div_nonneg (hw g) (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 f (mem_univ f)
      have hc_pos : 0 < ((E f).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨u, hu⟩
      have hss0 := (mul_eq_zero.mp hg0).resolve_left (ne_of_gt (div_pos hf hc_pos))
      have hu0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sum_nonneg fun _ _ ↦ sq_nonneg _).mp hss0 u hu
      have hv0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hu0 v hv
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv0)
    · intro h
      refine mul_eq_zero_of_right _ (sum_eq_zero fun f _ ↦ ?_)
      by_cases hf : 0 < w f
      · have : ∑ u ∈ E f, ∑ v ∈ E f, (x u - x v) ^ 2 = 0 :=
          sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ by simp [h f hf u hu v hv]
        simp [this]
      · simp [le_antisymm (not_lt.mp hf) (hw f)]
  constructor
  · intro hpos
    rw [hlam2_eq] at hpos
    refine ⟨fun u v ↦ ?_⟩
    by_contra hnot
    let C : Finset V := univ.filter fun x ↦ (hypergraphCliqueGraph E w).Reachable u x
    have hu_in : u ∈ C := mem_filter.mpr ⟨mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hv_out : v ∉ C := fun hm ↦ hnot (mem_filter.mp hm).2
    let x : V → ℝ := fun a ↦ if a ∈ C then 1 else 0
    have hx_ker : x ⬝ᵥ (L *ᵥ x) = 0 := (hker_iff x).mpr fun f hf a ha b hb ↦ by
      by_cases hab : a = b
      · rw [hab]
      · have hadj : (hypergraphCliqueGraph E w).Adj a b := ⟨hab, f, hf, ha, hb⟩
        have hmem_iff : a ∈ C ↔ b ∈ C := by
          simp only [C, mem_filter, mem_univ, true_and]
          exact ⟨fun hr ↦ hr.trans hadj.reachable, fun hr ↦ hr.trans hadj.symm.reachable⟩
        simp [x, hmem_iff]
    let c := (∑ a : V, x a) / Fintype.card V
    let z : V → ℝ := fun a ↦ x a - c
    have hz_ker : z ⬝ᵥ (L *ᵥ z) = 0 := by
      rw [hypergraphLapMatrix_quadForm] at hx_ker ⊢
      simpa [z] using hx_ker
    have hz_sum : ∑ a : V, z a = 0 := by
      have hc_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [z, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      dsimp [c]; field_simp [hc_ne]; ring
    have hz_nz : ∃ a : V, z a ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := hall u; have h2 := hall v
      simp [z, x, hu_in, hv_out] at h1 h2; linarith
    have hq_sum (y : V → ℝ) : y ⬝ᵥ (L *ᵥ y) = ∑ a : V, e a * ⟪b a, WithLp.toLp 2 y⟫_ℝ ^ 2 := by
      have h1 := symm_hilbert_quadForm_eq_eigensum (H := ℝ) hs y
      have hL : y ⬝ᵥ (L *ᵥ y) = ∑ i : V, ∑ j : V, L i j * ⟪y i, y j⟫_ℝ := by
        simp only [dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
        refine sum_congr rfl fun i _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hL, h1]
      refine sum_congr rfl fun a _ ↦ ?_
      congr 1
      have hcoeff : ∑ i : V, (b a).ofLp i • y i = ⟪b a, WithLp.toLp 2 y⟫_ℝ := by
        simp [PiLp.inner_apply, smul_eq_mul, mul_comm]
      rw [hcoeff, Real.norm_eq_abs, sq_abs]
    have h1_eig_mem (a : V) (h1 : ⟪b a, WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ ≠ 0) : e a = 0 := by
      have hleft : (b a).ofLp ⬝ᵥ (L *ᵥ (1 : V → ℝ)) = 0 := by
        simp [L, hypergraphLapMatrix_mulVec_one]
      have hright : (b a).ofLp ⬝ᵥ (L *ᵥ (1 : V → ℝ)) =
          e a * ⟪b a, WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
        have hT : Lᵀ = L := by
          ext i j; have := congrFun (congrFun hs.eq i) j; simpa [conjTranspose_apply] using this
        rw [hT]
        have heig := hs.mulVec_eigenvectorBasis a
        change L *ᵥ (b a).ofLp = e a • (b a).ofLp at heig
        rw [heig, smul_dotProduct, smul_eq_mul]
        congr 1; simp [PiLp.inner_apply, dotProduct, mul_comm]
      exact (mul_eq_zero.mp (hright.symm.trans hleft)).resolve_right h1
    have hz_eig_mem (a : V) (ha : ⟪b a, WithLp.toLp 2 z⟫_ℝ ≠ 0) : e a = 0 := by
      have h0 : ∑ a' : V, e a' * ⟪b a', WithLp.toLp 2 z⟫_ℝ ^ 2 = 0 := by
        rw [← hq_sum z, hz_ker]
      have hterm := (sum_eq_zero_iff_of_nonneg fun a' _ ↦
        mul_nonneg (hnn a') (sq_nonneg _)).mp h0 a (mem_univ a)
      exact (mul_eq_zero.mp hterm).resolve_right (pow_ne_zero 2 ha)
    let uE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    let zE : EuclideanSpace ℝ V := WithLp.toLp 2 z
    have hnot_sub : ¬ ∀ a : V, e a = 0 → a = idx ⟨0, Nat.zero_lt_of_lt hcard⟩ := by
      intro hall
      have hu_eq : uE = ⟪b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩), uE⟫_ℝ •
          b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) := by
        have hrep := (b.sum_repr' uE).symm
        rw [← add_sum_erase univ _ (mem_univ (idx ⟨0, Nat.zero_lt_of_lt hcard⟩))] at hrep
        have hrest : ∑ a ∈ univ.erase (idx ⟨0, Nat.zero_lt_of_lt hcard⟩),
            ⟪b a, uE⟫_ℝ • b a = 0 :=
          sum_eq_zero fun a ha ↦ by
            have h0 : ⟪b a, uE⟫_ℝ = 0 := by
              by_contra hne; exact (mem_erase.mp ha).1 (hall a (h1_eig_mem a hne))
            simp [h0]
        rw [hrest, add_zero] at hrep; exact hrep
      have hz_eq : zE = ⟪b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩), zE⟫_ℝ •
          b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) := by
        have hrep := (b.sum_repr' zE).symm
        rw [← add_sum_erase univ _ (mem_univ (idx ⟨0, Nat.zero_lt_of_lt hcard⟩))] at hrep
        have hrest : ∑ a ∈ univ.erase (idx ⟨0, Nat.zero_lt_of_lt hcard⟩),
            ⟪b a, zE⟫_ℝ • b a = 0 :=
          sum_eq_zero fun a ha ↦ by
            have h0 : ⟪b a, zE⟫_ℝ = 0 := by
              by_contra hne; exact (mem_erase.mp ha).1 (hall a (hz_eig_mem a hne))
            simp [h0]
        rw [hrest, add_zero] at hrep; exact hrep
      have hu_ne : ⟪b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩), uE⟫_ℝ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hu_eq
        have := congrFun (congrArg WithLp.ofLp hu_eq) u; simp [uE] at this
      have horth : ⟪uE, zE⟫_ℝ = 0 := by
        simp [uE, zE, PiLp.inner_apply, hz_sum]
      rw [hu_eq, hz_eq, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one] at horth
      have hz0 : ⟪b (idx ⟨0, Nat.zero_lt_of_lt hcard⟩), zE⟫_ℝ = 0 :=
        (mul_eq_zero.mp horth).resolve_left hu_ne
      rw [hz0, zero_smul] at hz_eq
      obtain ⟨v1, hv1⟩ := hz_nz
      exact hv1 (congrFun (congrArg WithLp.ofLp hz_eq) v1)
    push Not at hnot_sub
    obtain ⟨a2, ha2_zero, ha2_ne⟩ := hnot_sub
    have hk_ge : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ invIdx a2 := by
      change 1 ≤ (invIdx a2).val
      have hp : (invIdx a2).val ≠ 0 := fun h0 ↦ by
        apply ha2_ne
        have : invIdx a2 = ⟨0, Nat.zero_lt_of_lt hcard⟩ := Fin.ext h0
        have := congrArg idx this
        rwa [hidx_inv] at this
      omega
    have hle : e (idx ⟨1, hcard⟩) ≤ e a2 := by simpa [hidx_inv] using hmono hk_ge
    linarith
  · intro hconn
    rw [hlam2_eq]
    have hconst_of_zero (a : V) (ha : e a = 0) : ∀ i j, (b a).ofLp i = (b a).ofLp j := by
      have hker := (hker_iff _).mp ((hquad_ba a).trans ha)
      have hwalk : ∀ {i j : V}, (hypergraphCliqueGraph E w).Walk i j →
          (b a).ofLp i = (b a).ofLp j := by
        intro i j p
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          obtain ⟨_, f, hf, hx, hy⟩ := hxy
          exact (hker f hf x hx y hy).trans ih
      intro i j; exact hwalk (hconn.preconnected i j).some
    have hunique (a a' : V) (h1 : e a = 0) (h2 : e a' = 0) : a = a' := by
      by_contra hne
      have hc1 := hconst_of_zero a h1
      have hc2 := hconst_of_zero a' h2
      obtain ⟨v0⟩ := ‹Nonempty V›
      have hinner0 : ⟪b a, b a'⟫_ℝ = 0 := b.orthonormal.2 hne
      have hsum : ⟪b a, b a'⟫_ℝ = (Fintype.card V : ℝ) * ((b a).ofLp v0 * (b a').ofLp v0) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        calc
          ∑ i : V, (b a').ofLp i * (b a).ofLp i = ∑ _i : V, (b a).ofLp v0 * (b a').ofLp v0 :=
            sum_congr rfl fun i _ ↦ by rw [hc1 i v0, hc2 i v0, mul_comm]
          _ = (Fintype.card V : ℝ) * ((b a).ofLp v0 * (b a').ofLp v0) := by simp [nsmul_eq_mul]
      rw [hsum] at hinner0
      have hc_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hinner0).resolve_left hc_ne) with ha0 | ha'0
      · have hb0 : b a = 0 := by ext i; exact (hc1 i v0).trans ha0
        have hn := hnorm_ba a; simp [hb0] at hn
      · have hb0 : b a' = 0 := by ext i; exact (hc2 i v0).trans ha'0
        have hn := hnorm_ba a'; simp [hb0] at hn
    by_contra hle
    have h1_zero : e (idx ⟨1, hcard⟩) = 0 := le_antisymm (not_lt.mp hle) (hnn _)
    have h0_zero : e (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) = 0 :=
      le_antisymm ((hmono (show (⟨0, Nat.zero_lt_of_lt hcard⟩ : Fin (Fintype.card V)) ≤
        ⟨1, hcard⟩ from Nat.zero_le 1)).trans h1_zero.le) (hnn _)
    have hEq := hunique _ _ h0_zero h1_zero
    have hval := congrArg Fin.val (ef.injective hEq)
    dsimp at hval; omega

end SignedAndHypergraphLaplacians

end OptimizationDynamics.Distributed
