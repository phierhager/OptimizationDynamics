/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Consensus
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Nat
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Ring.RingNF

/-!
# Time-varying communication graphs and joint connectivity

This module formalizes time-varying directed communication graphs `Adj : ℕ → V → V → Prop`,
matrix transition products `Φ(s, n) = W_{s+n-1} ⋯ W_s`, and the `B`-joint strong connectivity
(uniform joint connectivity) condition.

## Main results

* `transitionMatrix_isRowStochastic`: products of row-stochastic matrices are row-stochastic.
* `transitionMatrix_isDoublyStochastic`: products of doubly stochastic matrices are doubly
  stochastic.
* `transitionMatrix_isColumnStochastic`: products of column-stochastic matrices are column
  stochastic.
* `transitionMatrix_pos_of_joint_connectivity`: under `B`-joint strong connectivity and uniform
  positive self-loops and edge weights `η > 0`, every entry of the `(|V| - 1) * B`-step
  transition matrix is at least `η ^ ((|V| - 1) * B)`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace OptimizationDynamics.Distributed

section TransitionMatrices

variable {V : Type*} [Fintype V]

/-- Column stochasticity: nonnegative entries with every column summing to `1`. -/
def IsColumnStochastic (A : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i : V, A i j = 1

/-- Transition matrix product over `n` steps starting at time `s`:
`transitionMatrix W s n = W (s + n - 1) * ⋯ * W s`. -/
noncomputable def transitionMatrix [DecidableEq V] (W : ℕ → Matrix V V ℝ) (s : ℕ) :
    ℕ → Matrix V V ℝ
  | 0 => 1
  | n + 1 => W (s + n) * transitionMatrix W s n

@[simp]
theorem transitionMatrix_zero [DecidableEq V] (W : ℕ → Matrix V V ℝ) (s : ℕ) :
    transitionMatrix W s 0 = 1 := rfl

@[simp]
theorem transitionMatrix_succ [DecidableEq V] (W : ℕ → Matrix V V ℝ) (s n : ℕ) :
    transitionMatrix W s (n + 1) = W (s + n) * transitionMatrix W s n := rfl

theorem transitionMatrix_add [DecidableEq V] (W : ℕ → Matrix V V ℝ) (s m n : ℕ) :
    transitionMatrix W s (m + n) = transitionMatrix W (s + m) n * transitionMatrix W s m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, transitionMatrix_succ, ih, transitionMatrix_succ, Matrix.mul_assoc,
      Nat.add_assoc]

theorem transitionMatrix_succ_right [DecidableEq V] (W : ℕ → Matrix V V ℝ) (s n : ℕ) :
    transitionMatrix W s (n + 1) = transitionMatrix W (s + 1) n * W s := by
  rw [Nat.add_comm n 1, transitionMatrix_add]
  simp [transitionMatrix]

theorem transitionMatrix_nonneg [DecidableEq V] {W : ℕ → Matrix V V ℝ} (hnn : ∀ t i j, 0 ≤ W t i j)
    (s n : ℕ) (i j : V) : 0 ≤ transitionMatrix W s n i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    simp only [transitionMatrix_succ, mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (hnn (s + n) i k) (ih k j)

theorem isRowStochastic_one [DecidableEq V] : IsRowStochastic (1 : Matrix V V ℝ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h := congrFun (Matrix.one_mulVec (1 : V → ℝ)) i
    simpa [Matrix.mulVec, dotProduct] using h

theorem isRowStochastic_mul {A B : Matrix V V ℝ}
    (hA : IsRowStochastic A) (hB : IsRowStochastic B) : IsRowStochastic (A * B) := by
  refine ⟨fun i j ↦ sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j), fun i ↦ ?_⟩
  simp only [mul_apply]
  calc
    ∑ x : V, ∑ x_1 : V, A i x_1 * B x_1 x
      = ∑ x_1 : V, A i x_1 * ∑ x : V, B x_1 x := by
          rw [sum_comm]
          exact sum_congr rfl fun k _ ↦ (mul_sum ..).symm
    _ = ∑ x_1 : V, A i x_1 := by
          refine sum_congr rfl fun k _ ↦ by rw [hB.2 k, mul_one]
    _ = 1 := hA.2 i

theorem isColumnStochastic_one [DecidableEq V] : IsColumnStochastic (1 : Matrix V V ℝ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h := congrFun (Matrix.one_mulVec (1 : V → ℝ)) j
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, eq_comm] at h ⊢

theorem isColumnStochastic_mul {A B : Matrix V V ℝ}
    (hA : IsColumnStochastic A) (hB : IsColumnStochastic B) : IsColumnStochastic (A * B) := by
  refine ⟨fun i j ↦ sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j), fun j ↦ ?_⟩
  simp only [mul_apply]
  calc
    ∑ i : V, ∑ k : V, A i k * B k j
      = ∑ k : V, (∑ i : V, A i k) * B k j := by
          rw [sum_comm]
          exact sum_congr rfl fun k _ ↦ (sum_mul ..).symm
    _ = ∑ k : V, B k j := by
          refine sum_congr rfl fun k _ ↦ by rw [hA.2 k, one_mul]
    _ = 1 := hB.2 j

theorem isDoublyStochastic_one [DecidableEq V] : IsDoublyStochastic (1 : Matrix V V ℝ) :=
  ⟨isRowStochastic_one, isColumnStochastic_one.2⟩

theorem isDoublyStochastic_mul {A B : Matrix V V ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) : IsDoublyStochastic (A * B) :=
  ⟨isRowStochastic_mul hA.1 hB.1, (isColumnStochastic_mul ⟨hA.1.1, hA.2⟩ ⟨hB.1.1, hB.2⟩).2⟩

theorem transitionMatrix_isRowStochastic [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    (hW : ∀ t, IsRowStochastic (W t)) (s n : ℕ) :
    IsRowStochastic (transitionMatrix W s n) := by
  induction n with
  | zero => exact isRowStochastic_one
  | succ n ih => exact isRowStochastic_mul (hW (s + n)) ih

theorem transitionMatrix_isColumnStochastic [DecidableEq V] {A : ℕ → Matrix V V ℝ}
    (hA : ∀ t, IsColumnStochastic (A t)) (s n : ℕ) :
    IsColumnStochastic (transitionMatrix A s n) := by
  induction n with
  | zero => exact isColumnStochastic_one
  | succ n ih => exact isColumnStochastic_mul (hA (s + n)) ih

theorem transitionMatrix_isDoublyStochastic [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t)) (s n : ℕ) :
    IsDoublyStochastic (transitionMatrix W s n) := by
  induction n with
  | zero => exact isDoublyStochastic_one
  | succ n ih => exact isDoublyStochastic_mul (hW (s + n)) ih

/-- Time-varying linear consensus trajectory `x (t + 1) = consensusStep (W t) (x t)`. -/
def timeVaryingConsensus (W : ℕ → Matrix V V ℝ) (x₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => consensusStep (W t) (timeVaryingConsensus W x₀ t)

theorem consensusStep_eq_mulVec (W : Matrix V V ℝ) (x : V → ℝ) :
    consensusStep W x = W *ᵥ x := rfl

theorem timeVaryingConsensus_add [DecidableEq V] (W : ℕ → Matrix V V ℝ) (x₀ : V → ℝ) (s n : ℕ) :
    timeVaryingConsensus W x₀ (s + n) =
      transitionMatrix W s n *ᵥ timeVaryingConsensus W x₀ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, timeVaryingConsensus, consensusStep_eq_mulVec, ih,
      transitionMatrix_succ, mulVec_mulVec]

end TransitionMatrices

section JointConnectivity

variable {V : Type*} [Fintype V]

/-- Directed union adjacency over the time window `[s, s + B)`. -/
def UnionAdj (Adj : ℕ → V → V → Prop) (s B : ℕ) (u v : V) : Prop :=
  ∃ k ∈ Finset.Ico s (s + B), Adj k u v

/-- A directed adjacency relation is strongly connected if every vertex can reach every other. -/
def IsStronglyConnected (E : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen E u v

/-- Uniform `B`-joint strong connectivity: `0 < B` and for every start time `s`, the union graph
over `[s, s + B)` is strongly connected. -/
def IsJointlyStronglyConnected (B : ℕ) (Adj : ℕ → V → V → Prop) : Prop :=
  0 < B ∧ ∀ s : ℕ, IsStronglyConnected (UnionAdj Adj s B)

/-- Uniform positive lower bound `η > 0` on self-loops `W t i i` and active directed edges
`Adj t j i → η ≤ W t i j`, together with entrywise nonnegativity. -/
def HasUniformPositiveEdges (W : ℕ → Matrix V V ℝ) (Adj : ℕ → V → V → Prop) (η : ℝ) : Prop :=
  0 < η ∧ (∀ t i j, 0 ≤ W t i j) ∧ (∀ t i, η ≤ W t i i) ∧ (∀ t j i, Adj t j i → η ≤ W t i j)

theorem transitionMatrix_diag_ge [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hW : HasUniformPositiveEdges W Adj η) (s n : ℕ) (i : V) :
    η ^ n ≤ transitionMatrix W s n i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [transitionMatrix_succ, mul_apply, pow_succ']
    have hdiag : η * η ^ n ≤ W (s + n) i i * transitionMatrix W s n i i :=
      mul_le_mul (hW.2.2.1 (s + n) i) ih (pow_nonneg hW.1.le n)
        (le_trans hW.1.le (hW.2.2.1 (s + n) i))
    have hsum : W (s + n) i i * transitionMatrix W s n i i ≤
        ∑ k : V, W (s + n) i k * transitionMatrix W s n k i :=
      Finset.single_le_sum (fun k _ ↦
        mul_nonneg (hW.2.1 (s + n) i k) (transitionMatrix_nonneg hW.2.1 s n k i)) (mem_univ i)
    exact hdiag.trans hsum

theorem transitionMatrix_block_edge_ge [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hW : HasUniformPositiveEdges W Adj η) {s B : ℕ} {j i : V}
    (hEdge : UnionAdj Adj s B j i) :
    η ^ B ≤ transitionMatrix W s B i j := by
  obtain ⟨k, hk, hadj⟩ := hEdge
  rw [Finset.mem_Ico] at hk
  let m := k - s
  let r := B - (m + 1)
  have hB : B = m + 1 + r := by omega
  have hk_eq : s + m = k := by omega
  rw [hB, transitionMatrix_add, transitionMatrix_succ, mul_apply, pow_add, pow_add, pow_one]
  have h1 : η ^ r ≤ transitionMatrix W (s + (m + 1)) r i i :=
    transitionMatrix_diag_ge hW _ _ i
  have h2 : η ≤ W (s + m) i j := by rw [hk_eq]; exact hW.2.2.2 k j i hadj
  have h3 : η ^ m ≤ transitionMatrix W s m j j := transitionMatrix_diag_ge hW s m j
  have hmid : η * η ^ m ≤ (W (s + m) * transitionMatrix W s m) i j := by
    rw [mul_apply]
    refine le_trans (mul_le_mul h2 h3 (pow_nonneg hW.1.le m) (le_trans hW.1.le h2)) ?_
    exact Finset.single_le_sum (fun l _ ↦
      mul_nonneg (hW.2.1 (s + m) i l) (transitionMatrix_nonneg hW.2.1 s m l j)) (mem_univ j)
  have hleft : η ^ m * η * η ^ r ≤
      transitionMatrix W (s + (m + 1)) r i i * (W (s + m) * transitionMatrix W s m) i j := by
    calc
      η ^ m * η * η ^ r = η ^ r * (η * η ^ m) := by ring
      _ ≤ transitionMatrix W (s + (m + 1)) r i i * (W (s + m) * transitionMatrix W s m) i j :=
        mul_le_mul h1 hmid (mul_nonneg hW.1.le (pow_nonneg hW.1.le m))
          (transitionMatrix_nonneg hW.2.1 _ _ i i)
  have hterm_nn : ∀ l, 0 ≤ (W (s + m) * transitionMatrix W s m) l j := fun l ↦ by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun p _ ↦
      mul_nonneg (hW.2.1 (s + m) l p) (transitionMatrix_nonneg hW.2.1 s m p j)
  refine hleft.trans ?_
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun l _ ↦
    mul_nonneg (transitionMatrix_nonneg hW.2.1 (s + (m + 1)) r i l) (hterm_nn l))
    (mem_univ i)

/-- **Joint connectivity positivity (`[nedic2015]`).** Under uniform `B`-joint strong connectivity
and uniform positive lower bound `η > 0` on self-loops and active edges, every entry of the
`(Fintype.card V - 1) * B`-step transition matrix is at least `η ^ ((Fintype.card V - 1) * B)`.
This differs from Lemma 1 in `[nedic2015]` by stating the lower bound directly on an arbitrary
finite vertex type `V` with explicit uniform edge and self-loop floor `η`. -/
@[main_result, cite nedic2015 "Lemma 1, positive transition products under B-strong connectivity"
  (relation := adapted)]
theorem transitionMatrix_pos_of_joint_connectivity [DecidableEq V] {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hConn : IsJointlyStronglyConnected B Adj)
    (hW : HasUniformPositiveEdges W Adj η) (s : ℕ) (i j : V) :
    η ^ ((Fintype.card V - 1) * B) ≤
      transitionMatrix W s ((Fintype.card V - 1) * B) i j := by
  classical
  let R : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun v ↦ η ^ (k * B) ≤ transitionMatrix W s (k * B) v j
  have hR_step : ∀ k, R k ⊆ R (k + 1) := by
    intro k v hv
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ v, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, transitionMatrix_add, mul_apply, pow_add]
    have hdiag := transitionMatrix_diag_ge hW (s + k * B) B v
    have hmul : η ^ (k * B) * η ^ B ≤
        transitionMatrix W (s + k * B) B v v * transitionMatrix W s (k * B) v j := by
      rw [mul_comm (η ^ (k * B))]
      exact mul_le_mul hdiag hv.2 (pow_nonneg hW.1.le (k * B))
        (transitionMatrix_nonneg hW.2.1 (s + k * B) B v v)
    exact hmul.trans (Finset.single_le_sum (fun l _ ↦
      mul_nonneg (transitionMatrix_nonneg hW.2.1 (s + k * B) B v l)
        (transitionMatrix_nonneg hW.2.1 s (k * B) l j)) (mem_univ v))
  have hR_grow : ∀ k, R k ≠ univ → (R k).card + 1 ≤ (R (k + 1)).card := by
    intro k hne
    have hnonempty : (R k).Nonempty := by
      refine ⟨j, mem_filter.mpr ⟨mem_univ j, ?_⟩⟩
      simpa using transitionMatrix_diag_ge hW s (k * B) j
    obtain ⟨u0, hu0⟩ := hnonempty
    have hex_out : ∃ v0, v0 ∉ R k := by
      by_contra h
      push Not at h
      exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨v0, hv0⟩ := hex_out
    have hreach : Relation.ReflTransGen (UnionAdj Adj (s + k * B) B) u0 v0 :=
      hConn.2 (s + k * B) u0 v0
    have hex_edge : ∃ u' ∈ R k, ∃ v' ∉ R k, UnionAdj Adj (s + k * B) B u' v' := by
      clear hne hR_step
      induction hreach with
      | refl => exact absurd hu0 hv0
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ R k
        · exact ⟨b, hb, c, hv0, hbc⟩
        · exact ih hb
    obtain ⟨u', hu', v', hv', hadj⟩ := hex_edge
    have hv'_new : v' ∈ R (k + 1) := by
      rw [mem_filter] at hu' ⊢
      refine ⟨mem_univ v', ?_⟩
      rw [Nat.add_mul, Nat.one_mul, transitionMatrix_add, mul_apply, pow_add]
      have hedge := transitionMatrix_block_edge_ge hW hadj
      have hmul : η ^ (k * B) * η ^ B ≤
          transitionMatrix W (s + k * B) B v' u' * transitionMatrix W s (k * B) u' j := by
        rw [mul_comm (η ^ (k * B))]
        exact mul_le_mul hedge hu'.2 (pow_nonneg hW.1.le (k * B))
          (transitionMatrix_nonneg hW.2.1 (s + k * B) B v' u')
      exact hmul.trans (Finset.single_le_sum (fun l _ ↦
        mul_nonneg (transitionMatrix_nonneg hW.2.1 (s + k * B) B v' l)
          (transitionMatrix_nonneg hW.2.1 s (k * B) l j)) (mem_univ u'))
    have hsub : insert v' (R k) ⊆ R (k + 1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hv'_new
      · exact hR_step k hx'
    calc
      (R k).card + 1 = (insert v' (R k)).card := (card_insert_of_notMem hv').symm
      _ ≤ (R (k + 1)).card := card_le_card hsub
  have hcard : ∀ k, min (k + 1) (Fintype.card V) ≤ (R k).card := by
    intro k
    induction k with
    | zero =>
      have hj : j ∈ R 0 := mem_filter.mpr ⟨mem_univ j, by simp⟩
      have hpos : 1 ≤ (R 0).card := Finset.card_pos.mpr ⟨j, hj⟩
      exact le_trans (min_le_left 1 (Fintype.card V)) hpos
    | succ k ih =>
      by_cases hfull : R k = univ
      · have hfull' : R (k + 1) = univ :=
          eq_univ_iff_forall.mpr fun v ↦ hR_step k (hfull ▸ mem_univ v)
        rw [hfull', card_univ]
        exact min_le_right _ _
      · have hg := hR_grow k hfull
        have hlt : (R k).card < Fintype.card V := by
          by_contra hge
          have heq : (R k).card = Fintype.card V :=
            le_antisymm (card_le_univ (R k)) (by omega)
          exact hfull (Finset.eq_univ_of_card (R k) heq)
        have hmin : min (k + 1) (Fintype.card V) = k + 1 := min_eq_left (by omega)
        rw [hmin] at ih
        omega
  have hfin : Fintype.card V ≤ (R (Fintype.card V - 1)).card := by
    by_cases hV : Fintype.card V = 0
    · simp [hV]
    · have hk := hcard (Fintype.card V - 1)
      have hmin : min (Fintype.card V - 1 + 1) (Fintype.card V) = Fintype.card V := by omega
      rwa [hmin] at hk
  have huniv : R (Fintype.card V - 1) = univ :=
    Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) hfin)
  have hi : i ∈ R (Fintype.card V - 1) := huniv ▸ mem_univ i
  exact (mem_filter.mp hi).2

end JointConnectivity

end OptimizationDynamics.Distributed
