/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.RoughPathStability
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Arbitrary-Depth Truncated Tensor Algebra, `exp_N`/`log_N`, and Path Signatures

This module constructs the arbitrary-depth truncated tensor algebra `T^{(N)}(ℝ^d)` (Lyons 1998;
Friz–Victoir Ch. 7), its nilpotent augmentation ideal, the truncated exponential and logarithm
bijection via `PowerSeries.subst_exp_log` and `PowerSeries.subst_log_exp_sub_one`, the step-`N`
group of unit-level-0 elements, and arbitrary-depth piecewise-linear path signatures with Chen's
identity and exact reversal inversion:

1. **Truncated tensor algebra `TruncTensor N d`:**
   - Graded tensor structure `c : ∀ k : Fin (N + 1), (Fin k.val → Fin d) → ℝ` with exact
     `Ring` and `Algebra ℝ` instances (zero clash with pointwise `Pi` instances!).
   - Concatenation product: `(A * B)_k(w) = ∑_{i=0}^k A_i(w|_{0..i}) * B_{k-i}(w|_{i..k})`.
2. **Nilpotent augmentation ideal & truncated `exp_N` / `log_N`:**
   - `IsAugIdeal a`: `a.c 0 Fin.elim0 = 0`, `tPow_eq_zero_of_isAugIdeal`: **`a^(N + 1) = 0`**.
   - `tExp_comm_add`: `tExp a * tExp b = tExp (a + b)` for commuting augmentation-ideal elements.
   - **`tExp_tLog`**: `tExp (tLog u) = 1 + u` for every `u` with `u_0 = 0`.
   - **`tLog_tExp`**: `tLog (tExp a - 1) = a` for every `a` with `a_0 = 0`.
   - Genuine **`Group` instance** on
     `UnitTensor N d := { S : TruncTensor N d // S.c 0 Fin.elim0 = 1 }`
     with inverse `S⁻¹ = tExp (-tLog (S - 1))`.
3. **Arbitrary-depth piecewise-linear path signatures `pathSigN`:**
   - `segSigN v = tExp (lift1 v)`, exact closed form `(segSigN v).c k w = (1 / k!) * ∏ i, v (w i)`.
   - **`sigN_append` (Chen's identity)**: `pathSigN (γ₁ ++ γ₂) = pathSigN γ₁ * pathSigN γ₂`.
   - **`sigN_mul_reverse_neg`**: `pathSigN γ * pathSigN (γ.reverse.map Neg.neg) = 1`.
   - **`toStep2_pathSigN` bridge** (`2 ≤ N`): exact agreement with `RoughPathStability.pathSig2`.

## References

* [evans2010], Chapter 1 (Banach and tensor algebra preliminaries).
* [karatzasshreve1991], Chapter 3 (iterated path integrals and Chen's identity).
-/

@[expose] public section

namespace OptimizationDynamics.Foundations.Analysis

open Finset
open scoped BigOperators

section TruncTensorAlgebra

variable {N d : ℕ}

/-- **Truncated tensor algebra** `T^{(N)}(ℝ^d) = ⨁_{k=0}^N (ℝ^d)^{⊗ k}`, wrapped as a structure
so the concatenation product never collides with pointwise `Pi` multiplication. -/
@[ext]
structure TruncTensor (N d : ℕ) where
  /-- Graded tensor component at level `k ≤ N` and word `w : Fin k → Fin d`. -/
  c : ∀ k : Fin (N + 1), (Fin k.val → Fin d) → ℝ

namespace TruncTensor

/-- Prefix restriction of a word `w : Fin k → Fin d` to length `i ≤ k`. -/
def wordPre {k : ℕ} (w : Fin k → Fin d) (i : ℕ) (hi : i ≤ k) : Fin i → Fin d :=
  fun j ↦ w ⟨j.1, lt_of_lt_of_le j.2 hi⟩

/-- Suffix restriction of a word `w : Fin k → Fin d` starting at index `i ≤ k`. -/
def wordSuf {k : ℕ} (w : Fin k → Fin d) (i : ℕ) (hi : i ≤ k) : Fin (k - i) → Fin d :=
  fun j ↦ w ⟨i + j.1, by omega⟩

/-- Subword slice of `w : Fin k → Fin d` of length `m` starting at index `i` (`i + m ≤ k`). -/
def wordMid {k : ℕ} (w : Fin k → Fin d) (i m : ℕ) (h : i + m ≤ k) : Fin m → Fin d :=
  fun j ↦ w ⟨i + j.1, by omega⟩

/-- Zero element of `T^{(N)}(ℝ^d)`. -/
def tZero (N d : ℕ) : TruncTensor N d := ⟨fun _ _ ↦ 0⟩

/-- Addition in `T^{(N)}(ℝ^d)`. -/
def tAdd (A B : TruncTensor N d) : TruncTensor N d := ⟨fun k w ↦ A.c k w + B.c k w⟩

/-- Negation in `T^{(N)}(ℝ^d)`. -/
def tNeg (A : TruncTensor N d) : TruncTensor N d := ⟨fun k w ↦ -A.c k w⟩

/-- Scalar multiplication in `T^{(N)}(ℝ^d)`. -/
def tSmul (r : ℝ) (A : TruncTensor N d) : TruncTensor N d := ⟨fun k w ↦ r * A.c k w⟩

/-- Multiplicative identity `1` of `T^{(N)}(ℝ^d)`: `1` at level `0`, `0` at all levels `k ≥ 1`. -/
def tOne (N d : ℕ) : TruncTensor N d := ⟨fun k _ ↦ if k.val = 0 then 1 else 0⟩

/-- **Truncated tensor product** in `T^{(N)}(ℝ^d)`:
`(A * B)_k(w) = ∑_{i=0}^k A_i(w|_{0..i}) * B_{k-i}(w|_{i..k})`. -/
def tMul (A B : TruncTensor N d) : TruncTensor N d :=
  ⟨fun k w ↦ ∑ i ∈ range (k.val + 1),
    if hi : i ≤ k.val then
      A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
      B.c ⟨k.val - i, by omega⟩ (wordMid w i (k.val - i) (by omega))
    else 0⟩

instance : Zero (TruncTensor N d) := ⟨tZero N d⟩
instance : One (TruncTensor N d) := ⟨tOne N d⟩
instance : Add (TruncTensor N d) := ⟨tAdd⟩
instance : Neg (TruncTensor N d) := ⟨tNeg⟩
instance : Sub (TruncTensor N d) := ⟨fun A B ↦ tAdd A (tNeg B)⟩
instance : Mul (TruncTensor N d) := ⟨tMul⟩
instance : SMul ℝ (TruncTensor N d) := ⟨tSmul⟩

@[simp] theorem zero_c (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (0 : TruncTensor N d).c k w = 0 := rfl

@[simp] theorem one_c (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (1 : TruncTensor N d).c k w = if k.val = 0 then 1 else 0 := rfl

@[simp] theorem add_c (A B : TruncTensor N d) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (A + B).c k w = A.c k w + B.c k w := rfl

@[simp] theorem neg_c (A : TruncTensor N d) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (-A).c k w = -A.c k w := rfl

@[simp] theorem sub_c (A B : TruncTensor N d) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (A - B).c k w = A.c k w - B.c k w := by
  change A.c k w + -B.c k w = _; ring

@[simp] theorem smul_c (r : ℝ) (A : TruncTensor N d) (k : Fin (N + 1))
    (w : Fin k.val → Fin d) : (r • A).c k w = r * A.c k w := rfl

theorem mul_c (A B : TruncTensor N d) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (A * B).c k w = ∑ i ∈ range (k.val + 1),
      if hi : i ≤ k.val then
        A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
        B.c ⟨k.val - i, by omega⟩ (wordMid w i (k.val - i) (by omega))
      else 0 := rfl

/-- Helper: word equality under equal length and matching index values. -/
private theorem eval_congr_word {A : TruncTensor N d} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < N + 1) (hk₂ : k₂ < N + 1) (heq : k₁ = k₂)
    (w₁ : Fin k₁ → Fin d) (w₂ : Fin k₂ → Fin d)
    (hw : ∀ r : ℕ, (hr : r < k₁) → w₁ ⟨r, hr⟩ = w₂ ⟨r, heq ▸ hr⟩) :
    A.c ⟨k₁, hk₁⟩ w₁ = A.c ⟨k₂, hk₂⟩ w₂ := by
  subst heq; congr 1; funext r; exact hw r.1 r.2

theorem mul_zero_level (A B : TruncTensor N d) :
    (A * B).c 0 (fun j ↦ j.elim0) = A.c 0 (fun j ↦ j.elim0) * B.c 0 (fun j ↦ j.elim0) := by
  rw [mul_c, show (0 : Fin (N + 1)).val + 1 = 1 from rfl, Finset.sum_range_one,
    dite_eq_left (Nat.zero_le _)]
  congr 1

theorem tOne_mul (A : TruncTensor N d) : (1 : TruncTensor N d) * A = A := by
  ext k w
  rw [mul_c, Finset.sum_eq_single 0]
  · rw [dite_eq_left (Nat.zero_le _), one_c, ite_eq_left rfl, one_mul]
    exact eval_congr_word _ _ (Nat.sub_zero k.val) _ _ fun r hr ↦ by
      simp [wordMid]
  · intro i hi hne
    have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [dite_eq_left hik, one_c, ite_eq_right hne, zero_mul]
  · intro h; exact absurd (mem_range.mpr (Nat.zero_lt_succ k.val)) h

theorem tMul_one (A : TruncTensor N d) : A * (1 : TruncTensor N d) = A := by
  ext k w
  rw [mul_c, Finset.sum_eq_single k.val]
  · rw [dite_eq_left le_rfl, one_c, ite_eq_left (Nat.sub_self k.val), mul_one]
    exact eval_congr_word _ _ rfl _ _ fun r hr ↦ by simp [wordMid]
  · intro i hi hne
    have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [dite_eq_left hik, one_c, ite_eq_right (by omega : k.val - i ≠ 0), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k.val)) h

/-- **Associativity of the truncated tensor product** in `T^{(N)}(ℝ^d)`. -/
theorem tMul_assoc (A B C : TruncTensor N d) : (A * B) * C = A * (B * C) := by
  apply TruncTensor.ext; funext k w
  let K := k.val
  let f : ℕ → ℕ → ℝ := fun i j ↦
    if h : i ≤ j ∧ j ≤ K then
      A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
      B.c ⟨j - i, by omega⟩ (wordMid w i (j - i) (by omega)) *
      C.c ⟨K - j, by omega⟩ (wordMid w j (K - j) (by omega))
    else 0
  have hlhs : ((A * B) * C).c k w = ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), f i j := by
    rw [mul_c]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [dite_eq_left hjK, mul_c, Finset.sum_mul]
    have hsub : range (j + 1) ⊆ range (K + 1) := range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [dite_eq_left hij]
      have hf : f i j =
          A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
          B.c ⟨j - i, by omega⟩ (wordMid w i (j - i) (by omega)) *
          C.c ⟨K - j, by omega⟩ (wordMid w j (K - j) (by omega)) :=
        dite_eq_left ⟨hij, hjK⟩
      rw [hf]
      have hA : A.c ⟨i, by omega⟩ (wordMid (wordMid w 0 j (by omega)) 0 i (by omega)) =
          A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) :=
        eval_congr_word _ _ rfl _ _ fun r hr ↦ by simp [wordMid]
      have hB : B.c ⟨j - i, by omega⟩ (wordMid (wordMid w 0 j (by omega)) i (j - i) (by omega)) =
          B.c ⟨j - i, by omega⟩ (wordMid w i (j - i) (by omega)) :=
        eval_congr_word _ _ rfl _ _ fun r hr ↦ by simp [wordMid]
      rw [hA, hB]
    · intro i _ hi
      have hni : ¬(i ≤ j ∧ j ≤ K) := fun h ↦ hi (mem_range.mpr (by omega))
      exact dite_eq_right hni
  have hrhs : (A * (B * C)).c k w = ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), f i j := by
    rw [mul_c]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [dite_eq_left hiK, mul_c, Finset.mul_sum]
    have hbij : ∑ m ∈ range (K - i + 1),
        A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
        (if hm : m ≤ K - i then
          B.c ⟨m, by omega⟩ (wordMid (wordMid w i (K - i) (by omega)) 0 m (by omega)) *
          C.c ⟨K - i - m, by omega⟩
            (wordMid (wordMid w i (K - i) (by omega)) m (K - i - m) (by omega))
        else 0) =
        ∑ j ∈ Icc i K, f i j := by
      refine Finset.sum_bij (fun m _ ↦ i + m) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_Icc]; rw [mem_range] at hm; omega
      · intro m₁ _ m₂ _ h; omega
      · intro j hj; rw [mem_Icc] at hj; exact ⟨j - i, mem_range.mpr (by omega), by omega⟩
      · intro m hm
        have hmK : m ≤ K - i := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [dite_eq_left hmK]
        have hf : f i (i + m) =
            A.c ⟨i, by omega⟩ (wordMid w 0 i (by omega)) *
            B.c ⟨i + m - i, by omega⟩ (wordMid w i (i + m - i) (by omega)) *
            C.c ⟨K - (i + m), by omega⟩ (wordMid w (i + m) (K - (i + m)) (by omega)) :=
          dite_eq_left ⟨by omega, by omega⟩
        rw [hf, mul_assoc]
        congr 1
        have hB : B.c ⟨m, by omega⟩ (wordMid (wordMid w i (K - i) (by omega)) 0 m (by omega)) =
            B.c ⟨i + m - i, by omega⟩ (wordMid w i (i + m - i) (by omega)) :=
          eval_congr_word _ _ (by omega) _ _ fun r hr ↦ by simp [wordMid]
        have hC : C.c ⟨K - i - m, by omega⟩
              (wordMid (wordMid w i (K - i) (by omega)) m (K - i - m) (by omega)) =
            C.c ⟨K - (i + m), by omega⟩ (wordMid w (i + m) (K - (i + m)) (by omega)) :=
          eval_congr_word _ _ (by omega) _ _ fun r hr ↦ by
            simp only [wordMid]; congr 1; ext; dsimp; omega
        rw [hB, hC]
    have hsub2 : Icc i K ⊆ range (K + 1) := fun j hj ↦ by
      rw [mem_Icc] at hj; exact mem_range.mpr (by omega)
    rw [hbij]
    refine Finset.sum_subset hsub2 fun j _ hnj ↦ ?_
    have hnot : ¬(i ≤ j ∧ j ≤ K) := by rw [mem_Icc] at hnj; exact hnj
    exact dite_eq_right hnot
  exact hlhs.trans (Finset.sum_comm.trans hrhs.symm)

instance : AddCommGroup (TruncTensor N d) where
  add_assoc A B C := by ext k w; exact add_assoc _ _ _
  zero_add A := by ext k w; exact zero_add _
  add_zero A := by ext k w; exact add_zero _
  neg_add_cancel A := by ext k w; exact neg_add_cancel _
  add_comm A B := by ext k w; exact add_comm _ _
  nsmul := fun m A ↦ ⟨fun k w ↦ (m : ℝ) * A.c k w⟩
  nsmul_zero A := by ext k w; change ((0 : ℕ) : ℝ) * A.c k w = 0; simp
  nsmul_succ m A := by
    ext k w; change ((m + 1 : ℕ) : ℝ) * A.c k w = (m : ℝ) * A.c k w + A.c k w; push_cast; ring
  zsmul := fun m A ↦ ⟨fun k w ↦ (m : ℝ) * A.c k w⟩
  zsmul_zero' A := by ext k w; change ((0 : ℤ) : ℝ) * A.c k w = 0; simp
  zsmul_succ' m A := by
    ext k w
    change ((m.succ : ℤ) : ℝ) * A.c k w = ((m : ℤ) : ℝ) * A.c k w + A.c k w
    push_cast; ring
  zsmul_neg' m A := by
    ext k w
    change ((Int.negSucc m : ℤ) : ℝ) * A.c k w = -(((m.succ : ℕ) : ℝ) * A.c k w)
    push_cast; ring
  sub_eq_add_neg _ _ := rfl

theorem sum_c {ι : Type*} (s : Finset ι) (g : ι → TruncTensor N d)
    (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (∑ x ∈ s, g x).c k w = ∑ x ∈ s, (g x).c k w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_c, ih]

instance : Ring (TruncTensor N d) where
  left_distrib A B C := by
    ext k w
    simp only [add_c, mul_c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  right_distrib A B C := by
    ext k w
    simp only [add_c, mul_c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  zero_mul A := by
    ext k w; simp only [zero_c, mul_c]
    exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
  mul_zero A := by
    ext k w; simp only [zero_c, mul_c]
    exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
  mul_assoc := tMul_assoc
  one_mul := tOne_mul
  mul_one := tMul_one

instance : Module ℝ (TruncTensor N d) where
  one_smul A := by ext k w; exact one_mul _
  mul_smul r₁ r₂ A := by ext k w; exact mul_assoc _ _ _
  smul_zero r := by ext k w; exact mul_zero _
  smul_add r A B := by ext k w; exact mul_add _ _ _
  add_smul r₁ r₂ A := by ext k w; exact add_mul _ _ _
  zero_smul A := by ext k w; exact zero_mul _

private theorem smul_one_mul (r : ℝ) (A : TruncTensor N d) :
    (r • (1 : TruncTensor N d)) * A = r • A := by
  have h : (r • (1 : TruncTensor N d)) * A = r • ((1 : TruncTensor N d) * A) := by
    ext k w; simp only [mul_c, smul_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [h, tOne_mul]

private theorem mul_smul_one (A : TruncTensor N d) (r : ℝ) :
    A * (r • (1 : TruncTensor N d)) = r • A := by
  have h : A * (r • (1 : TruncTensor N d)) = r • (A * (1 : TruncTensor N d)) := by
    ext k w; simp only [mul_c, smul_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [h, tMul_one]

instance : Algebra ℝ (TruncTensor N d) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : TruncTensor N d)
      map_one' := by ext k w; exact one_mul _
      map_mul' := fun r₁ r₂ ↦ by
        change (r₁ * r₂) • (1 : TruncTensor N d) = (r₁ • 1) * (r₂ • 1)
        rw [smul_one_mul, smul_smul]
      map_zero' := by ext k w; exact zero_mul _
      map_add' := fun r₁ r₂ ↦ by ext k w; exact add_mul _ _ _ }
  commutes' r A := by
    change (r • (1 : TruncTensor N d)) * A = A * (r • (1 : TruncTensor N d))
    rw [smul_one_mul, mul_smul_one]
  smul_def' r A := by
    change r • A = (r • (1 : TruncTensor N d)) * A
    exact (smul_one_mul r A).symm

end TruncTensor

end TruncTensorAlgebra

section NilpotentExpLog

variable {N d : ℕ}

/-- Canonical empty word of length `0` indexed by `(0 : Fin (N + 1)).val`. -/
def emptyWord {N d : ℕ} : Fin (0 : Fin (N + 1)).val → Fin d :=
  fun j ↦ j.elim0

/-- Membership in the **nilpotent augmentation ideal** `T_+^{(N)}(ℝ^d)`: `a_0 = 0`. -/
def IsAugIdeal (a : TruncTensor N d) : Prop :=
  a.c 0 emptyWord = 0

theorem IsAugIdeal.zero : IsAugIdeal (0 : TruncTensor N d) := rfl

theorem IsAugIdeal.add {a b : TruncTensor N d} (ha : IsAugIdeal a) (hb : IsAugIdeal b) :
    IsAugIdeal (a + b) := by
  change a.c 0 emptyWord + b.c 0 emptyWord = 0; rw [ha, hb, add_zero]

theorem IsAugIdeal.neg {a : TruncTensor N d} (ha : IsAugIdeal a) : IsAugIdeal (-a) := by
  change -a.c 0 emptyWord = 0; rw [ha, neg_zero]

theorem IsAugIdeal.sub {a b : TruncTensor N d} (ha : IsAugIdeal a) (hb : IsAugIdeal b) :
    IsAugIdeal (a - b) := ha.add hb.neg

theorem IsAugIdeal.smul (r : ℝ) {a : TruncTensor N d} (ha : IsAugIdeal a) :
    IsAugIdeal (r • a) := by
  change r * a.c 0 emptyWord = 0; rw [ha, mul_zero]

theorem IsAugIdeal.mul {a b : TruncTensor N d} (ha : IsAugIdeal a) (_hb : IsAugIdeal b) :
    IsAugIdeal (a * b) := by
  change (a * b).c 0 (fun j ↦ j.elim0) = 0
  rw [TruncTensor.mul_zero_level]
  exact mul_eq_zero_of_left ha _

/-- **Graded vanishing of powers:** for any `a` in the augmentation ideal, `(a ^ m).c k w = 0`
whenever `k < m`. -/
theorem tPow_apply_eq_zero {a : TruncTensor N d} (ha : IsAugIdeal a) :
    ∀ (m : ℕ) (k : Fin (N + 1)) (w : Fin k.val → Fin d), k.val < m → (a ^ m).c k w = 0 := by
  intro m
  induction m with
  | zero => intro k _ hk; omega
  | succ m ih =>
    intro k w hk
    rw [pow_succ, TruncTensor.mul_c]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [dite_eq_left hik]
    by_cases h1 : i < m
    · rw [ih ⟨i, by omega⟩ _ h1, zero_mul]
    · have ha0 : a.c ⟨k.val - i, by omega⟩ (TruncTensor.wordMid w i (k.val - i) (by omega)) = 0 :=
        (TruncTensor.eval_congr_word (A := a) (by omega) (Nat.zero_lt_succ N) (by omega)
          _ Fin.elim0 fun r hr ↦ by omega).trans ha
      rw [ha0, mul_zero]

/-- **Nilpotency of the augmentation ideal:** `a ^ (N + 1) = 0` for every `a` with `a_0 = 0`. -/
theorem tPow_eq_zero_of_isAugIdeal {a : TruncTensor N d} (ha : IsAugIdeal a) :
    a ^ (N + 1) = 0 := by
  ext k w
  exact tPow_apply_eq_zero ha (N + 1) k w k.2

/-- **Truncated exponential polynomial** matching `PowerSeries.exp ℝ` through degree `N`. -/
noncomputable def expPoly (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (N + 1), Polynomial.C ((PowerSeries.exp ℝ).coeff k) * Polynomial.X ^ k

/-- **Truncated logarithm polynomial** matching `PowerSeries.log ℝ` through degree `N`. -/
noncomputable def logPoly (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (N + 1), Polynomial.C ((PowerSeries.log ℝ).coeff k) * Polynomial.X ^ k

/-- **Truncated exponential** `exp_N(a) = ∑_{k=0}^N (1 / k!) • a^k` in `T^{(N)}(ℝ^d)`. -/
noncomputable def tExp (a : TruncTensor N d) : TruncTensor N d :=
  ∑ k ∈ range (N + 1), ((1 / (k.factorial : ℝ)) • a ^ k)

/-- **Truncated logarithm** `log_N(u) = ∑_{k=1}^N ((-1)^{k+1} / k) • u^k` in `T^{(N)}(ℝ^d)`. -/
noncomputable def tLog (u : TruncTensor N d) : TruncTensor N d :=
  ∑ k ∈ range (N + 1), (((PowerSeries.log ℝ).coeff k) • u ^ k)

theorem aeval_expPoly (a : TruncTensor N d) :
    Polynomial.aeval a (expPoly N) = tExp a := by
  unfold expPoly tExp
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    ← Algebra.smul_def, PowerSeries.coeff_exp]
  congr 1
  simp [one_div]

theorem aeval_logPoly (u : TruncTensor N d) :
    Polynomial.aeval u (logPoly N) = tLog u := by
  unfold logPoly tLog
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def]

theorem tExp_zero_level {a : TruncTensor N d} (ha : IsAugIdeal a) :
    (tExp a).c 0 emptyWord = 1 := by
  unfold tExp
  rw [TruncTensor.sum_c, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [TruncTensor.smul_c, tPow_apply_eq_zero ha k 0 emptyWord (Nat.pos_of_ne_zero hk), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.zero_lt_succ N)) h

theorem tLog_isAugIdeal {u : TruncTensor N d} (hu : IsAugIdeal u) :
    IsAugIdeal (tLog u) := by
  unfold IsAugIdeal tLog
  rw [TruncTensor.sum_c]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [TruncTensor.smul_c]
  by_cases hk0 : k = 0
  · subst hk0; simp [PowerSeries.coeff_log]
  · rw [tPow_apply_eq_zero hu k 0 emptyWord (Nat.pos_of_ne_zero hk0), mul_zero]

private theorem coeff_truncPoly_eq {f : PowerSeries ℝ} {k : ℕ} (hk : k ≤ N) :
    PowerSeries.coeff k
      (↑(∑ j ∈ range (N + 1), Polynomial.C (PowerSeries.coeff j f) *
          (Polynomial.X : Polynomial ℝ) ^ j) : PowerSeries ℝ) =
      PowerSeries.coeff k f := by
  rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hj]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) h

private theorem coeff_truncPoly_eq_zero {f : PowerSeries ℝ} {k : ℕ} (hk : N < k) :
    PowerSeries.coeff k
      (↑(∑ j ∈ range (N + 1), Polynomial.C (PowerSeries.coeff j f) *
          (Polynomial.X : Polynomial ℝ) ^ j) : PowerSeries ℝ) = 0 := by
  rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hne : k ≠ j := by have := mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private theorem coeff_pow_eq_of_const_zero {f g : PowerSeries ℝ}
    (heq : ∀ j ≤ N, PowerSeries.coeff j f = PowerSeries.coeff j g) :
    ∀ (k m : ℕ), m ≤ N → PowerSeries.coeff m (f ^ k) = PowerSeries.coeff m (g ^ k) := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h1 : ij.1 ≤ m := by rw [Finset.mem_antidiagonal] at hij; omega
    have h2 : ij.2 ≤ m := by rw [Finset.mem_antidiagonal] at hij; omega
    rw [ih ij.1 (h1.trans hm), heq ij.2 (h2.trans hm)]

private theorem coeff_pow_eq_zero_of_lt {g : PowerSeries ℝ} (h0 : PowerSeries.coeff 0 g = 0) :
    ∀ (k m : ℕ), m < k → PowerSeries.coeff m (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : ij.1 < k
    · rw [ih ij.1 h1, zero_mul]
    · have h2 : ij.2 = 0 := by omega
      rw [h2, h0, mul_zero]

private theorem poly_coe_comp_eq_subst (p q : Polynomial ℝ)
    (hq : PowerSeries.HasSubst (↑q : PowerSeries ℝ)) :
    (↑(p.comp q) : PowerSeries ℝ) =
      PowerSeries.subst (↑q : PowerSeries ℝ) (↑p : PowerSeries ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add,
      ih₁, ih₂, PowerSeries.subst_add hq]
  | monomial k r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, PowerSeries.subst_mul hq, PowerSeries.subst_C r,
      PowerSeries.subst_pow hq, PowerSeries.subst_X hq]
    rfl

private theorem coeff_comp_trunc_eq {F G : PowerSeries ℝ} (hG0 : PowerSeries.constantCoeff G = 0)
    (p q : Polynomial ℝ)
    (hp : ∀ k ≤ N, PowerSeries.coeff k (↑p : PowerSeries ℝ) = PowerSeries.coeff k F)
    (hp0 : ∀ k, N < k → PowerSeries.coeff k (↑p : PowerSeries ℝ) = 0)
    (hq : ∀ k ≤ N, PowerSeries.coeff k (↑q : PowerSeries ℝ) = PowerSeries.coeff k G)
    {m : ℕ} (hm : m ≤ N) :
    (p.comp q).coeff m = PowerSeries.coeff m (F.subst G) := by
  have hGc0 : PowerSeries.coeff 0 G = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hG0
  have hq0 : PowerSeries.constantCoeff (↑q : PowerSeries ℝ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq 0 (Nat.zero_le N), hGc0]
  have hsq : PowerSeries.HasSubst (↑q : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hq0
  have hsG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  rw [← Polynomial.coeff_coe, poly_coe_comp_eq_subst p q hsq]
  rw [PowerSeries.coeff_subst' hsq, PowerSeries.coeff_subst' hsG]
  refine finsum_congr fun k ↦ ?_
  by_cases hk : k ≤ N
  · rw [hp k hk, coeff_pow_eq_of_const_zero hq k m hm]
  · rw [hp0 k (Nat.lt_of_not_ge hk),
      coeff_pow_eq_zero_of_lt hGc0 k m (lt_of_le_of_lt hm (Nat.lt_of_not_ge hk)),
      zero_smul, smul_zero]

private theorem aeval_eq_zero_of_coeff_zero {a : TruncTensor N d} (ha : IsAugIdeal a)
    {p : Polynomial ℝ} (h : ∀ m ≤ N, p.coeff m = 0) :
    Polynomial.aeval a p = 0 := by
  have hdvd : Polynomial.X ^ (N + 1) ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun m hm ↦ h m (Nat.lt_succ_iff.mp hm)
  obtain ⟨q, rfl⟩ := hdvd
  rw [map_mul, map_pow, Polynomial.aeval_X, tPow_eq_zero_of_isAugIdeal ha, zero_mul]

/-- **Exact exponential addition law** for commuting elements of the augmentation ideal:
`tExp a * tExp b = tExp (a + b)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 3, Exponential law in truncated tensor algebra"
  (relation := adapted)]
theorem tExp_comm_add {a b : TruncTensor N d}
    (ha : IsAugIdeal a) (hb : IsAugIdeal b) (hcomm : Commute a b) :
    tExp a * tExp b = tExp (a + b) := by
  unfold tExp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsum : ∀ p q : ℕ, (1 / (p.factorial : ℝ) * (1 / (q.factorial : ℝ))) • (a ^ p * b ^ q) =
      if p + q ≤ N then
        ((1 / ((p + q).factorial : ℝ)) * ((p + q).choose p : ℝ)) • (a ^ p * b ^ q)
      else 0 := by
    intro p q
    split_ifs with hle
    · congr 1
      have hch : ((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) =
          ((p + q).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
        exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using h)
      have hp : (p.factorial : ℝ) ≠ 0 := by positivity
      have hq : (q.factorial : ℝ) ≠ 0 := by positivity
      have hpq : ((p + q).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hp, hq, hpq]
      linarith
    · have hab_zero : a ^ p * b ^ q = 0 := by
        ext k w
        rw [TruncTensor.mul_c]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [dite_eq_left hik]
        by_cases h1 : i < p
        · rw [tPow_apply_eq_zero ha p ⟨i, by omega⟩ _ h1, zero_mul]
        · have h2 : k.val - i < q := by omega
          rw [tPow_apply_eq_zero hb q ⟨k.val - i, by omega⟩ _ h2, mul_zero]
      rw [hab_zero, smul_zero]
  simp_rw [hsum]
  calc ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
          (if p + q ≤ N then
            ((1 / ((p + q).factorial : ℝ)) * ((p + q).choose p : ℝ)) • (a ^ p * b ^ q)
          else 0)
      = ∑ k ∈ range (N + 1), ∑ p ∈ range (k + 1),
          ((1 / (k.factorial : ℝ)) * (k.choose p : ℝ)) • (a ^ p * b ^ (k - p)) := by
        rw [← Finset.sum_product', ← Finset.sum_filter]
        symm
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro ⟨k, p⟩ hkp
          simp only [mem_sigma, mem_range, mem_filter, mem_product] at hkp ⊢; omega
        · intro ⟨k₁, p₁⟩ h₁ ⟨k₂, p₂⟩ h₂ heq
          simp only [mem_sigma, mem_range] at h₁ h₂
          simp only [Prod.mk.injEq] at heq
          have hk : k₁ = k₂ := by omega
          exact Sigma.ext hk (heq_of_eq heq.1)
        · intro ⟨p, q⟩ hpq
          simp only [mem_filter, mem_product, mem_range] at hpq
          exact ⟨⟨p + q, p⟩, by simp only [mem_sigma, mem_range]; omega, by simp⟩
        · intro ⟨k, p⟩ hkp
          simp only [mem_sigma, mem_range] at hkp
          have hadd : p + (k - p) = k := by omega
          change ((1 / (k.factorial : ℝ)) * (k.choose p : ℝ)) • (a ^ p * b ^ (k - p)) =
            ((1 / ((p + (k - p)).factorial : ℝ)) * ((p + (k - p)).choose p : ℝ)) •
              (a ^ p * b ^ (k - p))
          rw [hadd]
    _ = ∑ k ∈ range (N + 1), (1 / (k.factorial : ℝ)) • (a + b) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcomm.add_pow k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hnat : a ^ p * b ^ (k - p) * (k.choose p : TruncTensor N d) =
            (k.choose p : ℝ) • (a ^ p * b ^ (k - p)) := by
          have hc : (k.choose p : TruncTensor N d) =
              algebraMap ℝ (TruncTensor N d) (k.choose p : ℝ) := (map_natCast _ _).symm
          rw [hc, ← Algebra.commutes, ← Algebra.smul_def]
        rw [hnat, smul_smul]

/-- **`tExp a * tExp (-a) = 1`** for every element `a` of the augmentation ideal. -/
theorem tExp_mul_tExp_neg {a : TruncTensor N d} (ha : IsAugIdeal a) :
    tExp a * tExp (-a) = 1 := by
  have hcomm : Commute a (-a) := Commute.neg_right (Commute.refl a)
  rw [tExp_comm_add ha ha.neg hcomm, add_neg_cancel]
  unfold tExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (mem_range.mpr (Nat.zero_lt_succ N)) h

/-- **Truncated exponential–logarithm identity:** `tExp (tLog u) = 1 + u` for every `u` in the
augmentation ideal (`u_0 = 0`), proved directly from `PowerSeries.subst_exp_log`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Chapter 3, Truncated exponential–logarithm bijection" (relation := adapted)]
theorem tExp_tLog {u : TruncTensor N d} (hu : IsAugIdeal u) :
    tExp (tLog u) = 1 + u := by
  rw [← aeval_logPoly, ← aeval_expPoly, ← Polynomial.aeval_comp]
  have heq : Polynomial.aeval u ((expPoly N).comp (logPoly N) - (1 + Polynomial.X)) = 0 :=
    aeval_eq_zero_of_coeff_zero hu fun m hm ↦ by
      rw [Polynomial.coeff_sub,
        coeff_comp_trunc_eq PowerSeries.constantCoeff_log (expPoly N) (logPoly N)
          (fun k hk ↦ coeff_truncPoly_eq hk)
          (fun k hk ↦ coeff_truncPoly_eq_zero hk)
          (fun k hk ↦ coeff_truncPoly_eq hk) hm,
        PowerSeries.subst_exp_log ℝ]
      simp [PowerSeries.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X, eq_comm]
  simp only [map_sub, map_add, map_one, Polynomial.aeval_X] at heq
  exact sub_eq_zero.mp heq

/-- **Truncated logarithm–exponential identity:** `tLog (tExp a - 1) = a` for every `a` in the
augmentation ideal (`a_0 = 0`), proved directly from `PowerSeries.subst_log_exp_sub_one`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Chapter 3, Truncated logarithm–exponential bijection" (relation := adapted)]
theorem tLog_tExp {a : TruncTensor N d} (ha : IsAugIdeal a) :
    tLog (tExp a - 1) = a := by
  have h1 : Polynomial.aeval a (expPoly N - 1) = tExp a - 1 := by
    rw [map_sub, aeval_expPoly, map_one]
  rw [← h1, ← aeval_logPoly, ← Polynomial.aeval_comp]
  have heq : Polynomial.aeval a ((logPoly N).comp (expPoly N - 1) - Polynomial.X) = 0 :=
    aeval_eq_zero_of_coeff_zero ha fun m hm ↦ by
      have hG0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
        simp [PowerSeries.constantCoeff_exp]
      rw [Polynomial.coeff_sub,
        coeff_comp_trunc_eq hG0 (logPoly N) (expPoly N - 1)
          (fun k hk ↦ coeff_truncPoly_eq hk)
          (fun k hk ↦ coeff_truncPoly_eq_zero hk)
          (fun k hk ↦ by
            rw [Polynomial.coe_sub, map_sub, Polynomial.coe_one, map_sub]
            exact congrArg (· - PowerSeries.coeff k (1 : PowerSeries ℝ))
              (coeff_truncPoly_eq (f := PowerSeries.exp ℝ) hk)) hm,
        PowerSeries.subst_log_exp_sub_one ℝ]
      simp [PowerSeries.coeff_X, Polynomial.coeff_X, eq_comm]
  simp only [map_sub, Polynomial.aeval_X] at heq
  exact sub_eq_zero.mp heq

end NilpotentExpLog

section UnitGroupAndSignatures

variable {N d : ℕ}

/-- **Affine group of unit-level-0 truncated tensors** `{ S ∈ T^{(N)}(ℝ^d) | S_0 = 1 }`. -/
abbrev UnitTensor (N d : ℕ) := { S : TruncTensor N d // S.c 0 emptyWord = 1 }

noncomputable instance : Group (UnitTensor N d) where
  one := ⟨1, rfl⟩
  mul A B := ⟨A.1 * B.1, by
    change (A.1 * B.1).c 0 (fun j ↦ j.elim0) = 1
    rw [TruncTensor.mul_zero_level]
    exact (congrArg₂ (· * ·) A.2 B.2).trans (one_mul 1)⟩
  inv A := ⟨tExp (-tLog (A.1 - 1)),
    tExp_zero_level (tLog_isAugIdeal (by
      unfold IsAugIdeal; rw [TruncTensor.sub_c, A.2]; simp)).neg⟩
  mul_assoc A B C := Subtype.ext (mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (one_mul A.1)
  mul_one A := Subtype.ext (mul_one A.1)
  inv_mul_cancel A := Subtype.ext <| by
    have hu : IsAugIdeal (A.1 - 1) := by
      unfold IsAugIdeal; rw [TruncTensor.sub_c, A.2]; simp
    have hl : IsAugIdeal (tLog (A.1 - 1)) := tLog_isAugIdeal hu
    have hA : A.1 = tExp (tLog (A.1 - 1)) := by
      rw [tExp_tLog hu]; abel
    change tExp (-tLog (A.1 - 1)) * A.1 = 1
    conv_lhs => rhs; rw [hA]
    have := tExp_mul_tExp_neg hl.neg
    rwa [neg_neg] at this

/-- **Level-1 embedding** `v ↦ (0, v, 0, …)` of `v ∈ ℝ^d` into `T^{(N)}(ℝ^d)`. -/
def lift1 (v : Fin d → ℝ) : TruncTensor N d :=
  ⟨fun k w ↦ if h : k.val = 1 then v (w ⟨0, by omega⟩) else 0⟩

theorem lift1_isAugIdeal (v : Fin d → ℝ) : IsAugIdeal (lift1 (N := N) v) := by
  simp [IsAugIdeal, lift1]

theorem lift1_neg (v : Fin d → ℝ) : lift1 (N := N) (-v) = -lift1 (N := N) v := by
  ext k w
  by_cases h : k.val = 1 <;> simp [lift1, h]

/-- **Exact closed-form tensor power** of a level-1 vector:
`((lift1 v) ^ m).c k w = ∏ i, v (w i)` when `k = m`, and `0` otherwise. -/
theorem lift1_pow_apply (v : Fin d → ℝ) :
    ∀ (m : ℕ) (k : Fin (N + 1)) (w : Fin k.val → Fin d),
      ((lift1 (N := N) v) ^ m).c k w = if k.val = m then ∏ i : Fin k.val, v (w i) else 0 := by
  intro m
  induction m with
  | zero =>
    intro k w
    simp only [pow_zero, TruncTensor.one_c]
    split_ifs with h
    · have : IsEmpty (Fin k.val) := ⟨fun i ↦ absurd i.2 (by omega)⟩
      simp
    · rfl
  | succ m ih =>
    intro k w
    rw [pow_succ, TruncTensor.mul_c]
    by_cases hkm : k.val = m + 1
    · rw [ite_eq_left hkm, Finset.sum_eq_single m]
      · rw [dite_eq_left (by omega : m ≤ k.val), ih]
        simp only [↓reduceIte, lift1, show k.val - m = 1 by omega, ↓reduceDIte]
        have hL : ∏ i : Fin k.val, v (w i) =
            ∏ i : Fin (m + 1), v (w ⟨i.1, by omega⟩) := by
          refine Finset.prod_bij (fun i _ ↦ ⟨i.1, by omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hL, Fin.prod_univ_castSucc]
        simp [TruncTensor.wordMid]
      · intro i hi hne
        have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [dite_eq_left hik, ih]; simp [hne]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · rw [ite_eq_right hkm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k.val := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [dite_eq_left hik]
      by_cases hi' : i = m
      · have hne : k.val - i ≠ 1 := by omega
        simp [lift1, hne]
      · rw [ih]; simp [hi']

/-- **Level-`N` truncated signature of a single linear segment** `v ∈ ℝ^d`:
`segSigN v = tExp (lift1 v)`. -/
noncomputable def segSigN (v : Fin d → ℝ) : TruncTensor N d :=
  tExp (lift1 v)

/-- **Exact `1/k!` formula for a single segment signature:**
`(segSigN v).c k w = (1 / k!) * ∏ i, v (w i)`. -/
theorem segSigN_apply (v : Fin d → ℝ) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    (segSigN (N := N) v).c k w = (1 / (k.val.factorial : ℝ)) * ∏ i : Fin k.val, v (w i) := by
  unfold segSigN tExp
  rw [TruncTensor.sum_c, Finset.sum_eq_single k.val]
  · simp [lift1_pow_apply]
  · intro m _ hm
    rw [TruncTensor.smul_c, lift1_pow_apply]; simp [Ne.symm hm]
  · intro h; exact absurd (mem_range.mpr k.2) h

/-- **Exact reversal cancellation for a single segment:** `segSigN v * segSigN (-v) = 1`. -/
theorem segSigN_mul_neg (v : Fin d → ℝ) :
    segSigN (N := N) v * segSigN (N := N) (-v) = 1 := by
  unfold segSigN
  rw [lift1_neg]
  exact tExp_mul_tExp_neg (lift1_isAugIdeal v)

/-- **Arbitrary-depth truncated signature of a piecewise-linear path**
given by its list of displacement vectors `[v₁, …, v_m]`. -/
noncomputable def pathSigN (vs : List (Fin d → ℝ)) : TruncTensor N d :=
  vs.foldl (fun acc v ↦ acc * segSigN v) 1

private theorem foldl_tMul (init : TruncTensor N d) (vs : List (Fin d → ℝ)) :
    vs.foldl (fun acc v ↦ acc * segSigN v) init = init * pathSigN vs := by
  induction vs generalizing init with
  | nil => simp [pathSigN]
  | cons v vs ih =>
    simp only [List.foldl_cons, pathSigN]
    rw [ih (init * segSigN v), ih (1 * segSigN v), one_mul, mul_assoc]

/-- **Chen's Identity at Arbitrary Truncation Depth `N`:**
`pathSigN (γ₁ ++ γ₂) = pathSigN γ₁ * pathSigN γ₂` for ALL piecewise-linear paths `γ₁, γ₂`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Chapter 3, Chen's identity for depth-N truncated signatures" (relation := adapted)]
theorem sigN_append (γ₁ γ₂ : List (Fin d → ℝ)) :
    pathSigN (N := N) (γ₁ ++ γ₂) = pathSigN (N := N) γ₁ * pathSigN (N := N) γ₂ := by
  unfold pathSigN
  rw [List.foldl_append, foldl_tMul]
  rfl

/-- **Path reversal gives the exact group inverse at every depth `N`:**
`pathSigN γ * pathSigN (γ.reverse.map Neg.neg) = 1`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Chapter 3, Reversal inverse identity for path signatures" (relation := adapted)]
theorem sigN_mul_reverse_neg (γ : List (Fin d → ℝ)) :
    pathSigN (N := N) γ * pathSigN (N := N) (γ.reverse.map Neg.neg) = 1 := by
  induction γ using List.reverseRecOn with
  | nil => simp [pathSigN]
  | append_singleton γ v ih =>
    have hrev : ((γ ++ [v]).reverse.map Neg.neg) = [-v] ++ γ.reverse.map Neg.neg := by
      simp [List.reverse_append]
    rw [hrev, sigN_append, sigN_append]
    have hseg : pathSigN (N := N) [v] = segSigN (N := N) v := by simp [pathSigN]
    have hsegn : pathSigN (N := N) [-v] = segSigN (N := N) (-v) := by simp [pathSigN]
    rw [hseg, hsegn]
    calc (pathSigN γ * segSigN v) * (segSigN (-v) * pathSigN (γ.reverse.map Neg.neg))
        = pathSigN γ * (segSigN v * segSigN (-v)) * pathSigN (γ.reverse.map Neg.neg) := by
          simp only [mul_assoc]
      _ = pathSigN γ * 1 * pathSigN (γ.reverse.map Neg.neg) := by rw [segSigN_mul_neg]
      _ = 1 := by rw [mul_one, ih]

/-- **Projection from `T^{(N)}(ℝ^d)` (`2 ≤ N`) to `RoughPathStability.Step2 d`.** -/
def toStep2 {N d : ℕ} (hN : 2 ≤ N) (S : TruncTensor N d) : Step2 d :=
  (S.c 0 emptyWord,
   fun i ↦ S.c ⟨1, by omega⟩ (fun _ ↦ i),
   fun i j ↦ S.c ⟨2, by omega⟩ ![i, j])

/-- **Exact `N = 2` bridge:** `toStep2` sends `segSigN v` identically to
`RoughPathStability.segSig2 v`. -/
theorem toStep2_segSigN {N d : ℕ} (hN : 2 ≤ N) (v : Fin d → ℝ) :
    toStep2 hN (segSigN v) = segSig2 v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [toStep2, segSig2]; rw [segSigN_apply]
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact Finset.prod_eq_one fun i _ ↦ absurd i.2 (Nat.not_lt_zero _)
  · funext i; dsimp [toStep2, segSig2]; rw [segSigN_apply]; simp
  · funext i j; dsimp [toStep2, segSig2]; rw [segSigN_apply]
    simp [Fin.prod_univ_two, Nat.factorial]; ring

/-- **Exact `N = 2` algebra homomorphism:** `toStep2` intertwines `TruncTensor` multiplication
with `RoughPathStability.step2Mul`. -/
theorem toStep2_mul {N d : ℕ} (hN : 2 ≤ N) (A B : TruncTensor N d) :
    toStep2 hN (A * B) = step2Mul (toStep2 hN A) (toStep2 hN B) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact TruncTensor.mul_zero_level A B
  · funext i
    dsimp [toStep2, step2Mul]
    rw [TruncTensor.mul_c]
    change ∑ r ∈ range 2, _ = _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [dite_eq_left (by omega : 0 ≤ 1), dite_eq_left (by omega : 1 ≤ 1)]
    have h0A : A.c ⟨0, by omega⟩ (TruncTensor.wordMid (fun _ : Fin 1 ↦ i) 0 0 (by omega)) =
        A.c 0 emptyWord :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by omega
    have h0B : B.c ⟨1 - 0, by omega⟩
        (TruncTensor.wordMid (fun _ : Fin 1 ↦ i) 0 (1 - 0) (by omega)) =
        B.c ⟨1, by omega⟩ (fun _ ↦ i) :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ rfl
    have h1A : A.c ⟨1, by omega⟩ (TruncTensor.wordMid (fun _ : Fin 1 ↦ i) 0 1 (by omega)) =
        A.c ⟨1, by omega⟩ (fun _ ↦ i) :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ rfl
    have h1B : B.c ⟨1 - 1, by omega⟩
        (TruncTensor.wordMid (fun _ : Fin 1 ↦ i) 1 (1 - 1) (by omega)) =
        B.c 0 emptyWord :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by omega
    rw [h0A, h0B, h1A, h1B]; ring
  · funext i j
    dsimp [toStep2, step2Mul]
    rw [TruncTensor.mul_c]
    change ∑ r ∈ range 3, _ = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [dite_eq_left (by omega : 0 ≤ 2), dite_eq_left (by omega : 1 ≤ 2),
      dite_eq_left (by omega : 2 ≤ 2)]
    have h0A : A.c ⟨0, by omega⟩ (TruncTensor.wordMid ![i, j] 0 0 (by omega)) = A.c 0 emptyWord :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by omega
    have h0B : B.c ⟨2 - 0, by omega⟩ (TruncTensor.wordMid ![i, j] 0 (2 - 0) (by omega)) =
        B.c ⟨2, by omega⟩ ![i, j] :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by simp [TruncTensor.wordMid]
    have h1A : A.c ⟨1, by omega⟩ (TruncTensor.wordMid ![i, j] 0 1 (by omega)) =
        A.c ⟨1, by omega⟩ (fun _ ↦ i) :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by
        have : r = 0 := by omega
        subst this; rfl
    have h1B : B.c ⟨2 - 1, by omega⟩ (TruncTensor.wordMid ![i, j] 1 (2 - 1) (by omega)) =
        B.c ⟨1, by omega⟩ (fun _ ↦ j) :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by
        have : r = 0 := by omega
        subst this; rfl
    have h2A : A.c ⟨2, by omega⟩ (TruncTensor.wordMid ![i, j] 0 2 (by omega)) =
        A.c ⟨2, by omega⟩ ![i, j] :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by simp [TruncTensor.wordMid]
    have h2B : B.c ⟨2 - 2, by omega⟩ (TruncTensor.wordMid ![i, j] 2 (2 - 2) (by omega)) =
        B.c 0 emptyWord :=
      TruncTensor.eval_congr_word _ _ rfl _ _ fun r hr ↦ by omega
    rw [h0A, h0B, h1A, h1B, h2A, h2B]; ring

/-- **Exact `N = 2` signature bridge:** `toStep2 (pathSigN γ) = pathSig2 γ` for ALL
piecewise-linear paths `γ` in `ℝ^d`. -/
theorem toStep2_pathSigN {N d : ℕ} (hN : 2 ≤ N) (γ : List (Fin d → ℝ)) :
    toStep2 hN (pathSigN γ) = pathSig2 γ := by
  induction γ using List.reverseRecOn with
  | nil =>
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i; simp [toStep2, pathSigN, pathSig2, step2One]
    · funext i j; simp [toStep2, pathSigN, pathSig2, step2One]
  | append_singleton γ v ih =>
    rw [sigN_append, pathSig2_append, toStep2_mul, ih]
    have h1 : pathSigN (N := N) [v] = segSigN (N := N) v := by simp [pathSigN]
    have h2 : pathSig2 [v] = segSig2 v := by simp [pathSig2, step2One_mul]
    rw [h1, h2, toStep2_segSigN]

end UnitGroupAndSignatures

end OptimizationDynamics.Foundations.Analysis
