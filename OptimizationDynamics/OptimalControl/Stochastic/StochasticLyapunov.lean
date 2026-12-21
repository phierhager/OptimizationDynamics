/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Matrix Frobenius Helpers and Linear Stochastic Lyapunov ODEs

Provides diamond-free Frobenius norm utilities, entrywise Bochner matrix interval integrals
`matInt`, entrywise matrix derivatives `MatHasDerivWithinAt`, fundamental matrices for linear
matrix ODEs, and global existence, uniqueness, symmetry, and PSDness of the backward linear
stochastic Lyapunov ODE:
```
P(t) = G + ∫_t^T (Ã(s)ᵀ P(s) + P(s) Ã(s) + ∑_j C̃_j(s)ᵀ P(s) C̃_j(s) + M(s)) ds
```
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Matrix Interval

namespace OptimizationDynamics.OptimalControl.Stochastic

section MatrixHelpers

variable {d k m r c : ℕ}

/-- Real Frobenius inner product `∑ i, ∑ j, A i j * B i j`. -/
def frobInner (A B : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin c, A i j * B i j

/-- Real Frobenius norm `√(∑ i, ∑ j, (A i j)²)`. -/
def frobNorm (A : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  Real.sqrt (frobInner A A)

lemma frobNorm_nonneg (A : Matrix (Fin r) (Fin c) ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frobNorm_sq (A : Matrix (Fin r) (Fin c) ℝ) : frobNorm A ^ 2 = frobInner A A :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

lemma entry_abs_le_frobNorm (A : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    |A i j| ≤ frobNorm A := by
  have h1 : A i j ^ 2 ≤ frobInner A A := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin c, A i' j' * A i' j')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
    rw [sq]
    exact Finset.single_le_sum (f := fun j' ↦ A i j' * A i j')
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
  calc |A i j| = Real.sqrt (A i j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (frobInner A A) := Real.sqrt_le_sqrt h1

lemma frobNorm_le_sum_entry_abs (A : Matrix (Fin r) (Fin c) ℝ) :
    frobNorm A ≤ ∑ i : Fin r, ∑ j : Fin c, |A i j| := by
  have hsum : frobInner A A ≤ (∑ i : Fin r, ∑ j : Fin c, |A i j|) ^ 2 := by
    calc frobInner A A = ∑ i : Fin r, ∑ j : Fin c, |A i j| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [sq_abs, sq]
      _ ≤ ∑ i : Fin r, (∑ j : Fin c, |A i j|) ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
      _ ≤ (∑ i : Fin r, ∑ j : Fin c, |A i j|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, hsum⟩

lemma frobNorm_zero : frobNorm (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := by
  simp [frobNorm, frobInner]

lemma frobNorm_eq_zero_iff (A : Matrix (Fin r) (Fin c) ℝ) : frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j
    exact abs_nonpos_iff.mp ((entry_abs_le_frobNorm A i j).trans_eq h)
  · rintro rfl; exact frobNorm_zero

lemma frobNorm_neg (A : Matrix (Fin r) (Fin c) ℝ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobInner]

lemma frobNorm_transpose (A : Matrix (Fin r) (Fin c) ℝ) : frobNorm Aᵀ = frobNorm A := by
  simp only [frobNorm, frobInner, Matrix.transpose_apply]
  congr 1; exact Finset.sum_comm

lemma frobNorm_smul (a : ℝ) (A : Matrix (Fin r) (Fin c) ℝ) :
    frobNorm (a • A) = |a| * frobNorm A := by
  simp only [frobNorm, frobInner, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin r, ∑ j : Fin c, a * A i j * (a * A i j) =
      a ^ 2 * ∑ i : Fin r, ∑ j : Fin c, A i j * A i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma frobNorm_add_le (A B : Matrix (Fin r) (Fin c) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : frobInner A B ≤ frobNorm A * frobNorm B := by
    have hsq : (frobInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
      let u : Fin r × Fin c → ℝ := fun p ↦ A p.1 p.2
      let v : Fin r × Fin c → ℝ := fun p ↦ B p.1 p.2
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin c)) u v
      simpa [frobInner, Fintype.sum_prod_type, sq, u, v] using h
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq
      (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))).2
  have hexp : frobInner (A + B) (A + B) = frobInner A A + 2 * frobInner A B + frobInner B B := by
    simp only [frobInner, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    have hmid : ∑ i : Fin r, ∑ j : Fin c, B i j * A i j =
        ∑ i : Fin r, ∑ j : Fin c, A i j * B i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h2 : ∑ i : Fin r, ∑ j : Fin c, 2 * (A i j * B i j) =
        2 * ∑ i : Fin r, ∑ j : Fin c, A i j * B i j := by
      simp_rw [← Finset.mul_sum]
    linarith [hmid, h2]
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, hexp, add_sq, frobNorm_sq, frobNorm_sq]; linarith
  exact (abs_le.mp (abs_le_of_sq_le_sq hsq
    (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))).2

lemma frobNorm_sub_le (A B : Matrix (Fin r) (Fin c) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans_eq (by rw [frobNorm_neg])

lemma frobNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin r) (Fin c) ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Submultiplicativity of the Frobenius norm: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`. -/
lemma frobNorm_mul_le {p : ℕ} (A : Matrix (Fin r) (Fin p) ℝ) (B : Matrix (Fin p) (Fin c) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobInner (A * B) (A * B) ≤ frobInner A A * frobInner B B := by
    calc frobInner (A * B) (A * B)
        = ∑ i : Fin r, ∑ j : Fin c, (∑ l : Fin p, A i l * B l j) ^ 2 := by
          simp only [frobInner, Matrix.mul_apply, sq]
      _ ≤ ∑ i : Fin r, ∑ j : Fin c,
            (∑ l : Fin p, (A i l) ^ 2) * (∑ l : Fin p, (B l j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ A i l) (fun l ↦ B l j)
      _ = (∑ i : Fin r, ∑ l : Fin p, A i l * A i l) *
            (∑ j : Fin c, ∑ l : Fin p, B l j * B l j) := by
          simp_rw [sq, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = frobInner A A * frobInner B B := by
          congr 1; simp only [frobInner]; exact Finset.sum_comm
  have hsq' : frobNorm (A * B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq, frobNorm_sq]; exact hsq
  exact (abs_le.mp (abs_le_of_sq_le_sq hsq'
    (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))).2

lemma frobNorm_one (n : ℕ) : frobNorm (1 : Matrix (Fin n) (Fin n) ℝ) = Real.sqrt n := by
  simp [frobNorm, frobInner, Matrix.one_apply]

lemma continuous_mat_entry (i : Fin r) (j : Fin c) :
    Continuous (fun A : Matrix (Fin r) (Fin c) ℝ ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i)

lemma continuous_frobNorm : Continuous (frobNorm (r := r) (c := c)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_mat_entry i j).mul (continuous_mat_entry i j))

lemma continuousOn_mat_of_entries {s : Set ℝ} {f : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (h : ∀ i j, ContinuousOn (fun t ↦ f t i j) s) : ContinuousOn f s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j

lemma continuousOn_mat_mul {p : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin r) (Fin p) ℝ} {g : ℝ → Matrix (Fin p) (Fin c) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t * g t) s :=
  continuousOn_mat_of_entries fun i j ↦
    (continuousOn_finsetSum Finset.univ fun l _ ↦
      ((continuous_mat_entry i l).comp_continuousOn hf).mul
        ((continuous_mat_entry l j).comp_continuousOn hg)).congr fun t _ ↦ by
      simp [Matrix.mul_apply]

lemma continuousOn_mat_transpose {s : Set ℝ} {f : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ (f t)ᵀ) s :=
  continuousOn_mat_of_entries fun i j ↦ (continuous_mat_entry j i).comp_continuousOn hf

lemma frobNorm_bound_on_Icc {T : ℝ} {f : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc 0 T, frobNorm (f s) ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_frobNorm.comp_continuousOn hf)).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have h1 := hM ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  change ‖frobNorm (f s)‖ ≤ M at h1
  rw [Real.norm_of_nonneg (frobNorm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

/-- Entrywise Bochner interval integral of a real matrix-valued function. -/
def matInt (a b : ℝ) (f : ℝ → Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ ∫ s in a..b, f s i j

@[simp] lemma matInt_apply (a b : ℝ) (f : ℝ → Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    matInt a b f i j = ∫ s in a..b, f s i j := rfl

lemma matInt_same (a : ℝ) (f : ℝ → Matrix (Fin r) (Fin c) ℝ) :
    matInt a a f = 0 := by ext i j; simp

lemma matInt_zero (a b : ℝ) :
    matInt a b (0 : ℝ → Matrix (Fin r) (Fin c) ℝ) = 0 := by ext i j; simp

lemma matInt_neg (a b : ℝ) (f : ℝ → Matrix (Fin r) (Fin c) ℝ) :
    matInt a b (fun s ↦ -f s) = -matInt a b f := by
  ext i j; simp [intervalIntegral.integral_neg]

lemma matInt_sub {a b : ℝ} {f g : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    matInt a b (fun s ↦ f s - g s) = matInt a b f - matInt a b g := by
  ext i j; simp only [matInt_apply, Matrix.sub_apply]
  exact intervalIntegral.integral_sub
    (((continuous_mat_entry i j).comp_continuousOn hf).intervalIntegrable)
    (((continuous_mat_entry i j).comp_continuousOn hg).intervalIntegrable)

lemma matInt_add_adjacent {a b c' : ℝ} {f : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (h1 : ContinuousOn f (uIcc a b)) (h2 : ContinuousOn f (uIcc b c')) :
    matInt a b f + matInt b c' f = matInt a c' f := by
  ext i j; simp only [matInt_apply, Matrix.add_apply]
  exact intervalIntegral.integral_add_adjacent_intervals
    (((continuous_mat_entry i j).comp_continuousOn h1).intervalIntegrable)
    (((continuous_mat_entry i j).comp_continuousOn h2).intervalIntegrable)

lemma matInt_congr {a b : ℝ} {f g : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (h : ∀ s ∈ uIcc a b, f s = g s) : matInt a b f = matInt a b g := by
  ext i j; exact intervalIntegral.integral_congr fun s hs ↦ congrFun (congrFun (h s hs) i) j

lemma matInt_congr_ae {a b : ℝ} {f g : ℝ → Matrix (Fin r) (Fin c) ℝ}
    (h : ∀ s ∈ Ι a b, f s = g s) : matInt a b f = matInt a b g := by
  ext i j; exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦
    congrFun (congrFun (h s hs) i) j)

lemma frobNorm_conj_le {p q : ℕ} (S : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) :
    frobNorm (Sᵀ * P * S) ≤ frobNorm S ^ 2 * frobNorm P := by
  have h1 := frobNorm_mul_le (Sᵀ * P) S
  have h2 := mul_le_mul_of_nonneg_right (frobNorm_mul_le Sᵀ P) (frobNorm_nonneg S)
  rw [frobNorm_transpose] at h2
  exact (h1.trans h2).trans_eq (by ring)

lemma continuousOn_matInt_right {f : ℝ → Matrix (Fin r) (Fin c) ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun t ↦ matInt a t f) (Icc a b) := by
  have hshift : ContinuousOn (fun x ↦ f (x + a)) (Icc 0 (b - a)) :=
    hf.comp (continuousOn_id.add continuousOn_const) fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, hM_nn, hM⟩ := frobNorm_bound_on_Icc hshift
  refine continuousOn_mat_of_entries fun i j ↦ ?_
  have hij : ContinuousOn (fun s ↦ f s i j) (Icc a b) :=
    (continuous_mat_entry i j).comp_continuousOn hf
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M) fun t₁ ht₁ t₂ ht₂ ↦ ?_
    ).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM_nn]
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
  have h1 : IntervalIntegrable (fun s ↦ f s i j) volume a t₁ :=
    (hij.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
  have h2 : IntervalIntegrable (fun s ↦ f s i j) volume t₁ t₂ :=
    (hij.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
  have hsub : (∫ s in a..t₁, f s i j) - (∫ s in a..t₂, f s i j) =
      -(∫ s in t₁..t₂, f s i j) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; abel
  simp only [matInt_apply]; rw [hsub, abs_neg, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  calc |∫ s in t₁..t₂, f s i j|
      ≤ ∫ s in t₁..t₂, |f s i j| := intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ _s in t₁..t₂, M := intervalIntegral.integral_mono_on hle
        (((hij.mono (Icc_subset_Icc ht₁.1 ht₂.2)).abs).intervalIntegrable_of_Icc hle)
        intervalIntegrable_const fun s hs ↦
          (entry_abs_le_frobNorm _ i j).trans (by
            have := hM (s - a) ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
            simpa [sub_add_cancel] using this)
    _ = M * (t₂ - t₁) := by simp; ring

lemma continuousOn_matInt_left {f : ℝ → Matrix (Fin r) (Fin c) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun t ↦ matInt t b f) (Icc a b) := by
  have hc := continuousOn_matInt_right hab hf
  have hfull : ContinuousOn (fun t ↦ matInt a b f - matInt a t f) (Icc a b) :=
    continuousOn_const.sub hc
  refine hfull.congr fun t ht ↦ ?_
  have hsp := matInt_add_adjacent
    (by rw [uIcc_of_le ht.1]; exact hf.mono (Icc_subset_Icc_right ht.2))
    (by rw [uIcc_of_le ht.2]; exact hf.mono (Icc_subset_Icc_left ht.1))
  rw [← hsp]; abel_nf

lemma frobNorm_matInt_le {f : ℝ → Matrix (Fin r) (Fin c) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    frobNorm (matInt a b f) ≤ ∫ s in a..b, frobNorm (f s) := by
  let M := matInt a b f
  by_cases hM : frobNorm M = 0
  · rw [hM]; exact intervalIntegral.integral_nonneg hab fun s _ ↦ frobNorm_nonneg _
  · have hM_pos : 0 < frobNorm M := lt_of_le_of_ne (frobNorm_nonneg M) (Ne.symm hM)
    have hint_f : ∀ i j, IntervalIntegrable (fun s ↦ f s i j) volume a b := fun i j ↦
      ((continuous_mat_entry i j).comp_continuousOn hf).intervalIntegrable_of_Icc hab
    have hlin : frobInner M M = ∫ s in a..b, frobInner M (f s) := by
      simp only [frobInner]
      calc ∑ i : Fin r, ∑ j : Fin c, M i j * M i j
          = ∑ i : Fin r, ∑ j : Fin c, ∫ s in a..b, M i j * f s i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [intervalIntegral.integral_const_mul]; rfl
        _ = ∑ i : Fin r, ∫ s in a..b, ∑ j : Fin c, M i j * f s i j :=
            Finset.sum_congr rfl fun i _ ↦
              (intervalIntegral.integral_finsetSum fun j _ ↦ (hint_f i j).const_mul (M i j)).symm
        _ = ∫ s in a..b, ∑ i : Fin r, ∑ j : Fin c, M i j * f s i j :=
            (intervalIntegral.integral_finsetSum fun i _ ↦
              (Finset.sum_induction (fun j ↦ fun s ↦ M i j * f s i j)
                (fun g ↦ IntervalIntegrable g volume a b)
                (fun _ _ h1 h2 ↦ h1.add h2) IntervalIntegrable.zero (s := Finset.univ)
                fun j _ ↦ (hint_f i j).const_mul (M i j)).congr_ae
                (Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])).symm
    have hcs_s : ∀ s, frobInner M (f s) ≤ frobNorm M * frobNorm (f s) := fun s ↦ by
      have hsq : (frobInner M (f s)) ^ 2 ≤ (frobNorm M * frobNorm (f s)) ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq]
        let u : Fin r × Fin c → ℝ := fun p ↦ M p.1 p.2
        let v : Fin r × Fin c → ℝ := fun p ↦ f s p.1 p.2
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin c)) u v
        simpa [frobInner, Fintype.sum_prod_type, sq, u, v] using h
      exact (abs_le.mp (abs_le_of_sq_le_sq hsq
        (mul_nonneg (frobNorm_nonneg M) (frobNorm_nonneg (f s))))).2
    have hbound : frobNorm M ^ 2 ≤ frobNorm M * ∫ s in a..b, frobNorm (f s) := by
      rw [frobNorm_sq, hlin, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun s _ ↦ hcs_s s
      · exact (Finset.sum_induction (fun i ↦ fun s ↦ ∑ j : Fin c, M i j * f s i j)
          (fun g ↦ IntervalIntegrable g volume a b)
          (fun _ _ h1 h2 ↦ h1.add h2) IntervalIntegrable.zero (s := Finset.univ) fun i _ ↦
            (Finset.sum_induction (fun j ↦ fun s ↦ M i j * f s i j)
              (fun g ↦ IntervalIntegrable g volume a b)
              (fun _ _ h1 h2 ↦ h1.add h2) IntervalIntegrable.zero (s := Finset.univ)
              fun j _ ↦ (hint_f i j).const_mul (M i j)).congr_ae
              (Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])).congr_ae
          (Eventually.of_forall fun s ↦ by simp [frobInner, Finset.sum_apply])
      · exact ((continuous_frobNorm.comp_continuousOn hf).const_mul (frobNorm M)
          ).intervalIntegrable_of_Icc hab
    exact le_of_mul_le_mul_left (by rwa [sq] at hbound) hM_pos

/-- For `ℝ`, `M.IsHermitian` is identical to `M.IsSymm`. -/
lemma isHermitian_iff_isSymm_real (M : Matrix (Fin d) (Fin d) ℝ) :
    M.IsHermitian ↔ M.IsSymm := by
  simp [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma posSemidef_conj_real {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (S : Matrix (Fin d) (Fin c) ℝ) : (Sᵀ * P * S).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same S

lemma posSemidef_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma posSemidef_matInt {f : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hpsd : ∀ s ∈ Icc a b, (f s).PosSemidef) :
    (matInt a b f).PosSemidef := by
  have hsym : (matInt a b f).IsHermitian := by
    rw [isHermitian_iff_isSymm_real]; ext i j
    simp only [Matrix.transpose_apply, matInt_apply]
    exact intervalIntegral.integral_congr fun s hs ↦
      congrFun (congrFun ((isHermitian_iff_isSymm_real _).mp
        (hpsd s (by simpa [uIcc_of_le hab] using hs)).1) i) j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v ↦ ?_⟩
  have hint : ∀ i j, IntervalIntegrable (fun s ↦ v i * (f s i j * v j)) volume a b := fun i j ↦
    ((((continuous_mat_entry i j).comp_continuousOn hf).mul_const (v j)).const_mul (v i)
      ).intervalIntegrable_of_Icc hab
  have hquad : star v ⬝ᵥ (matInt a b f).mulVec v =
      ∫ s in a..b, star v ⬝ᵥ (f s).mulVec v := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, matInt_apply]
    calc ∑ i : Fin d, ∑ j : Fin d, v i * ((∫ s in a..b, f s i j) * v j)
        = ∑ i : Fin d, ∑ j : Fin d, ∫ s in a..b, v i * (f s i j * v j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      _ = ∑ i : Fin d, ∫ s in a..b, ∑ j : Fin d, v i * (f s i j * v j) :=
          Finset.sum_congr rfl fun i _ ↦
            (intervalIntegral.integral_finsetSum fun j _ ↦ hint i j).symm
      _ = ∫ s in a..b, ∑ i : Fin d, ∑ j : Fin d, v i * (f s i j * v j) :=
          (intervalIntegral.integral_finsetSum fun i _ ↦
            (Finset.sum_induction (fun j ↦ fun s ↦ v i * (f s i j * v j))
              (fun g ↦ IntervalIntegrable g volume a b)
              (fun _ _ h1 h2 ↦ h1.add h2) IntervalIntegrable.zero (s := Finset.univ)
              fun j _ ↦ hint i j).congr_ae
              (Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])).symm
  rw [hquad]
  exact intervalIntegral.integral_nonneg hab fun s hs ↦ (hpsd s hs).dotProduct_mulVec_nonneg v

/-- Uniform coercivity constant `μ > 0` for any real positive definite matrix `R`. -/
lemma posDef_exists_coercive {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef) :
    ∃ μ > 0, ∀ v : Fin k → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ R.mulVec v := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, one_pos, fun v ↦ by simp [dotProduct]⟩
  · let S : Set (Fin k → ℝ) := {v | v ⬝ᵥ v = 1}
    have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1, by
      simp [S, dotProduct, Pi.single_apply]⟩
    have hS_closed : IsClosed S := isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i))
      continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      have h1 : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun j ↦ v j * v j)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      rw [hv] at h1; rw [Real.norm_eq_abs]; nlinarith [sq_abs (v i)]
    have hcont : Continuous (fun v : Fin k → ℝ ↦ v ⬝ᵥ R.mulVec v) := by
      have hrew : (fun v : Fin k → ℝ ↦ v ⬝ᵥ R.mulVec v) =
          fun v ↦ ∑ i : Fin k, v i * ∑ j : Fin k, R i j * v j := by
        ext v; simp [dotProduct, Matrix.mulVec]
      rw [hrew]
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
      ).exists_isMinOn hS_ne hcont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by intro h; simp [S, h] at hv₀S
    refine ⟨v₀ ⬝ᵥ R.mulVec v₀, by simpa [star_trivial] using hR.dotProduct_mulVec_pos hv₀_ne,
      fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hvv : 0 < v ⬝ᵥ v := lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun j ↦ v j * v j) (fun _ _ ↦ mul_self_nonneg _)
          (Finset.mem_univ i))
      let w : Fin k → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
      have hwS : w ∈ S := by
        change w ⬝ᵥ w = 1
        simp only [w, dotProduct, Pi.smul_apply, smul_eq_mul]
        calc ∑ j, (√(v ⬝ᵥ v))⁻¹ * v j * ((√(v ⬝ᵥ v))⁻¹ * v j)
            = (√(v ⬝ᵥ v))⁻¹ ^ 2 * ∑ j, v j * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v) := by rw [inv_pow, Real.sq_sqrt hvv.le]; rfl
          _ = 1 := inv_mul_cancel₀ hvv.ne'
      have hmin : v₀ ⬝ᵥ R.mulVec v₀ ≤ w ⬝ᵥ R.mulVec w := hv₀_min hwS
      have hquad_w : w ⬝ᵥ R.mulVec w = (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ R.mulVec v) := by
        simp only [w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hvv.le]
      rw [hquad_w] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hvv.le
      have hcomm : (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ R.mulVec v) * (v ⬝ᵥ v) = v ⬝ᵥ R.mulVec v := by
        field_simp [hvv.ne']
      linarith [hmul, hcomm]

lemma isUnit_det_of_coercive {M : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : Fin k → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M.mulVec v) : IsUnit M.det := by
  by_contra hnu
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by simpa [isUnit_iff_ne_zero] using hnu)
  have h := hcoerc v; rw [hMv, dotProduct_zero] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvv : 0 < v ⬝ᵥ v := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j ↦ v j * v j) (fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i))
  linarith [mul_pos hμ hvv]

/-- Uniform Frobenius norm bound on `M⁻¹` from uniform quadratic coercivity `μ * ‖v‖² ≤ vᵀ M v`. -/
lemma frobNorm_inv_le_of_coercive {M : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : Fin k → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M.mulVec v) :
    frobNorm M⁻¹ ≤ (k : ℝ) / μ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_det_of_coercive hμ hcoerc)
  have hcol : ∀ j : Fin k, ∑ i : Fin k, (M⁻¹ i j) ^ 2 ≤ (1 / μ) ^ 2 := fun j ↦ by
    let v : Fin k → ℝ := fun i ↦ M⁻¹ i j
    have hMv : M.mulVec v = Pi.single j 1 := by
      ext i
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, v,
        eq_comm] using congrFun (congrFun hmul i) j
    have hc := hcoerc v; rw [hMv] at hc
    have hrhs : v ⬝ᵥ Pi.single j (1 : ℝ) = M⁻¹ j j := by simp [dotProduct, v, Pi.single_apply]
    have hvv : v ⬝ᵥ v = ∑ i, (M⁻¹ i j) ^ 2 := by simp [dotProduct, v, sq]
    rw [hrhs, hvv] at hc
    have hdiag : M⁻¹ j j ≤ Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ (M⁻¹ i j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))))
    have hsq_le : μ * Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) ^ 2 ≤ Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hc.trans hdiag
    have hnorm_le : Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) ≤ 1 / μ := by
      by_cases h0 : Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) = 0
      · rw [h0]; positivity
      · have hp : 0 < Real.sqrt (∑ i, (M⁻¹ i j) ^ 2) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        rw [le_div_iff₀ hμ]; nlinarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
  have hsum_sq : frobInner M⁻¹ M⁻¹ ≤ (k : ℝ) * (1 / μ) ^ 2 := by
    calc frobInner M⁻¹ M⁻¹ = ∑ j : Fin k, ∑ i : Fin k, (M⁻¹ i j) ^ 2 := by
          simp only [frobInner, sq]; exact Finset.sum_comm
      _ ≤ ∑ _j : Fin k, (1 / μ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (k : ℝ) * (1 / μ) ^ 2 := by simp
  have hsqrt_le : Real.sqrt k ≤ (k : ℝ) := by
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc frobNorm M⁻¹ ≤ Real.sqrt ((k : ℝ) * (1 / μ) ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt k / μ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (by positivity)]; ring
    _ ≤ (k : ℝ) / μ := div_le_div_of_nonneg_right hsqrt_le hμ.le

lemma inv_sub_inv_eq {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
    (h1 : IsUnit M₁.det) (h2 : IsUnit M₂.det) :
    M₁⁻¹ - M₂⁻¹ = -(M₁⁻¹ * (M₁ - M₂) * M₂⁻¹) := by
  have hm1 : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ h1
  have hm2 : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ h2
  calc M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * M₂⁻¹ := by rw [hm2, hm1, mul_one, one_mul]
    _ = -(M₁⁻¹ * (M₁ - M₂) * M₂⁻¹) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

lemma posSemidef_of_tendsto {P_seq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {P : Matrix (Fin d) (Fin d) ℝ}
    (hlim : ∀ i j, Tendsto (fun n ↦ P_seq n i j) atTop (𝓝 (P i j)))
    (hpsd : ∀ n, (P_seq n).PosSemidef) : P.PosSemidef := by
  have hsym : P.IsHermitian := by
    rw [isHermitian_iff_isSymm_real]; ext i j
    have heq : ∀ n, P_seq n j i = P_seq n i j := fun n ↦
      congrFun (congrFun ((isHermitian_iff_isSymm_real _).mp (hpsd n).1) i) j
    exact tendsto_nhds_unique (hlim j i) ((hlim i j).congr fun n ↦ (heq n).symm)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v ↦ ?_⟩
  have hq : Tendsto (fun n ↦ star v ⬝ᵥ (P_seq n).mulVec v) atTop
      (𝓝 (star v ⬝ᵥ P.mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ ↦ (hlim i j).mul tendsto_const_nhds)
  exact ge_of_tendsto hq (Eventually.of_forall fun n ↦ (hpsd n).dotProduct_mulVec_nonneg v)

/-- Entrywise differentiability of a matrix curve on `s`. -/
def MatHasDerivWithinAt (f : ℝ → Matrix (Fin r) (Fin c) ℝ)
    (f' : Matrix (Fin r) (Fin c) ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivWithinAt (fun u ↦ f u i j) (f' i j) s t

lemma matHasDerivWithinAt_matInt {f : ℝ → Matrix (Fin r) (Fin c) ℝ} {a b t : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    MatHasDerivWithinAt (fun u ↦ matInt a u f) (f t) (Icc a b) t := fun i j ↦ by
  have hij : ContinuousOn (fun s ↦ f s i j) (Icc a b) :=
    (continuous_mat_entry i j).comp_continuousOn hf
  have haint : IntervalIntegrable (fun s ↦ f s i j) volume a t :=
    hij.intervalIntegrable_of_Icc hab |>.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  by_cases heq : a = b
  · subst heq; have hta : t = a := le_antisymm ht.2 ht.1; subst hta
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    by_cases hta : t = a
    · have ht_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
      have hcw : ContinuousWithinAt (fun s ↦ f s i j) (Ioi a) a :=
        ((hij a ht_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlt)).mono Ioi_subset_Ici_self
      have hsm : StronglyMeasurableAtFilter (fun s ↦ f s i j) (𝓝[Ioi a] a) volume :=
        (hij.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a).filter_mono
          ((nhdsWithin_mono a Ioi_subset_Ici_self).trans
            (le_of_eq (nhdsWithin_Icc_eq_nhdsGE hlt).symm))
      subst hta
      exact (intervalIntegral.integral_hasDerivWithinAt_right haint (s := Ici t) (t := Ioi t)
        hsm hcw).mono Icc_subset_Ici_self
    · by_cases htb : t = b
      · have ht_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
        have hcw : ContinuousWithinAt (fun s ↦ f s i j) (Iic b) b :=
          (hij b ht_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlt)
        have hsm : StronglyMeasurableAtFilter (fun s ↦ f s i j) (𝓝[Iic b] b) volume :=
          (hij.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc b).filter_mono
            (le_of_eq (nhdsWithin_Icc_eq_nhdsLE hlt).symm)
        subst htb
        exact (intervalIntegral.integral_hasDerivWithinAt_right haint (s := Iic t) (t := Iic t)
          hsm hcw).mono Icc_subset_Iic_self
      · have hta' : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        have htb' : t < b := lt_of_le_of_ne ht.2 htb
        have hmem := Icc_mem_nhds hta' htb'
        have hsm : StronglyMeasurableAtFilter (fun s ↦ f s i j) (𝓝 t) volume :=
          (hij.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
            (le_of_eq (nhdsWithin_eq_nhds.mpr hmem).symm)
        exact (intervalIntegral.integral_hasDerivAt_right haint hsm
          ((hij t ht).continuousAt hmem)).hasDerivWithinAt

lemma matHasDerivWithinAt_mul {p : ℕ}
    {f : ℝ → Matrix (Fin r) (Fin p) ℝ} {g : ℝ → Matrix (Fin p) (Fin c) ℝ}
    {f' : Matrix (Fin r) (Fin p) ℝ} {g' : Matrix (Fin p) (Fin c) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hf : MatHasDerivWithinAt f f' s t) (hg : MatHasDerivWithinAt g g' s t) :
    MatHasDerivWithinAt (fun u ↦ f u * g u) (f' * g t + f t * g') s t := fun i j ↦ by
  have h := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Fin p))) fun l _ ↦
    (hf i l).mul (hg l j)
  have heq : (f' * g t + f t * g') i j =
      ∑ l : Fin p, (f' i l * g t l j + f t i l * g' l j) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [heq]
  exact h.congr (fun u _ ↦ by simp [Matrix.mul_apply, Finset.sum_apply])
    (by simp [Matrix.mul_apply, Finset.sum_apply])

lemma matInt_eq_sub_of_matHasDerivWithinAt {f f' : ℝ → Matrix (Fin r) (Fin c) ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Icc a b, MatHasDerivWithinAt f (f' t) (Icc a b) t) :
    matInt a b f' = f b - f a := by
  ext i j
  simp only [matInt_apply, Matrix.sub_apply]
  have hij : ContinuousOn (fun s ↦ f' s i j) (Icc a b) :=
    (continuous_mat_entry i j).comp_continuousOn hf'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hd t ht i j).continuousWithinAt)
    (fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩ i j).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hij.intervalIntegrable_of_Icc hab)

end MatrixHelpers

section LinearLyapunovODE

variable {d m : ℕ}

/-- Entrywise uniform-tail Frobenius bound for a telescoping matrix series. -/
private lemma matrix_tsum_sub_frobNorm_le {seq : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {bnd : ℕ → ℝ} (hbnd_nn : ∀ n, 0 ≤ bnd n) (hbnd_sum : Summable bnd)
    {base : Matrix (Fin d) (Fin d) ℝ}
    (htele : ∀ n t, seq n t = base + ∑ j ∈ Finset.range n, (seq (j + 1) t - seq j t))
    {t : ℝ} (hterm_bd : ∀ i j n, ‖seq (n + 1) t i j - seq n t i j‖ ≤ bnd n)
    {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, X i j = base i j + ∑' k : ℕ, (seq (k + 1) t i j - seq k t i j)) (n : ℕ) :
    frobNorm (X - seq n t) ≤ (d : ℝ) * ∑' k : ℕ, bnd (n + k) := by
  let S : ℝ := ∑' k : ℕ, bnd (n + k)
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ hbnd_nn (n + k)
  have hs_n : Summable (fun k ↦ bnd (n + k)) := hbnd_sum.comp_injective (add_right_injective n)
  have hsum_ij : ∀ i j, |X i j - seq n t i j| ≤ S := fun i j ↦ by
    have hentry : Summable (fun k ↦ seq (k + 1) t i j - seq k t i j) :=
      Summable.of_norm_bounded hbnd_sum (hterm_bd i j)
    have hsp := hentry.sum_add_tsum_nat_add n
    have hsh : (∑' k : ℕ, (seq (k + n + 1) t i j - seq (k + n) t i j)) =
        ∑' k : ℕ, (seq (n + k + 1) t i j - seq (n + k) t i j) :=
      tsum_congr fun k ↦ by rw [add_comm k n]
    have hseq_ij : seq n t i j =
        base i j + ∑ c ∈ Finset.range n, (seq (c + 1) t i j - seq c t i j) := by
      have := congrFun (congrFun (htele n t) i) j
      simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply] using this
    have hsub : X i j - seq n t i j =
        ∑' k : ℕ, (seq (n + k + 1) t i j - seq (n + k) t i j) := by
      rw [hX i j, hseq_ij, ← hsp, hsh]; ring
    rw [hsub]
    have hs_ij : Summable (fun k ↦ seq (n + k + 1) t i j - seq (n + k) t i j) :=
      Summable.of_norm_bounded hs_n fun k ↦ hterm_bd i j (n + k)
    have hnt : ‖∑' k : ℕ, (seq (n + k + 1) t i j - seq (n + k) t i j)‖ ≤
        ∑' k : ℕ, ‖seq (n + k + 1) t i j - seq (n + k) t i j‖ := norm_tsum_le_tsum_norm hs_ij.norm
    rw [Real.norm_eq_abs] at hnt
    exact hnt.trans (hs_ij.norm.tsum_le_tsum (fun k ↦ hterm_bd i j (n + k)) hs_n)
  have hsq : frobInner (X - seq n t) (X - seq n t) ≤ ((d : ℝ) * S) ^ 2 := by
    have hle1 : frobInner (X - seq n t) (X - seq n t) ≤
        ∑ _i : Fin d, ∑ _j : Fin d, S ^ 2 := by
      unfold frobInner
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [Matrix.sub_apply, ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsum_ij i j) 2
    have hconst : (∑ _i : Fin d, ∑ _j : Fin d, S ^ 2) = ((d : ℝ) * S) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hle1.trans_eq hconst
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg d) hS_nn, hsq⟩

private lemma tendsto_tail_mul (bnd : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * ∑' k : ℕ, bnd (n + k)) atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add bnd).const_mul c
  rw [mul_zero] at h
  exact h.congr fun n ↦ congrArg (c * ·) (tsum_congr fun k ↦ by rw [add_comm])

private noncomputable def picardF (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (leftMul : Bool)
    (s : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if leftMul then A s * M else -(M * A s)

private noncomputable def picardSeq (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (leftMul : Bool) :
    ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, t => 1 + matInt 0 t (fun s ↦ picardF A leftMul s (picardSeq A leftMul n s))

private lemma picard_volterra_bound {L T : ℝ} (hL : 0 < L)
    {seq : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hstep : ∀ n t, t ∈ Icc 0 T →
      frobNorm (seq (n + 1) t - seq n t) ≤
        Real.sqrt d * (L * t) ^ (n + 1) / (n + 1).factorial)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (i j : Fin d) :
    ‖seq (n + 1) t i j - seq n t i j‖ ≤
      Real.sqrt d * (L * T) ^ (n + 1) / (n + 1).factorial := by
  rw [Real.norm_eq_abs]
  exact (entry_abs_le_frobNorm _ i j).trans ((hstep n t ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hL.le ht.1) (mul_le_mul_of_nonneg_left ht.2 hL.le) _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)))

/-- Picard existence for one half of the fundamental matrix pair:
`X(t) = 1 + ∫₀ᵗ (if leftMul then A(s) X(s) else -(X(s) A(s))) ds`. -/
private lemma picard_fundamental_half {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (leftMul : Bool) :
    ∃ X : ℝ → Matrix (Fin d) (Fin d) ℝ, ContinuousOn X (Icc 0 T) ∧ X 0 = 1 ∧
      ∀ t ∈ Icc 0 T, X t = 1 + matInt 0 t (fun s ↦ picardF A leftMul s (X s)) := by
  obtain ⟨MA, _, hMA⟩ := frobNorm_bound_on_Icc hA
  let L : ℝ := MA + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hA_bd : ∀ s ∈ Icc 0 T, frobNorm (A s) ≤ L := fun s hs ↦ by
    dsimp [L]; linarith [hMA s hs]
  have hF_cont : ∀ {g : ℝ → Matrix (Fin d) (Fin d) ℝ}, ContinuousOn g (Icc 0 T) →
      ContinuousOn (fun s ↦ picardF A leftMul s (g s)) (Icc 0 T) := fun {g} hg ↦ by
    unfold picardF; cases leftMul
    · exact (continuousOn_mat_mul hg hA).neg
    · exact continuousOn_mat_mul hA hg
  have hF_lip : ∀ s ∈ Icc 0 T, ∀ M₁ M₂,
      frobNorm (picardF A leftMul s M₁ - picardF A leftMul s M₂) ≤ L * frobNorm (M₁ - M₂) :=
    fun s hs M₁ M₂ ↦ by
      unfold picardF; cases leftMul
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show -(M₁ * A s) - -(M₂ * A s) = -((M₁ - M₂) * A s) by
          rw [Matrix.sub_mul]; abel, frobNorm_neg]
        exact (frobNorm_mul_le _ _).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hA_bd s hs) (frobNorm_nonneg _))
      · simp only [↓reduceIte, ← Matrix.mul_sub]
        exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hA_bd s hs)
          (frobNorm_nonneg _))
  have hseq_cont : ∀ n, ContinuousOn (picardSeq A leftMul n) (Icc 0 T) := fun n ↦ by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih => exact continuousOn_const.add (continuousOn_matInt_right hT (hF_cont ih))
  have hdiff_bd : ∀ n t, t ∈ Icc 0 T →
      frobNorm (picardSeq A leftMul (n + 1) t - picardSeq A leftMul n t) ≤
        Real.sqrt d * (L * t) ^ (n + 1) / (n + 1).factorial := fun n ↦ by
    induction n with
    | zero =>
      intro t ht
      have hF0 : ContinuousOn (fun s ↦ picardF A leftMul s 1) (Icc 0 t) :=
        (hF_cont continuousOn_const).mono (Icc_subset_Icc_right ht.2)
      have heq : picardSeq A leftMul 1 t - picardSeq A leftMul 0 t =
          matInt 0 t (fun s ↦ picardF A leftMul s 1) := by
        change (1 + matInt 0 t (fun s ↦ picardF A leftMul s 1)) - 1 = _; abel
      rw [heq]
      calc frobNorm (matInt 0 t (fun s ↦ picardF A leftMul s 1))
          ≤ ∫ s in (0 : ℝ)..t, frobNorm (picardF A leftMul s 1) := frobNorm_matInt_le ht.1 hF0
        _ ≤ ∫ _s in (0 : ℝ)..t, L * Real.sqrt d :=
            intervalIntegral.integral_mono_on ht.1
              ((continuous_frobNorm.comp_continuousOn hF0).intervalIntegrable_of_Icc ht.1)
              (continuousOn_const.intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
                have h0 : picardF A leftMul s 0 = 0 := by unfold picardF; cases leftMul <;> simp
                have h := hF_lip s ⟨hs.1, hs.2.trans ht.2⟩ 1 0
                rw [h0, sub_zero, sub_zero, frobNorm_one] at h; exact h
        _ = Real.sqrt d * (L * t) ^ 1 / Nat.factorial 1 := by simp; ring
    | succ n ih =>
      intro t ht
      have hF1 : ContinuousOn (fun s ↦ picardF A leftMul s (picardSeq A leftMul (n + 1) s))
          (Icc 0 t) := (hF_cont (hseq_cont (n + 1))).mono (Icc_subset_Icc_right ht.2)
      have hF2 : ContinuousOn (fun s ↦ picardF A leftMul s (picardSeq A leftMul n s))
          (Icc 0 t) := (hF_cont (hseq_cont n)).mono (Icc_subset_Icc_right ht.2)
      have heq : picardSeq A leftMul (n + 2) t - picardSeq A leftMul (n + 1) t =
          matInt 0 t (fun s ↦ picardF A leftMul s (picardSeq A leftMul (n + 1) s) -
            picardF A leftMul s (picardSeq A leftMul n s)) := by
        change (1 + matInt 0 t _) - (1 + matInt 0 t _) = _
        rw [add_sub_add_left_eq_sub, ← matInt_sub (by rwa [uIcc_of_le ht.1])
          (by rwa [uIcc_of_le ht.1])]
      rw [heq]
      calc frobNorm (matInt 0 t _)
          ≤ ∫ s in (0 : ℝ)..t, frobNorm (picardF A leftMul s (picardSeq A leftMul (n + 1) s) -
              picardF A leftMul s (picardSeq A leftMul n s)) :=
            frobNorm_matInt_le ht.1 (hF1.sub hF2)
        _ ≤ ∫ s in (0 : ℝ)..t, L * (Real.sqrt d * (L * s) ^ (n + 1) / (n + 1).factorial) :=
            intervalIntegral.integral_mono_on ht.1
              ((continuous_frobNorm.comp_continuousOn
                (hF1.sub hF2)).intervalIntegrable_of_Icc ht.1)
              ((continuous_const.mul (continuous_const.mul
                ((continuous_const.mul continuous_id).pow (n + 1)) |>.div_const _)
                ).continuousOn.intervalIntegrable_of_Icc ht.1) fun s hs ↦
                  (hF_lip s ⟨hs.1, hs.2.trans ht.2⟩ _ _).trans
                    (mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) hL.le)
        _ = Real.sqrt d * (L * t) ^ (n + 2) / (n + 2).factorial := by
            have hrew : (fun s : ℝ ↦ L * (Real.sqrt d * (L * s) ^ (n + 1) / (n + 1).factorial)) =
                fun s : ℝ ↦ (Real.sqrt d * L ^ (n + 2) / (n + 1).factorial) * s ^ (n + 1) := by
              ext s; rw [mul_pow, pow_succ]; ring
            rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero _), sub_zero, mul_pow, pow_succ,
              Nat.factorial_succ (n + 1), Nat.cast_mul]
            have hf1 : ((n + 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
            have hcast : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
            rw [hcast]; field_simp [hf1, hn2]; push_cast; ring
  let bnd : ℕ → ℝ := fun n ↦ Real.sqrt d * (L * T) ^ (n + 1) / (n + 1).factorial
  have hbnd_nn : ∀ n, 0 ≤ bnd n := fun _ ↦ by dsimp [bnd]; positivity
  have hbnd_sum : Summable bnd :=
    ((Real.summable_pow_div_factorial (L * T)).comp_injective Nat.succ_injective).mul_left
      (Real.sqrt d) |>.congr fun n ↦ by simp [bnd, mul_div_assoc]
  have htele : ∀ n t, picardSeq A leftMul n t = (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ j ∈ Finset.range n, (picardSeq A leftMul (j + 1) t - picardSeq A leftMul j t) :=
    fun n t ↦ by
      induction n with
      | zero => simp [picardSeq]
      | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel
  have hterm_bd : ∀ i j n t, t ∈ Icc 0 T →
      ‖picardSeq A leftMul (n + 1) t i j - picardSeq A leftMul n t i j‖ ≤ bnd n :=
    fun i j n _ ht ↦ picard_volterra_bound hL hdiff_bd n ht i j
  let X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t i j ↦
    (1 : Matrix (Fin d) (Fin d) ℝ) i j +
      ∑' n : ℕ, (picardSeq A leftMul (n + 1) t i j - picardSeq A leftMul n t i j)
  have hX_cont : ContinuousOn X (Icc 0 T) :=
    continuousOn_mat_of_entries fun i j ↦
      continuousOn_const.add (continuousOn_tsum
        (fun n ↦ (continuous_mat_entry i j).comp_continuousOn
          ((hseq_cont (n + 1)).sub (hseq_cont n)))
        hbnd_sum fun n t ht ↦ hterm_bd i j n t ht)
  have hX_unif : ∀ n t, t ∈ Icc 0 T →
      frobNorm (X t - picardSeq A leftMul n t) ≤ (d : ℝ) * ∑' k : ℕ, bnd (n + k) :=
    fun n t ht ↦ matrix_tsum_sub_frobNorm_le hbnd_nn hbnd_sum htele
      (fun i j k ↦ hterm_bd i j k t ht) (fun _ _ ↦ rfl) n
  have hX_0 : X 0 = 1 := by
    ext i j
    have h0 : ∀ n, picardSeq A leftMul (n + 1) 0 i j - picardSeq A leftMul n 0 i j = 0 :=
      fun n ↦ by
        have hm : picardSeq A leftMul (n + 1) 0 - picardSeq A leftMul n 0 = 0 := by
          cases n <;> simp [picardSeq, matInt_same]
        have := congrFun (congrFun hm i) j
        simpa only [Matrix.sub_apply, Matrix.zero_apply] using this
    simp only [X, h0, tsum_zero, add_zero]
  have htail_lim := tendsto_tail_mul bnd (d : ℝ)
  have hX_eq : ∀ t ∈ Icc 0 T, X t = 1 + matInt 0 t (fun s ↦ picardF A leftMul s (X s)) :=
    fun t ht ↦ by
      ext i j
      have hentry : Summable (fun n ↦
          picardSeq A leftMul (n + 1) t i j - picardSeq A leftMul n t i j) :=
        Summable.of_norm_bounded hbnd_sum fun n ↦ hterm_bd i j n t ht
      have hLHS : Tendsto (fun n ↦ picardSeq A leftMul (n + 1) t i j) atTop (𝓝 (X t i j)) := by
        have h := (hentry.hasSum.tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1)).const_add ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
        exact h.congr fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [htele (n + 1) t, Matrix.add_apply, Matrix.sum_apply]
          simp only [Matrix.sub_apply]
      have hRHS : Tendsto (fun n ↦ (1 + matInt 0 t (fun s ↦
          picardF A leftMul s (picardSeq A leftMul n s))) i j)
          atTop (𝓝 ((1 + matInt 0 t (fun s ↦ picardF A leftMul s (X s))) i j)) := by
        refine tendsto_const_nhds.add ?_
        have hdiff_int : ∀ n, |(∫ s in (0 : ℝ)..t, picardF A leftMul s (X s) i j) -
            (∫ s in (0 : ℝ)..t, picardF A leftMul s (picardSeq A leftMul n s) i j)| ≤
            t * L * ((d : ℝ) * ∑' k : ℕ, bnd (n + k)) := fun n ↦ by
          have hFX := (hF_cont hX_cont).mono (Icc_subset_Icc_right ht.2)
          have hFn := (hF_cont (hseq_cont n)).mono (Icc_subset_Icc_right ht.2)
          have hiX : ContinuousOn (fun s ↦ picardF A leftMul s (X s) i j) (Icc 0 t) :=
            (continuous_mat_entry i j).comp_continuousOn hFX
          have hin : ContinuousOn (fun s ↦ picardF A leftMul s (picardSeq A leftMul n s) i j)
              (Icc 0 t) := (continuous_mat_entry i j).comp_continuousOn hFn
          rw [← intervalIntegral.integral_sub (hiX.intervalIntegrable_of_Icc ht.1)
            (hin.intervalIntegrable_of_Icc ht.1)]
          calc |∫ s in (0 : ℝ)..t, (picardF A leftMul s (X s) i j -
                  picardF A leftMul s (picardSeq A leftMul n s) i j)|
              ≤ ∫ s in (0 : ℝ)..t, |picardF A leftMul s (X s) i j -
                  picardF A leftMul s (picardSeq A leftMul n s) i j| :=
                intervalIntegral.abs_integral_le_integral_abs ht.1
            _ ≤ ∫ _s in (0 : ℝ)..t, L * ((d : ℝ) * ∑' k : ℕ, bnd (n + k)) :=
                intervalIntegral.integral_mono_on ht.1
                  ((hiX.sub hin).abs.intervalIntegrable_of_Icc ht.1)
                  (continuousOn_const.intervalIntegrable_of_Icc ht.1) fun s hs ↦
                    (entry_abs_le_frobNorm _ i j).trans ((hF_lip s ⟨hs.1, hs.2.trans ht.2⟩ _ _
                      ).trans (mul_le_mul_of_nonneg_left
                        (hX_unif n s ⟨hs.1, hs.2.trans ht.2⟩) hL.le))
            _ = t * L * ((d : ℝ) * ∑' k : ℕ, bnd (n + k)) := by simp; ring
        have hsq := squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_int
          (by simpa using htail_lim.const_mul (t * L))
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact hsq.congr fun n ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; rfl
      exact tendsto_nhds_unique hLHS hRHS
  exact ⟨X, hX_cont, hX_0, hX_eq⟩

/-- Existence of a fundamental matrix pair `(Ψ, Θ)` on `[0, T]` with `Ψ' = A Ψ`, `Θ' = -Θ A`,
`Ψ(0) = Θ(0) = I`, and `Θ(t) Ψ(t) = Ψ(t) Θ(t) = I` for all `t ∈ [0, T]`. -/
lemma exists_fundamental_matrix {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) :
    ∃ Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ,
      ContinuousOn Ψ (Icc 0 T) ∧ ContinuousOn Θ (Icc 0 T) ∧
      Ψ 0 = 1 ∧ Θ 0 = 1 ∧
      (∀ t ∈ Icc 0 T, Ψ t = 1 + matInt 0 t (fun s ↦ A s * Ψ s)) ∧
      (∀ t ∈ Icc 0 T, Θ t = 1 - matInt 0 t (fun s ↦ Θ s * A s)) ∧
      (∀ t ∈ Icc 0 T, Θ t * Ψ t = 1 ∧ Ψ t * Θ t = 1) := by
  obtain ⟨Ψ, hΨ_c, hΨ_0, hΨ_eq⟩ := picard_fundamental_half hT hA true
  obtain ⟨Θ, hΘ_c, hΘ_0, hΘ_eq⟩ := picard_fundamental_half hT hA false
  have hΨ_eq' : ∀ t ∈ Icc 0 T, Ψ t = 1 + matInt 0 t (fun s ↦ A s * Ψ s) := fun t ht ↦ by
    simpa [picardF] using hΨ_eq t ht
  have hΘ_eq' : ∀ t ∈ Icc 0 T, Θ t = 1 - matInt 0 t (fun s ↦ Θ s * A s) := fun t ht ↦ by
    have h := hΘ_eq t ht
    simp only [picardF, Bool.false_eq_true, ↓reduceIte] at h
    rw [matInt_neg] at h
    simpa [sub_eq_add_neg] using h
  have hinv : ∀ t ∈ Icc 0 T, Θ t * Ψ t = 1 ∧ Ψ t * Θ t = 1 := fun t ht ↦ by
    have hder : ∀ s ∈ Icc 0 T, MatHasDerivWithinAt (fun u ↦ Θ u * Ψ u) 0 (Icc 0 T) s :=
        fun s hs ↦ by
      have hΨd : MatHasDerivWithinAt Ψ (A s * Ψ s) (Icc 0 T) s := fun i j ↦ by
        have h := (matHasDerivWithinAt_matInt hT (continuousOn_mat_mul hA hΨ_c) hs i j).const_add
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
        exact h.congr_of_mem (fun u hu ↦ congrFun (congrFun (hΨ_eq' u hu) i) j) hs
      have hΘd : MatHasDerivWithinAt Θ (-(Θ s * A s)) (Icc 0 T) s := fun i j ↦ by
        have h := (matHasDerivWithinAt_matInt hT (continuousOn_mat_mul hΘ_c hA) hs i j).const_sub
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
        exact h.congr_of_mem (fun u hu ↦ congrFun (congrFun (hΘ_eq' u hu) i) j) hs
      have hp := matHasDerivWithinAt_mul hΘd hΨd
      have h0 : -(Θ s * A s) * Ψ s + Θ s * (A s * Ψ s) = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
      rwa [h0] at hp
    have hftc := matInt_eq_sub_of_matHasDerivWithinAt ht.1 continuousOn_const
      (fun s hs i j ↦ (hder s ⟨hs.1, hs.2.trans ht.2⟩ i j).mono (Icc_subset_Icc_right ht.2))
    change matInt 0 t 0 = Θ t * Ψ t - Θ 0 * Ψ 0 at hftc
    rw [matInt_zero, hΘ_0, hΨ_0, mul_one] at hftc
    have hleft : Θ t * Ψ t = 1 := sub_eq_zero.mp hftc.symm
    exact ⟨hleft, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hleft⟩
  exact ⟨Ψ, Θ, hΨ_c, hΘ_c, hΨ_0, hΘ_0, hΨ_eq', hΘ_eq', hinv⟩

/-- Backward Volterra operator for the linear stochastic Lyapunov ODE. -/
private def lyapOp
    (C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (T : ℝ)
    (Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Θ t)ᵀ * ((Ψ T)ᵀ * G * Ψ T +
    matInt t T (fun s ↦ (Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s) * Ψ s)) * Θ t

private lemma lyapOp_diff_le
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    {Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {MΨ MΘ : ℝ} {BC : Fin m → ℝ}
    (hC : ∀ j, ContinuousOn (C_t j) (Icc 0 T))
    (hM : ContinuousOn M (Icc 0 T))
    (hΨ_c : ContinuousOn Ψ (Icc 0 T))
    (hMΨ : ∀ s ∈ Icc 0 T, frobNorm (Ψ s) ≤ MΨ)
    (hMΘ : ∀ s ∈ Icc 0 T, frobNorm (Θ s) ≤ MΘ)
    (hBC : ∀ j, ∀ s ∈ Icc 0 T, frobNorm (C_t j s) ≤ BC j)
    {P₁ P₂ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP₁ : ContinuousOn P₁ (Icc 0 T)) (hP₂ : ContinuousOn P₂ (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let K_lip := MΘ ^ 2 * MΨ ^ 2 * (∑ j : Fin m, (BC j) ^ 2) + 1
    frobNorm (lyapOp C_t M G T Ψ Θ P₁ t - lyapOp C_t M G T Ψ Θ P₂ t) ≤
      K_lip * ∫ s in t..T, frobNorm (P₁ s - P₂ s) := by
  intro K_lip
  let noise : (ℝ → Matrix (Fin d) (Fin d) ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun P s ↦ ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s
  have hnoise_c : ∀ {P}, ContinuousOn P (Icc 0 T) → ContinuousOn (noise P) (Icc 0 T) :=
    fun {P} hP ↦ (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j)) hP) (hC j)
      ).add hM
  have hm1 : ContinuousOn (fun s ↦ (Ψ s)ᵀ * noise P₁ s * Ψ s) (uIcc t T) := by
    rw [uIcc_of_le ht.2]
    exact (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
      (hnoise_c hP₁)) hΨ_c).mono (Icc_subset_Icc_left ht.1)
  have hm2 : ContinuousOn (fun s ↦ (Ψ s)ᵀ * noise P₂ s * Ψ s) (uIcc t T) := by
    rw [uIcc_of_le ht.2]
    exact (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
      (hnoise_c hP₂)) hΨ_c).mono (Icc_subset_Icc_left ht.1)
  have heq : lyapOp C_t M G T Ψ Θ P₁ t - lyapOp C_t M G T Ψ Θ P₂ t =
      (Θ t)ᵀ * matInt t T (fun s ↦
        (Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * (P₁ s - P₂ s) * C_t j s) * Ψ s) * Θ t := by
    dsimp only [lyapOp]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_left_eq_sub, ← matInt_sub hm1 hm2]
    congr 2; refine matInt_congr fun s _ ↦ ?_
    dsimp only [noise]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  have hmid_c : ContinuousOn (fun s ↦
      (Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * (P₁ s - P₂ s) * C_t j s) * Ψ s) (Icc t T) :=
    (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
      (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j))
          (hP₁.sub hP₂)) (hC j))) hΨ_c).mono (Icc_subset_Icc_left ht.1)
  calc frobNorm ((Θ t)ᵀ * matInt t T _ * Θ t)
      ≤ frobNorm (Θ t) ^ 2 * frobNorm (matInt t T _) := frobNorm_conj_le _ _
    _ ≤ MΘ ^ 2 * ∫ s in t..T, frobNorm
          ((Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * (P₁ s - P₂ s) * C_t j s) * Ψ s) :=
        mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) (hMΘ t ht) 2)
          (frobNorm_matInt_le ht.2 hmid_c) (frobNorm_nonneg _) (sq_nonneg _)
    _ ≤ MΘ ^ 2 * ∫ s in t..T,
          (MΨ ^ 2 * (∑ j : Fin m, (BC j) ^ 2)) * frobNorm (P₁ s - P₂ s) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.2
          ((continuous_frobNorm.comp_continuousOn hmid_c).intervalIntegrable_of_Icc ht.2)
          (((continuous_frobNorm.comp_continuousOn ((hP₁.sub hP₂).mono (Icc_subset_Icc_left ht.1))
            ).const_mul _).intervalIntegrable_of_Icc ht.2) fun s hs ↦ ?_) (sq_nonneg _)
        have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
        have hsum_bd : frobNorm (∑ j : Fin m, (C_t j s)ᵀ * (P₁ s - P₂ s) * C_t j s) ≤
            (∑ j : Fin m, (BC j) ^ 2) * frobNorm (P₁ s - P₂ s) := by
          refine (frobNorm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦
            (frobNorm_conj_le (C_t j s) (P₁ s - P₂ s)).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frobNorm_nonneg _)
                (hBC j s hsT) 2) (frobNorm_nonneg _))
        calc frobNorm ((Ψ s)ᵀ * _ * Ψ s)
            ≤ frobNorm (Ψ s) ^ 2 * frobNorm _ := frobNorm_conj_le _ _
          _ ≤ MΨ ^ 2 * ((∑ j : Fin m, (BC j) ^ 2) * frobNorm (P₁ s - P₂ s)) :=
              mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) (hMΨ s hsT) 2) hsum_bd
                (frobNorm_nonneg _) (sq_nonneg _)
          _ = _ := by ring
    _ ≤ K_lip * ∫ s in t..T, frobNorm (P₁ s - P₂ s) := by
        rw [intervalIntegral.integral_const_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [K_lip]; linarith)
          (intervalIntegral.integral_nonneg ht.2 fun s _ ↦ frobNorm_nonneg _)

private lemma lyap_sol_eq_fp
    {A_t : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    {Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A_t (Icc 0 T))
    (hC : ∀ j, ContinuousOn (C_t j) (Icc 0 T))
    (hM : ContinuousOn M (Icc 0 T))
    (hΨ_c : ContinuousOn Ψ (Icc 0 T))
    (hΨ_eq : ∀ t ∈ Icc 0 T, Ψ t = 1 + matInt 0 t (fun s ↦ A_t s * Ψ s))
    (hinv : ∀ t ∈ Icc 0 T, Θ t * Ψ t = 1 ∧ Ψ t * Θ t = 1)
    {Q : ℝ → Matrix (Fin d) (Fin d) ℝ} (hQc : ContinuousOn Q (Icc 0 T))
    (hQeq : ∀ t ∈ Icc 0 T, Q t = G + matInt t T (fun s ↦
      (A_t s)ᵀ * Q s + Q s * A_t s +
        ∑ j : Fin m, (C_t j s)ᵀ * Q s * C_t j s + M s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Q t = lyapOp C_t M G T Ψ Θ Q t := by
  let noise : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ ∑ j : Fin m, (C_t j s)ᵀ * Q s * C_t j s + M s
  let rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ (A_t s)ᵀ * Q s + Q s * A_t s + ∑ j : Fin m, (C_t j s)ᵀ * Q s * C_t j s + M s
  have hnoise_c : ContinuousOn noise (Icc 0 T) :=
    (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j)) hQc) (hC j)
      ).add hM
  have hrhs_c : ContinuousOn rhs (Icc 0 T) :=
    ((continuousOn_mat_mul (continuousOn_mat_transpose hA) hQc).add
      (continuousOn_mat_mul hQc hA)).add hnoise_c |>.congr fun s _ ↦ by
        simp only [rhs, noise, Pi.add_apply]; abel
  have hder : ∀ s ∈ Icc 0 T, MatHasDerivWithinAt (fun u ↦ (Ψ u)ᵀ * Q u * Ψ u)
      (-((Ψ s)ᵀ * noise s * Ψ s)) (Icc 0 T) s := fun s hs ↦ by
    have hΨd : MatHasDerivWithinAt Ψ (A_t s * Ψ s) (Icc 0 T) s := fun i j ↦ by
      have h := (matHasDerivWithinAt_matInt hT (continuousOn_mat_mul hA hΨ_c) hs i j).const_add
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
      exact h.congr_of_mem (fun u hu ↦ congrFun (congrFun (hΨ_eq u hu) i) j) hs
    have hΨtd : MatHasDerivWithinAt (fun u ↦ (Ψ u)ᵀ) ((Ψ s)ᵀ * (A_t s)ᵀ) (Icc 0 T) s :=
      fun i j ↦ by
        have heq : (A_t s * Ψ s) j i = ((Ψ s)ᵀ * (A_t s)ᵀ) i j := by
          change (A_t s * Ψ s)ᵀ i j = ((Ψ s)ᵀ * (A_t s)ᵀ) i j
          rw [Matrix.transpose_mul]
        exact heq ▸ hΨd j i
    have hQd : MatHasDerivWithinAt Q (-(rhs s)) (Icc 0 T) s := fun i j ↦ by
      have h := (matHasDerivWithinAt_matInt hT hrhs_c hs i j).neg.const_add
        (G i j + matInt 0 T rhs i j)
      have hcongr : HasDerivWithinAt (fun u ↦ Q u i j) (-matInt 0 T rhs i j |> fun _ ↦ -rhs s i j)
          (Icc 0 T) s :=
        h.congr_of_mem (fun u hu ↦ by
          have hsp := congrFun (congrFun (matInt_add_adjacent
            (by rw [uIcc_of_le hu.1]; exact hrhs_c.mono (Icc_subset_Icc_right hu.2))
            (by rw [uIcc_of_le hu.2]; exact hrhs_c.mono (Icc_subset_Icc_left hu.1))) i) j
          rw [congrFun (congrFun (hQeq u hu) i) j, Matrix.add_apply]
          simp only [Matrix.add_apply] at hsp
          change G i j + matInt u T rhs i j = G i j + matInt 0 T rhs i j + -matInt 0 u rhs i j
          linarith) hs
      exact hcongr
    have hp := matHasDerivWithinAt_mul (matHasDerivWithinAt_mul hΨtd hQd) hΨd
    convert hp using 1
    dsimp only [rhs, noise]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hmid_c : ContinuousOn (fun s ↦ -((Ψ s)ᵀ * noise s * Ψ s)) (Icc t T) :=
    (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
      hnoise_c) hΨ_c).neg.mono (Icc_subset_Icc_left ht.1)
  have hftc := matInt_eq_sub_of_matHasDerivWithinAt ht.2 hmid_c
    (fun s hs i j ↦ (hder s ⟨ht.1.trans hs.1, hs.2⟩ i j).mono (Icc_subset_Icc_left ht.1))
  rw [matInt_neg, hQeq T ⟨hT, le_rfl⟩, matInt_same, add_zero] at hftc
  have hcore : (Ψ t)ᵀ * Q t * Ψ t = (Ψ T)ᵀ * G * Ψ T +
      matInt t T (fun s ↦ (Ψ s)ᵀ * noise s * Ψ s) := by
    calc (Ψ t)ᵀ * Q t * Ψ t = (Ψ T)ᵀ * G * Ψ T -
          ((Ψ T)ᵀ * G * Ψ T - (Ψ t)ᵀ * Q t * Ψ t) := by abel
      _ = (Ψ T)ᵀ * G * Ψ T + matInt t T (fun s ↦ (Ψ s)ᵀ * noise s * Ψ s) := by
          rw [← hftc]; abel
  dsimp only [lyapOp]; rw [← hcore]
  have hinv_tT : (Θ t)ᵀ * (Ψ t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, (hinv t ht).2, Matrix.transpose_one]
  calc Q t = ((Θ t)ᵀ * (Ψ t)ᵀ) * Q t * (Ψ t * Θ t) := by
          rw [hinv_tT, (hinv t ht).2, one_mul, mul_one]
    _ = (Θ t)ᵀ * ((Ψ t)ᵀ * Q t * Ψ t) * Θ t := by simp only [Matrix.mul_assoc]

private lemma lyap_fp_eq_sol
    {A_t : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    {Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A_t (Icc 0 T))
    (hC : ∀ j, ContinuousOn (C_t j) (Icc 0 T))
    (hM : ContinuousOn M (Icc 0 T))
    (hΨ_c : ContinuousOn Ψ (Icc 0 T))
    (hΘ_c : ContinuousOn Θ (Icc 0 T))
    (hΘ_eq : ∀ t ∈ Icc 0 T, Θ t = 1 - matInt 0 t (fun s ↦ Θ s * A_t s))
    (hinv : ∀ t ∈ Icc 0 T, Θ t * Ψ t = 1 ∧ Ψ t * Θ t = 1)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hPc : ContinuousOn P (Icc 0 T))
    (hP_fp : ∀ t ∈ Icc 0 T, P t = lyapOp C_t M G T Ψ Θ P t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    P t = G + matInt t T (fun s ↦
      (A_t s)ᵀ * P s + P s * A_t s +
        ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s) := by
  let noise : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s
  let rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ (A_t s)ᵀ * P s + P s * A_t s + ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s
  have hnoise_c : ContinuousOn noise (Icc 0 T) :=
    (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j)) hPc) (hC j)
      ).add hM
  have hrhs_c : ContinuousOn rhs (Icc 0 T) :=
    ((continuousOn_mat_mul (continuousOn_mat_transpose hA) hPc).add
      (continuousOn_mat_mul hPc hA)).add hnoise_c |>.congr fun s _ ↦ by
        simp only [rhs, noise, Pi.add_apply]; abel
  have hmid_c : ContinuousOn (fun s ↦ (Ψ s)ᵀ * noise s * Ψ s) (Icc 0 T) :=
    continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
      hnoise_c) hΨ_c
  let S : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun u ↦ (Ψ T)ᵀ * G * Ψ T + matInt u T (fun s ↦ (Ψ s)ᵀ * noise s * Ψ s)
  have hder : ∀ s ∈ Icc 0 T, MatHasDerivWithinAt P (-(rhs s)) (Icc 0 T) s := fun s hs ↦ by
    have hΘd : MatHasDerivWithinAt Θ (-(Θ s * A_t s)) (Icc 0 T) s := fun i j ↦ by
      have h := (matHasDerivWithinAt_matInt hT (continuousOn_mat_mul hΘ_c hA) hs i j).const_sub
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
      exact h.congr_of_mem (fun u hu ↦ congrFun (congrFun (hΘ_eq u hu) i) j) hs
    have hΘtd : MatHasDerivWithinAt (fun u ↦ (Θ u)ᵀ) (-((A_t s)ᵀ * (Θ s)ᵀ)) (Icc 0 T) s :=
      fun i j ↦ by
        have heq : (-(Θ s * A_t s)) j i = (-((A_t s)ᵀ * (Θ s)ᵀ)) i j := by
          change (-(Θ s * A_t s))ᵀ i j = (-((A_t s)ᵀ * (Θ s)ᵀ)) i j
          rw [Matrix.transpose_neg, Matrix.transpose_mul]
        exact heq ▸ hΘd j i
    have hSd : MatHasDerivWithinAt S (-((Ψ s)ᵀ * noise s * Ψ s)) (Icc 0 T) s := fun i j ↦ by
      have h := (matHasDerivWithinAt_matInt hT hmid_c hs i j).neg.const_add
        (((Ψ T)ᵀ * G * Ψ T) i j + matInt 0 T (fun τ ↦ (Ψ τ)ᵀ * noise τ * Ψ τ) i j)
      have hcongr : HasDerivWithinAt (fun u ↦ S u i j) (-((Ψ s)ᵀ * noise s * Ψ s) i j)
          (Icc 0 T) s :=
        h.congr_of_mem (fun u hu ↦ by
          have hsp := congrFun (congrFun (matInt_add_adjacent
            (by rw [uIcc_of_le hu.1]; exact hmid_c.mono (Icc_subset_Icc_right hu.2))
            (by rw [uIcc_of_le hu.2]; exact hmid_c.mono (Icc_subset_Icc_left hu.1))) i) j
          simp only [Matrix.add_apply] at hsp
          change ((Ψ T)ᵀ * G * Ψ T) i j + matInt u T (fun τ ↦ (Ψ τ)ᵀ * noise τ * Ψ τ) i j =
            ((Ψ T)ᵀ * G * Ψ T) i j + matInt 0 T (fun τ ↦ (Ψ τ)ᵀ * noise τ * Ψ τ) i j +
              -matInt 0 u (fun τ ↦ (Ψ τ)ᵀ * noise τ * Ψ τ) i j
          linarith) hs
      exact hcongr
    have hp : MatHasDerivWithinAt (fun u ↦ (Θ u)ᵀ * S u * Θ u)
        ((-((A_t s)ᵀ * (Θ s)ᵀ) * S s + (Θ s)ᵀ * -((Ψ s)ᵀ * noise s * Ψ s)) * Θ s +
          (Θ s)ᵀ * S s * -(Θ s * A_t s)) (Icc 0 T) s :=
      matHasDerivWithinAt_mul (matHasDerivWithinAt_mul hΘtd hSd) hΘd
    have hcongr : MatHasDerivWithinAt P _ (Icc 0 T) s := fun i j ↦
      (hp i j).congr_of_mem (fun u hu ↦ congrFun (congrFun (hP_fp u hu) i) j) hs
    convert hcongr using 1
    have hP_s : (Θ s)ᵀ * S s * Θ s = P s := (hP_fp s hs).symm
    have hinv1 : (Θ s)ᵀ * (Ψ s)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, (hinv s hs).2, Matrix.transpose_one]
    have hinv2 : Ψ s * Θ s = 1 := (hinv s hs).2
    have hrhs_eq : rhs s = (A_t s)ᵀ * P s + P s * A_t s + noise s := by
      dsimp only [rhs, noise]; abel
    rw [hrhs_eq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
    calc -((A_t s)ᵀ * P s + P s * A_t s + noise s)
        = -((A_t s)ᵀ * ((Θ s)ᵀ * (S s * Θ s))) +
          (-(((Θ s)ᵀ * (Ψ s)ᵀ) * (noise s * (Ψ s * Θ s))) +
           -(((Θ s)ᵀ * (S s * Θ s)) * A_t s)) := by
            have hP' : (Θ s)ᵀ * (S s * Θ s) = P s := by rw [← Matrix.mul_assoc, hP_s]
            rw [hP', hinv1, hinv2, one_mul, mul_one]; abel
      _ = _ := by simp only [Matrix.mul_assoc]; abel
  have hftc := matInt_eq_sub_of_matHasDerivWithinAt ht.2
    (hrhs_c.neg.mono (Icc_subset_Icc_left ht.1))
    (fun s hs i j ↦ (hder s ⟨ht.1.trans hs.1, hs.2⟩ i j).mono (Icc_subset_Icc_left ht.1))
  change matInt t T (fun s ↦ -rhs s) = P T - P t at hftc
  rw [matInt_neg] at hftc
  have hPT : P T = G := by
    rw [hP_fp T ⟨hT, le_rfl⟩]; dsimp only [lyapOp]; rw [matInt_same, add_zero]
    have h1 : (Θ T)ᵀ * (Ψ T)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, (hinv T ⟨hT, le_rfl⟩).2, Matrix.transpose_one]
    calc (Θ T)ᵀ * ((Ψ T)ᵀ * G * Ψ T) * Θ T
        = ((Θ T)ᵀ * (Ψ T)ᵀ) * G * (Ψ T * Θ T) := by simp only [Matrix.mul_assoc]
      _ = G := by rw [h1, (hinv T ⟨hT, le_rfl⟩).2, one_mul, mul_one]
  rw [hPT] at hftc
  calc P t = G - (G - P t) := by abel
    _ = G + matInt t T rhs := by rw [← hftc]; abel

private noncomputable def lyapSeq
    (C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (M : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (T : ℝ)
    (Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 0
  | n + 1, t => lyapOp C_t M G T Ψ Θ (lyapSeq C_t M G T Ψ Θ n) t

private lemma lyap_volterra_unique
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    {Ψ Θ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {K_lip : ℝ} (hK_pos : 0 < K_lip)
    (h𝒯_diff : ∀ {P₁ P₂}, ContinuousOn P₁ (Icc 0 T) → ContinuousOn P₂ (Icc 0 T) →
      ∀ t ∈ Icc 0 T, frobNorm (lyapOp C_t M G T Ψ Θ P₁ t - lyapOp C_t M G T Ψ Θ P₂ t) ≤
        K_lip * ∫ s in t..T, frobNorm (P₁ s - P₂ s))
    {P Q : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hP_cont : ContinuousOn P (Icc 0 T)) (hQc : ContinuousOn Q (Icc 0 T))
    (hP_fp : ∀ u ∈ Icc 0 T, P u = lyapOp C_t M G T Ψ Θ P u)
    (hQ_fp : ∀ u ∈ Icc 0 T, Q u = lyapOp C_t M G T Ψ Θ Q u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Q t = P t := by
  let g : ℝ → ℝ := fun τ ↦ frobNorm (Q (T - τ) - P (T - τ))
  have hg_c : ContinuousOn g (Icc 0 T) :=
    continuous_frobNorm.comp_continuousOn ((hQc.sub hP_cont).comp
      (continuousOn_const.sub continuousOn_id)
      (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
  have hbd : ∀ τ ∈ Icc 0 T, g τ ≤ K_lip * ∫ r in (0 : ℝ)..τ, g r := fun τ hτ ↦ by
    have ht' : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have h1 := h𝒯_diff hQc hP_cont (T - τ) ht'
    rw [← hQ_fp (T - τ) ht', ← hP_fp (T - τ) ht'] at h1
    have hch : ∫ s in (T - τ)..T, frobNorm (Q s - P s) = ∫ r in (0 : ℝ)..τ, g r := by
      have h := intervalIntegral.integral_comp_sub_left (fun r ↦ frobNorm (Q r - P r)) T
        (a := 0) (b := τ)
      simpa [g] using h.symm
    rwa [hch] at h1
  obtain ⟨Mg_raw, hMg_raw⟩ :=
    (isCompact_Icc.image_of_continuousOn hg_c).isBounded.subset_closedBall 0
  let Mg : ℝ := max Mg_raw 0
  have hiter : ∀ n : ℕ, ∀ τ ∈ Icc 0 T, g τ ≤ Mg * (K_lip * τ) ^ n / n.factorial := fun n ↦ by
    induction n with
    | zero =>
      intro τ hτ
      have h1 := hMg_raw ⟨τ, hτ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      change ‖frobNorm (Q (T - τ) - P (T - τ))‖ ≤ Mg_raw at h1
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)] at h1
      simpa [g, Mg] using h1.trans (le_max_left _ _)
    | succ n ih =>
      intro τ hτ
      calc g τ ≤ K_lip * ∫ r in (0 : ℝ)..τ, g r := hbd τ hτ
        _ ≤ K_lip * ∫ r in (0 : ℝ)..τ, Mg * (K_lip * r) ^ n / n.factorial :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.1
              ((hg_c.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
              ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)
                |>.div_const _).continuousOn.intervalIntegrable_of_Icc hτ.1)
              fun r hr ↦ ih r ⟨hr.1, hr.2.trans hτ.2⟩) hK_pos.le
        _ = Mg * (K_lip * τ) ^ (n + 1) / (n + 1).factorial := by
            have hrew : (fun r : ℝ ↦ Mg * (K_lip * r) ^ n / n.factorial) =
                fun r : ℝ ↦ (Mg * K_lip ^ n / n.factorial) * r ^ n := by
              ext r; rw [mul_pow]; ring
            rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow, pow_succ,
              Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
              show (n : ℝ) + 1 ≠ 0 by positivity]
            ring
  have hlim : Tendsto (fun n : ℕ ↦ Mg * (K_lip * (T - t)) ^ n / n.factorial) atTop (𝓝 0) := by
    have h := (Real.summable_pow_div_factorial (K_lip * (T - t))).tendsto_atTop_zero.const_mul Mg
    rw [mul_zero] at h
    exact h.congr fun n ↦ by ring
  have h0 : g (T - t) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    hiter n (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  exact sub_eq_zero.mp ((frobNorm_eq_zero_iff _).mp
    (le_antisymm (by simpa [g] using h0) (frobNorm_nonneg _)))

/-- **Backward linear stochastic Lyapunov ODE existence, uniqueness, symmetry, and PSDness.** -/
lemma linear_lyapunov_exists_unique_psd
    {A_t : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A_t (Icc 0 T))
    (hC : ∀ j, ContinuousOn (C_t j) (Icc 0 T))
    (hM : ContinuousOn M (Icc 0 T))
    (hG_psd : G.PosSemidef)
    (hM_psd : ∀ t ∈ Icc 0 T, (M t).PosSemidef) :
    ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      (ContinuousOn P (Icc 0 T) ∧ P T = G ∧
      (∀ t ∈ Icc 0 T, (P t).PosSemidef) ∧
      ∀ t ∈ Icc 0 T, P t = G + matInt t T (fun s ↦
        (A_t s)ᵀ * P s + P s * A_t s +
          ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s)) ∧
      ∀ Q : ℝ → Matrix (Fin d) (Fin d) ℝ,
        ContinuousOn Q (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Q t = G + matInt t T (fun s ↦
          (A_t s)ᵀ * Q s + Q s * A_t s +
            ∑ j : Fin m, (C_t j s)ᵀ * Q s * C_t j s + M s)) →
        ∀ t ∈ Icc 0 T, Q t = P t := by
  obtain ⟨Ψ, Θ, hΨ_c, hΘ_c, _, _, hΨ_eq, hΘ_eq, hinv⟩ := exists_fundamental_matrix hT hA
  let seq := lyapSeq C_t M G T Ψ Θ
  have h𝒯_cont : ∀ {P}, ContinuousOn P (Icc 0 T) →
      ContinuousOn (lyapOp C_t M G T Ψ Θ P) (Icc 0 T) :=
    fun {P} hP ↦ continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΘ_c)
      (continuousOn_const.add (continuousOn_matInt_left hT
        (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
          ((continuousOn_finsetSum _ fun j _ ↦
            continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j)) hP)
              (hC j)).add hM)) hΨ_c)))) hΘ_c
  obtain ⟨MΨ, _, hMΨ⟩ := frobNorm_bound_on_Icc hΨ_c
  obtain ⟨MΘ, _, hMΘ⟩ := frobNorm_bound_on_Icc hΘ_c
  choose BC _ hBC using fun j : Fin m ↦ frobNorm_bound_on_Icc (hC j)
  let K_lip : ℝ := MΘ ^ 2 * MΨ ^ 2 * (∑ j : Fin m, (BC j) ^ 2) + 1
  have hK_pos : 0 < K_lip := by dsimp [K_lip]; positivity
  have h𝒯_diff : ∀ {P₁ P₂}, ContinuousOn P₁ (Icc 0 T) → ContinuousOn P₂ (Icc 0 T) →
      ∀ t ∈ Icc 0 T, frobNorm (lyapOp C_t M G T Ψ Θ P₁ t - lyapOp C_t M G T Ψ Θ P₂ t) ≤
        K_lip * ∫ s in t..T, frobNorm (P₁ s - P₂ s) :=
    fun hP₁ hP₂ _ ht ↦ lyapOp_diff_le hC hM hΨ_c hMΨ hMΘ hBC hP₁ hP₂ ht
  have hseq_cont : ∀ n, ContinuousOn (seq n) (Icc 0 T) := fun n ↦ by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih => exact h𝒯_cont ih
  have hseq_psd : ∀ n t, t ∈ Icc 0 T → (seq n t).PosSemidef := fun n ↦ by
    induction n with
    | zero => intro _ _; exact Matrix.PosSemidef.zero
    | succ n ih =>
      intro t ht
      have hmid_c : ContinuousOn (fun s ↦
          (Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * seq n s * C_t j s + M s) * Ψ s) (Icc t T) :=
        (continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose hΨ_c)
          ((continuousOn_finsetSum _ fun j _ ↦
            continuousOn_mat_mul (continuousOn_mat_mul (continuousOn_mat_transpose (hC j))
              (hseq_cont n)) (hC j)).add hM)) hΨ_c).mono (Icc_subset_Icc_left ht.1)
      have hinner : ((Ψ T)ᵀ * G * Ψ T +
          matInt t T (fun s ↦
            (Ψ s)ᵀ * (∑ j : Fin m, (C_t j s)ᵀ * seq n s * C_t j s + M s) * Ψ s)).PosSemidef :=
        (posSemidef_conj_real hG_psd (Ψ T)).add (posSemidef_matInt ht.2 hmid_c fun s hs ↦
          posSemidef_conj_real ((posSemidef_sum Finset.univ fun j _ ↦
            posSemidef_conj_real (ih s ⟨ht.1.trans hs.1, hs.2⟩) (C_t j s)).add
            (hM_psd s ⟨ht.1.trans hs.1, hs.2⟩)) (Ψ s))
      exact posSemidef_conj_real hinner (Θ t)
  obtain ⟨B, hB_nn, hB⟩ := frobNorm_bound_on_Icc (hseq_cont 1)
  have hdiff_bd : ∀ n t, t ∈ Icc 0 T →
      frobNorm (seq (n + 1) t - seq n t) ≤ B * (K_lip * (T - t)) ^ n / n.factorial := fun n ↦ by
    induction n with
    | zero => intro t ht; simpa [seq, lyapSeq] using hB t ht
    | succ n ih =>
      intro t ht
      calc frobNorm (lyapOp C_t M G T Ψ Θ (seq (n + 1)) t -
              lyapOp C_t M G T Ψ Θ (seq n) t)
          ≤ K_lip * ∫ s in t..T, frobNorm (seq (n + 1) s - seq n s) :=
            h𝒯_diff (hseq_cont (n + 1)) (hseq_cont n) t ht
        _ ≤ K_lip * ∫ s in t..T, B * (K_lip * (T - s)) ^ n / n.factorial :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.2
              ((continuous_frobNorm.comp_continuousOn ((hseq_cont (n + 1)).sub (hseq_cont n))
                ).mono (Icc_subset_Icc_left ht.1) |>.intervalIntegrable_of_Icc ht.2)
              ((continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_id)
                ).pow n) |>.div_const _).continuousOn.intervalIntegrable_of_Icc ht.2)
              fun s hs ↦ ih s ⟨ht.1.trans hs.1, hs.2⟩) hK_pos.le
        _ = B * (K_lip * (T - t)) ^ (n + 1) / (n + 1).factorial := by
            have hsub : ∫ s in t..T, (T - s) ^ n = (T - t) ^ (n + 1) / (n + 1 : ℝ) := by
              have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) T
                (a := t) (b := T)
              rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at h
              exact h
            have hrew : (fun s : ℝ ↦ B * (K_lip * (T - s)) ^ n / n.factorial) =
                fun s : ℝ ↦ (B * K_lip ^ n / n.factorial) * (T - s) ^ n := by
              ext s; rw [mul_pow]; ring
            rw [hrew, intervalIntegral.integral_const_mul, hsub, mul_pow, pow_succ,
              Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
              show (n : ℝ) + 1 ≠ 0 by positivity]
            ring
  let bnd : ℕ → ℝ := fun n ↦ B * (K_lip * T) ^ n / n.factorial
  have hbnd_nn : ∀ n, 0 ≤ bnd n := fun _ ↦ by dsimp [bnd]; positivity
  have hbnd_sum : Summable bnd :=
    (Real.summable_pow_div_factorial (K_lip * T)).mul_left B |>.congr fun n ↦ by
      simp [bnd, mul_div_assoc]
  have htele : ∀ n t, seq n t = (0 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ j ∈ Finset.range n, (seq (j + 1) t - seq j t) := fun n t ↦ by
    induction n with
    | zero => simp [seq, lyapSeq]
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel
  have hterm_bd : ∀ i j n t, t ∈ Icc 0 T → ‖seq (n + 1) t i j - seq n t i j‖ ≤ bnd n :=
    fun i j n t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (entry_abs_le_frobNorm _ i j).trans ((hdiff_bd n t ht).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hK_pos.le (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK_pos.le) n)
          hB_nn) (by positivity)))
  let P : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t i j ↦
    (0 : Matrix (Fin d) (Fin d) ℝ) i j + ∑' n : ℕ, (seq (n + 1) t i j - seq n t i j)
  have hP_cont : ContinuousOn P (Icc 0 T) :=
    continuousOn_mat_of_entries fun i j ↦
      continuousOn_const.add (continuousOn_tsum
        (fun n ↦ (continuous_mat_entry i j).comp_continuousOn
          ((hseq_cont (n + 1)).sub (hseq_cont n)))
        hbnd_sum fun n t ht ↦ hterm_bd i j n t ht)
  have hP_lim : ∀ t ∈ Icc 0 T, ∀ i j,
      Tendsto (fun n ↦ seq n t i j) atTop (𝓝 (P t i j)) := fun t ht i j ↦ by
    have hentry := Summable.of_norm_bounded hbnd_sum fun n ↦ hterm_bd i j n t ht
    have h0 : Tendsto (fun n ↦ ∑ c ∈ Finset.range n, (seq (c + 1) t - seq c t) i j) atTop
        (𝓝 (P t i j)) := by
      simpa only [P, Matrix.zero_apply, zero_add, Matrix.sub_apply] using
        hentry.hasSum.tendsto_sum_nat
    exact h0.congr fun n ↦ by
      rw [htele n t, zero_add, Matrix.sum_apply]
  have hP_psd : ∀ t ∈ Icc 0 T, (P t).PosSemidef := fun t ht ↦
    posSemidef_of_tendsto (hP_lim t ht) (fun n ↦ hseq_psd n t ht)
  have hP_unif : ∀ n t, t ∈ Icc 0 T →
      frobNorm (P t - seq n t) ≤ (d : ℝ) * ∑' k : ℕ, bnd (n + k) :=
    fun n t ht ↦ matrix_tsum_sub_frobNorm_le hbnd_nn hbnd_sum htele
      (fun i j k ↦ hterm_bd i j k t ht) (fun _ _ ↦ rfl) n
  have htail := tendsto_tail_mul bnd (d : ℝ)
  have hP_fp : ∀ t ∈ Icc 0 T, P t = lyapOp C_t M G T Ψ Θ P t := fun t ht ↦ by
    have hbound : ∀ n, frobNorm (lyapOp C_t M G T Ψ Θ P t - lyapOp C_t M G T Ψ Θ (seq n) t) ≤
        K_lip * (T - t) * ((d : ℝ) * ∑' k : ℕ, bnd (n + k)) := fun n ↦
      (h𝒯_diff hP_cont (hseq_cont n) t ht).trans ((mul_le_mul_of_nonneg_left
        ((intervalIntegral.integral_mono_on ht.2
          ((continuous_frobNorm.comp_continuousOn ((hP_cont.sub (hseq_cont n)).mono
            (Icc_subset_Icc_left ht.1))).intervalIntegrable_of_Icc ht.2)
          (continuousOn_const.intervalIntegrable_of_Icc ht.2)
          fun s hs ↦ hP_unif n s ⟨ht.1.trans hs.1, hs.2⟩).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul]))
        hK_pos.le).trans_eq (by ring))
    have hdiff_lim : Tendsto (fun n ↦
        frobNorm (lyapOp C_t M G T Ψ Θ P t - lyapOp C_t M G T Ψ Θ (seq n) t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ frobNorm_nonneg _) hbound
        (by simpa only [mul_zero] using htail.const_mul (K_lip * (T - t)))
    ext i j
    have hR : Tendsto (fun n ↦ lyapOp C_t M G T Ψ Θ (seq n) t i j) atTop
        (𝓝 (lyapOp C_t M G T Ψ Θ P t i j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact entry_abs_le_frobNorm
          (lyapOp C_t M G T Ψ Θ P t - lyapOp C_t M G T Ψ Θ (seq n) t) i j) hdiff_lim
    exact tendsto_nhds_unique ((hP_lim t ht i j).comp (tendsto_add_atTop_nat 1)) hR
  have hP_eq : ∀ t ∈ Icc 0 T, P t = G + matInt t T (fun s ↦
      (A_t s)ᵀ * P s + P s * A_t s +
        ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s) :=
    fun _ ht ↦ lyap_fp_eq_sol hT hA hC hM hΨ_c hΘ_c hΘ_eq hinv hP_cont hP_fp ht
  have hP_T : P T = G := by rw [hP_eq T ⟨hT, le_rfl⟩, matInt_same, add_zero]
  refine ⟨P, ⟨hP_cont, hP_T, hP_psd, hP_eq⟩, fun Q hQc hQeq _ ht ↦ ?_⟩
  exact lyap_volterra_unique hK_pos h𝒯_diff hP_cont hQc hP_fp
    (fun _ hu ↦ lyap_sol_eq_fp hT hA hC hM hΨ_c hΨ_eq hinv hQc hQeq hu) ht

/-- Any continuous solution of the backward linear stochastic Lyapunov ODE with PSD terminal
data and PSD forcing is PSD on `[0, T]`. -/
lemma linear_lyapunov_posSemidef
    {A_t : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {C_t : Fin m → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A_t (Icc 0 T))
    (hC : ∀ j, ContinuousOn (C_t j) (Icc 0 T))
    (hM : ContinuousOn M (Icc 0 T))
    (hG_psd : G.PosSemidef)
    (hM_psd : ∀ t ∈ Icc 0 T, (M t).PosSemidef)
    (hPc : ContinuousOn P (Icc 0 T))
    (hPeq : ∀ t ∈ Icc 0 T, P t = G + matInt t T (fun s ↦
      (A_t s)ᵀ * P s + P s * A_t s +
        ∑ j : Fin m, (C_t j s)ᵀ * P s * C_t j s + M s)) :
    ∀ t ∈ Icc 0 T, (P t).PosSemidef := by
  obtain ⟨P₀, ⟨_, _, hP₀_psd, _⟩, huniq⟩ :=
    linear_lyapunov_exists_unique_psd hT hA hC hM hG_psd hM_psd
  intro t ht
  rw [huniq P hPc hPeq t ht]
  exact hP₀_psd t ht

end LinearLyapunovODE

end OptimizationDynamics.OptimalControl.Stochastic
