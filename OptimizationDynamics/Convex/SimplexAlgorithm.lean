/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Dantzig's simplex algorithm and Bland's anti-cycling finite termination (`5.01`)

Formalizes the standard-form simplex method for finite-dimensional linear programs
`min { c ⬝ᵥ x | A *ᵥ x = b, x ≥ 0 }` (`A : Matrix (Fin m) (Fin n) ℝ`):

* **`SimplexBasis A b`**: invertible column basis `rows : Fin m ↪ Fin n` with nonnegative basic
  solution `x_B = (A_B)⁻¹ *ᵥ b ≥ 0`.
* **`basicSolution` / `simplexMultipliers` / `reducedCost`**: primal basic feasible solution,
  dual multiplier vector `y = (A_Bᵀ)⁻¹ *ᵥ c_B`, and reduced costs `r = c - Aᵀ *ᵥ y`, with exact
  optimality (`isLPOptimal_of_nonneg_reducedCost`) and unbounded-ray certificates
  (`unbounded_of_nonpos_direction`).
* **`pivotBasis`**: explicit elementary pivot matrix `E` proving nonsingularity, updated inverse
  `A_{B'}⁻¹ = E * A_B⁻¹`, primal feasibility, and objective monotonicity
  `c ⬝ᵥ x_{B'} = c ⬝ᵥ x_B + θ * r_e`.
* **`simplex_bland_terminates`** (`[bland1977]`): deterministic Bland's rule (least-index entering
  and leaving variables) cannot cycle and terminates in finitely many pivots at either an optimal
  basic feasible primal-dual pair or an unbounded feasible improving ray.
-/

@[expose] public section

open Filter Finset Matrix Set

namespace OptimizationDynamics.ConvexDuality

section SimplexCore

variable {m n : ℕ}

/-- A standard-form feasible simplex basis for `A *ᵥ x = b`, `x ≥ 0`: an injective selection of
`m` columns whose square submatrix is nonsingular and yields a nonnegative basic solution. -/
structure SimplexBasis (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) where
  /-- Ordered selection of the `m` basic column indices. -/
  rows : Fin m ↪ Fin n
  /-- Nonsingularity of the basis matrix `A_B`. -/
  hdet : IsUnit (A.submatrix id rows).det
  /-- Nonnegativity of the basic variable values `A_B⁻¹ *ᵥ b ≥ 0`. -/
  hfeas : ∀ i : Fin m, 0 ≤ ((A.submatrix id rows)⁻¹ *ᵥ b) i

namespace SimplexBasis

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}

/-- The `m × m` square basis submatrix `A_B`. -/
def mat (β : SimplexBasis A b) : Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix id β.rows

/-- The set of basic column indices `B ⊆ Fin n`. -/
def basisSet (β : SimplexBasis A b) : Finset (Fin n) :=
  univ.image β.rows

@[simp]
theorem mem_basisSet_iff (β : SimplexBasis A b) (j : Fin n) :
    j ∈ β.basisSet ↔ ∃ i : Fin m, β.rows i = j := by
  simp [basisSet]

/-- The basic variable vector `x_B = A_B⁻¹ *ᵥ b`. -/
noncomputable def basicVal (β : SimplexBasis A b) : Fin m → ℝ :=
  β.mat⁻¹ *ᵥ b

theorem basicVal_nonneg (β : SimplexBasis A b) (i : Fin m) : 0 ≤ β.basicVal i :=
  β.hfeas i

/-- The primal basic feasible solution `x ∈ ℝⁿ` supported on `β.basisSet`. -/
noncomputable def basicSolution (β : SimplexBasis A b) (j : Fin n) : ℝ :=
  ∑ i : Fin m, if β.rows i = j then β.basicVal i else 0

@[simp]
theorem basicSolution_rows (β : SimplexBasis A b) (i : Fin m) :
    β.basicSolution (β.rows i) = β.basicVal i := by
  dsimp [basicSolution]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (β.rows.injective heq) hne
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem basicSolution_eq_zero_of_not_mem (β : SimplexBasis A b) {j : Fin n}
    (hj : j ∉ β.basisSet) : β.basicSolution j = 0 := by
  dsimp [basicSolution]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine ite_eq_right_iff.mpr fun heq ↦ ?_
  exact absurd ((β.mem_basisSet_iff j).mpr ⟨i, heq⟩) hj

theorem basicSolution_nonneg (β : SimplexBasis A b) (j : Fin n) : 0 ≤ β.basicSolution j := by
  by_cases hj : j ∈ β.basisSet
  · obtain ⟨i, rfl⟩ := (β.mem_basisSet_iff j).mp hj
    rw [basicSolution_rows]
    exact β.basicVal_nonneg i
  · rw [basicSolution_eq_zero_of_not_mem β hj]

theorem mulVec_basicSolution (β : SimplexBasis A b) : A *ᵥ β.basicSolution = b := by
  have hmat : A *ᵥ β.basicSolution = β.mat *ᵥ β.basicVal := by
    ext r
    simp only [Matrix.mulVec, dotProduct, basicSolution, Finset.mul_sum, mat,
      Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (β.rows i)]
    · simp
    · intro j _ hne
      simp [hne.symm]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  rw [hmat, basicVal, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv β.mat β.hdet, Matrix.one_mulVec]

theorem basicSolution_eq_of_basisSet_eq {β₁ β₂ : SimplexBasis A b}
    (hB : β₁.basisSet = β₂.basisSet) : β₁.basicSolution = β₂.basicSolution := by
  have hmul : β₁.mat *ᵥ (fun i ↦ β₂.basicSolution (β₁.rows i)) = b := by
    have h1 : A *ᵥ β₂.basicSolution = b := β₂.mulVec_basicSolution
    conv_rhs => rw [← h1]
    ext r
    simp only [Matrix.mulVec, dotProduct, mat, Matrix.submatrix_apply, id_eq]
    symm
    calc ∑ j : Fin n, A r j * β₂.basicSolution j
        = ∑ j ∈ β₁.basisSet, A r j * β₂.basicSolution j := by
          refine (Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
          rw [hB] at hj
          rw [β₂.basicSolution_eq_zero_of_not_mem hj, mul_zero]
      _ = ∑ i : Fin m, A r (β₁.rows i) * β₂.basicSolution (β₁.rows i) := by
          exact Finset.sum_image fun i _ j _ heq ↦ β₁.rows.injective heq
  have hval : (fun i ↦ β₂.basicSolution (β₁.rows i)) = β₁.basicVal := by
    have h := congrArg (β₁.mat⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul β₁.mat β₁.hdet, Matrix.one_mulVec] at h
    exact h
  ext j
  by_cases hj : j ∈ β₁.basisSet
  · obtain ⟨i, rfl⟩ := (β₁.mem_basisSet_iff j).mp hj
    rw [β₁.basicSolution_rows, ← congrFun hval i]
  · rw [β₁.basicSolution_eq_zero_of_not_mem hj,
      β₂.basicSolution_eq_zero_of_not_mem (hB ▸ hj)]

/-- Dual simplex multipliers `y = (A_Bᵀ)⁻¹ *ᵥ c_B`. -/
noncomputable def multipliers (c : Fin n → ℝ) (β : SimplexBasis A b) : Fin m → ℝ :=
  (β.matᵀ)⁻¹ *ᵥ (fun i ↦ c (β.rows i))

/-- Reduced costs `r_j = c_j - (Aᵀ *ᵥ y)_j`. -/
noncomputable def reducedCost (c : Fin n → ℝ) (β : SimplexBasis A b) (j : Fin n) : ℝ :=
  c j - (Aᵀ *ᵥ β.multipliers c) j

@[simp]
theorem reducedCost_rows (c : Fin n → ℝ) (β : SimplexBasis A b) (i : Fin m) :
    β.reducedCost c (β.rows i) = 0 := by
  have hdetT : IsUnit β.matᵀ.det := by rw [Matrix.det_transpose]; exact β.hdet
  have hmul : β.matᵀ *ᵥ β.multipliers c = fun i ↦ c (β.rows i) := by
    dsimp [multipliers]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv β.matᵀ hdetT, Matrix.one_mulVec]
  have hi := congrFun hmul i
  change c (β.rows i) - (β.matᵀ *ᵥ β.multipliers c) i = 0
  linarith

theorem reducedCost_eq_zero_of_mem (c : Fin n → ℝ) (β : SimplexBasis A b) {j : Fin n}
    (hj : j ∈ β.basisSet) : β.reducedCost c j = 0 := by
  obtain ⟨i, rfl⟩ := (β.mem_basisSet_iff j).mp hj
  exact β.reducedCost_rows c i

theorem dot_basicSolution_eq_dual (c : Fin n → ℝ) (β : SimplexBasis A b) :
    c ⬝ᵥ β.basicSolution = b ⬝ᵥ β.multipliers c := by
  have h0 : β.reducedCost c ⬝ᵥ β.basicSolution = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ β.basisSet
    · rw [β.reducedCost_eq_zero_of_mem c hj, zero_mul]
    · rw [β.basicSolution_eq_zero_of_not_mem hj, mul_zero]
  have hsub : β.reducedCost c ⬝ᵥ β.basicSolution =
      c ⬝ᵥ β.basicSolution - b ⬝ᵥ β.multipliers c := by
    calc β.reducedCost c ⬝ᵥ β.basicSolution
        = (c - Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.basicSolution := rfl
      _ = c ⬝ᵥ β.basicSolution - (Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.basicSolution :=
          sub_dotProduct _ _ _
      _ = c ⬝ᵥ β.basicSolution - β.multipliers c ⬝ᵥ (A *ᵥ β.basicSolution) := by
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c ⬝ᵥ β.basicSolution - b ⬝ᵥ β.multipliers c := by
          rw [β.mulVec_basicSolution, dotProduct_comm (β.multipliers c) b]
  linarith

/-- If every reduced cost is nonnegative, then `(basicSolution, multipliers)` is an optimal
primal-dual pair for the standard-form LP. -/
theorem isOptimal_of_nonneg_reducedCost (c : Fin n → ℝ) (β : SimplexBasis A b)
    (hopt : ∀ j : Fin n, 0 ≤ β.reducedCost c j) :
    ((∀ j, 0 ≤ β.basicSolution j) ∧ A *ᵥ β.basicSolution = b) ∧
      (∀ j, (Aᵀ *ᵥ β.multipliers c) j ≤ c j) ∧
      c ⬝ᵥ β.basicSolution = b ⬝ᵥ β.multipliers c ∧
      (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → A *ᵥ x = b → c ⬝ᵥ β.basicSolution ≤ c ⬝ᵥ x) := by
  have hdual : ∀ j, (Aᵀ *ᵥ β.multipliers c) j ≤ c j := fun j ↦ by
    have := hopt j; dsimp [reducedCost] at this; linarith
  have hgap := β.dot_basicSolution_eq_dual c
  refine ⟨⟨β.basicSolution_nonneg, β.mulVec_basicSolution⟩, hdual, hgap, fun x hx0 hAx ↦ ?_⟩
  rw [hgap]
  calc b ⬝ᵥ β.multipliers c
      = (A *ᵥ x) ⬝ᵥ β.multipliers c := by rw [hAx]
    _ = x ⬝ᵥ (Aᵀ *ᵥ β.multipliers c) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ x ⬝ᵥ c := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdual j) (hx0 j)
    _ = c ⬝ᵥ x := dotProduct_comm _ _

/-- The tableau column (basic direction) `d_B = A_B⁻¹ *ᵥ A_{·, e}` for entering column `e`. -/
noncomputable def dirVal (β : SimplexBasis A b) (e : Fin n) : Fin m → ℝ :=
  β.mat⁻¹ *ᵥ (fun r ↦ A r e)

/-- The full nullspace improving direction `v = e_e - ∑ i, d_i e_{β.rows i}` in `ℝⁿ`. -/
noncomputable def direction (β : SimplexBasis A b) (e : Fin n) (j : Fin n) : ℝ :=
  (if j = e then (1 : ℝ) else 0) - ∑ i : Fin m, if β.rows i = j then β.dirVal e i else 0

theorem mulVec_direction (β : SimplexBasis A b) (e : Fin n) :
    A *ᵥ β.direction e = 0 := by
  have hsum : A *ᵥ (fun j ↦ ∑ i : Fin m, if β.rows i = j then β.dirVal e i else 0) =
      fun r ↦ A r e := by
    have hmat : A *ᵥ (fun j ↦ ∑ i : Fin m, if β.rows i = j then β.dirVal e i else 0) =
        β.mat *ᵥ β.dirVal e := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mat, Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (β.rows i)]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hmat, dirVal, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv β.mat β.hdet, Matrix.one_mulVec]
  ext r
  have hsub_vec : β.direction e = (fun j ↦ if j = e then (1 : ℝ) else 0) -
      (fun j ↦ ∑ i : Fin m, if β.rows i = j then β.dirVal e i else 0) := rfl
  rw [hsub_vec, Matrix.mulVec_sub, hsum]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hne; simp [hne]
  · intro he; exact absurd (Finset.mem_univ e) he

theorem dot_direction_eq_reducedCost (c : Fin n → ℝ) (β : SimplexBasis A b) (e : Fin n) :
    c ⬝ᵥ β.direction e = β.reducedCost c e := by
  have hnull : (Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.direction e = 0 := by
    have hcomm : (Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.direction e =
        β.multipliers c ⬝ᵥ (A *ᵥ β.direction e) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomm, β.mulVec_direction e, dotProduct_zero]
  have heq : β.reducedCost c ⬝ᵥ β.direction e = c ⬝ᵥ β.direction e := by
    calc β.reducedCost c ⬝ᵥ β.direction e
        = (c - Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.direction e := rfl
      _ = c ⬝ᵥ β.direction e - (Aᵀ *ᵥ β.multipliers c) ⬝ᵥ β.direction e :=
          sub_dotProduct _ _ _
      _ = c ⬝ᵥ β.direction e := by rw [hnull, sub_zero]
  rw [← heq]
  dsimp [direction, dotProduct]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin n, β.reducedCost c j * (if j = e then (1 : ℝ) else 0) =
      β.reducedCost c e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro j _ hne; simp [hne]
    · intro he; exact absurd (Finset.mem_univ e) he
  have h2 : ∑ j : Fin n, β.reducedCost c j *
      (∑ i : Fin m, if β.rows i = j then β.dirVal e i else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ β.basisSet
    · rw [β.reducedCost_eq_zero_of_mem c hj, zero_mul]
    · have h0 : ∑ i : Fin m, (if β.rows i = j then β.dirVal e i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ((β.mem_basisSet_iff j).mpr ⟨i, h⟩) hj
      rw [h0, mul_zero]
  rw [h1, h2, sub_zero]

theorem unbounded_of_nonpos_dirVal (c : Fin n → ℝ) (β : SimplexBasis A b)
    {e : Fin n} (_he_neg : β.reducedCost c e < 0) (he_not : e ∉ β.basisSet)
    (hnp : ∀ i : Fin m, β.dirVal e i ≤ 0) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ j, 0 ≤ β.basicSolution j + t * β.direction e j) ∧
      A *ᵥ (β.basicSolution + t • β.direction e) = b ∧
      c ⬝ᵥ (β.basicSolution + t • β.direction e) =
        c ⬝ᵥ β.basicSolution + t * β.reducedCost c e := by
  intro t ht
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hdir_nn : 0 ≤ β.direction e j := by
      dsimp [direction]
      have h1 : 0 ≤ if j = e then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h2 : ∑ i : Fin m, (if β.rows i = j then β.dirVal e i else 0) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ by
          split_ifs
          · exact hnp i
          · exact le_rfl
      linarith
    have := β.basicSolution_nonneg j
    have _ := he_not
    nlinarith
  · rw [Matrix.mulVec_add, β.mulVec_basicSolution, Matrix.mulVec_smul, β.mulVec_direction e,
      smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, β.dot_direction_eq_reducedCost c e]

/-- Pivot row map replacing slot `p : Fin m` with entering column `e ∉ β.basisSet`. -/
def pivotRows (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet) (p : Fin m) :
    Fin m ↪ Fin n :=
  ⟨Function.update β.rows p e, fun i₁ i₂ heq ↦ by
    by_cases h1 : i₁ = p <;> by_cases h2 : i₂ = p
    · exact h1.trans h2.symm
    · subst h1; simp only [Function.update_self, Function.update_of_ne h2] at heq
      exact absurd ((β.mem_basisSet_iff e).mpr ⟨i₂, heq.symm⟩) he_not
    · subst h2; simp only [Function.update_self, Function.update_of_ne h1] at heq
      exact absurd ((β.mem_basisSet_iff e).mpr ⟨i₁, heq⟩) he_not
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
      exact β.rows.injective heq⟩

/-- Explicit pivot update replacing slot `p : Fin m` with entering column `e ∉ β.basisSet`
along a positive tableau entry `d_p > 0` attaining the minimum ratio `x_p / d_p`. -/
noncomputable def pivot (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet)
    (p : Fin m) (hdp : 0 < β.dirVal e p)
    (hmin : ∀ i : Fin m, 0 < β.dirVal e i →
      β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i) :
    SimplexBasis A b :=
  let rows' := β.pivotRows e he_not p
  let d := β.dirVal e
  let E : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦
      if i = p then (if j = p then (d p)⁻¹ else 0)
      else (if j = i then 1 else if j = p then -(d i / d p) else 0)
  have hEM : (E * β.mat⁻¹) * (A.submatrix id rows') = 1 := by
    rw [Matrix.mul_assoc]
    have hMM' (j : Fin m) (r : Fin m) :
        (β.mat⁻¹ * A.submatrix id rows') r j =
          if j = p then d r else if r = j then 1 else 0 := by
      by_cases hj : j = p
      · rw [hj]
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        have hrp : rows' p = e := by change Function.update (⇑β.rows) p e p = e; simp
        simp_rw [hrp]
        rfl
      · simp only [hj, ↓reduceIte]
        have hrj : rows' j = β.rows j := by
          change Function.update (⇑β.rows) p e j = β.rows j; simp [hj]
        have heq : (β.mat⁻¹ * A.submatrix id rows') r j = (β.mat⁻¹ * β.mat) r j := by
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hrj, mat]
        rw [heq, Matrix.nonsing_inv_mul β.mat β.hdet, Matrix.one_apply]
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hMM' j]
    rw [Matrix.one_apply]
    by_cases hi : i = p
    · rw [hi]
      by_cases hj : j = p
      · rw [hj]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp only [E, Matrix.of_apply, ↓reduceIte]
          exact inv_mul_cancel₀ hdp.ne'
        · intro k _ hne; simp [E, hne]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp [E, Ne.symm hj]
        · intro k _ hne; simp [E, hne]
        · intro hp; exact absurd (Finset.mem_univ p) hp
    · by_cases hj : j = p
      · rw [hj]
        simp only [hi, ↓reduceIte]
        calc ∑ k : Fin m, E i k * d k
            = ∑ k : Fin m, (if k = i then d i else if k = p then -(d i / d p) * d p else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp [E]; simp only [hi, ↓reduceIte]
              by_cases hki : k = i
              · rw [hki]; simp
              · by_cases hkp : k = p
                · rw [hkp]; simp [Ne.symm hi]
                · simp [hki, hkp]
          _ = d i + -(d i / d p) * d p := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_single p]
              · simp [Ne.symm hi]; ring
              · intro k hk hkp
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                simp [hki, hkp]
              · intro hp; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ p⟩) hp
          _ = 0 := by rw [neg_mul, div_mul_cancel₀ _ hdp.ne', add_neg_cancel]
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · rw [hij] at hi ⊢; simp [E, hi]
          · simp [E, hi, hij]
        · intro k _ hki
          by_cases hkp : k = p
          · rw [hkp]; simp [E, hi, Ne.symm hj]
          · by_cases hkj : k = j
            · rw [hkj] at hki hkp ⊢; simp [E, hi, hki, hkp]
            · simp [hkj]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hdet' : IsUnit (A.submatrix id rows').det := by
    have hmul : (E * β.mat⁻¹).det * (A.submatrix id rows').det = 1 := by
      rw [← Matrix.det_mul, hEM, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  have hinv' : (A.submatrix id rows')⁻¹ = E * β.mat⁻¹ :=
    Matrix.inv_eq_left_inv hEM
  { rows := rows'
    hdet := hdet'
    hfeas := fun i ↦ by
      rw [hinv', ← Matrix.mulVec_mulVec]
      change 0 ≤ (E *ᵥ β.basicVal) i
      rw [Matrix.mulVec, dotProduct]
      by_cases hi : i = p
      · rw [hi]
        rw [Finset.sum_eq_single p]
        · simp only [E, Matrix.of_apply, ↓reduceIte]
          exact mul_nonneg (inv_nonneg.mpr hdp.le) (β.basicVal_nonneg p)
        · intro k _ hne; simp [E, hne]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · have hval : ∑ k : Fin m, E i k * β.basicVal k =
            β.basicVal i - (β.basicVal p / d p) * d i := by
          calc ∑ k : Fin m, E i k * β.basicVal k
              = ∑ k : Fin m, (if k = i then β.basicVal i
                  else if k = p then -(d i / d p) * β.basicVal p else 0) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                dsimp [E]; simp only [hi, ↓reduceIte]
                by_cases hki : k = i
                · rw [hki]; simp
                · by_cases hkp : k = p
                  · rw [hkp]; simp [Ne.symm hi]
                  · simp [hki, hkp]
            _ = β.basicVal i + -(d i / d p) * β.basicVal p := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_single p]
                · simp [Ne.symm hi]; ring
                · intro k hk hkp
                  simp [(Finset.mem_erase.mp hk).1, hkp]
                · intro hp; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ p⟩) hp
            _ = β.basicVal i - (β.basicVal p / d p) * d i := by ring
        rw [hval]
        have hθ : 0 ≤ β.basicVal p / d p := div_nonneg (β.basicVal_nonneg p) hdp.le
        by_cases hdi : 0 < d i
        · have hle := hmin i hdi
          have hmul : (β.basicVal p / d p) * d i ≤ β.basicVal i := (le_div_iff₀ hdi).mp hle
          linarith
        · have hle : d i ≤ 0 := not_lt.mp hdi
          nlinarith [β.basicVal_nonneg i] }

theorem pivot_rows (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet)
    (p : Fin m) (hdp : 0 < β.dirVal e p)
    (hmin : ∀ i : Fin m, 0 < β.dirVal e i →
      β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i) :
    ⇑(β.pivot e he_not p hdp hmin).rows = Function.update β.rows p e := by
  ext i; rfl

theorem pivot_basisSet (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet)
    (p : Fin m) (hdp : 0 < β.dirVal e p)
    (hmin : ∀ i : Fin m, 0 < β.dirVal e i →
      β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i) :
    (β.pivot e he_not p hdp hmin).basisSet = insert e (β.basisSet.erase (β.rows p)) := by
  ext j
  simp only [mem_basisSet_iff, pivot_rows, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hip : i = p
    · subst hip; left; simpa using hi.symm
    · right; rw [Function.update_of_ne hip] at hi
      exact ⟨fun hjeq ↦ hip (β.rows.injective (hi.trans hjeq)), i, hi⟩
  · rintro (rfl | ⟨hne, i, rfl⟩)
    · exact ⟨p, by simp⟩
    · have hip : i ≠ p := fun h ↦ hne (by rw [h])
      exact ⟨i, by rw [Function.update_of_ne hip]⟩

theorem pivot_basicSolution (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet)
    (p : Fin m) (hdp : 0 < β.dirVal e p)
    (hmin : ∀ i : Fin m, 0 < β.dirVal e i →
      β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i) :
    (β.pivot e he_not p hdp hmin).basicSolution =
      β.basicSolution + (β.basicVal p / β.dirVal e p) • β.direction e := by
  let β' := β.pivot e he_not p hdp hmin
  let θ : ℝ := β.basicVal p / β.dirVal e p
  let x' : Fin n → ℝ := β.basicSolution + θ • β.direction e
  have hAx' : A *ᵥ x' = b := by
    dsimp [x']
    rw [Matrix.mulVec_add, β.mulVec_basicSolution, Matrix.mulVec_smul, β.mulVec_direction e,
      smul_zero, add_zero]
  have hsupp : ∀ j, j ∉ β'.basisSet → x' j = 0 := by
    intro j hj
    have hmem' : j ∉ insert e (β.basisSet.erase (β.rows p)) := by
      rwa [← β.pivot_basisSet e he_not p hdp hmin]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hmem'
    have hj_ne_e : j ≠ e := hmem'.1
    by_cases hjp : j = β.rows p
    · subst hjp
      dsimp [x', direction]
      rw [β.basicSolution_rows p, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_e)]
      have hsum : ∑ i : Fin m, (if β.rows i = β.rows p then β.dirVal e i else 0) =
          β.dirVal e p := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro i _ hne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (β.rows.injective h) hne
        · intro hp; exact absurd (Finset.mem_univ p) hp
      rw [hsum, zero_sub]
      dsimp [θ]
      field_simp [hdp.ne']; ring
    · have hj_not : j ∉ β.basisSet := fun h ↦ hmem'.2 hjp h
      dsimp [x', direction]
      rw [β.basicSolution_eq_zero_of_not_mem hj_not,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_e)]
      have hsum : ∑ i : Fin m, (if β.rows i = j then β.dirVal e i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ((β.mem_basisSet_iff j).mpr ⟨i, h⟩) hj_not
      simp [hsum]
  have hmul : β'.mat *ᵥ (fun i ↦ x' (β'.rows i)) = b := by
    conv_rhs => rw [← hAx']
    ext r
    simp only [Matrix.mulVec, dotProduct, mat, Matrix.submatrix_apply, id_eq]
    symm
    calc ∑ j : Fin n, A r j * x' j
        = ∑ j ∈ β'.basisSet, A r j * x' j := by
          refine (Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
          rw [hsupp j hj, mul_zero]
      _ = ∑ i : Fin m, A r (β'.rows i) * x' (β'.rows i) :=
          Finset.sum_image fun i _ j _ heq ↦ β'.rows.injective heq
  have hval : (fun i ↦ x' (β'.rows i)) = β'.basicVal := by
    have h := congrArg (β'.mat⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul β'.mat β'.hdet, Matrix.one_mulVec] at h
    exact h
  ext j
  by_cases hj : j ∈ β'.basisSet
  · obtain ⟨i, rfl⟩ := (β'.mem_basisSet_iff j).mp hj
    rw [β'.basicSolution_rows, ← congrFun hval i]
  · rw [β'.basicSolution_eq_zero_of_not_mem hj]
    exact (hsupp j hj).symm

theorem pivot_cost (c : Fin n → ℝ) (β : SimplexBasis A b) (e : Fin n) (he_not : e ∉ β.basisSet)
    (p : Fin m) (hdp : 0 < β.dirVal e p)
    (hmin : ∀ i : Fin m, 0 < β.dirVal e i →
      β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i) :
    c ⬝ᵥ (β.pivot e he_not p hdp hmin).basicSolution =
      c ⬝ᵥ β.basicSolution + (β.basicVal p / β.dirVal e p) * β.reducedCost c e := by
  rw [β.pivot_basicSolution e he_not p hdp hmin, dotProduct_add, dotProduct_smul, smul_eq_mul,
    β.dot_direction_eq_reducedCost c e]

end SimplexBasis

end SimplexCore

section BlandRule

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}

/-- Outcome of one deterministic Bland simplex step from a basis `β`. -/
inductive BlandStepResult {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (c : Fin n → ℝ) (β : SimplexBasis A b)
  | /-- Optimal basic feasible basis (`r_j ≥ 0` for all `j`). -/
    optimal (hopt : ∀ j : Fin n, 0 ≤ β.reducedCost c j)
  | /-- Unbounded improving ray certified by entering variable `e`. -/
    unbounded (e : Fin n)
      (he_neg : β.reducedCost c e < 0) (he_not : e ∉ β.basisSet)
      (hnp : ∀ i : Fin m, β.dirVal e i ≤ 0)
  | /-- Next basis produced by Bland's least-index entering and leaving rules. -/
    next (e : Fin n) (p : Fin m)
      (he_neg : β.reducedCost c e < 0)
      (he_min : ∀ j : Fin n, j < e → 0 ≤ β.reducedCost c j)
      (he_not : e ∉ β.basisSet)
      (hdp : 0 < β.dirVal e p)
      (hratio : ∀ i : Fin m, 0 < β.dirVal e i →
        β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i)
      (hl_min : ∀ i : Fin m, 0 < β.dirVal e i →
        β.basicVal i / β.dirVal e i = β.basicVal p / β.dirVal e p →
        β.rows p ≤ β.rows i)
      (β' : SimplexBasis A b)
      (hβ' : β' = β.pivot e he_not p hdp hratio)

/-- Deterministic Bland pivot rule selecting the minimum-index negative reduced cost column
and, among minimum-ratio leaving rows, the minimum-index column. -/
noncomputable def blandStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (β : SimplexBasis A b) : BlandStepResult c β := by
  classical
  let negSet : Finset (Fin n) := univ.filter fun j ↦ β.reducedCost c j < 0
  by_cases hneg : negSet.Nonempty
  · let e : Fin n := negSet.min' hneg
    have he_mem : e ∈ negSet := Finset.min'_mem negSet hneg
    have he_neg : β.reducedCost c e < 0 := (Finset.mem_filter.mp he_mem).2
    have he_min : ∀ j : Fin n, j < e → 0 ≤ β.reducedCost c j := fun j hje ↦ by
      by_contra hlt
      push Not at hlt
      have hj_mem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      exact (not_le_of_gt hje) (Finset.min'_le negSet j hj_mem)
    have he_not : e ∉ β.basisSet := fun hmem ↦ by
      rw [β.reducedCost_eq_zero_of_mem c hmem] at he_neg
      exact lt_irrefl 0 he_neg
    let posRows : Finset (Fin m) := univ.filter fun i ↦ 0 < β.dirVal e i
    by_cases hpos : posRows.Nonempty
    · have hex₀ := posRows.exists_min_image (fun i ↦ β.basicVal i / β.dirVal e i) hpos
      let p₀ : Fin m := Classical.choose hex₀
      have hp₀_spec := Classical.choose_spec hex₀
      have hp₀_mem : p₀ ∈ posRows := hp₀_spec.1
      have hp₀_min : ∀ i ∈ posRows,
          β.basicVal p₀ / β.dirVal e p₀ ≤ β.basicVal i / β.dirVal e i := hp₀_spec.2
      let θ : ℝ := β.basicVal p₀ / β.dirVal e p₀
      let tiedCols : Finset (Fin n) :=
        (posRows.filter fun i ↦ β.basicVal i / β.dirVal e i = θ).image β.rows
      have htied_ne : tiedCols.Nonempty :=
        ⟨β.rows p₀, Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, rfl⟩, rfl⟩⟩
      let l : Fin n := tiedCols.min' htied_ne
      have hl_mem : l ∈ tiedCols := Finset.min'_mem tiedCols htied_ne
      have hp_ex : ∃ p, p ∈ posRows.filter (fun i ↦ β.basicVal i / β.dirVal e i = θ) ∧
          β.rows p = l := Finset.mem_image.mp hl_mem
      let p : Fin m := Classical.choose hp_ex
      have hp_spec := Classical.choose_spec hp_ex
      have hp_filt := hp_spec.1
      have hp_eq : β.rows p = l := hp_spec.2
      have hp_pos : p ∈ posRows := (Finset.mem_filter.mp hp_filt).1
      have hp_rat : β.basicVal p / β.dirVal e p = θ := (Finset.mem_filter.mp hp_filt).2
      have hdp : 0 < β.dirVal e p := (Finset.mem_filter.mp hp_pos).2
      have hratio : ∀ i : Fin m, 0 < β.dirVal e i →
          β.basicVal p / β.dirVal e p ≤ β.basicVal i / β.dirVal e i := fun i hdi ↦ by
        rw [hp_rat]; exact hp₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
      have hl_min : ∀ i : Fin m, 0 < β.dirVal e i →
          β.basicVal i / β.dirVal e i = β.basicVal p / β.dirVal e p →
          β.rows p ≤ β.rows i := fun i hdi hrat ↦ by
        rw [hp_eq]
        refine Finset.min'_le tiedCols (β.rows i) ?_
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩, hrat.trans hp_rat⟩, rfl⟩
      exact BlandStepResult.next e p he_neg he_min he_not hdp hratio hl_min
        (β.pivot e he_not p hdp hratio) rfl
    · have hnp : ∀ i : Fin m, β.dirVal e i ≤ 0 := fun i ↦ by
        by_contra hgt
        push Not at hgt
        exact hpos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
      exact BlandStepResult.unbounded e he_neg he_not hnp
  · have hopt : ∀ j : Fin n, 0 ≤ β.reducedCost c j := fun j ↦ by
      by_contra hlt
      push Not at hlt
      exact hneg ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
    exact BlandStepResult.optimal hopt

/-- Single deterministic transition step of Bland's rule (freezing at terminal bases). -/
noncomputable def blandNext (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (β : SimplexBasis A b) : SimplexBasis A b :=
  match blandStep A b c β with
  | BlandStepResult.next _ _ _ _ _ _ _ _ β' _ => β'
  | BlandStepResult.optimal _ => β
  | BlandStepResult.unbounded _ _ _ _ => β

/-- Sequence of bases generated by Bland's rule, freezing once optimal or unbounded. -/
noncomputable def blandSeq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (β₀ : SimplexBasis A b) : ℕ → SimplexBasis A b
  | 0 => β₀
  | k + 1 => blandNext A b c (blandSeq A b c β₀ k)

/-- Terminal predicate for Bland's simplex sequence (optimal basis or unbounded ray). -/
def IsBlandTerminal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (β : SimplexBasis A b) : Prop :=
  match blandStep A b c β with
  | BlandStepResult.optimal _ => True
  | BlandStepResult.unbounded _ _ _ _ => True
  | BlandStepResult.next _ _ _ _ _ _ _ _ _ _ => False

/-- **Bland's anti-cycling finite termination theorem (`5.01`).**
From any initial feasible simplex basis `β₀`, deterministic Bland's rule terminates in finitely
many pivots at either an optimal basic feasible primal-dual pair or an unbounded improving ray
[bland1977]. -/
@[main_result, cite bland1977 "Theorem 1, finite termination of Bland's simplex rule"
  (relation := exact)]
theorem simplex_bland_terminates (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (β₀ : SimplexBasis A b) :
    ∃ k : ℕ, IsBlandTerminal A b c (blandSeq A b c β₀ k) := by
  classical
  by_contra hno
  push Not at hno
  let seq := blandSeq A b c β₀
  have hstep_data (k : ℕ) :
      ∃ (e : Fin n) (p : Fin m)
        (he_neg : (seq k).reducedCost c e < 0)
        (he_min : ∀ j : Fin n, j < e → 0 ≤ (seq k).reducedCost c j)
        (he_not : e ∉ (seq k).basisSet)
        (hdp : 0 < (seq k).dirVal e p)
        (hratio : ∀ i : Fin m, 0 < (seq k).dirVal e i →
          (seq k).basicVal p / (seq k).dirVal e p ≤ (seq k).basicVal i / (seq k).dirVal e i)
        (hl_min : ∀ i : Fin m, 0 < (seq k).dirVal e i →
          (seq k).basicVal i / (seq k).dirVal e i = (seq k).basicVal p / (seq k).dirVal e p →
          (seq k).rows p ≤ (seq k).rows i),
        seq (k + 1) = (seq k).pivot e he_not p hdp hratio := by
    have hnt := hno k
    cases h : blandStep A b c (seq k) with
    | optimal _ =>
      exact absurd (by simp [IsBlandTerminal, h] : IsBlandTerminal A b c (seq k)) hnt
    | unbounded _ _ _ _ =>
      exact absurd (by simp [IsBlandTerminal, h] : IsBlandTerminal A b c (seq k)) hnt
    | next e p he_neg he_min he_not hdp hratio hl_min β' hβ' =>
      refine ⟨e, p, he_neg, he_min, he_not, hdp, hratio, hl_min, ?_⟩
      change blandNext A b c (seq k) = (seq k).pivot e he_not p hdp hratio
      rw [blandNext, h]
      exact hβ'
  choose ent leave h_eneg h_emin h_enot h_dp h_rat h_lmin h_next using hstep_data
  have hcost_mono (k : ℕ) : c ⬝ᵥ (seq (k + 1)).basicSolution ≤ c ⬝ᵥ (seq k).basicSolution := by
    rw [h_next k, (seq k).pivot_cost c (ent k) (h_enot k) (leave k) (h_dp k) (h_rat k)]
    have hθ : 0 ≤ (seq k).basicVal (leave k) / (seq k).dirVal (ent k) (leave k) :=
      div_nonneg ((seq k).basicVal_nonneg _) (h_dp k).le
    nlinarith [h_eneg k]
  have hcost_antitone : Antitone (fun k ↦ c ⬝ᵥ (seq k).basicSolution) :=
    antitone_nat_of_succ_le hcost_mono
  obtain ⟨a, b', hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (seq k).basisSet)
  have hcycle : ∃ a b' : ℕ, a < b' ∧ (seq a).basisSet = (seq b').basisSet := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b', hlt, hab_eq⟩
    · exact ⟨b', a, hgt, hab_eq.symm⟩
  obtain ⟨k₀, k₁, hlt₀₁, hB_eq⟩ := hcycle
  have hcost_eq : c ⬝ᵥ (seq k₀).basicSolution = c ⬝ᵥ (seq k₁).basicSolution := by
    rw [SimplexBasis.basicSolution_eq_of_basisSet_eq hB_eq]
  have hθ_zero (k : ℕ) (hk₀ : k₀ ≤ k) (hk₁ : k < k₁) :
      (seq k).basicVal (leave k) = 0 := by
    have hle1 : c ⬝ᵥ (seq k₁).basicSolution ≤ c ⬝ᵥ (seq (k + 1)).basicSolution :=
      hcost_antitone hk₁
    have hle2 : c ⬝ᵥ (seq k).basicSolution ≤ c ⬝ᵥ (seq k₀).basicSolution :=
      hcost_antitone hk₀
    have heq_step : c ⬝ᵥ (seq (k + 1)).basicSolution = c ⬝ᵥ (seq k).basicSolution :=
      le_antisymm (hcost_mono k) (by linarith)
    rw [h_next k, (seq k).pivot_cost c (ent k) (h_enot k) (leave k) (h_dp k) (h_rat k)] at heq_step
    have hmul0 : ((seq k).basicVal (leave k) / (seq k).dirVal (ent k) (leave k)) *
        (seq k).reducedCost c (ent k) = 0 := by linarith
    have hdiv0 : (seq k).basicVal (leave k) / (seq k).dirVal (ent k) (leave k) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right (h_eneg k).ne
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (h_dp k).ne'
  have hx_const (k : ℕ) (hk₀ : k₀ ≤ k) (hk₁ : k ≤ k₁) :
      (seq k).basicSolution = (seq k₀).basicSolution := by
    induction k with
    | zero =>
      have : k₀ = 0 := Nat.eq_zero_of_le_zero hk₀
      subst this; rfl
    | succ k ih =>
      by_cases hkeq : k + 1 = k₀
      · subst hkeq; rfl
      · have hk₀' : k₀ ≤ k := by omega
        have hk₁' : k < k₁ := by omega
        rw [h_next k, (seq k).pivot_basicSolution (ent k) (h_enot k) (leave k) (h_dp k) (h_rat k),
          hθ_zero k hk₀' hk₁', zero_div, zero_smul, add_zero]
        exact ih hk₀' hk₁'.le
  let T : Finset (Fin n) := (Finset.Ico k₀ k₁).image ent
  have hT_ne : T.Nonempty :=
    ⟨ent k₀, Finset.mem_image.mpr ⟨k₀, Finset.mem_Ico.mpr ⟨le_rfl, hlt₀₁⟩, rfl⟩⟩
  have hleave_in_T (k : ℕ) (hk : k ∈ Finset.Ico k₀ k₁) : (seq k).rows (leave k) ∈ T := by
    have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < k₁ := (Finset.mem_Ico.mp hk).2
    by_contra hnot
    have hstay : ∀ j : ℕ, k + 1 ≤ j → j ≤ k₁ → (seq k).rows (leave k) ∉ (seq j).basisSet := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hjk : j = k
        · rw [hjk, h_next k, (seq k).pivot_basisSet (ent k) (h_enot k) (leave k) (h_dp k) (h_rat k)]
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          refine ⟨fun heq ↦ ?_, fun h _ ↦ h rfl⟩
          exact hnot (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)
        · have hj1' : k + 1 ≤ j := by omega
          have hj2' : j ≤ k₁ := by omega
          have hmem_prev := ih hj1' hj2'
          rw [h_next j, (seq j).pivot_basisSet (ent j) (h_enot j) (leave j) (h_dp j) (h_rat j)]
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          refine ⟨fun heq ↦ ?_, fun _ hmem ↦ hmem_prev hmem⟩
          exact hnot (Finset.mem_image.mpr
            ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq.symm⟩)
    have hstay_pre : ∀ j : ℕ, k₀ ≤ j → j ≤ k → (seq k).rows (leave k) ∈ (seq j).basisSet := by
      intro j hj0 hjk
      have hback : ∀ d : ℕ, d ≤ k - k₀ → (seq k).rows (leave k) ∈ (seq (k - d)).basisSet := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [Nat.sub_zero]
          exact ((seq k).mem_basisSet_iff _).mpr ⟨leave k, rfl⟩
        | succ d ih =>
          intro hd
          have hmem := ih (by omega)
          have heq_sub : k - d = (k - (d + 1)) + 1 := by omega
          rw [heq_sub, h_next (k - (d + 1)),
            (seq (k - (d + 1))).pivot_basisSet (ent _) (h_enot _) (leave _) (h_dp _) (h_rat _)]
            at hmem
          simp only [Finset.mem_insert, Finset.mem_erase] at hmem
          rcases hmem with heq | ⟨_, hmem'⟩
          · exfalso
            exact hnot (Finset.mem_image.mpr
              ⟨k - (d + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq.symm⟩)
          · exact hmem'
      have := hback (k - j) (by omega)
      have heq : k - (k - j) = j := by omega
      rwa [heq] at this
    have hin_k0 := hstay_pre k₀ le_rfl hk_ge
    have hout_k1 := hstay k₁ (by omega) le_rfl
    exact hout_k1 (hB_eq ▸ hin_k0)
  have hent_leaves_in_T (j : Fin n) (hj : j ∈ T) :
      ∃ p ∈ Finset.Ico k₀ k₁, (seq p).rows (leave p) = j := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
    have hs_ge : k₀ ≤ s := (Finset.mem_Ico.mp hs).1
    have hs_lt : s < k₁ := (Finset.mem_Ico.mp hs).2
    have hs_in : ent s ∈ (seq (s + 1)).basisSet := by
      rw [h_next s, (seq s).pivot_basisSet]
      exact Finset.mem_insert_self _ _
    have hs_out : ent s ∉ (seq s).basisSet := h_enot s
    by_cases h1 : ∃ p ∈ Finset.Ico (s + 1) k₁, (seq p).rows (leave p) = ent s
    · obtain ⟨p, hp, hpeq⟩ := h1
      exact ⟨p, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hp).1; omega,
        (Finset.mem_Ico.mp hp).2⟩, hpeq⟩
    · push Not at h1
      have hkeep : ∀ t : ℕ, s + 1 ≤ t → t ≤ k₁ → ent s ∈ (seq t).basisSet := by
        intro t ht1 ht2
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases hts : t = s
          · rw [hts]; exact hs_in
          · have hmem := ih (by omega) (by omega)
            rw [h_next t, (seq t).pivot_basisSet]
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hmem⟩)
            exact (h1 t (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).symm
      have hin_k1 : ent s ∈ (seq k₁).basisSet := hkeep k₁ (by omega) le_rfl
      have hin_k0 : ent s ∈ (seq k₀).basisSet := hB_eq.symm ▸ hin_k1
      by_contra hno_all
      push Not at hno_all
      have hkeep_pre : ∀ t : ℕ, k₀ ≤ t → t ≤ s → ent s ∈ (seq t).basisSet := by
        intro t ht0 hts
        induction t with
        | zero =>
          have h0 : k₀ = 0 := Nat.eq_zero_of_le_zero ht0
          exact h0 ▸ hin_k0
        | succ t ih =>
          by_cases ht0' : t + 1 = k₀
          · exact ht0' ▸ hin_k0
          · have hmem := ih (by omega) (by omega)
            rw [h_next t, (seq t).pivot_basisSet]
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hmem⟩)
            exact (hno_all t (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).symm
      exact hs_out (hkeep_pre s hs_ge le_rfl)
  let q : Fin n := T.max' hT_ne
  have hq_T : q ∈ T := Finset.max'_mem T hT_ne
  obtain ⟨s, hs_ico, hs_ent⟩ := Finset.mem_image.mp hq_T
  obtain ⟨p, hp_ico, hp_leave⟩ := hent_leaves_in_T q hq_T
  let r : Fin n := ent p
  have hr_T : r ∈ T := Finset.mem_image.mpr ⟨p, hp_ico, rfl⟩
  have hr_lt_q : r < q := by
    have hle : r ≤ q := Finset.le_max' T r hr_T
    have hne : r ≠ q := fun heq ↦ by
      have hmem : r ∈ (seq p).basisSet := by
        rw [heq, ← hp_leave]
        exact ((seq p).mem_basisSet_iff _).mpr ⟨leave p, rfl⟩
      exact h_enot p hmem
    exact lt_of_le_of_ne hle hne
  let u : Fin n → ℝ := (seq s).reducedCost c
  let v : Fin n → ℝ := (seq p).direction r
  have huv_neg : u ⬝ᵥ v < 0 := by
    have hnull : (Aᵀ *ᵥ (seq s).multipliers c) ⬝ᵥ v = 0 := by
      have hcomm : (Aᵀ *ᵥ (seq s).multipliers c) ⬝ᵥ v =
          (seq s).multipliers c ⬝ᵥ (A *ᵥ v) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm, (seq p).mulVec_direction r, dotProduct_zero]
    have h1 : u ⬝ᵥ v = c ⬝ᵥ v := by
      calc (c - Aᵀ *ᵥ (seq s).multipliers c) ⬝ᵥ v
          = c ⬝ᵥ v - (Aᵀ *ᵥ (seq s).multipliers c) ⬝ᵥ v := sub_dotProduct _ _ _
        _ = c ⬝ᵥ v := by rw [hnull, sub_zero]
    rw [h1, (seq p).dot_direction_eq_reducedCost c r]
    exact h_eneg p
  have hq_term_pos : 0 < u q * v q := by
    have huq : u q < 0 := by dsimp [u]; rw [← hs_ent]; exact h_eneg s
    have hvq : v q < 0 := by
      dsimp [v, SimplexBasis.direction]
      have hq_ne_r : q ≠ r := hr_lt_q.ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_ne_r), zero_sub]
      have hsum : ∑ i : Fin m, (if (seq p).rows i = q then (seq p).dirVal r i else 0) =
          (seq p).dirVal r (leave p) := by
        rw [Finset.sum_eq_single (leave p)]
        · simp [hp_leave]
        · intro i _ hne
          refine ite_eq_right_iff.mpr fun h ↦ ?_
          exact absurd ((seq p).rows.injective (h.trans hp_leave.symm)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact neg_lt_zero.mpr (h_dp p)
    exact mul_pos_of_neg_of_neg huq hvq
  have hterm_nn (j : Fin n) : 0 ≤ u j * v j := by
    by_cases hjr : j = r
    · subst hjr
      have hur : 0 ≤ u r := by
        dsimp [u]; exact h_emin s r (hs_ent.symm ▸ hr_lt_q)
      have hvr : v r = 1 := by
        dsimp [v, SimplexBasis.direction]
        simp only [↓reduceIte]
        have hsum : ∑ i : Fin m, (if (seq p).rows i = r then (seq p).dirVal r i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            ite_eq_right_iff.mpr fun h ↦
              absurd (((seq p).mem_basisSet_iff r).mpr ⟨i, h⟩) (h_enot p)
        rw [hsum, sub_zero]
      rw [hvr, mul_one]; exact hur
    · by_cases hjB : j ∈ (seq p).basisSet
      · by_cases hjT : j ∈ T
        · by_cases hjq : j = q
          · subst hjq; exact hq_term_pos.le
          · have hj_lt_q : j < q := lt_of_le_of_ne (Finset.le_max' T j hjT) hjq
            have huj : 0 ≤ u j := by dsimp [u]; exact h_emin s j (hs_ent.symm ▸ hj_lt_q)
            obtain ⟨i, hi⟩ := ((seq p).mem_basisSet_iff j).mp hjB
            obtain ⟨t, ht_ico, ht_leave⟩ := hent_leaves_in_T j hjT
            have hxj0 : (seq p).basicVal i = 0 := by
              calc (seq p).basicVal i
                  = (seq p).basicSolution j := by rw [← hi, (seq p).basicSolution_rows]
                _ = (seq k₀).basicSolution j := by
                    rw [hx_const p (Finset.mem_Ico.mp hp_ico).1 (Finset.mem_Ico.mp hp_ico).2.le]
                _ = (seq t).basicSolution j := by
                    rw [hx_const t (Finset.mem_Ico.mp ht_ico).1 (Finset.mem_Ico.mp ht_ico).2.le]
                _ = (seq t).basicVal (leave t) := by
                    rw [← ht_leave, (seq t).basicSolution_rows]
                _ = 0 := hθ_zero t (Finset.mem_Ico.mp ht_ico).1 (Finset.mem_Ico.mp ht_ico).2
            have hdi_np : (seq p).dirVal r i ≤ 0 := by
              by_contra hpos
              push Not at hpos
              have hrat_eq : (seq p).basicVal i / (seq p).dirVal r i =
                  (seq p).basicVal (leave p) / (seq p).dirVal r (leave p) := by
                rw [hxj0, zero_div,
                  hθ_zero p (Finset.mem_Ico.mp hp_ico).1 (Finset.mem_Ico.mp hp_ico).2, zero_div]
              have hq_le_j : q ≤ j := by
                have := h_lmin p i hpos hrat_eq
                rwa [hp_leave, hi] at this
              exact (not_le_of_gt hj_lt_q) hq_le_j
            have hvj : 0 ≤ v j := by
              dsimp [v, SimplexBasis.direction]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjr), zero_sub]
              have hsum : ∑ i' : Fin m, (if (seq p).rows i' = j then (seq p).dirVal r i' else 0) =
                  (seq p).dirVal r i := by
                rw [Finset.sum_eq_single i]
                · simp [hi]
                · intro i' _ hne
                  exact ite_eq_right_iff.mpr fun h ↦
                    absurd ((seq p).rows.injective (h.trans hi.symm)) hne
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hsum]
              linarith
            exact mul_nonneg huj hvj
        · have hj_in_s : j ∈ (seq s).basisSet := by
            have hp_ge : k₀ ≤ p := (Finset.mem_Ico.mp hp_ico).1
            have hp_lt : p < k₁ := (Finset.mem_Ico.mp hp_ico).2
            have hs_ge : k₀ ≤ s := (Finset.mem_Ico.mp hs_ico).1
            have hs_lt : s < k₁ := (Finset.mem_Ico.mp hs_ico).2
            have hnot_leave : ∀ k ∈ Finset.Ico k₀ k₁, (seq k).rows (leave k) ≠ j := fun k hk heq ↦
              hjT (heq ▸ hleave_in_T k hk)
            have hstay_back : ∀ t : ℕ, k₀ ≤ t → t ≤ p → j ∈ (seq t).basisSet := by
              intro t ht0 htp
              have hback : ∀ d : ℕ, d ≤ p - k₀ → j ∈ (seq (p - d)).basisSet := by
                intro d
                induction d with
                | zero => intro _; simpa using hjB
                | succ d ih =>
                  intro hd
                  have hm := ih (by omega)
                  have heq_sub : p - d = (p - (d + 1)) + 1 := by omega
                  rw [heq_sub, h_next (p - (d + 1)), (seq (p - (d + 1))).pivot_basisSet] at hm
                  simp only [Finset.mem_insert, Finset.mem_erase] at hm
                  rcases hm with heq | ⟨_, hm'⟩
                  · exact absurd (Finset.mem_image.mpr
                      ⟨p - (d + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq.symm⟩) hjT
                  · exact hm'
              have := hback (p - t) (by omega)
              have heq : p - (p - t) = t := by omega
              rwa [heq] at this
            have hj_k0 : j ∈ (seq k₀).basisSet :=
              hstay_back k₀ le_rfl hp_ge
            have hstay_fwd : ∀ t : ℕ, k₀ ≤ t → t ≤ k₁ → j ∈ (seq t).basisSet := by
              intro t ht0 htk
              induction t with
              | zero =>
                have h0 : k₀ = 0 := Nat.eq_zero_of_le_zero ht0
                exact h0 ▸ hj_k0
              | succ t ih =>
                by_cases hteq : t + 1 = k₀
                · exact hteq ▸ hj_k0
                · have hm := ih (by omega) (by omega)
                  rw [h_next t, (seq t).pivot_basisSet]
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨(hnot_leave t (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).symm, hm⟩)
            exact hstay_fwd s hs_ge hs_lt.le
          have huj0 : u j = 0 := (seq s).reducedCost_eq_zero_of_mem c hj_in_s
          rw [huj0, zero_mul]
      · have hvj0 : v j = 0 := by
          dsimp [v, SimplexBasis.direction]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjr), zero_sub]
          have hsum : ∑ i : Fin m, (if (seq p).rows i = j then (seq p).dirVal r i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦
              ite_eq_right_iff.mpr fun h ↦
                absurd (((seq p).mem_basisSet_iff j).mpr ⟨i, h⟩) hjB
          simp [hsum]
        rw [hvj0, mul_zero]
  have huv_pos : 0 < u ⬝ᵥ v :=
    lt_of_lt_of_le hq_term_pos
      (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (mem_univ q))
  linarith

end BlandRule

end OptimizationDynamics.ConvexDuality
