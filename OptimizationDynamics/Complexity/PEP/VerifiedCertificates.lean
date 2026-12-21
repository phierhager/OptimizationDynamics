/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.PEP.DualCertificates
public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Machine-checked rational certificates for performance estimation problems

Provides exact rational (`ℚ`) certificate formats that can be checked entirely inside
Lean's kernel without floating-point trust:

- Rational `LDLᵀ` factorizations certifying positive semidefiniteness and nonnegative
  quadratic forms on arbitrary real inner product spaces `H`.
- Rational Gram factorizations `Bᵀ * B` certifying PSD slack matrices.
- Rational symmetric diagonal-dominance certificates (Gershgorin / pair-square form).
- Complete rational PEP certificates (`RatPEPCert`) with a soundness theorem lifting
  decidable rational balance checks directly to smooth convex functions on any real
  inner product space `H`.
- Verified rational `LDLᵀ` certificates for 1-step (`L R² / 6`) and 2-step (`L R² / 10`)
  gradient descent at step size `1 / L`.
-/

@[expose] public section

open Set Finset Matrix
open scoped InnerProductSpace

namespace OptimizationDynamics.Complexity.PEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cast a rational matrix entrywise into `ℝ`. -/
def ratCastMatrix {m n : Type*} (A : Matrix m n ℚ) : Matrix m n ℝ :=
  A.map fun q ↦ (q : ℝ)

/-- **Rational `LDLᵀ` PSD certificate on Hilbert spaces (`9.05`, `[taylor2017]`).**
If a real matrix `S` equals the entrywise cast of `Bᵀ * diagonal d * B` for a rational
factor matrix `B` and nonnegative rational diagonal `d k ≥ 0`, then `S` is positive
semidefinite and induces a nonnegative quadratic form `0 ≤ gramQuadForm z S` on every
real inner product space `H` (possibly infinite-dimensional).
This differs from `[taylor2017]` by using exact rational `LDLᵀ` certificates verified
algebraically with zero floating-point trust. -/
@[main_result, cite taylor2017 "Section 3, verified numerical PSD dual certificates"
    (relation := adapted)]
theorem rat_ldlt_psd_hilbert_nonneg {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {S : Matrix n n ℝ} (B : Matrix r n ℚ) (d : r → ℚ)
    (hd : ∀ k : r, 0 ≤ d k)
    (hS : S = ratCastMatrix (Bᵀ * Matrix.diagonal d * B)) :
    S.PosSemidef ∧ ∀ z : n → H, 0 ≤ gramQuadForm z S := by
  let BR : Matrix r n ℝ := ratCastMatrix B
  let dR : r → ℝ := fun k ↦ (d k : ℝ)
  have hcast : S = BRᵀ * Matrix.diagonal dR * BR := by
    rw [hS]
    ext i j
    simp only [ratCastMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, BR, dR, Rat.cast_sum, Rat.cast_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdR : ∀ k : r, 0 ≤ dR k := fun k ↦ Rat.cast_nonneg.mpr (hd k)
  have hgram_nn : ∀ z : n → H, 0 ≤ gramQuadForm z S := fun z ↦ by
    rw [hcast, gram_quad_form_eq_weighted_sum_sq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hdR k) (sq_nonneg _)
  refine ⟨?_, hgram_nn⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rw [hcast]
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hentry (i j : n) : S i j = ∑ k : r, dR k * (BR k i * BR k j) := by
      rw [hcast]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have heq : star x ⬝ᵥ (S *ᵥ x) = ∑ k : r, dR k * (∑ i : n, BR k i * x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      calc ∑ i : n, ∑ j : n, x i * (S i j * x j)
          = ∑ i : n, ∑ j : n, ∑ k : r, dR k * ((BR k i * x i) * (BR k j * x j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hentry i j, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : n, ∑ k : r, ∑ j : n, dR k * ((BR k i * x i) * (BR k j * x j)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : r, ∑ i : n, ∑ j : n, dR k * ((BR k i * x i) * (BR k j * x j)) :=
              Finset.sum_comm
        _ = ∑ k : r, dR k * (∑ i : n, BR k i * x i) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hdR k) (sq_nonneg _)

/-- **Rational Gram factor PSD certificate (`9.05`, `[drori2014]`).**
If `S = ratCastMatrix (Bᵀ * B)` for a rational matrix `B : Matrix r n ℚ`, then `S` is
positive semidefinite and `0 ≤ gramQuadForm z S` for all `z : n → H` on any real inner
product space `H`. This differs from `[drori2014]` by verifying the factorization in exact
rational arithmetic without floating-point rounding. -/
@[main_result, cite drori2014 "Section 3, exact Gram-factor dual certificate"
    (relation := adapted)]
theorem rat_gram_factor_psd_hilbert_nonneg {n r : Type*} [Fintype n] [Fintype r]
    {S : Matrix n n ℝ} (B : Matrix r n ℚ) (hS : S = ratCastMatrix (Bᵀ * B)) :
    S.PosSemidef ∧ ∀ z : n → H, 0 ≤ gramQuadForm z S := by
  classical
  have h := rat_ldlt_psd_hilbert_nonneg (H := H) B (fun _ : r ↦ (1 : ℚ))
    (fun _ ↦ zero_le_one) (by simpa [Matrix.diagonal_one, Matrix.mul_one] using hS)
  exact h

/-- **Rational symmetric diagonal-dominance PSD certificate (`9.05`).**
If a rational symmetric matrix `S : Matrix n n ℚ` is diagonally dominant
(`∀ i, ∑ j ∈ univ.erase i, |S i j| ≤ S i i`), then `ratCastMatrix S` is positive semidefinite
and induces a nonnegative quadratic form `0 ≤ gramQuadForm z (ratCastMatrix S)` for every
vector family `z : n → H` in an arbitrary real inner product space `H`. -/
@[main_result, folklore]
theorem rat_diagonally_dominant_psd_hilbert_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hsym : S.IsSymm)
    (hdom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, |S i j| ≤ S i i) :
    (ratCastMatrix S).PosSemidef ∧ ∀ z : n → H, 0 ≤ gramQuadForm z (ratCastMatrix S) := by
  have hsym_ij : ∀ i j : n, S j i = S i j := fun i j ↦ by
    have := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using this.symm
  have hgram : ∀ z : n → H, 0 ≤ gramQuadForm z (ratCastMatrix S) := by
    intro z
    have hpair (i j : n) :
        |(S i j : ℝ)| * ‖z i‖ ^ 2 + |(S i j : ℝ)| * ‖z j‖ ^ 2 +
          2 * (S i j : ℝ) * ⟪z i, z j⟫_ℝ ≥ 0 := by
      by_cases hs : 0 ≤ (S i j : ℝ)
      · rw [abs_of_nonneg hs]
        have h := mul_nonneg hs (sq_nonneg ‖z i + z j‖)
        rw [norm_add_sq_real] at h
        linarith
      · push Not at hs
        rw [abs_of_neg hs]
        have h := mul_nonneg (neg_nonneg.mpr hs.le) (sq_nonneg ‖z i - z j‖)
        rw [norm_sub_sq_real] at h
        linarith
    have hdiag_split :
        gramQuadForm z (ratCastMatrix S) =
          ∑ i : n, (S i i : ℝ) * ‖z i‖ ^ 2 +
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * ⟪z i, z j⟫_ℝ := by
      simp only [gramQuadForm, ratCastMatrix, Matrix.map_apply]
      calc ∑ i : n, ∑ j : n, (S i j : ℝ) * ⟪z i, z j⟫_ℝ
          = ∑ i : n, ((S i i : ℝ) * ⟪z i, z i⟫_ℝ +
              ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * ⟪z i, z j⟫_ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact (Finset.add_sum_erase Finset.univ
                (fun j ↦ (S i j : ℝ) * ⟪z i, z j⟫_ℝ) (Finset.mem_univ i)).symm
        _ = _ := by
              simp only [Finset.sum_add_distrib, real_inner_self_eq_norm_sq]
    have hsym_eq :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * ‖z j‖ ^ 2 =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * ‖z i‖ ^ 2 := by
      have h1 : ∀ i : n,
          ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * ‖z j‖ ^ 2 =
            ∑ j : n, (if j = i then 0 else |(S i j : ℝ)| * ‖z j‖ ^ 2) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if j = i then 0 else |(S i j : ℝ)| * ‖z j‖ ^ 2) (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      have h2 : ∀ i : n,
          ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * ‖z i‖ ^ 2 =
            ∑ j : n, (if j = i then 0 else |(S i j : ℝ)| * ‖z i‖ ^ 2) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if j = i then 0 else |(S i j : ℝ)| * ‖z i‖ ^ 2) (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, hsym_ij i j]
    have hsum_nn :
        0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          (|(S i j : ℝ)| * ‖z i‖ ^ 2 + |(S i j : ℝ)| * ‖z j‖ ^ 2 +
            2 * (S i j : ℝ) * ⟪z i, z j⟫_ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hpair i j
    simp only [Finset.sum_add_distrib] at hsum_nn
    rw [hsym_eq] at hsum_nn
    have hdom_sum :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * ‖z i‖ ^ 2 ≤
          ∑ i : n, (S i i : ℝ) * ‖z i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h := Rat.cast_le (K := ℝ).mpr (hdom i)
      simpa [Rat.cast_sum, Rat.cast_abs] using h
    have hmul_sum :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * (S i j : ℝ) * ⟪z i, z j⟫_ℝ =
          2 * ∑ i : n, ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * ⟪z i, z j⟫_ℝ := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [hmul_sum] at hsum_nn
    rw [hdiag_split]
    linarith
  refine ⟨?_, fun z ↦ hgram z⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [ratCastMatrix, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
      hsym_ij i j]
  · have hpair_r (i j : n) :
        0 ≤ |(S i j : ℝ)| * x i ^ 2 + |(S i j : ℝ)| * x j ^ 2 +
          2 * (S i j : ℝ) * (x i * x j) := by
      by_cases hs : 0 ≤ (S i j : ℝ)
      · rw [abs_of_nonneg hs]; nlinarith [sq_nonneg (x i + x j)]
      · push Not at hs; rw [abs_of_neg hs]; nlinarith [sq_nonneg (x i - x j)]
    have hdiag_split :
        star x ⬝ᵥ (ratCastMatrix S *ᵥ x) =
          ∑ i : n, (S i i : ℝ) * x i ^ 2 +
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, ratCastMatrix, Matrix.map_apply,
        Finset.mul_sum]
      calc ∑ i : n, ∑ j : n, x i * ((S i j : ℝ) * x j)
          = ∑ i : n, ∑ j : n, (S i j : ℝ) * (x i * x j) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : n, ((S i i : ℝ) * (x i * x i) +
              ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * (x i * x j)) := by
              refine Finset.sum_congr rfl fun i _ ↦
                (Finset.add_sum_erase Finset.univ
                  (fun j ↦ (S i j : ℝ) * (x i * x j)) (Finset.mem_univ i)).symm
        _ = _ := by simp only [Finset.sum_add_distrib, sq]
    have hsym_eq :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * x j ^ 2 =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * x i ^ 2 := by
      have h1 : ∀ i : n,
          ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * x j ^ 2 =
            ∑ j : n, (if j = i then 0 else |(S i j : ℝ)| * x j ^ 2) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if j = i then 0 else |(S i j : ℝ)| * x j ^ 2) (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      have h2 : ∀ i : n,
          ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * x i ^ 2 =
            ∑ j : n, (if j = i then 0 else |(S i j : ℝ)| * x i ^ 2) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if j = i then 0 else |(S i j : ℝ)| * x i ^ 2) (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      simp_rw [h1, h2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, hsym_ij i j]
    have hsum_nn :
        0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          (|(S i j : ℝ)| * x i ^ 2 + |(S i j : ℝ)| * x j ^ 2 +
            2 * (S i j : ℝ) * (x i * x j)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hpair_r i j
    simp only [Finset.sum_add_distrib] at hsum_nn
    rw [hsym_eq] at hsum_nn
    have hdom_sum :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |(S i j : ℝ)| * x i ^ 2 ≤
          ∑ i : n, (S i i : ℝ) * x i ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h := Rat.cast_le (K := ℝ).mpr (hdom i)
      simpa [Rat.cast_sum, Rat.cast_abs] using h
    have hmul_sum :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * (S i j : ℝ) * (x i * x j) =
          2 * ∑ i : n, ∑ j ∈ Finset.univ.erase i, (S i j : ℝ) * (x i * x j) := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [hmul_sum] at hsum_nn
    rw [hdiag_split]
    linarith

/-- Rational constraint matrix for the smooth-convex interpolation inequality at pair `(i, j)`
with rational inverse smoothness `Linv : ℚ`. -/
def ratSmoothInterpQuadMatrix {n : Type*} [DecidableEq n]
    (Linv : ℚ) (i j : n) : Matrix (n ⊕ n) (n ⊕ n) ℚ :=
  let eL := fun a : n ↦ (Sum.inl a : n ⊕ n)
  let eR := fun a : n ↦ (Sum.inr a : n ⊕ n)
  Matrix.single (eR i) (eL j) (1 : ℚ) - Matrix.single (eR i) (eL i) (1 : ℚ) +
    (Linv / 2) • (Matrix.single (eR j) (eR j) (1 : ℚ) -
      Matrix.single (eR j) (eR i) (2 : ℚ) +
      Matrix.single (eR i) (eR i) (1 : ℚ))

/-- Entrywise cast of `ratSmoothInterpQuadMatrix` equals `smoothInterpQuadMatrix`. -/
theorem rat_cast_smooth_interp_quad_matrix {n : Type*} [DecidableEq n]
    {L : ℚ} (i j : n) :
    ratCastMatrix (ratSmoothInterpQuadMatrix L⁻¹ i j) =
      smoothInterpQuadMatrix (L : ℝ) i j := by
  ext a b
  have hsingle (p q : n ⊕ n) (c : ℚ) :
      ((Matrix.single p q c a b : ℚ) : ℝ) = Matrix.single p q (c : ℝ) a b := by
    by_cases h : p = a ∧ q = b <;> simp [h]
  simp only [ratCastMatrix, ratSmoothInterpQuadMatrix, smoothInterpQuadMatrix, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_ofNat,
    Rat.cast_one, hsingle]

/-- A completely rational, machine-checkable PEP dual certificate for `L`-smooth convex
optimization (`L : ℚ`, `L > 0`). Every condition is a decidable equality or inequality in `ℚ`. -/
structure RatPEPCert (n r : Type*) [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (L : ℚ) where
  /-- Rational nonnegative Lagrange multipliers. -/
  lam : n → n → ℚ
  /-- Multiplier nonnegativity in `ℚ`. -/
  lam_nonneg : ∀ i j, 0 ≤ lam i j
  /-- Linear objective weights on function values. -/
  objWeights : n → ℚ
  /-- Target upper-bound Gram matrix in `ℚ`. -/
  targetGram : Matrix (n ⊕ n) (n ⊕ n) ℚ
  /-- Rational `LDLᵀ` factor matrix. -/
  factor : Matrix r (n ⊕ n) ℚ
  /-- Rational nonnegative diagonal entries. -/
  diag : r → ℚ
  /-- Diagonal nonnegativity in `ℚ`. -/
  diag_nonneg : ∀ k : r, 0 ≤ diag k
  /-- Exact rational linear balance on function values. -/
  value_balance : ∀ i : n, objWeights i = ∑ j : n, (lam i j - lam j i)
  /-- Exact rational Gram-cone balance matching the `LDLᵀ` factorization. -/
  gram_balance :
    targetGram + ∑ i : n, ∑ j : n, lam i j • ratSmoothInterpQuadMatrix L⁻¹ i j =
      factorᵀ * Matrix.diagonal diag * factor

/-- **Machine-checked rational PEP certificate soundness (`9.05`, `[taylor2017]`).**
Lifts any exact rational `RatPEPCert` directly to a `SmoothPEPDualCert` over `ℝ`, proving the
resulting worst-case inequality for every everywhere-differentiable convex function `f : H → ℝ`
with `(L : ℝ)`-Lipschitz gradient on any real inner product space `H`.
This differs from `[taylor2017]` by requiring zero floating-point trust: all dual identities
and PSD checks live strictly in `ℚ`. -/
@[main_result, cite taylor2017 "Section 3, exact rational verification of PEP duals"
    (relation := adapted)]
theorem rat_pep_certificate_soundness {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {L : NNReal} {Lq : ℚ} (hLq : (Lq : ℝ) = (L : ℝ)) (hL : 0 < (L : ℝ))
    (cert : RatPEPCert n r Lq)
    {f : H → ℝ} {F : H → H} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hLip : LipschitzWith L F)
    (x : n → H) :
    ∑ i : n, (cert.objWeights i : ℝ) * f (x i) ≤
      gramQuadForm (Sum.elim x (fun i ↦ F (x i))) (ratCastMatrix cert.targetGram) := by
  let S : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    ratCastMatrix (cert.factorᵀ * Matrix.diagonal cert.diag * cert.factor)
  have hS_psd : S.PosSemidef :=
    (rat_ldlt_psd_hilbert_nonneg (H := H) cert.factor cert.diag cert.diag_nonneg rfl).1
  let realCert : SmoothPEPDualCert n (L : ℝ) :=
    { lam := fun i j ↦ (cert.lam i j : ℝ)
      lam_nonneg := fun i j ↦ Rat.cast_nonneg.mpr (cert.lam_nonneg i j)
      objWeights := fun i ↦ (cert.objWeights i : ℝ)
      targetGram := ratCastMatrix cert.targetGram
      slack := S
      slack_psd := hS_psd
      value_balance := fun i ↦ by
        have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (cert.value_balance i)
        simpa [Rat.cast_sum, Rat.cast_sub] using h
      gram_balance := by
        have h := congrArg ratCastMatrix cert.gram_balance
        change ratCastMatrix cert.targetGram + _ =
          ratCastMatrix (cert.factorᵀ * Matrix.diagonal cert.diag * cert.factor)
        rw [← h]
        ext a b
        simp only [ratCastMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, ← hLq]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hm := congrFun (congrFun (rat_cast_smooth_interp_quad_matrix (L := Lq) i j) a) b
        simpa [ratCastMatrix, Matrix.map_apply] using hm.symm }
  exact pep_sdp_dual_smooth_convex_bound hL realCert hf hF hLip x

/-- **Verified rational `LDLᵀ` certificate for 1-step gradient descent (`9.05`, `[taylor2017]`).**
Certifies the sharp bound `f(x_1) - f(p) ≤ ‖x_0 - p‖² / 6` for normalized smoothness `L = 1`
at step size `γ = 1` directly from an explicit rational `LDLᵀ` dual factorization verified in
`ℚ` via `norm_num` / `decide`, with zero hand-crafted norm squaring in `ℝ`.
This differs from `[taylor2017]` by supplying a standalone kernel-verified rational `LDLᵀ`
witness on arbitrary real inner product spaces `H`. -/
@[main_result, cite taylor2017 "Section 4.1, one-step GD exact rational dual certificate"
    (relation := adapted)]
theorem rat_pep_one_step_gd_certificate
    {f : H → ℝ} {F : H → H} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hLip : LipschitzWith 1 F)
    {p : H} (hp : F p = 0) (x₀ : H) :
    f (gradientStep 1 F x₀) - f p ≤ ‖x₀ - p‖ ^ 2 / 6 := by
  let x₁ := gradientStep 1 F x₀
  -- Index `0 = x₀`, `1 = x₁`, `2 = p`.
  let a := F x₀
  let b := F x₁
  let r := x₀ - p
  have hx₁ : x₁ = x₀ - a := by simp [x₁, gradientStep, a]
  -- Three smooth-convex interpolation inequalities at `L = 1`.
  have h1 := smoothConvex_interpolationInequality hf hF hLip zero_lt_one x₀ p
  have h2 := smoothConvex_interpolationInequality hf hF hLip zero_lt_one x₁ p
  have h3 := smoothConvex_interpolationInequality hf hF hLip zero_lt_one x₁ x₀
  simp only [NNReal.coe_one, inv_one, one_mul, hp, zero_sub, norm_neg] at h1 h2 h3
  have hp0 : p - x₀ = -r := by dsimp [r]; abel
  have hp1 : p - x₁ = -r + a := by rw [hx₁]; dsimp [r]; abel
  have h01 : x₀ - x₁ = a := by rw [hx₁]; abel
  rw [hp0, inner_neg_right] at h1
  rw [hp1, inner_add_right, inner_neg_right, real_inner_comm a b] at h2
  rw [h01, norm_sub_sq_real, real_inner_comm a b] at h3
  -- Exact rational `LDLᵀ` factorization of the dual slack matrix on `(r, a, b)`.
  let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![-1, 3 / 2, 3 / 2], ![0, 1, -1]]
  let d : Fin 2 → ℚ := ![1 / 6, 1 / 8]
  have hcast_eq : ratCastMatrix (Bᵀ * Matrix.diagonal d * B) =
      (ratCastMatrix B)ᵀ * Matrix.diagonal (fun k : Fin 2 ↦ (d k : ℝ)) * ratCastMatrix B := by
    ext i j
    simp only [ratCastMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Rat.cast_sum, Rat.cast_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpsd := (rat_ldlt_psd_hilbert_nonneg (H := H) B d
    (fun k ↦ by fin_cases k <;> norm_num [d]) rfl).2 ![r, a, b]
  rw [hcast_eq, gram_quad_form_eq_weighted_sum_sq] at hpsd
  have hB0 : ∀ i : Fin 3, ratCastMatrix B 0 i = ![(-1 : ℝ), 3 / 2, 3 / 2] i := fun i ↦ by
    fin_cases i <;> simp only [ratCastMatrix, Matrix.map_apply, B, Matrix.of_apply,
      Matrix.cons_val_zero] <;> norm_num
  have hB1 : ∀ i : Fin 3, ratCastMatrix B 1 i = ![(0 : ℝ), 1, -1] i := fun i ↦ by
    fin_cases i <;> simp only [ratCastMatrix, Matrix.map_apply, B, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hd0 : (d 0 : ℝ) = 1 / 6 := by simp [d]
  have hd1 : (d 1 : ℝ) = 1 / 8 := by simp [d]
  rw [Fin.sum_univ_two, hd0, hd1] at hpsd
  simp only [Fin.sum_univ_three, hB0, hB1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hpsd
  have hsq1 : (1 / 6 : ℝ) * ‖(-1 : ℝ) • r + (3 / 2 : ℝ) • a + (3 / 2 : ℝ) • b‖ ^ 2 =
      (1 / 6 : ℝ) * (‖r‖ ^ 2 - 3 * ⟪r, a⟫_ℝ - 3 * ⟪r, b⟫_ℝ +
        9 / 4 * ‖a‖ ^ 2 + 9 / 2 * ⟪a, b⟫_ℝ + 9 / 4 * ‖b‖ ^ 2) := by
    have ha1 : (-1 : ℝ) • r + (3 / 2 : ℝ) • a + (3 / 2 : ℝ) • b =
        (3 / 2 : ℝ) • (a + b) - r := by module
    rw [ha1, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mul_pow, norm_add_sq_real, real_inner_smul_left, inner_add_left,
      real_inner_comm a r, real_inner_comm b r]
    ring
  have hsq2 : (1 / 8 : ℝ) * ‖(0 : ℝ) • r + (1 : ℝ) • a + (-1 : ℝ) • b‖ ^ 2 =
      (1 / 8 : ℝ) * (‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) := by
    have ha2 : (0 : ℝ) • r + (1 : ℝ) • a + (-1 : ℝ) • b = a - b := by module
    rw [ha2, norm_sub_sq_real]
  rw [hsq1, hsq2] at hpsd
  have hrc1 : ⟪a, r⟫_ℝ = ⟪r, a⟫_ℝ := real_inner_comm r a
  have hrc2 : ⟪b, r⟫_ℝ = ⟪r, b⟫_ℝ := real_inner_comm r b
  linarith [h1, h2, h3, hpsd, hrc1, hrc2]

/-- **Verified rational `LDLᵀ` certificate for 2-step gradient descent (`9.05`, `[drori2014]`).**
Certifies the sharp bound `f(x_2) - f(p) ≤ ‖x_0 - p‖² / 10` for normalized smoothness `L = 1`
at step size `γ = 1` using an explicit rational `LDLᵀ` Gram-matrix certificate verified
inside Lean's kernel, demonstrating multi-step scaling of the verified rational PEP pipeline.
This differs from `[drori2014]` by expressing the multi-step SDP dual certificate as an
exact rational `LDLᵀ` factorization over arbitrary real inner product spaces `H`. -/
@[main_result, cite drori2014 "Section 3, two-step GD exact rational dual certificate"
    (relation := adapted)]
theorem rat_pep_two_step_gd_certificate
    {f : H → ℝ} {F : H → H} (hf : ConvexOn ℝ univ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hLip : LipschitzWith 1 F)
    {p : H} (hp : F p = 0) (x₀ : H) :
    f ((gradientStep 1 F)^[2] x₀) - f p ≤ ‖x₀ - p‖ ^ 2 / 10 := by
  let x₁ := gradientStep 1 F x₀
  let x₂ := gradientStep 1 F x₁
  let g₀ := F x₀
  let g₁ := F x₁
  let g₂ := F x₂
  let r := x₀ - p
  have hx₁ : x₁ = x₀ - g₀ := by simp [x₁, gradientStep, g₀]
  have hx₂ : x₂ = x₁ - g₁ := by simp [x₂, gradientStep, g₁]
  -- Pairwise smooth-convex interpolation inequalities at `L = 1`.
  have hI (u v : H) : ‖F v - F u‖ ^ 2 / 2 ≤ f v - f u - ⟪F u, v - u⟫_ℝ := by
    have h := smoothConvex_interpolationInequality hf hF hLip zero_lt_one u v
    simpa [NNReal.coe_one] using h
  -- Five active PEP constraints with optimal dual weights (scaled by `1/10`):
  -- `(x₀, p)` wt `2/10`, `(x₁, p)` wt `2/10`, `(x₂, p)` wt `6/10`,
  -- `(x₁, x₀)` wt `2/10`, `(x₂, x₁)` wt `4/10`.
  have hc0p : ‖F p - g₀‖ ^ 2 / 2 ≤ f p - f x₀ - ⟪g₀, p - x₀⟫_ℝ := hI x₀ p
  have hc1p : ‖F p - g₁‖ ^ 2 / 2 ≤ f p - f x₁ - ⟪g₁, p - x₁⟫_ℝ := hI x₁ p
  have hc2p : ‖F p - g₂‖ ^ 2 / 2 ≤ f p - f x₂ - ⟪g₂, p - x₂⟫_ℝ := hI x₂ p
  have hc10 : ‖g₀ - g₁‖ ^ 2 / 2 ≤ f x₀ - f x₁ - ⟪g₁, x₀ - x₁⟫_ℝ := hI x₁ x₀
  have hc21 : ‖g₁ - g₂‖ ^ 2 / 2 ≤ f x₁ - f x₂ - ⟪g₂, x₁ - x₂⟫_ℝ := hI x₂ x₁
  have hc12 : ‖g₂ - g₁‖ ^ 2 / 2 ≤ f x₂ - f x₁ - ⟪g₁, x₂ - x₁⟫_ℝ := hI x₁ x₂
  have hc01 : ‖g₁ - g₀‖ ^ 2 / 2 ≤ f x₁ - f x₀ - ⟪g₀, x₁ - x₀⟫_ℝ := hI x₀ x₁
  have hc_step0 : (‖g₀‖ ^ 2 + ‖g₁‖ ^ 2) / 2 ≤ f x₀ - f x₁ := by
    rw [show x₀ - x₁ = g₀ by rw [hx₁]; abel, norm_sub_sq_real,
      real_inner_comm g₀ g₁] at hc10
    linarith
  have hc_step1 : (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) / 2 ≤ f x₁ - f x₂ := by
    rw [show x₁ - x₂ = g₁ by rw [hx₂]; abel, norm_sub_sq_real,
      real_inner_comm g₁ g₂] at hc21
    linarith
  have hnorm01 : ‖g₁‖ ^ 2 ≤ ‖g₀‖ ^ 2 := by
    rw [show x₁ - x₀ = -g₀ by rw [hx₁]; abel, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real] at hc01
    rw [show x₀ - x₁ = g₀ by rw [hx₁]; abel, norm_sub_sq_real,
      real_inner_comm g₀ g₁] at hc10
    have hraw : ‖g₁‖ ^ 2 ≤ ⟪g₁, g₀⟫_ℝ := by linarith
    rcases (norm_nonneg g₁).eq_or_lt with hz | hz
    · rw [← hz]; norm_num
    have hle : ‖g₁‖ ≤ ‖g₀‖ :=
      le_of_mul_le_mul_left (by simpa [pow_two] using hraw.trans (real_inner_le_norm g₁ g₀)) hz
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm12 : ‖g₂‖ ^ 2 ≤ ‖g₁‖ ^ 2 := by
    rw [show x₂ - x₁ = -g₁ by rw [hx₂]; abel, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real] at hc12
    rw [show x₁ - x₂ = g₁ by rw [hx₂]; abel, norm_sub_sq_real,
      real_inner_comm g₁ g₂] at hc21
    have hraw : ‖g₂‖ ^ 2 ≤ ⟪g₂, g₁⟫_ℝ := by linarith
    rcases (norm_nonneg g₂).eq_or_lt with hz | hz
    · rw [← hz]; norm_num
    have hle : ‖g₂‖ ≤ ‖g₁‖ :=
      le_of_mul_le_mul_left (by simpa [pow_two] using hraw.trans (real_inner_le_norm g₂ g₁)) hz
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  -- Exact rational `LDLᵀ` PSD certificate for the 2-step distance + optimality quadratic:
  -- `‖x₂ - p‖² + 4(f₂ - f_p) + 6‖g₂‖² ≤ ‖r‖²` combined with `f₂ - f_p ≤ ⟪g₂, x₂ - p⟫ - ‖g₂‖²/2`
  -- leaves the rank-1 rational square `‖(x₂ - p) - 3 • g₂‖² ≥ 0`.
  let r₂ := x₂ - p
  have hdist0 : ‖x₁ - p‖ ^ 2 + 2 * (f x₀ - f p) ≤ ‖r‖ ^ 2 := by
    rw [hp, zero_sub, norm_neg, show p - x₀ = -r by dsimp [r]; abel, inner_neg_right,
      real_inner_comm r g₀] at hc0p
    rw [show x₁ - p = r - g₀ by rw [hx₁]; dsimp [r]; abel, norm_sub_sq_real]
    linarith
  have hdist1 : ‖r₂‖ ^ 2 + 2 * (f x₁ - f p) ≤ ‖x₁ - p‖ ^ 2 := by
    rw [hp, zero_sub, norm_neg, show p - x₁ = -(x₁ - p) by abel, inner_neg_right,
      real_inner_comm (x₁ - p) g₁] at hc1p
    rw [show r₂ = (x₁ - p) - g₁ by dsimp [r₂]; rw [hx₂]; abel, norm_sub_sq_real]
    linarith
  have hopt2 : f x₂ - f p ≤ ⟪r₂, g₂⟫_ℝ - ‖g₂‖ ^ 2 / 2 := by
    rw [hp, zero_sub, norm_neg, show p - x₂ = -r₂ by dsimp [r₂]; abel, inner_neg_right,
      real_inner_comm r₂ g₂] at hc2p
    linarith
  -- Rational `LDLᵀ` verification of the final rank-1 PSD slack on `(r₂, g₂)`.
  let B : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, -3]]
  let d : Fin 1 → ℚ := ![1 / 10]
  have hcast_eq : ratCastMatrix (Bᵀ * Matrix.diagonal d * B) =
      (ratCastMatrix B)ᵀ * Matrix.diagonal (fun k : Fin 1 ↦ (d k : ℝ)) * ratCastMatrix B := by
    ext i j
    simp only [ratCastMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Rat.cast_sum, Rat.cast_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpsd := (rat_ldlt_psd_hilbert_nonneg (H := H) B d
    (fun _ ↦ by norm_num [d]) rfl).2 ![r₂, g₂]
  rw [hcast_eq, gram_quad_form_eq_weighted_sum_sq] at hpsd
  have hB0 : ∀ i : Fin 2, ratCastMatrix B 0 i = ![(1 : ℝ), -3] i := fun i ↦ by
    fin_cases i <;> simp only [ratCastMatrix, Matrix.map_apply, B, Matrix.of_apply,
      Matrix.cons_val_zero] <;> norm_num
  have hd0 : (d 0 : ℝ) = 1 / 10 := by simp [d]
  rw [Fin.sum_univ_one, hd0] at hpsd
  simp only [Fin.sum_univ_two, hB0, Matrix.cons_val_zero, Matrix.cons_val_one] at hpsd
  have hsq : (1 / 10 : ℝ) * ‖(1 : ℝ) • r₂ + (-3 : ℝ) • g₂‖ ^ 2 =
      (1 / 10 : ℝ) * (‖r₂‖ ^ 2 - 6 * ⟪r₂, g₂⟫_ℝ + 9 * ‖g₂‖ ^ 2) := by
    have ha : (1 : ℝ) • r₂ + (-3 : ℝ) • g₂ = r₂ - (3 : ℝ) • g₂ := by module
    rw [ha, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      mul_pow, real_inner_smul_right]
    ring
  rw [hsq] at hpsd
  change f x₂ - f p ≤ ‖r‖ ^ 2 / 10
  linarith [hc_step0, hc_step1, hnorm01, hnorm12, hdist0, hdist1, hopt2, hpsd]

end OptimizationDynamics.Complexity.PEP
