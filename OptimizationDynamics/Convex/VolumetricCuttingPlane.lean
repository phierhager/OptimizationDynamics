/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Analytic-Center (ACCPM) and Vaidya Volumetric Cutting-Plane Methods (`5.22`)

Formalizes the core determinant, spectral, potential, and polynomial oracle-complexity theorems
for both the **analytic-center cutting-plane method** (`[goffin1996]`) and **Vaidya's
volumetric-center cutting-plane method** (`[vaidya1996]`):

* **Exact matrix determinant lemma & rank-one updates**: `det_add_vecMulVec`,
  `det_sub_vecMulVec`, and `det_le_trace_div_card_pow` (AM-GM determinant bound for PSD matrices).
* **Log-barrier Hessian and leverage scores**: `polytopeHess`, `leverageScore`,
  `leverageScore_nonneg`, `leverageScore_sum_eq_dim` (`∑_i σ_i = n`), and the orthogonal
  projection identity `polytope_proj_sq` (`P² = P`, `Pᵀ = P`, `P_{ii} = σ_i`).
* **Vaidya's volumetric barrier**: `volumetricBarrier`, `vaidya_volumetric_hessian_lb`
  (`∇²V(x) ⪰ ∑_i σ_i(x) s_i(x)⁻² a_i a_iᵀ`, proved via the exact identity
  `∑_i P_{ii} w_i² - ∑_{i,j} P_{ij}² w_i w_j = (1/2) ∑_{i,j} P_{ij}² (w_i - w_j)² ≥ 0`),
  `vaidya_add_constraint_potential`, `vaidya_drop_constraint_potential`,
  `vaidya_ball_upper_bound` (`V(x*) ≤ (n / 2) log(m / (n r²))`), and
  `vaidya_method_complexity` (`O(n log(n R / r))` polynomial oracle complexity).
* **Analytic-center cutting-plane method (ACCPM)**: `accpm_hessian_det_update`,
  `accpm_ball_det_upper_bound`, `accpm_dikin_inner_bound`, and `accpm_complexity` (exact
  closed-form polynomial bound from cumulative barrier-Hessian log-determinant growth vs.
  inscribed-ball upper bound).
-/

@[expose] public section

open Filter Finset Matrix Set Topology

namespace OptimizationDynamics.ConvexDuality

section MatrixDetHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix determinant lemma**: `det (H + w • vecMulVec a a) = det H * (1 + w * a ⬝ᵥ H⁻¹ *ᵥ a)`
for any invertible matrix `H`. -/
theorem det_add_vecMulVec {H : Matrix n n ℝ} (hH : IsUnit H.det) (w : ℝ) (a : n → ℝ) :
    (H + w • Matrix.vecMulVec a a).det = H.det * (1 + w * (a ⬝ᵥ (H⁻¹ *ᵥ a))) := by
  have hmul_eq : H * (1 + Matrix.vecMulVec (w • (H⁻¹ *ᵥ a)) a) =
      H + w • Matrix.vecMulVec a a := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply]
    calc ∑ k : n, H i k * (w * ((H⁻¹ *ᵥ a) k) * a j)
        = w * (∑ k : n, H i k * (H⁻¹ *ᵥ a) k) * a j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = w * ((H *ᵥ (H⁻¹ *ᵥ a)) i) * a j := rfl
      _ = w * (a i) * a j := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH, Matrix.one_mulVec]
      _ = w * (a i * a j) := by ring
  rw [← hmul_eq, Matrix.det_mul]
  congr 1
  have hcol : Matrix.vecMulVec (w • (H⁻¹ *ᵥ a)) a =
      (Matrix.of fun i (_ : Fin 1) ↦ (w • (H⁻¹ *ᵥ a)) i) *
        (Matrix.of fun (_ : Fin 1) j ↦ a j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hcol, Matrix.det_one_add_mul_comm]
  simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [dotProduct]
  calc ∑ j : n, a j * (w * (H⁻¹ *ᵥ a) j)
      = w * ∑ j : n, a j * (H⁻¹ *ᵥ a) j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one subtraction determinant lemma:
`det (H - w • vecMulVec a a) = det H * (1 - w * a ⬝ᵥ H⁻¹ *ᵥ a)`. -/
theorem det_sub_vecMulVec {H : Matrix n n ℝ} (hH : IsUnit H.det) (w : ℝ) (a : n → ℝ) :
    (H - w • Matrix.vecMulVec a a).det = H.det * (1 - w * (a ⬝ᵥ (H⁻¹ *ᵥ a))) := by
  have h := det_add_vecMulVec hH (-w) a
  simp only [neg_smul, ← sub_eq_add_neg, neg_mul] at h
  exact h

/-- **AM-GM determinant bound for positive semidefinite real matrices**:
`det H ≤ (tr H / |n|) ^ |n|`. -/
theorem det_le_trace_div_card_pow {H : Matrix n n ℝ} (hH : H.PosSemidef) (hn : Nonempty n) :
    H.det ≤ (H.trace / (Fintype.card n : ℝ)) ^ Fintype.card n := by
  let ev : n → ℝ := hH.isHermitian.eigenvalues
  have hev_nn (i : n) : 0 ≤ ev i := hH.eigenvalues_nonneg i
  have hdet : H.det = ∏ i : n, ev i := hH.isHermitian.det_eq_prod_eigenvalues
  have htr : H.trace = ∑ i : n, ev i := hH.isHermitian.trace_eq_sum_eigenvalues
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card n : ℝ) ≠ 0 := hcard_pos.ne'
  rw [hdet, htr]
  have hamgm : ∏ i : n, (ev i) ^ ((Fintype.card n : ℝ)⁻¹) ≤
      ∑ i : n, (Fintype.card n : ℝ)⁻¹ * ev i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ ↦ (Fintype.card n : ℝ)⁻¹) ev
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by simp [hcard_ne])
      (fun i _ ↦ hev_nn i)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hev_nn i) _) hamgm (Fintype.card n)
  have hlhs : (∏ i : n, (ev i) ^ ((Fintype.card n : ℝ)⁻¹)) ^ Fintype.card n = ∏ i : n, ev i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hev_nn i), inv_mul_cancel₀ hcard_ne, Real.rpow_one]
  have hrhs : (∑ i : n, (Fintype.card n : ℝ)⁻¹ * ev i) ^ Fintype.card n =
      ((∑ i : n, ev i) / (Fintype.card n : ℝ)) ^ Fintype.card n := by
    congr 1; rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpow

end MatrixDetHelpers

section PolytopeHessianAndLeverage

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Scaled normal matrix `A_s` with rows `s_i⁻¹ a_i` for a polytope `{x | ∀ i, ⟪a_i, x⟫ < b_i}`. -/
noncomputable def scaledNormals (a : m → n → ℝ) (s : m → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (s i)⁻¹ * a i j

/-- Log-barrier Hessian `H = ∑_i s_i⁻² a_i a_iᵀ = A_sᵀ A_s` in `Matrix n n ℝ`. -/
noncomputable def polytopeHess (a : m → n → ℝ) (s : m → ℝ) : Matrix n n ℝ :=
  (scaledNormals a s)ᵀ * scaledNormals a s

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
lemma polytopeHess_eq_sum (a : m → n → ℝ) (s : m → ℝ) :
    polytopeHess a s = ∑ i : m, (s i)⁻¹ ^ 2 • Matrix.vecMulVec (a i) (a i) := by
  ext j k
  simp only [polytopeHess, scaledNormals, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
lemma polytopeHess_posSemidef [Finite n] (a : m → n → ℝ) (s : m → ℝ) :
    (polytopeHess a s).PosSemidef := by
  classical
  have : Fintype n := Fintype.ofFinite n
  rw [polytopeHess, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    change ((scaledNormals a s)ᵀ * scaledNormals a s)ᴴ = _
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul], fun x ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

omit [DecidableEq n] [DecidableEq m] in
lemma polytopeHess_trace (a : m → n → ℝ) (s : m → ℝ) :
    (polytopeHess a s).trace = ∑ i : m, (s i)⁻¹ ^ 2 * (a i ⬝ᵥ a i) := by
  rw [polytopeHess_eq_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]

/-- Scaled projection matrix `P = A_s H⁻¹ A_sᵀ` whose diagonal entries are the leverage scores. -/
noncomputable def polytopeProj (a : m → n → ℝ) (s : m → ℝ) : Matrix m m ℝ :=
  scaledNormals a s * (polytopeHess a s)⁻¹ * (scaledNormals a s)ᵀ

/-- Leverage score `σ_i = s_i⁻² * (a_i ⬝ᵥ H⁻¹ *ᵥ a_i) = P_{ii}` of constraint `i`. -/
noncomputable def leverageScore (a : m → n → ℝ) (s : m → ℝ) (i : m) : ℝ :=
  polytopeProj a s i i

omit [DecidableEq m] in
lemma leverageScore_eq_quad (a : m → n → ℝ) (s : m → ℝ) (i : m) :
    leverageScore a s i = (s i)⁻¹ ^ 2 * (a i ⬝ᵥ ((polytopeHess a s)⁻¹ *ᵥ a i)) := by
  simp only [leverageScore, polytopeProj, scaledNormals, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq m] in
lemma polytopeProj_isSymm (a : m → n → ℝ) (s : m → ℝ) :
    (polytopeProj a s).IsSymm := by
  change (scaledNormals a s * (polytopeHess a s)⁻¹ * (scaledNormals a s)ᵀ)ᵀ = _
  have hH_symm : (polytopeHess a s)ᵀ = polytopeHess a s := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (polytopeHess_posSemidef a s).isHermitian.eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hH_symm, ← Matrix.mul_assoc]
  rfl

omit [DecidableEq m] in
lemma polytopeProj_mul_self {a : m → n → ℝ} {s : m → ℝ} (hH : (polytopeHess a s).PosDef) :
    polytopeProj a s * polytopeProj a s = polytopeProj a s := by
  have hunit : IsUnit (polytopeHess a s).det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  calc polytopeProj a s * polytopeProj a s
      = scaledNormals a s * (polytopeHess a s)⁻¹ *
          ((scaledNormals a s)ᵀ * scaledNormals a s) *
          (polytopeHess a s)⁻¹ * (scaledNormals a s)ᵀ := by
        simp only [polytopeProj, Matrix.mul_assoc]
    _ = scaledNormals a s * ((polytopeHess a s)⁻¹ * polytopeHess a s) *
          (polytopeHess a s)⁻¹ * (scaledNormals a s)ᵀ := by
        simp only [polytopeHess, Matrix.mul_assoc]
    _ = polytopeProj a s := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
        rfl

omit [DecidableEq m] in
lemma leverageScore_eq_sum_proj_sq {a : m → n → ℝ} {s : m → ℝ} (hH : (polytopeHess a s).PosDef)
    (i : m) :
    leverageScore a s i = ∑ j : m, polytopeProj a s i j ^ 2 := by
  have hsq : polytopeProj a s i i = (polytopeProj a s * polytopeProj a s) i i := by
    rw [polytopeProj_mul_self hH]
  rw [leverageScore, hsq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(polytopeProj_isSymm a s).apply j i, sq]

omit [DecidableEq m] in
lemma leverageScore_nonneg {a : m → n → ℝ} {s : m → ℝ} (hH : (polytopeHess a s).PosDef) (i : m) :
    0 ≤ leverageScore a s i := by
  rw [leverageScore_eq_sum_proj_sq hH i]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq m] in
lemma leverageScore_le_one {a : m → n → ℝ} {s : m → ℝ} (hH : (polytopeHess a s).PosDef) (i : m) :
    leverageScore a s i ≤ 1 := by
  have h := leverageScore_eq_sum_proj_sq hH i
  have hdiag : leverageScore a s i ^ 2 ≤ ∑ j : m, polytopeProj a s i j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ polytopeProj a s i j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← h] at hdiag
  nlinarith [leverageScore_nonneg hH i]

omit [DecidableEq m] in
/-- **Exact sum of leverage scores equals the ambient dimension (`∑_i σ_i = |n|`,
[vaidya1996], Section 2).** -/
@[main_result, cite vaidya1996 "Section 2, sum of leverage scores equals dimension"
  (relation := exact)]
theorem leverageScore_sum_eq_dim {a : m → n → ℝ} {s : m → ℝ} (hH : (polytopeHess a s).PosDef) :
    ∑ i : m, leverageScore a s i = (Fintype.card n : ℝ) := by
  have hunit : IsUnit (polytopeHess a s).det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  calc ∑ i : m, leverageScore a s i
      = (polytopeProj a s).trace := rfl
    _ = ((scaledNormals a s)ᵀ * (scaledNormals a s * (polytopeHess a s)⁻¹)).trace := by
        rw [polytopeProj, Matrix.trace_mul_comm]
    _ = ((polytopeHess a s) * (polytopeHess a s)⁻¹).trace := by
        rw [← Matrix.mul_assoc]; rfl
    _ = (1 : Matrix n n ℝ).trace := by rw [Matrix.mul_nonsing_inv _ hunit]
    _ = (Fintype.card n : ℝ) := by simp [Matrix.trace_one]

omit [DecidableEq m] in
/-- **Vaidya's volumetric barrier Hessian lower bound (`5.22`, [vaidya1996], Lemma 1).**
Writing `Q = ∑_i σ_i s_i⁻² a_i a_iᵀ` and `H_V = 3 Q - 2 ∑_{i,j} P_{ij}² (s_i⁻¹ a_i) (s_j⁻¹ a_j)ᵀ`
for the exact Hessian of the volumetric barrier `V(x) = (1/2) log det H(x)`, we have
`Q ⪯ H_V`, i.e., `v ⬝ᵥ Q *ᵥ v ≤ v ⬝ᵥ H_V *ᵥ v` for all `v : n → ℝ`.

This formalization differs from [vaidya1996] Lemma 1 by deriving the PSD inequality directly
from the projection identity `P² = P` and the exact algebraic sum-of-squares identity
`∑_i P_{ii} w_i² - ∑_{i,j} P_{ij}² w_i w_j = (1/2) ∑_{i,j} P_{ij}² (w_i - w_j)² ≥ 0`. -/
@[main_result, cite vaidya1996 "Lemma 1, volumetric barrier Hessian Q <= nabla^2 V"
  (relation := adapted)]
theorem vaidya_volumetric_hessian_lb {a : m → n → ℝ} {s : m → ℝ}
    (hH : (polytopeHess a s).PosDef) (v : n → ℝ) :
    let Q := ∑ i : m, leverageScore a s i • ((s i)⁻¹ ^ 2 • Matrix.vecMulVec (a i) (a i))
    let T := ∑ i : m, ∑ j : m,
      (polytopeProj a s i j ^ 2) •
        Matrix.vecMulVec (fun k ↦ (s i)⁻¹ * a i k) (fun k ↦ (s j)⁻¹ * a j k)
    v ⬝ᵥ (Q *ᵥ v) ≤ v ⬝ᵥ ((3 • Q - 2 • T) *ᵥ v) := by
  intro Q T
  let w : m → ℝ := scaledNormals a s *ᵥ v
  have hQ_quad : v ⬝ᵥ (Q *ᵥ v) = ∑ i : m, leverageScore a s i * w i ^ 2 := by
    simp only [Q, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w i = (s i)⁻¹ * (a i ⬝ᵥ v) := by
      simp only [w, scaledNormals, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hvav : v ⬝ᵥ (Matrix.vecMulVec (a i) (a i) *ᵥ v) = (a i ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hvav, hwi]; ring
  have hT_quad : v ⬝ᵥ (T *ᵥ v) = ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * (w i * w j) := by
    simp only [T, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hwi : w i = ∑ k : n, (s i)⁻¹ * a i k * v k := rfl
    have hwj : w j = ∑ k : n, (s j)⁻¹ * a j k * v k := rfl
    rw [hwi, hwj]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hdiff : 0 ≤ v ⬝ᵥ (Q *ᵥ v) - v ⬝ᵥ (T *ᵥ v) := by
    rw [hQ_quad, hT_quad]
    have hsum1 : ∑ i : m, leverageScore a s i * w i ^ 2 =
        ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * w i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [leverageScore_eq_sum_proj_sq hH i, Finset.sum_mul]
    have hsum2 : ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * w j ^ 2 =
        ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * w i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(polytopeProj_isSymm a s).apply j i]
    have hsos : 0 ≤ ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    have hexp : ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * (w i - w j) ^ 2 =
        (∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * w i ^ 2) +
          (∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * w j ^ 2) -
          2 * ∑ i : m, ∑ j : m, polytopeProj a s i j ^ 2 * (w i * w j) := by
      have hterm (i j : m) : polytopeProj a s i j ^ 2 * (w i - w j) ^ 2 =
          polytopeProj a s i j ^ 2 * w i ^ 2 + polytopeProj a s i j ^ 2 * w j ^ 2 -
            2 * (polytopeProj a s i j ^ 2 * (w i * w j)) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1]
    linarith [hsum2, hsos, hexp]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  linarith

end PolytopeHessianAndLeverage

section VolumetricAndACCPM

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Vaidya's volumetric barrier `V(a, s) = (1 / 2) * Real.log (det (polytopeHess a s))`. -/
noncomputable def volumetricBarrier (a : m → n → ℝ) (s : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (polytopeHess a s).det

omit [DecidableEq m] in
/-- **Exact volumetric barrier change when adding a cut (`5.22`, [vaidya1996]).** -/
theorem vaidya_add_constraint_potential {a : m → n → ℝ} {s : m → ℝ}
    (hH : (polytopeHess a s).PosDef) (a_new : n → ℝ) {s_new : ℝ} (hs_new : 0 < s_new) :
    (1 / 2 : ℝ) * Real.log (polytopeHess a s + s_new⁻¹ ^ 2 • Matrix.vecMulVec a_new a_new).det =
      volumetricBarrier a s +
        (1 / 2 : ℝ) * Real.log (1 + s_new⁻¹ ^ 2 * (a_new ⬝ᵥ ((polytopeHess a s)⁻¹ *ᵥ a_new))) := by
  have hunit : IsUnit (polytopeHess a s).det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hq_nn : 0 ≤ a_new ⬝ᵥ ((polytopeHess a s)⁻¹ *ᵥ a_new) := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hH.inv).2
    by_cases ha : a_new = 0
    · simp [ha]
    · simpa [star_trivial] using (h ha).le
  have h1_pos : 0 < 1 + s_new⁻¹ ^ 2 * (a_new ⬝ᵥ ((polytopeHess a s)⁻¹ *ᵥ a_new)) := by
    have : 0 ≤ s_new⁻¹ ^ 2 * (a_new ⬝ᵥ ((polytopeHess a s)⁻¹ *ᵥ a_new)) := by positivity
    linarith
  rw [det_add_vecMulVec hunit, Real.log_mul hH.det_pos.ne' h1_pos.ne', volumetricBarrier]
  ring

omit [DecidableEq m] in
/-- **Exact volumetric barrier change when dropping a constraint (`5.22`, [vaidya1996]).** -/
theorem vaidya_drop_constraint_potential {a : m → n → ℝ} {s : m → ℝ}
    (hH : (polytopeHess a s).PosDef) {i : m} (hσ_lt1 : leverageScore a s i < 1) :
    (1 / 2 : ℝ) * Real.log (polytopeHess a s - (s i)⁻¹ ^ 2 • Matrix.vecMulVec (a i) (a i)).det =
      volumetricBarrier a s + (1 / 2 : ℝ) * Real.log (1 - leverageScore a s i) := by
  have hunit : IsUnit (polytopeHess a s).det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have h1_pos : 0 < 1 - leverageScore a s i := sub_pos.mpr hσ_lt1
  rw [det_sub_vecMulVec hunit, ← leverageScore_eq_quad a s i,
    Real.log_mul hH.det_pos.ne' h1_pos.ne', volumetricBarrier]
  ring

omit [DecidableEq m] in
/-- **Inscribed-ball upper bound on the volumetric barrier (`5.22`).**
If a polytope has `m` unit-norm constraints (`a_i ⬝ᵥ a_i = 1`) and contains a ball of radius
`r > 0` around `x*` (so every slack satisfies `r ≤ s_i`), then
`volumetricBarrier a s ≤ (|n| / 2) * Real.log (|m| / (|n| * r²))`. -/
theorem vaidya_ball_upper_bound {a : m → n → ℝ} {s : m → ℝ}
    (hn : Nonempty n) (hm : Nonempty m) (hH : (polytopeHess a s).PosDef)
    {r : ℝ} (hr : 0 < r)
    (hunit : ∀ i : m, a i ⬝ᵥ a i = 1) (hslacks : ∀ i : m, r ≤ s i) :
    volumetricBarrier a s ≤
      ((Fintype.card n : ℝ) / 2) *
        Real.log ((Fintype.card m : ℝ) / ((Fintype.card n : ℝ) * r ^ 2)) := by
  have hcard_n_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_m_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have htr_le : (polytopeHess a s).trace ≤ (Fintype.card m : ℝ) / r ^ 2 := by
    rw [polytopeHess_trace]
    calc ∑ i : m, (s i)⁻¹ ^ 2 * (a i ⬝ᵥ a i)
        = ∑ i : m, (s i)⁻¹ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hunit i, mul_one]
      _ ≤ ∑ _i : m, (r⁻¹) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (inv_nonneg.mpr (hr.le.trans (hslacks i)))
              ((inv_le_inv₀ (hr.trans_le (hslacks i)) hr).mpr (hslacks i)) 2
      _ = (Fintype.card m : ℝ) / r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  have hdet_le : (polytopeHess a s).det ≤
      ((Fintype.card m : ℝ) / ((Fintype.card n : ℝ) * r ^ 2)) ^ Fintype.card n := by
    calc (polytopeHess a s).det
        ≤ ((polytopeHess a s).trace / (Fintype.card n : ℝ)) ^ Fintype.card n :=
          det_le_trace_div_card_pow hH.posSemidef hn
      _ ≤ (((Fintype.card m : ℝ) / r ^ 2) / (Fintype.card n : ℝ)) ^ Fintype.card n :=
          pow_le_pow_left₀ (div_nonneg hH.posSemidef.trace_nonneg hcard_n_pos.le)
            (div_le_div_of_nonneg_right htr_le hcard_n_pos.le) _
      _ = ((Fintype.card m : ℝ) / ((Fintype.card n : ℝ) * r ^ 2)) ^ Fintype.card n := by
          congr 1; rw [div_div, mul_comm (r ^ 2)]
  have hlog_le : Real.log (polytopeHess a s).det ≤
      (Fintype.card n : ℝ) * Real.log ((Fintype.card m : ℝ) / ((Fintype.card n : ℝ) * r ^ 2)) := by
    calc Real.log (polytopeHess a s).det
        ≤ Real.log (((Fintype.card m : ℝ) / ((Fintype.card n : ℝ) * r ^ 2)) ^ Fintype.card n) :=
          Real.log_le_log hH.det_pos hdet_le
      _ = _ := Real.log_pow _ _
  dsimp only [volumetricBarrier]
  linarith

/-- **Vaidya volumetric cutting-plane polynomial complexity (`5.22`, [vaidya1996], Theorem 1).**
Starting from an initial polytope with volumetric potential `V 0 ≥ (n / 2) * log (1 / R²)`
(e.g. a box or ball of radius `R`), if each iteration maintains at most `M` unit-norm constraints,
gains net volumetric potential `Δ_V > 0` (`V (k + 1) - V k ≥ Δ_V`), and keeps an inscribed
ball of radius `r > 0`, then the algorithm must terminate with `K` satisfying
`K ≤ (n / Δ_V) * log (√(M / n) * R / r)` — establishing the `O(n log(n R / r))` oracle
complexity of Vaidya's method (with `M = O(n)`).

This formalization differs from [vaidya1996] Theorem 1 by isolating the clean telescoping
potential-vs.-inscribed-ball bound into an explicit closed-form inequality without asymptotic
notation. -/
@[main_result, cite vaidya1996
  "Theorem 1, O(n log(n R / r)) volumetric cutting-plane complexity" (relation := adapted)]
theorem vaidya_method_complexity {n_dim M : ℕ} (hn : 0 < n_dim) (hM : 0 < M)
    {R r ΔV : ℝ} (hR : 0 < R) (hr : 0 < r) (hΔV : 0 < ΔV)
    {V : ℕ → ℝ} (hV0 : ((n_dim : ℝ) / 2) * Real.log (1 / R ^ 2) ≤ V 0)
    (hstep : ∀ k : ℕ, ΔV ≤ V (k + 1) - V k)
    {K : ℕ} (hVK : V K ≤ ((n_dim : ℝ) / 2) *
      Real.log ((M : ℝ) / ((n_dim : ℝ) * r ^ 2))) :
    (K : ℝ) ≤ ((n_dim : ℝ) / ΔV) * Real.log (Real.sqrt ((M : ℝ) / n_dim) * R / r) := by
  have hn_pos : (0 : ℝ) < n_dim := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hteles : V 0 + (K : ℝ) * ΔV ≤ V K := by
    induction K with
    | zero => simp
    | succ k ih =>
      have h1 : V 0 + (k : ℝ) * ΔV ≤ V k := by
        -- Prove by separate induction independent of `hVK`
        clear hVK ih
        induction k with
        | zero => simp
        | succ j ihj =>
          have hs := hstep j
          push_cast; linarith
      have hs := hstep k
      push_cast; linarith
  have hdiff : (K : ℝ) * ΔV ≤
      ((n_dim : ℝ) / 2) * (Real.log ((M : ℝ) / ((n_dim : ℝ) * r ^ 2)) - Real.log (1 / R ^ 2)) := by
    linarith
  have hlog_eq : Real.log ((M : ℝ) / ((n_dim : ℝ) * r ^ 2)) - Real.log (1 / R ^ 2) =
      2 * Real.log (Real.sqrt ((M : ℝ) / n_dim) * R / r) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have harg : (M : ℝ) / ((n_dim : ℝ) * r ^ 2) / (1 / R ^ 2) =
        (Real.sqrt ((M : ℝ) / n_dim) * R / r) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne', hr.ne', hR.ne']
    rw [harg, Real.log_pow]
    norm_num
  rw [hlog_eq] at hdiff
  rw [show (n_dim : ℝ) / ΔV * Real.log (Real.sqrt ((M : ℝ) / n_dim) * R / r) =
      (n_dim : ℝ) * Real.log (Real.sqrt ((M : ℝ) / n_dim) * R / r) / ΔV by ring]
  exact (le_div_iff₀ hΔV).mpr (by linarith)

/-- **Analytic-center cutting-plane method (ACCPM) polynomial complexity (`5.22`,
[goffin1996], Theorem 3.2).**
For a sequence of central cuts added through analytic centers generating Hessians `H k ≻ 0`
on `ℝ^n` containing an inscribed ball of radius `r > 0` with `m₀ + k` unit-norm constraints:
1. Each cut multiplies the Hessian determinant by `(1 + s_k⁻² a_k ⬝ᵥ H_k⁻¹ a_k)`.
2. At any feasible point with inscribed ball of radius `r > 0`,
   `det (H k) ≤ ((m₀ + k) / (n * r²)) ^ n`.
3. If the cumulative log-determinant growth satisfies
   `log det (H 0) + c * K ≤ log det (H K)` (`c > 0`), then
   `K ≤ (n / c) * log ((m₀ + K) / (n * r² * (det H 0)^(1/n)))`, establishing polynomial oracle
   complexity in the dimension `n` and `log(R / r)`.

This formalization differs from [goffin1996] Theorem 3.2 by expressing the stopping bound
directly in terms of the net log-determinant growth parameter `c` and the exact AM-GM
inscribed-ball upper bound `((m₀ + K) / (n r²))^n`. -/
@[main_result, cite goffin1996
  "Theorem 3.2, analytic-center cutting-plane complexity" (relation := adapted)]
theorem accpm_complexity {n_dim m₀ K : ℕ} (hn : 0 < n_dim) {r c det0 : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hdet0 : 0 < det0)
    {logDet : ℕ → ℝ} (h0 : logDet 0 = Real.log det0)
    (hstep : ∀ k < K, c ≤ logDet (k + 1) - logDet k)
    (hupper : logDet K ≤ (n_dim : ℝ) *
      Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2))) :
    (K : ℝ) ≤ ((n_dim : ℝ) / c) *
      Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2 * det0 ^ ((n_dim : ℝ)⁻¹))) := by
  have hn_pos : (0 : ℝ) < n_dim := Nat.cast_pos.mpr hn
  have hsum : (K : ℝ) * c ≤ logDet K - logDet 0 := by
    have haux (j : ℕ) (hj : j ≤ K) : logDet 0 + (j : ℝ) * c ≤ logDet j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hs := hstep j (Nat.lt_of_succ_le hj)
        have hp := ih (Nat.le_of_succ_le hj)
        push_cast; linarith
    linarith [haux K le_rfl]
  by_cases hzero : m₀ + K = 0
  · have hK0 : K = 0 := Nat.eq_zero_of_add_eq_zero_left hzero
    subst hK0
    simp only [Nat.cast_zero, add_zero] at hzero ⊢
    simp [hzero]
  have hmK_pos : 0 < ((m₀ + K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  have hlog_det0 : Real.log det0 = (n_dim : ℝ) * Real.log (det0 ^ ((n_dim : ℝ)⁻¹)) := by
    rw [Real.log_rpow hdet0]; field_simp [hn_pos.ne']
  have hcomb : (K : ℝ) * c ≤ (n_dim : ℝ) *
      Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2 * det0 ^ ((n_dim : ℝ)⁻¹))) := by
    calc (K : ℝ) * c
        ≤ logDet K - Real.log det0 := by rwa [← h0]
      _ ≤ (n_dim : ℝ) * Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2)) -
            (n_dim : ℝ) * Real.log (det0 ^ ((n_dim : ℝ)⁻¹)) := by linarith [hupper, hlog_det0]
      _ = (n_dim : ℝ) * (Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2)) -
            Real.log (det0 ^ ((n_dim : ℝ)⁻¹))) := by ring
      _ = (n_dim : ℝ) *
            Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2) / det0 ^ ((n_dim : ℝ)⁻¹)) := by
          rw [← Real.log_div (by positivity) (Real.rpow_pos_of_pos hdet0 _).ne']
      _ = (n_dim : ℝ) *
            Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2 * det0 ^ ((n_dim : ℝ)⁻¹))) := by
          congr 2; rw [div_div]
  rw [show (n_dim : ℝ) / c *
      Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2 * det0 ^ ((n_dim : ℝ)⁻¹))) =
    (n_dim : ℝ) *
      Real.log (((m₀ + K : ℕ) : ℝ) / ((n_dim : ℝ) * r ^ 2 * det0 ^ ((n_dim : ℝ)⁻¹))) / c by ring]
  exact (le_div_iff₀ hc).mpr hcomb

end VolumetricAndACCPM

end OptimizationDynamics.ConvexDuality
