/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.InfiniteConicDuality
public import OptimizationDynamics.Convex.SecondOrderCone
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Complex Hermitian SDP, infinite-dimensional operator PSD cones, and Jordan SOCP (`5.03`, `5.04`)

Generalizes finite-dimensional real SDP (`Semidefinite.lean`) and Slater-qualified SOCP
(`SecondOrderCone.lean`) to maximal Hilbert and Banach generality:

* **Complex Hermitian SDP (`5.03`)**: `HermMatrix n` (real Hilbert space of `n × n` complex
  Hermitian matrices under `⟪A, B⟫_ℝ = (A * B).trace.re`), `hermPSDCone n`, self-duality
  (`isSelfDualCone_hermPSDCone`), interior characterization (`mem_interior_hermPSDCone_iff`),
  complementary slackness (`herm_psd_complementary_slackness`), and strong duality under primal
  Slater (`herm_sdp_strong_duality_of_primalSlater`).
* **Infinite-dimensional self-adjoint operator PSD cones (`5.03`)**: `SelfAdjointOp H` (real
  Banach space of bounded self-adjoint operators on an arbitrary real Hilbert space `H`),
  `operatorPSDCone H` (closed convex pointed cone), Loewner strict-positivity interior witness
  (`mem_interior_operatorPSDCone_of_coercive`), and Banach-space operator SDP strong duality under
  algebraic-interior qualification (`operator_sdp_strong_duality_of_core`).
* **Infinite-dimensional Hilbert SOCP & Jordan algebra (`5.04`)**:
  `hilbert_socp_strong_duality_of_core` and `hilbert_socp_ineq_strong_duality_of_core` under
  algebraic-interior qualification on arbitrary real Hilbert/Banach spaces, plus the complete
  spin-factor Euclidean Jordan algebra on `WithLp 2 (ℝ × H)` (`socMul`, `socUnit`, Jordan identity
  `socMul_jordan`, square characterization `mem_secondOrderCone_iff_exists_sq`, orthogonal spectral
  decomposition `soc_spectral_decomposition`, and full complementary slackness equivalence
  `soc_inner_eq_zero_iff_socMul_eq_zero`).
-/

@[expose] public section

open Filter Finset Matrix Set Topology OptimizationDynamics.ConvexAnalysis
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace OptimizationDynamics.ConvexDuality

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

private lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

section HermMatrixSpace

variable {n : Type*}

/-- The real vector space of `n × n` complex Hermitian matrices, endowed with the real Frobenius
inner product `⟪A, B⟫_ℝ = ∑ i j, (star (A i j) * B i j).re = (A * B).trace.re`. -/
@[ext]
structure HermMatrix (n : Type*) where
  /-- Underlying complex square matrix. -/
  val : Matrix n n ℂ
  /-- Hermiticity witness `valᴴ = val`. -/
  herm : val.IsHermitian

namespace HermMatrix

instance : Zero (HermMatrix n) :=
  ⟨⟨0, Matrix.isHermitian_zero⟩⟩

instance : Add (HermMatrix n) :=
  ⟨fun A B ↦ ⟨A.val + B.val, A.herm.add B.herm⟩⟩

instance : Neg (HermMatrix n) :=
  ⟨fun A ↦ ⟨-A.val, A.herm.neg⟩⟩

instance : Sub (HermMatrix n) :=
  ⟨fun A B ↦ ⟨A.val - B.val, A.herm.sub B.herm⟩⟩

instance : SMul ℕ (HermMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by
    change (k • A.val)ᴴ = k • A.val
    rw [Matrix.conjTranspose_nsmul, A.herm.eq]⟩⟩

instance : SMul ℤ (HermMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by
    change (k • A.val)ᴴ = k • A.val
    rw [Matrix.conjTranspose_zsmul, A.herm.eq]⟩⟩

noncomputable instance : SMul ℝ (HermMatrix n) :=
  ⟨fun r A ↦ ⟨r • A.val, A.herm.smul (IsSelfAdjoint.all r)⟩⟩

@[simp] theorem zero_val : (0 : HermMatrix n).val = 0 := rfl
@[simp] theorem add_val (A B : HermMatrix n) : (A + B).val = A.val + B.val := rfl
@[simp] theorem neg_val (A : HermMatrix n) : (-A).val = -A.val := rfl
@[simp] theorem sub_val (A B : HermMatrix n) : (A - B).val = A.val - B.val := rfl
@[simp] theorem smul_val (r : ℝ) (A : HermMatrix n) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (HermMatrix n) where
  add_assoc A B C := HermMatrix.ext (add_assoc A.val B.val C.val)
  zero_add A := HermMatrix.ext (zero_add A.val)
  add_zero A := HermMatrix.ext (add_zero A.val)
  nsmul := (· • ·)
  nsmul_zero A := HermMatrix.ext (zero_smul ℕ A.val)
  nsmul_succ k A := HermMatrix.ext (succ_nsmul A.val k)
  neg_add_cancel A := HermMatrix.ext (neg_add_cancel A.val)
  zsmul := (· • ·)
  zsmul_zero' A := HermMatrix.ext (zero_smul ℤ A.val)
  zsmul_succ' k A := HermMatrix.ext (SubNegMonoid.zsmul_succ' k A.val)
  zsmul_neg' k A := HermMatrix.ext (SubNegMonoid.zsmul_neg' k A.val)
  add_comm A B := HermMatrix.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := HermMatrix.ext (sub_eq_add_neg A.val B.val)

noncomputable instance : Module ℝ (HermMatrix n) where
  one_smul A := HermMatrix.ext (one_smul ℝ A.val)
  mul_smul r s A := HermMatrix.ext (mul_smul r s A.val)
  smul_zero r := HermMatrix.ext (smul_zero r)
  smul_add r A B := HermMatrix.ext (smul_add r A.val B.val)
  add_smul r s A := HermMatrix.ext (add_smul r s A.val)
  zero_smul A := HermMatrix.ext (zero_smul ℝ A.val)

section Normed

variable [Fintype n]

@[instance_reducible]
noncomputable instance frobCore : InnerProductSpace.Core ℝ (HermMatrix n) where
  inner A B := ∑ i : n, ∑ j : n, (star (A.val i j) * B.val i j).re
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : (star (B.val i j) * A.val i j).re =
        (star (star (B.val i j) * A.val i j)).re :=
      (Complex.conj_re _).symm
    rw [hconj, star_mul, star_star]
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rw [star_mul_self_re]
    exact sq_nonneg _
  definite A hA := by
    ext i j
    have hnn (a b : n) : 0 ≤ (star (A.val a b) * A.val a b).re := by
      rw [star_mul_self_re]; exact sq_nonneg _
    have hi : ∑ j' : n, (star (A.val i j') * A.val i j').re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn i' j').mp hA i (Finset.mem_univ i)
    have hij : (star (A.val i j) * A.val i j).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn i j').mp hi j (Finset.mem_univ j)
    rw [star_mul_self_re] at hij
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  add_left A B C := by
    simp only [add_val, Matrix.add_apply, star_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
  smul_left A B r := by
    simp only [smul_val, Matrix.smul_apply, starRingEnd_apply, star_trivial,
      Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star ((r : ℂ) * A.val i j) = (r : ℂ) * star (A.val i j) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hconj, mul_assoc, Complex.re_ofReal_mul]

noncomputable instance : NormedAddCommGroup (HermMatrix n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (HermMatrix n) :=
  InnerProductSpace.ofCore _

theorem inner_def (A B : HermMatrix n) :
    ⟪A, B⟫_ℝ = ∑ i : n, ∑ j : n, (star (A.val i j) * B.val i j).re :=
  rfl

theorem inner_eq_trace_re (A B : HermMatrix n) :
    ⟪A, B⟫_ℝ = (A.val * B.val).trace.re := by
  rw [inner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : star (A.val i j) = A.val j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq j) i
  have hB : star (B.val i j) = B.val j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun B.herm.eq j) i
  have hA' : star (A.val j i) = A.val i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq i) j
  rw [hA]
  calc (A.val j i * B.val i j).re
      = (star (A.val j i * B.val i j)).re := (Complex.conj_re _).symm
    _ = (star (B.val i j) * star (A.val j i)).re := by rw [star_mul]
    _ = (A.val i j * B.val j i).re := by rw [hB, hA', mul_comm]

theorem norm_sq_eq_sum (A : HermMatrix n) :
    ‖A‖ ^ 2 = ∑ i : n, ∑ j : n, ‖A.val i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ star_mul_self_re _

/-- Rank-1 complex Hermitian outer product `x xᴴ`. -/
def rankOne (x : n → ℂ) : HermMatrix n :=
  ⟨Matrix.of fun i j ↦ x i * star (x j), by
    ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]⟩

theorem inner_rankOne (x : n → ℂ) (A : HermMatrix n) :
    ⟪rankOne x, A⟫_ℝ = (star x ⬝ᵥ (A.val *ᵥ x)).re := by
  rw [inner_def, dotProduct]
  simp only [rankOne, Matrix.of_apply, Matrix.mulVec, dotProduct, star_mul, star_star,
    Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hA : star (A.val j i) = A.val i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq i) j
  calc (x j * star (x i) * A.val i j).re
      = (star (x j * star (x i) * A.val i j)).re := (Complex.conj_re _).symm
    _ = (star (A.val i j) * (x i * star (x j))).re := by simp [star_mul]
    _ = (star (x j) * (A.val j i * x i)).re := by
        have hA' : star (A.val i j) = A.val j i := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq j) i
        rw [hA']; congr 1; ring

end Normed

instance [Finite n] : FiniteDimensional ℝ (HermMatrix n) := by
  let _ := Fintype.ofFinite n
  let ι : HermMatrix n →ₗ[ℝ] (n → n → ℂ) :=
    { toFun := HermMatrix.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective ι fun _ _ h ↦ HermMatrix.ext h

noncomputable instance [Fintype n] : CompleteSpace (HermMatrix n) :=
  FiniteDimensional.complete ℝ (HermMatrix n)

end HermMatrix

end HermMatrixSpace

section HermPSDCone

variable (n : Type*) [Fintype n]

/-- The complex Hermitian positive semidefinite cone in `HermMatrix n`. -/
noncomputable def hermPSDCone : ProperCone ℝ (HermMatrix n) where
  carrier := {A | A.val.PosSemidef}
  zero_mem' := Matrix.PosSemidef.zero
  add_mem' hx hy := hx.add hy
  smul_mem' r _ hx := hx.smul r.2
  isClosed' := by
    have heq : {A : HermMatrix n | A.val.PosSemidef} =
        ⋂ x : n → ℂ, {A : HermMatrix n | 0 ≤ (star x ⬝ᵥ (A.val *ᵥ x)).re} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨_, h⟩ x
        exact (Complex.le_def.mp (h x)).1
      · intro h
        refine ⟨A.herm, fun x ↦ ?_⟩
        rw [Complex.le_def]
        refine ⟨h x, ?_⟩
        have hconj : star (star x ⬝ᵥ (A.val *ᵥ x)) = star x ⬝ᵥ (A.val *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : star (A.val j i) = A.val i j := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq i) j
          rw [hij]; ring
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at him ⊢
        linarith
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    let φ : HermMatrix n →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ (star x ⬝ᵥ (A.val *ᵥ x)).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
    exact LinearMap.continuous_of_finiteDimensional φ

variable {n}

@[simp]
theorem mem_hermPSDCone_iff {A : HermMatrix n} :
    A ∈ hermPSDCone n ↔ A.val.PosSemidef :=
  Iff.rfl

/-- **Self-duality of the complex Hermitian positive semidefinite cone (`5.03`).**

This formalization differs from [boyd2004] Example 2.24 by working over complex Hermitian
matrices equipped with the real Frobenius inner product `⟪A, B⟫_ℝ = (A * B).trace.re`. -/
@[main_result, cite boyd2004 "Example 2.24, self-duality of Hermitian PSD cone"
  (relation := adapted)]
theorem isSelfDualCone_hermPSDCone : IsSelfDualCone (hermPSDCone n) := by
  classical
  ext B
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual]
  constructor
  · intro hB
    rw [mem_hermPSDCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨B.herm, fun x ↦ ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [← HermMatrix.inner_rankOne x B]
      refine hB (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(HermMatrix.rankOne x).herm, fun y ↦ ?_⟩)
      have hy : star y ⬝ᵥ ((HermMatrix.rankOne x).val *ᵥ y) =
          star (star x ⬝ᵥ y) * (star x ⬝ᵥ y) := by
        simp only [HermMatrix.rankOne, dotProduct, Matrix.mulVec, Matrix.of_apply,
          star_sum, star_mul, star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hy, Complex.le_def]
      exact ⟨by rw [star_mul_self_re]; exact sq_nonneg _,
        by rw [Complex.zero_im, star_mul_self_im]⟩
    · have hconj : star (star x ⬝ᵥ (B.val *ᵥ x)) = star x ⬝ᵥ (B.val *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : star (B.val j i) = B.val i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun B.herm.eq i) j
        rw [hij]; ring
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at him ⊢
      linarith
  · intro hB A hA
    rw [mem_hermPSDCone_iff] at hA hB
    rw [HermMatrix.inner_eq_trace_re]
    let R := CFC.sqrt B.val
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B.val)
    have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
    have hRR : Rᴴ * R = B.val := by rw [hR_herm, ← sq, CFC.sq_sqrt B.val]
    have hcycle : (A.val * B.val).trace = (R * A.val * Rᴴ).trace := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A.val * Rᴴ) R, Matrix.mul_assoc]
    rw [hcycle]
    exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same R).trace_nonneg).1

/-- **Complex Hermitian PSD complementary slackness (`5.03`).**
If `A, B ∈ hermPSDCone n` satisfy `⟪A, B⟫_ℝ = 0`, then `A.val * B.val = 0`.

This lemma differs from [vandenberghe1996] Section 3 by proving cone-level complex matrix
orthogonality `A * B = 0` directly from `⟪A, B⟫_ℝ = 0` independently of primal-dual feasibility. -/
@[main_result, cite vandenberghe1996 "Section 3, Hermitian SDP complementary slackness"
  (relation := adapted)]
theorem herm_psd_complementary_slackness {A B : HermMatrix n}
    (hA : A ∈ hermPSDCone n) (hB : B ∈ hermPSDCone n) (h0 : ⟪A, B⟫_ℝ = 0) :
    A.val * B.val = 0 := by
  classical
  rw [mem_hermPSDCone_iff] at hA hB
  rw [HermMatrix.inner_eq_trace_re] at h0
  let Q := CFC.sqrt A.val
  let R := CFC.sqrt B.val
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A.val)
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B.val)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hQQ : Qᴴ * Q = A.val := by rw [hQ_herm, ← sq, CFC.sq_sqrt A.val]
  have hRR : Rᴴ * R = B.val := by rw [hR_herm, ← sq, CFC.sq_sqrt B.val]
  have hRAR_psd : (R * A.val * Rᴴ).PosSemidef := hA.mul_mul_conjTranspose_same R
  have hRAR_tr : (R * A.val * Rᴴ).trace = 0 := by
    have hcycle : (A.val * B.val).trace = (R * A.val * Rᴴ).trace := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A.val * Rᴴ) R, Matrix.mul_assoc]
    have hre : (R * A.val * Rᴴ).trace.re = 0 := by rw [← hcycle]; exact h0
    have him : (R * A.val * Rᴴ).trace.im = 0 :=
      (Complex.le_def.mp hRAR_psd.trace_nonneg).2.symm
    exact Complex.ext hre him
  have hRAR : R * A.val * Rᴴ = 0 := hRAR_psd.trace_eq_zero_iff.mp hRAR_tr
  let M : Matrix n n ℂ := Q * Rᴴ
  have hMM : Mᴴ * M = 0 := by
    have heq : Mᴴ * M = R * A.val * Rᴴ := by
      simp only [M]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        Matrix.mul_assoc R Qᴴ Q, hQQ]
    rw [heq, hRAR]
  have hM : M = 0 := by
    ext i j
    have hdiag : (Mᴴ * M) j j = 0 := by rw [hMM]; rfl
    have hsum : ∑ k : n, ‖M k j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.zero_re] at hre
      rw [← hre]
      exact Finset.sum_congr rfl fun k _ ↦ (star_mul_self_re (M k j)).symm
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖M k j‖).mp
      hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  calc A.val * B.val
      = Q * (Q * Rᴴ) * R := by
        rw [← hQQ, ← hRR, hQ_herm, hR_herm]; simp only [Matrix.mul_assoc]
    _ = Q * M * R := rfl
    _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]

/-- **Interior of the complex Hermitian PSD cone (`5.03`).** -/
@[main_result, folklore]
theorem mem_interior_hermPSDCone_iff {A : HermMatrix n} :
    A ∈ interior (hermPSDCone n : Set (HermMatrix n)) ↔ A.val.PosDef := by
  classical
  constructor
  · intro hA
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hA
    obtain ⟨ε, hε, hball⟩ := hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨A.herm, fun x hx ↦ ?_⟩
    have hxn_pos : 0 < ∑ i : n, ‖x i‖ ^ 2 := by
      have ⟨i, hi⟩ : ∃ i : n, x i ≠ 0 := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
        (Finset.single_le_sum (f := fun j : n ↦ ‖x j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    let r : ℝ := ε / (2 * Real.sqrt (Fintype.card n : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    let I : HermMatrix n := ⟨1, Matrix.isHermitian_one⟩
    have hdist : dist (A - r • I) A < ε := by
      rw [dist_eq_norm, show A - r • I - A = -(r • I) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hr_pos.le]
      have hI_sq : ‖I‖ ^ 2 = (Fintype.card n : ℝ) := by
        rw [HermMatrix.norm_sq_eq_sum]
        have hrow (i : n) : ∑ j : n, ‖(1 : Matrix n n ℂ) i j‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change ∑ i : n, ∑ j : n, ‖(1 : Matrix n n ℂ) i j‖ ^ 2 = (Fintype.card n : ℝ)
        simp [hrow]
      have hI_le : ‖I‖ ≤ Real.sqrt (Fintype.card n : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg I), hI_sq]
      calc r * ‖I‖
          ≤ r * Real.sqrt (Fintype.card n : ℝ) := mul_le_mul_of_nonneg_left hI_le hr_pos.le
        _ < r * (2 * Real.sqrt (Fintype.card n : ℝ) + 1) := by
            gcongr; linarith [Real.sqrt_nonneg (Fintype.card n : ℝ)]
        _ = ε := by dsimp [r]; field_simp
    have hpsd := mem_hermPSDCone_iff.mp (hball hdist)
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    have hge_re : 0 ≤ (star x ⬝ᵥ ((A - r • I).val *ᵥ x)).re := (Complex.le_def.mp hge).1
    have hval : (star x ⬝ᵥ ((A - r • I).val *ᵥ x)).re =
        (star x ⬝ᵥ (A.val *ᵥ x)).re - r * ∑ i : n, ‖x i‖ ^ 2 := by
      simp only [HermMatrix.sub_val, HermMatrix.smul_val, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, Complex.sub_re, Complex.real_smul,
        Complex.re_ofReal_mul, I, Matrix.one_mulVec]
      congr 2
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ star_mul_self_re (x i)
    rw [hval] at hge_re
    rw [Complex.lt_def]
    refine ⟨by rw [Complex.zero_re]; nlinarith, ?_⟩
    have hconj : star (star x ⬝ᵥ (A.val *ᵥ x)) = star x ⬝ᵥ (A.val *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (A.val j i) = A.val i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.herm.eq i) j
      rw [hij]; ring
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at him ⊢
    linarith
  · intro hA
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    by_cases hn : Nonempty n
    · let ev : n → ℝ := hA.isHermitian.eigenvalues
      have hev_pos (i : n) : 0 < ev i := hA.eigenvalues_pos i
      let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
      have hμ_pos : 0 < μ := by
        rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hev_pos i
      refine ⟨μ, hμ_pos, fun B hB ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hB
      change B.val.PosSemidef
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨B.herm, fun x ↦ ?_⟩
      have hquad_A : μ * (∑ i : n, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ (A.val *ᵥ x)).re := by
        let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
        let y : n → ℂ := Uᴴ *ᵥ x
        have hspec : A.val = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
          have hs := hA.isHermitian.spectral_theorem
          simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using hs
        have hy_norm : ∑ i : n, ‖y i‖ ^ 2 = ∑ i : n, ‖x i‖ ^ 2 := by
          have h1 : star y ⬝ᵥ y = star x ⬝ᵥ x := by
            simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
            have hUU' : U * Uᴴ = 1 := by
              simpa [U, Matrix.star_eq_conjTranspose] using
                Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
            rw [hUU', Matrix.vecMul_one]
          have hre := congrArg Complex.re h1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
          calc ∑ i : n, ‖y i‖ ^ 2
              = ∑ i : n, (star (y i) * y i).re :=
                Finset.sum_congr rfl fun i _ ↦ (star_mul_self_re (y i)).symm
            _ = ∑ i : n, (star (x i) * x i).re := hre
            _ = ∑ i : n, ‖x i‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ star_mul_self_re (x i)
        have hA_eq : star x ⬝ᵥ (A.val *ᵥ x) =
            ∑ i : n, (ev i : ℂ) * (star (y i) * y i) := by
          rw [hspec]
          calc star x ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ) *ᵥ x)
              = star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ y) := by
                simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_vecMul]
            _ = ∑ i : n, (ev i : ℂ) * (star (y i) * y i) := by
                simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hA_eq, Complex.re_sum, ← hy_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Complex.re_ofReal_mul, star_mul_self_re]
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)
      have hquad_diff : |(star x ⬝ᵥ ((B - A).val *ᵥ x)).re| ≤
          ‖B - A‖ * ∑ i : n, ‖x i‖ ^ 2 := by
        rw [← HermMatrix.inner_rankOne x (B - A)]
        calc |⟪HermMatrix.rankOne x, B - A⟫_ℝ|
            ≤ ‖HermMatrix.rankOne x‖ * ‖B - A‖ := abs_real_inner_le_norm _ _
          _ = ‖B - A‖ * ∑ i : n, ‖x i‖ ^ 2 := by
              rw [mul_comm]
              congr 1
              have hsq : ‖HermMatrix.rankOne x‖ ^ 2 = (∑ i : n, ‖x i‖ ^ 2) ^ 2 := by
                rw [HermMatrix.norm_sq_eq_sum]
                simp only [HermMatrix.rankOne, Matrix.of_apply, norm_mul, norm_star, mul_pow]
                rw [sq, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
              exact (sq_eq_sq₀ (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsq
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · have hsplit : (star x ⬝ᵥ (B.val *ᵥ x)).re =
            (star x ⬝ᵥ (A.val *ᵥ x)).re + (star x ⬝ᵥ ((B - A).val *ᵥ x)).re := by
          simp [HermMatrix.sub_val, Matrix.sub_mulVec, dotProduct_sub]
        have hlo : -(‖B - A‖ * ∑ i : n, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ ((B - A).val *ᵥ x)).re :=
          (abs_le.mp hquad_diff).1
        have hxn_nn : 0 ≤ ∑ i : n, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Complex.zero_re]; nlinarith
      · have hconj : star (star x ⬝ᵥ (B.val *ᵥ x)) = star x ⬝ᵥ (B.val *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : star (B.val j i) = B.val i j := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun B.herm.eq i) j
          rw [hij]; ring
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at him ⊢
        linarith
    · rw [not_nonempty_iff] at hn
      refine ⟨1, one_pos, fun B _ ↦ ?_⟩
      change B.val.PosSemidef
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨B.herm, fun x ↦ by simp [dotProduct]⟩

/-- **Strong duality and dual attainment for complex Hermitian SDP under primal Slater (`5.03`).**
Works for `min { ⟪C, X⟫_ℝ | X ⪰ 0, 𝒜 X = b }` over any finite-dimensional real Hilbert space `Y`.

This formalization differs from [vandenberghe1996] Section 4.1 by formulating the linear map
over an arbitrary real Hilbert space `Y` via the Riesz representation and deriving dual
attainment from the Banach algebraic-interior theorem. -/
@[main_result, cite vandenberghe1996
  "Section 4.1, complex Hermitian SDP strong duality under Slater" (relation := adapted)]
theorem herm_sdp_strong_duality_of_primalSlater
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (𝒜 : HermMatrix n →L[ℝ] Y) (b : Y) (C : HermMatrix n)
    (hsurj : Function.Surjective 𝒜)
    (hSlater : ∃ X₀ : HermMatrix n, X₀.val.PosDef ∧ 𝒜 X₀ = b)
    (hfinite : ∃ p : ℝ, ∀ X : HermMatrix n, X.val.PosSemidef → 𝒜 X = b → p ≤ ⟪C, X⟫_ℝ) :
    ∃ y : Y, C - 𝒜.adjoint y ∈ hermPSDCone n ∧
      (⨆ y' ∈ {y' : Y | C - 𝒜.adjoint y' ∈ hermPSDCone n}, (⟪y', b⟫_ℝ : EReal)) =
        (⟪y, b⟫_ℝ : EReal) ∧
      (⨅ X ∈ {X : HermMatrix n | X.val.PosSemidef ∧ 𝒜 X = b}, (⟪C, X⟫_ℝ : EReal)) =
        (⟪y, b⟫_ℝ : EReal) := by
  have hsd := isSelfDualCone_hermPSDCone (n := n)
  obtain ⟨X₀, hX₀_pd, hX₀_eq⟩ := hSlater
  have hX₀_int : X₀ ∈ interior (hermPSDCone n : Set (HermMatrix n)) :=
    mem_interior_hermPSDCone_iff.mpr hX₀_pd
  have hcore :
      IsAlgebraicInterior ((fun X ↦ 𝒜 X - b) '' (hermPSDCone n : Set (HermMatrix n))) 0 := by
    refine ⟨⟨X₀, mem_hermPSDCone_iff.mpr hX₀_pd.posSemidef, by simp [hX₀_eq]⟩, fun v ↦ ?_⟩
    obtain ⟨u, hu⟩ := hsurj v
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hX₀_int
    obtain ⟨ε, hε, hball⟩ := hX₀_int
    let δ : ℝ := ε / (‖u‖ + 1)
    refine ⟨δ, by positivity, ?_⟩
    have hmem : X₀ + δ • u ∈ hermPSDCone n := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ)]
      calc δ * ‖u‖ < δ * (‖u‖ + 1) := by gcongr; linarith
        _ = ε := by dsimp [δ]; field_simp)
    refine ⟨X₀ + δ • u, hmem, ?_⟩
    simp [map_add, map_smul, hX₀_eq, hu]
  obtain ⟨p, hp⟩ := hfinite
  set pval : EReal := ⨅ X ∈ {X : HermMatrix n | X.val.PosSemidef ∧ 𝒜 X = b}, (⟪C, X⟫_ℝ : EReal)
  have hne_top : pval ≠ ⊤ := by
    have hle : pval ≤ (⟪C, X₀⟫_ℝ : EReal) :=
      biInf_le (fun X ↦ (⟪C, X⟫_ℝ : EReal)) ⟨hX₀_pd.posSemidef, hX₀_eq⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hne_bot : pval ≠ ⊥ := by
    have hge : (p : EReal) ≤ pval :=
      le_iInf₂ fun X hX ↦ EReal.coe_le_coe_iff.mpr (hp X hX.1 hX.2)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  set pr : ℝ := pval.toReal
  have hpval_eq : pval = (pr : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have hp_le (X : HermMatrix n) (hX : IsBanachConicPrimalFeasible (hermPSDCone n) 𝒜 b X) :
      pr ≤ (innerSL ℝ C) X := by
    have hle : pval ≤ (⟪C, X⟫_ℝ : EReal) :=
      biInf_le (fun X ↦ (⟪C, X⟫_ℝ : EReal)) ⟨hX.1, hX.2⟩
    rw [hpval_eq] at hle
    exact EReal.coe_le_coe_iff.mp hle
  obtain ⟨ystar, hystar_feas, hystar_ge⟩ := banach_conic_strong_duality_of_core
    (hermPSDCone n).isClosed (hermPSDCone n).convex (hermPSDCone n).zero_mem
    (fun X hX t ht ↦ (hermPSDCone n).smul_mem hX ht) 𝒜 b (innerSL ℝ C)
    ⟨mem_hermPSDCone_iff.mpr hX₀_pd.posSemidef, hX₀_eq⟩ hcore hp_le
  let y : Y := (InnerProductSpace.toDual ℝ Y).symm ystar
  have hystar_apply (v : Y) : ystar v = ⟪y, v⟫_ℝ := by simp [y]
  have hy_cone : C - 𝒜.adjoint y ∈ hermPSDCone n := by
    have hmem : C - 𝒜.adjoint y ∈ ProperCone.innerDual (hermPSDCone n : Set (HermMatrix n)) := by
      rw [ProperCone.mem_innerDual]
      intro X hX
      have h0 := hystar_feas X hX
      change 0 ≤ ⟪C, X⟫_ℝ - ystar (𝒜 X) at h0
      rw [hystar_apply, show ⟪y, 𝒜 X⟫_ℝ = ⟪𝒜.adjoint y, X⟫_ℝ from
        (ContinuousLinearMap.adjoint_inner_left 𝒜 X y).symm] at h0
      rw [real_inner_comm (C - 𝒜.adjoint y) X, inner_sub_left]
      exact h0
    rwa [hsd] at hmem
  have hweak_all (y' : Y) (hy' : C - 𝒜.adjoint y' ∈ hermPSDCone n) : ⟪y', b⟫_ℝ ≤ pr := by
    have hle : (⟪y', b⟫_ℝ : EReal) ≤ pval := by
      refine le_iInf₂ fun X hX ↦ EReal.coe_le_coe_iff.mpr ?_
      have hdual_mem : C - 𝒜.adjoint y' ∈
          ProperCone.innerDual (hermPSDCone n : Set (HermMatrix n)) := by rwa [hsd]
      have h0 := ProperCone.mem_innerDual.mp hdual_mem hX.1
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hX.2] at h0
      have h1 : ⟪X, C⟫_ℝ = ⟪C, X⟫_ℝ := real_inner_comm C X
      have h2 : ⟪b, y'⟫_ℝ = ⟪y', b⟫_ℝ := real_inner_comm y' b
      linarith
    rw [hpval_eq] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hgap : ⟪y, b⟫_ℝ = pr := le_antisymm (hweak_all y hy_cone) (by rwa [← hystar_apply])
  refine ⟨y, hy_cone, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · exact iSup₂_le fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hgap ▸ hweak_all y' hy')
    · exact le_biSup (fun y' ↦ (⟪y', b⟫_ℝ : EReal)) hy_cone
  · rw [hpval_eq, hgap]

end HermPSDCone

section OperatorPSDCone

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The real Banach space of bounded self-adjoint linear operators on a real Hilbert space `H`. -/
abbrev SelfAdjointOp : Type _ :=
  {T : H →L[ℝ] H // ContinuousLinearMap.adjoint T = T}

namespace SelfAdjointOp

variable {H}

/-- Underlying bounded linear operator. -/
def val (T : SelfAdjointOp H) : H →L[ℝ] H := T.1

/-- Self-adjointness witness `T* = T`. -/
theorem isSelfAdjoint (T : SelfAdjointOp H) : ContinuousLinearMap.adjoint T.val = T.val := T.2

/-- The closed linear subspace of bounded self-adjoint operators in `H →L[ℝ] H`. -/
def submodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Submodule ℝ (H →L[ℝ] H) where
  carrier := {T | ContinuousLinearMap.adjoint T = T}
  zero_mem' := map_zero _
  add_mem' {S T} hS hT := by
    change ContinuousLinearMap.adjoint (S + T) = S + T
    rw [map_add, hS, hT]
  smul_mem' r {T} hT := by
    change ContinuousLinearMap.adjoint (r • T) = r • T
    rw [map_smulₛₗ, conj_trivial, hT]

theorem isClosed_submodule : IsClosed (submodule H : Set (H →L[ℝ] H)) := by
  have heq : (submodule H : Set (H →L[ℝ] H)) =
      {T : H →L[ℝ] H | ContinuousLinearMap.adjoint T = T} := rfl
  rw [heq]
  exact isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id

noncomputable instance : NormedAddCommGroup (SelfAdjointOp H) :=
  inferInstanceAs (NormedAddCommGroup (submodule H))

noncomputable instance : NormedSpace ℝ (SelfAdjointOp H) :=
  inferInstanceAs (NormedSpace ℝ (submodule H))

noncomputable instance : CompleteSpace (SelfAdjointOp H) :=
  isClosed_submodule.completeSpace_coe

@[ext]
theorem ext {S T : SelfAdjointOp H} (h : S.val = T.val) : S = T :=
  Subtype.ext h

@[simp] theorem zero_val : (0 : SelfAdjointOp H).val = 0 := rfl
@[simp] theorem add_val (S T : SelfAdjointOp H) : (S + T).val = S.val + T.val := rfl
@[simp] theorem neg_val (T : SelfAdjointOp H) : (-T).val = -T.val := rfl
@[simp] theorem sub_val (S T : SelfAdjointOp H) : (S - T).val = S.val - T.val := rfl
@[simp] theorem smul_val (r : ℝ) (T : SelfAdjointOp H) : (r • T).val = r • T.val := rfl

theorem norm_def (T : SelfAdjointOp H) : ‖T‖ = ‖T.val‖ := rfl

/-- The identity operator in `SelfAdjointOp H`. -/
def one : SelfAdjointOp H :=
  ⟨ContinuousLinearMap.id ℝ H, ContinuousLinearMap.adjoint_id⟩

end SelfAdjointOp

/-- The positive semidefinite operator cone `{T ∈ SelfAdjointOp H | ∀ x, 0 ≤ ⟪T x, x⟫_ℝ}`
on an arbitrary (possibly infinite-dimensional) real Hilbert space `H`. -/
def operatorPSDCone : Set (SelfAdjointOp H) :=
  {T | ∀ x : H, 0 ≤ ⟪T.val x, x⟫_ℝ}

variable {H}

@[simp]
theorem mem_operatorPSDCone_iff {T : SelfAdjointOp H} :
    T ∈ operatorPSDCone H ↔ ∀ x : H, 0 ≤ ⟪T.val x, x⟫_ℝ :=
  Iff.rfl

theorem zero_mem_operatorPSDCone : (0 : SelfAdjointOp H) ∈ operatorPSDCone H := by
  intro x; simp

theorem convex_operatorPSDCone : Convex ℝ (operatorPSDCone H) := by
  intro S hS T hT a b ha hb _ x
  change 0 ≤ ⟪a • S.val x + b • T.val x, x⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha (hS x)) (mul_nonneg hb (hT x))

theorem smul_mem_operatorPSDCone {T : SelfAdjointOp H} (hT : T ∈ operatorPSDCone H)
    {t : ℝ} (ht : 0 ≤ t) : t • T ∈ operatorPSDCone H := by
  intro x
  change 0 ≤ ⟪t • T.val x, x⟫_ℝ
  rw [real_inner_smul_left]
  exact mul_nonneg ht (hT x)

theorem isClosed_operatorPSDCone : IsClosed (operatorPSDCone H) := by
  have heq : operatorPSDCone H = ⋂ x : H, {T : SelfAdjointOp H | 0 ≤ ⟪T.val x, x⟫_ℝ} := by
    ext T; simp [operatorPSDCone]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  have hcont : Continuous (fun T : SelfAdjointOp H ↦ T.val x) :=
    (ContinuousLinearMap.apply ℝ H x).continuous.comp continuous_subtype_val
  exact hcont.inner continuous_const

/-- Pointedness of the operator PSD cone via polarization on a real Hilbert space. -/
theorem operatorPSDCone_pointed {T : SelfAdjointOp H}
    (hpos : T ∈ operatorPSDCone H) (hneg : -T ∈ operatorPSDCone H) : T = 0 := by
  have hquad (x : H) : ⟪T.val x, x⟫_ℝ = 0 :=
    le_antisymm (by
      have h := hneg x
      have hneg_eq : (-T).val x = -(T.val x) := rfl
      rw [hneg_eq, inner_neg_left] at h
      linarith) (hpos x)
  have hsym (x y : H) : ⟪T.val x, y⟫_ℝ = ⟪x, T.val y⟫_ℝ := by
    have hadj := ContinuousLinearMap.adjoint_inner_right T.val x y
    rw [T.isSelfAdjoint] at hadj
    exact hadj.symm
  have hbilin (x y : H) : ⟪T.val x, y⟫_ℝ = 0 := by
    have h := hquad (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad x, hquad y,
      zero_add, add_zero, hsym y x, real_inner_comm y (T.val x)] at h
    rw [real_inner_comm]
    linarith
  apply SelfAdjointOp.ext
  ext x
  exact inner_self_eq_zero.mp (hbilin x (T.val x))

/-- **Coercive operators lie in the topological interior of `operatorPSDCone H` (`5.03`).** -/
theorem mem_interior_operatorPSDCone_of_coercive {T : SelfAdjointOp H} {ε : ℝ} (hε : 0 < ε)
    (hcoerc : ∀ x : H, ε * ‖x‖ ^ 2 ≤ ⟪T.val x, x⟫_ℝ) :
    T ∈ interior (operatorPSDCone H) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun S hS x ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hS
  have hdiff : |⟪(S - T).val x, x⟫_ℝ| ≤ ‖S - T‖ * ‖x‖ ^ 2 := by
    calc |⟪(S - T).val x, x⟫_ℝ|
        ≤ ‖(S - T).val x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖(S - T).val‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((S - T).val.le_opNorm x) (norm_nonneg x)
      _ = ‖S - T‖ * ‖x‖ ^ 2 := by rw [SelfAdjointOp.norm_def]; ring
  have hsplit : ⟪S.val x, x⟫_ℝ = ⟪T.val x, x⟫_ℝ + ⟪(S - T).val x, x⟫_ℝ := by
    simp [SelfAdjointOp.sub_val, inner_sub_left]
  have hlo := (abs_le.mp hdiff).1
  nlinarith [hcoerc x, sq_nonneg ‖x‖]

/-- **Infinite-dimensional operator SDP strong duality and dual attainment under
algebraic-interior qualification (`5.03`).** Works on arbitrary real Hilbert spaces `H`
and arbitrary real Banach spaces `Y` without finite dimensionality, reflexivity, or
surjectivity of `𝒜`.

This formalization differs from [zowe1979] Section 3 by instantiating the Banach conic duality
theorem directly on the closed self-adjoint bounded operator PSD cone `operatorPSDCone H`. -/
@[main_result, cite zowe1979
  "Section 3, Banach operator SDP strong duality under core qualification" (relation := adapted)]
theorem operator_sdp_strong_duality_of_core
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (𝒜 : SelfAdjointOp H →L[ℝ] Y) (b : Y) (c : StrongDual ℝ (SelfAdjointOp H))
    {T₀ : SelfAdjointOp H}
    (hT₀ : IsBanachConicPrimalFeasible (operatorPSDCone H) 𝒜 b T₀)
    (hcore : IsAlgebraicInterior ((fun T ↦ 𝒜 T - b) '' operatorPSDCone H) 0)
    {p : ℝ} (hp : ∀ T, IsBanachConicPrimalFeasible (operatorPSDCone H) 𝒜 b T → p ≤ c T) :
    ∃ y : StrongDual ℝ Y,
      IsBanachConicDualFeasible (operatorPSDCone H) 𝒜 c y ∧ p ≤ y b :=
  banach_conic_strong_duality_of_core isClosed_operatorPSDCone convex_operatorPSDCone
    zero_mem_operatorPSDCone (fun _ hT _ ht ↦ smul_mem_operatorPSDCone hT ht)
    𝒜 b c hT₀ hcore hp

end OperatorPSDCone

section HilbertSOCP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Infinite-dimensional Hilbert SOCP strong duality and dual attainment under algebraic-interior
qualification (`5.04`).** Works on arbitrary real Hilbert spaces `H` and arbitrary real Banach
spaces `Y` without finite dimensionality, reflexivity, or surjectivity of `𝒜`.

This formalization differs from [zowe1979] Section 3 by instantiating the Banach conic duality
theorem directly on the infinite-dimensional Hilbert Lorentz cone `secondOrderCone H`. -/
@[main_result, cite zowe1979
  "Section 3, infinite-dimensional Hilbert SOCP strong duality under core" (relation := adapted)]
theorem hilbert_socp_strong_duality_of_core
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (𝒜 : WithLp 2 (ℝ × H) →L[ℝ] Y) (b : Y) (c : StrongDual ℝ (WithLp 2 (ℝ × H)))
    {z₀ : WithLp 2 (ℝ × H)}
    (hz₀ : IsBanachConicPrimalFeasible (secondOrderCone H) 𝒜 b z₀)
    (hcore : IsAlgebraicInterior ((fun z ↦ 𝒜 z - b) '' (secondOrderCone H : Set _)) 0)
    {p : ℝ} (hp : ∀ z, IsBanachConicPrimalFeasible (secondOrderCone H) 𝒜 b z → p ≤ c z) :
    ∃ y : StrongDual ℝ Y,
      IsBanachConicDualFeasible (secondOrderCone H) 𝒜 c y ∧ p ≤ y b :=
  banach_conic_strong_duality_of_core (secondOrderCone H).isClosed (secondOrderCone H).convex
    (secondOrderCone H).zero_mem (fun _ hz _ ht ↦ (secondOrderCone H).smul_mem hz ht)
    𝒜 b c hz₀ hcore hp

/-- **Infinite-dimensional Hilbert convex inequality SOCP strong duality under algebraic-interior
qualification (`5.04`).**

This formalization differs from [robinson1976] Theorem 1 by specializing the Banach conic
inequality duality result to the self-dual Hilbert Lorentz cone `secondOrderCone H` and applying
the Riesz representation to obtain a cone multiplier `y ∈ secondOrderCone H`. -/
@[main_result, cite robinson1976
  "Theorem 1, infinite-dimensional Hilbert convex SOCP strong duality" (relation := adapted)]
theorem hilbert_socp_ineq_strong_duality_of_core
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {s : Set X} (hs_conv : Convex ℝ s) {f : X → ℝ} (hf_conv : ConvexOn ℝ s f)
    (hf_epi_closed : IsClosed {q : X × ℝ | q.1 ∈ s ∧ f q.1 ≤ q.2})
    (𝒜 : X →L[ℝ] WithLp 2 (ℝ × H)) (b : WithLp 2 (ℝ × H))
    {x₀ : X} (hx₀ : x₀ ∈ s) (hfeas₀ : b - 𝒜 x₀ ∈ secondOrderCone H)
    (hcore : IsAlgebraicInterior
      ((fun q : X × WithLp 2 (ℝ × H) ↦ b - 𝒜 q.1 - q.2) ''
        (s ×ˢ (secondOrderCone H : Set _))) 0)
    {p : ℝ} (hp : ∀ x ∈ s, b - 𝒜 x ∈ secondOrderCone H → p ≤ f x) :
    ∃ y : WithLp 2 (ℝ × H), y ∈ secondOrderCone H ∧
      ∀ x ∈ s, p ≤ f x + ⟪y, 𝒜 x - b⟫_ℝ := by
  obtain ⟨ystar, hystar_cone, hystar_ineq⟩ := banach_conic_ineq_strong_duality_of_core
    hs_conv (secondOrderCone H).isClosed (secondOrderCone H).convex
    (fun _ hz _ ht ↦ (secondOrderCone H).smul_mem hz ht)
    hf_conv hf_epi_closed 𝒜 b hx₀ hfeas₀ hcore hp
  let y : WithLp 2 (ℝ × H) := (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H))).symm ystar
  have hystar_apply (w : WithLp 2 (ℝ × H)) : ystar w = ⟪y, w⟫_ℝ := by simp [y]
  have hy_mem : y ∈ secondOrderCone H := by
    have hdual : y ∈ ProperCone.innerDual (secondOrderCone H : Set (WithLp 2 (ℝ × H))) := by
      rw [ProperCone.mem_innerDual]
      intro w hw
      have h0 := hystar_cone w hw
      rw [hystar_apply, real_inner_comm] at h0
      exact h0
    rwa [isSelfDualCone_secondOrderCone] at hdual
  refine ⟨y, hy_mem, fun x hx ↦ ?_⟩
  have h0 := hystar_ineq x hx
  rw [hystar_apply, show b - 𝒜 x = -(𝒜 x - b) by abel, inner_neg_right, sub_neg_eq_add] at h0
  exact h0

/-! ### Spin-factor Euclidean Jordan algebra on `WithLp 2 (ℝ × H)` -/

/-- Spin-factor Jordan multiplication `(t₁, x₁) ∘ (t₂, x₂) = (t₁ t₂ + ⟪x₁, x₂⟫, t₁ x₂ + t₂ x₁)`. -/
def socMul (z w : WithLp 2 (ℝ × H)) : WithLp 2 (ℝ × H) :=
  WithLp.toLp 2
    ((WithLp.ofLp z).1 * (WithLp.ofLp w).1 + ⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℝ,
      (WithLp.ofLp z).1 • (WithLp.ofLp w).2 + (WithLp.ofLp w).1 • (WithLp.ofLp z).2)

/-- Jordan identity element `e = (1, 0)` in `WithLp 2 (ℝ × H)`. -/
def socUnit (H : Type*) [Zero H] :
    WithLp 2 (ℝ × H) :=
  WithLp.toLp 2 (1, 0)

omit [CompleteSpace H] in
theorem socMul_comm (z w : WithLp 2 (ℝ × H)) : socMul z w = socMul w z := by
  apply WithLp.ofLp_injective 2
  ext
  · simp [socMul, mul_comm, real_inner_comm]
  · simp [socMul, add_comm]

omit [CompleteSpace H] in
theorem socMul_socUnit (z : WithLp 2 (ℝ × H)) : socMul z (socUnit H) = z := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [socMul, socUnit]

omit [CompleteSpace H] in
theorem socMul_add_right (z w₁ w₂ : WithLp 2 (ℝ × H)) :
    socMul z (w₁ + w₂) = socMul z w₁ + socMul z w₂ := by
  apply WithLp.ofLp_injective 2
  ext
  · simp only [socMul, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_right]; ring
  · simp only [socMul, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, smul_add, add_smul]; abel

omit [CompleteSpace H] in
theorem socMul_smul_right (a : ℝ) (z w : WithLp 2 (ℝ × H)) :
    socMul z (a • w) = a • socMul z w := by
  apply WithLp.ofLp_injective 2
  ext
  · simp only [socMul, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      real_inner_smul_right]; ring
  · simp only [socMul, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
      smul_eq_mul, mul_comm a]

omit [CompleteSpace H] in
/-- **Jordan identity `(z² ∘ w) ∘ z = z² ∘ (w ∘ z)`** for the spin-factor Jordan algebra on
`WithLp 2 (ℝ × H)` (`5.04`). -/
theorem socMul_jordan (z w : WithLp 2 (ℝ × H)) :
    socMul (socMul z z) (socMul z w) = socMul z (socMul (socMul z z) w) := by
  apply WithLp.ofLp_injective 2
  ext
  · simp only [socMul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · simp only [socMul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    module

omit [CompleteSpace H] in
/-- **Cone-of-squares characterization of the Hilbert Lorentz cone (`5.04`).** -/
theorem mem_secondOrderCone_iff_exists_sq (z : WithLp 2 (ℝ × H)) :
    z ∈ secondOrderCone H ↔ ∃ w : WithLp 2 (ℝ × H), socMul w w = z := by
  have hz_eq : WithLp.ofLp z = ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
  constructor
  · intro hz
    have hz' : ‖(WithLp.ofLp z).2‖ ≤ (WithLp.ofLp z).1 := hz
    by_cases hx : (WithLp.ofLp z).2 = 0
    · refine ⟨WithLp.toLp 2 (Real.sqrt (WithLp.ofLp z).1, 0), ?_⟩
      apply WithLp.ofLp_injective 2
      ext
      · simp only [socMul, WithLp.ofLp_toLp, inner_zero_left, add_zero]
        exact Real.mul_self_sqrt (by linarith [norm_nonneg (WithLp.ofLp z).2])
      · simp only [socMul, WithLp.ofLp_toLp, smul_zero, add_zero]
        exact hx.symm
    · have ht_nn : 0 ≤ (WithLp.ofLp z).1 := (norm_nonneg _).trans hz'
      let s : ℝ := Real.sqrt ((WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2)
      let τ : ℝ := Real.sqrt (((WithLp.ofLp z).1 + s) / 2)
      have hs_nn : 0 ≤ (WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2 := by
        nlinarith [norm_nonneg (WithLp.ofLp z).2]
      have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by
        have hpos : 0 < (WithLp.ofLp z).1 := (norm_pos_iff.mpr hx).trans_le hz'
        linarith [Real.sqrt_nonneg ((WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2)])
      let y : H := (2 * τ)⁻¹ • (WithLp.ofLp z).2
      refine ⟨WithLp.toLp 2 (τ, y), ?_⟩
      apply WithLp.ofLp_injective 2
      ext
      · simp only [socMul, y, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * τ))]
        have hτ_sq : τ ^ 2 = ((WithLp.ofLp z).1 + s) / 2 := Real.sq_sqrt (by positivity)
        have hs_sq : s ^ 2 = (WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2 :=
          Real.sq_sqrt hs_nn
        field_simp [hτ_pos.ne']
        nlinarith [sq_nonneg ((WithLp.ofLp z).1 - s)]
      · simp only [socMul, y, smul_smul, ← add_smul]
        have hcoef : τ * (2 * τ)⁻¹ + τ * (2 * τ)⁻¹ = 1 := by field_simp [hτ_pos.ne']; ring
        rw [hcoef, one_smul]
  · rintro ⟨w, rfl⟩
    rw [mem_secondOrderCone_iff]
    simp only [socMul, real_inner_self_eq_norm_sq]
    have hnorm : ‖(WithLp.ofLp w).1 • (WithLp.ofLp w).2 +
        (WithLp.ofLp w).1 • (WithLp.ofLp w).2‖ = 2 * |(WithLp.ofLp w).1| * ‖(WithLp.ofLp w).2‖ := by
      rw [← two_smul ℝ, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.norm_eq_abs, mul_assoc]
    rw [hnorm]
    nlinarith [sq_nonneg (|(WithLp.ofLp w).1| - ‖(WithLp.ofLp w).2‖), sq_abs (WithLp.ofLp w).1]

omit [CompleteSpace H] in
/-- **Spectral decomposition in the Hilbert spin-factor Jordan algebra (`5.04`).**
Every `z = (t, x)` decomposes as `λ₁ • c₁ + λ₂ • c₂` into orthogonal idempotents
`c₁² = c₁`, `c₂² = c₂`, `c₁ ∘ c₂ = 0`, `c₁ + c₂ = (1, 0)` with eigenvalues `t ± ‖x‖`. -/
@[main_result, folklore]
theorem soc_spectral_decomposition (z : WithLp 2 (ℝ × H)) :
    ∃ (lam₁ lam₂ : ℝ) (c₁ c₂ : WithLp 2 (ℝ × H)),
      lam₁ = (WithLp.ofLp z).1 + ‖(WithLp.ofLp z).2‖ ∧
      lam₂ = (WithLp.ofLp z).1 - ‖(WithLp.ofLp z).2‖ ∧
      socMul c₁ c₁ = c₁ ∧
      socMul c₂ c₂ = c₂ ∧
      socMul c₁ c₂ = 0 ∧
      c₁ + c₂ = socUnit H ∧
      z = lam₁ • c₁ + lam₂ • c₂ ∧
      (z ∈ secondOrderCone H ↔ 0 ≤ lam₁ ∧ 0 ≤ lam₂) := by
  by_cases hx : (WithLp.ofLp z).2 = 0
  · refine ⟨(WithLp.ofLp z).1, (WithLp.ofLp z).1, WithLp.toLp 2 (1, 0), 0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx, norm_zero, add_zero]
    · rw [hx, norm_zero, sub_zero]
    · apply WithLp.ofLp_injective 2; ext <;> simp [socMul]
    · apply WithLp.ofLp_injective 2; ext <;> simp [socMul]
    · apply WithLp.ofLp_injective 2; ext <;> simp [socMul]
    · apply WithLp.ofLp_injective 2; ext <;> simp [socUnit]
    · apply WithLp.ofLp_injective 2
      ext
      · simp
      · simpa using hx
    · rw [mem_secondOrderCone_iff, hx, norm_zero]
      exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩
  · have hxn : 0 < ‖(WithLp.ofLp z).2‖ := norm_pos_iff.mpr hx
    let u : H := ‖(WithLp.ofLp z).2‖⁻¹ • (WithLp.ofLp z).2
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hxu : ‖(WithLp.ofLp z).2‖ • u = (WithLp.ofLp z).2 := by
      change ‖(WithLp.ofLp z).2‖ • (‖(WithLp.ofLp z).2‖⁻¹ • (WithLp.ofLp z).2) = _
      rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    let c₁ : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1 / 2, (1 / 2 : ℝ) • u)
    let c₂ : WithLp 2 (ℝ × H) := WithLp.toLp 2 (1 / 2, -(1 / 2 : ℝ) • u)
    refine ⟨(WithLp.ofLp z).1 + ‖(WithLp.ofLp z).2‖,
      (WithLp.ofLp z).1 - ‖(WithLp.ofLp z).2‖, c₁, c₂, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext
      · simp only [socMul, WithLp.ofLp_toLp, c₁, real_inner_smul_left, real_inner_smul_right, huu]
        norm_num
      · simp only [socMul, WithLp.ofLp_toLp, c₁, smul_smul, ← add_smul]
        norm_num
    · apply WithLp.ofLp_injective 2
      ext
      · simp only [socMul, WithLp.ofLp_toLp, c₂, real_inner_smul_left, real_inner_smul_right, huu]
        norm_num
      · simp only [socMul, WithLp.ofLp_toLp, c₂, smul_smul]
        module
    · apply WithLp.ofLp_injective 2
      ext
      · simp only [socMul, WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.fst_zero, c₁, c₂,
          real_inner_smul_left, real_inner_smul_right, huu]
        norm_num
      · simp only [socMul, WithLp.ofLp_toLp, WithLp.ofLp_zero, Prod.snd_zero, c₁, c₂, smul_smul]
        module
    · apply WithLp.ofLp_injective 2
      ext
      · simp [socUnit, c₁, c₂]; norm_num
      · simp [socUnit, c₁, c₂]
    · apply WithLp.ofLp_injective 2
      ext
      · simp [c₁, c₂]; ring
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
          c₁, c₂, smul_smul]
        calc (WithLp.ofLp z).2
            = ‖(WithLp.ofLp z).2‖ • u := hxu.symm
          _ = (((WithLp.ofLp z).1 + ‖(WithLp.ofLp z).2‖) * (1 / 2) +
                ((WithLp.ofLp z).1 - ‖(WithLp.ofLp z).2‖) * -(1 / 2)) • u := by congr 1; ring
          _ = (((WithLp.ofLp z).1 + ‖(WithLp.ofLp z).2‖) * (1 / 2)) • u +
                (((WithLp.ofLp z).1 - ‖(WithLp.ofLp z).2‖) * -(1 / 2)) • u := add_smul _ _ _
    · rw [mem_secondOrderCone_iff]
      constructor
      · intro h; exact ⟨by linarith, by linarith⟩
      · rintro ⟨_, h2⟩; linarith

omit [CompleteSpace H] in
/-- **Full Jordan complementary slackness equivalence for the Hilbert Lorentz cone (`5.04`).** -/
theorem soc_inner_eq_zero_iff_socMul_eq_zero {z s : WithLp 2 (ℝ × H)}
    (hz : z ∈ secondOrderCone H) (hs : s ∈ secondOrderCone H) :
    ⟪z, s⟫_ℝ = 0 ↔ socMul z s = 0 := by
  constructor
  · intro h0
    have hvec := soc_complementary_slackness_jordan hz hs h0
    have h1 : (WithLp.ofLp z).1 * (WithLp.ofLp s).1 +
        ⟪(WithLp.ofLp z).2, (WithLp.ofLp s).2⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at h0
      linarith [mul_comm (WithLp.ofLp z).1 (WithLp.ofLp s).1]
    apply WithLp.ofLp_injective 2
    exact Prod.ext h1 hvec
  · intro h0
    have h1 := congrArg (fun w : WithLp 2 (ℝ × H) ↦ (WithLp.ofLp w).1) h0
    simp only [socMul, WithLp.ofLp_zero, Prod.fst_zero] at h1
    rw [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    linarith [mul_comm (WithLp.ofLp z).1 (WithLp.ofLp s).1]

end HilbertSOCP

end OptimizationDynamics.ConvexDuality
