/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.ConicDuality
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Matrix.Order -- shake: keep

/-!
# Semidefinite programming (SDP) duality

This module formalizes the Hilbert space `SymMatrix n` of real `n × n` symmetric matrices equipped
with the Frobenius inner product `⟪A, B⟫ = (A * B).trace`, together with:

* The positive semidefinite cone `psdCone n : ProperCone ℝ (SymMatrix n)` and its membership
  (`A.val.PosSemidef`).
* Self-duality of the PSD cone (`isSelfDualCone_psdCone`), interior characterization
  (`mem_interior_psdCone_iff`: `A.val.PosDef`), and matrix complementary slackness
  (`psd_complementary_slackness`: `⟪A, B⟫ = 0 → A * B = 0`).
* Strong SDP duality and primal/dual attainment under primal or dual Slater strict feasibility
  (`sdp_strong_duality_of_primalSlater`, `sdp_primal_attainment_of_dualSlater`, and
  LMI-form `sdp_ineq_strong_duality_of_slater`).
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace OptimizationDynamics.ConvexDuality

section SymMatrixSpace

variable {n : Type*}

/-- The real vector space of `n × n` symmetric matrices, endowed with the Frobenius inner
product `⟪A, B⟫ = (A.val * B.val).trace`. -/
@[ext]
structure SymMatrix (n : Type*) where
  /-- Underlying real square matrix. -/
  val : Matrix n n ℝ
  /-- Symmetry witness `valᵀ = val`. -/
  symm : val.IsSymm

namespace SymMatrix

instance : Zero (SymMatrix n) :=
  ⟨⟨0, Matrix.isSymm_zero⟩⟩

instance : Add (SymMatrix n) :=
  ⟨fun A B ↦ ⟨A.val + B.val, A.symm.add B.symm⟩⟩

instance : Neg (SymMatrix n) :=
  ⟨fun A ↦ ⟨-A.val, A.symm.neg⟩⟩

instance : Sub (SymMatrix n) :=
  ⟨fun A B ↦ ⟨A.val - B.val, A.symm.sub B.symm⟩⟩

instance : SMul ℕ (SymMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by simp [Matrix.IsSymm, A.symm.eq]⟩⟩

instance : SMul ℤ (SymMatrix n) :=
  ⟨fun k A ↦ ⟨k • A.val, by simp [Matrix.IsSymm, A.symm.eq]⟩⟩

instance : SMul ℝ (SymMatrix n) :=
  ⟨fun r A ↦ ⟨r • A.val, A.symm.smul r⟩⟩

@[simp] theorem zero_val : (0 : SymMatrix n).val = 0 := rfl
@[simp] theorem add_val (A B : SymMatrix n) : (A + B).val = A.val + B.val := rfl
@[simp] theorem neg_val (A : SymMatrix n) : (-A).val = -A.val := rfl
@[simp] theorem sub_val (A B : SymMatrix n) : (A - B).val = A.val - B.val := rfl
@[simp] theorem smul_val (r : ℝ) (A : SymMatrix n) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (SymMatrix n) where
  add_assoc A B C := SymMatrix.ext (add_assoc A.val B.val C.val)
  zero_add A := SymMatrix.ext (zero_add A.val)
  add_zero A := SymMatrix.ext (add_zero A.val)
  nsmul := (· • ·)
  nsmul_zero A := SymMatrix.ext (zero_smul ℕ A.val)
  nsmul_succ k A := SymMatrix.ext (succ_nsmul A.val k)
  neg_add_cancel A := SymMatrix.ext (neg_add_cancel A.val)
  zsmul := (· • ·)
  zsmul_zero' A := SymMatrix.ext (zero_smul ℤ A.val)
  zsmul_succ' k A := SymMatrix.ext (SubNegMonoid.zsmul_succ' k A.val)
  zsmul_neg' k A := SymMatrix.ext (SubNegMonoid.zsmul_neg' k A.val)
  add_comm A B := SymMatrix.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := SymMatrix.ext (sub_eq_add_neg A.val B.val)

instance : Module ℝ (SymMatrix n) where
  one_smul A := SymMatrix.ext (one_smul ℝ A.val)
  mul_smul r s A := SymMatrix.ext (mul_smul r s A.val)
  smul_zero r := SymMatrix.ext (smul_zero r)
  smul_add r A B := SymMatrix.ext (smul_add r A.val B.val)
  add_smul r s A := SymMatrix.ext (add_smul r s A.val)
  zero_smul A := SymMatrix.ext (zero_smul ℝ A.val)

section Normed

variable [Fintype n]

@[instance_reducible]
noncomputable instance frobCore : InnerProductSpace.Core ℝ (SymMatrix n) where
  inner A B := ∑ i : n, ∑ j : n, A.val i j * B.val i j
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A.val i j)
  definite A hA := by
    ext i j
    have hi : ∑ j' : n, A.val i j' * A.val i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ mul_self_nonneg (A.val i' j')).mp hA i (mem_univ i)
    have hij : A.val i j * A.val i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_self_nonneg (A.val i j')).mp hi j
        (mem_univ j)
    exact mul_self_eq_zero.mp hij
  add_left A B C := by
    simp only [add_val, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left A B r := by
    simp only [smul_val, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial,
      mul_assoc, ← Finset.mul_sum]

noncomputable instance : NormedAddCommGroup (SymMatrix n) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (SymMatrix n) :=
  InnerProductSpace.ofCore _

end Normed

instance [Finite n] : FiniteDimensional ℝ (SymMatrix n) := by
  let _ := Fintype.ofFinite n
  let ι : SymMatrix n →ₗ[ℝ] (n → n → ℝ) :=
    { toFun := SymMatrix.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ι := fun _ _ h ↦ SymMatrix.ext h
  exact Module.Finite.of_injective ι hinj

noncomputable instance [Fintype n] : CompleteSpace (SymMatrix n) :=
  FiniteDimensional.complete ℝ (SymMatrix n)

section InnerLemmas

variable [Fintype n]

theorem inner_def (A B : SymMatrix n) :
    ⟪A, B⟫_ℝ = ∑ i : n, ∑ j : n, A.val i j * B.val i j :=
  rfl

theorem inner_eq_trace (A B : SymMatrix n) :
    ⟪A, B⟫_ℝ = (A.val * B.val).trace := by
  rw [inner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [B.symm.apply j i]

theorem norm_sq_eq_inner (A : SymMatrix n) :
    ‖A‖ ^ 2 = ∑ i : n, ∑ j : n, A.val i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A.val i j)).symm

/-- Symmetric identity matrix `Iₙ` in `SymMatrix n`. -/
def one [DecidableEq n] : SymMatrix n :=
  ⟨1, Matrix.isSymm_one⟩

/-- Rank-1 symmetric outer product `x xᵀ` in `SymMatrix n`. -/
def rankOne (x : n → ℝ) : SymMatrix n :=
  ⟨Matrix.of fun i j ↦ x i * x j, by
    ext i j
    simp [Matrix.transpose_apply, mul_comm]⟩

theorem inner_rankOne (x : n → ℝ) (A : SymMatrix n) :
    ⟪rankOne x, A⟫_ℝ = x ⬝ᵥ (A.val *ᵥ x) := by
  rw [inner_def, dotProduct]
  simp only [rankOne, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem norm_rankOne (x : n → ℝ) :
    ‖rankOne x‖ = ∑ i : n, x i ^ 2 := by
  have hsq : ‖rankOne x‖ ^ 2 = (∑ i : n, x i ^ 2) ^ 2 := by
    rw [norm_sq_eq_inner]
    simp only [rankOne, Matrix.of_apply, mul_pow]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).mp hsq

end InnerLemmas

end SymMatrix

end SymMatrixSpace

section PSDCone

variable (n : Type*) [Fintype n]

/-- The positive semidefinite cone `{A ∈ SymMatrix n | A.val.PosSemidef}` in `SymMatrix n`. -/
noncomputable def psdCone : ProperCone ℝ (SymMatrix n) where
  carrier := {A | A.val.PosSemidef}
  zero_mem' := Matrix.PosSemidef.zero
  add_mem' hx hy := hx.add hy
  smul_mem' r _ hx := hx.smul r.2
  isClosed' := by
    have heq : {A : SymMatrix n | A.val.PosSemidef} =
        ⋂ x : n → ℝ, {A : SymMatrix n | 0 ≤ x ⬝ᵥ (A.val *ᵥ x)} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨fun h x ↦ h.2 x, fun h ↦ ⟨A.symm, h⟩⟩
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    let φ : SymMatrix n →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ x ⬝ᵥ (A.val *ᵥ x)
        map_add' := fun A B ↦ by
          simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul] }
    exact LinearMap.continuous_of_finiteDimensional φ

variable {n}

@[simp]
theorem mem_psdCone_iff {A : SymMatrix n} :
    A ∈ psdCone n ↔ A.val.PosSemidef :=
  Iff.rfl

/-- **Self-duality of the positive semidefinite cone** ([boyd2004], Example 2.24).
`ProperCone.innerDual (psdCone n)` equals `psdCone n` in `SymMatrix n`. -/
@[main_result, cite boyd2004 "Example 2.24, self-duality of the positive semidefinite cone"
  (relation := exact)]
theorem isSelfDualCone_psdCone : IsSelfDualCone (psdCone n) := by
  classical
  ext B
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual]
  constructor
  · intro hB
    rw [mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨B.symm, fun x ↦ ?_⟩
    rw [star_trivial, ← SymMatrix.inner_rankOne x B]
    exact hB (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(SymMatrix.rankOne x).symm, fun y ↦ by
      have hy : star y ⬝ᵥ ((SymMatrix.rankOne x).val *ᵥ y) = (x ⬝ᵥ y) ^ 2 := by
        simp only [SymMatrix.rankOne, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hy]
      exact sq_nonneg _⟩)
  · intro hB A hA
    rw [mem_psdCone_iff] at hA hB
    rw [SymMatrix.inner_eq_trace]
    let R := CFC.sqrt B.val
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B.val)
    have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
    have hRR : Rᴴ * R = B.val := by
      rw [hR_herm, ← sq, CFC.sq_sqrt B.val]
    have hcycle : (A.val * B.val).trace = (R * A.val * Rᴴ).trace := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A.val * Rᴴ) R, Matrix.mul_assoc]
    rw [hcycle]
    exact (hA.mul_mul_conjTranspose_same R).trace_nonneg

/-- **Matrix complementary slackness for the PSD cone.**
If `A, B ∈ psdCone n` satisfy `⟪A, B⟫_ℝ = 0`, then `A.val * B.val = 0`.

This lemma differs from [vandenberghe1996] Section 3 by isolating the cone-level Frobenius
orthogonality implication `A * B = 0` independently of primal-dual SDP feasibility. -/
@[main_result, cite vandenberghe1996 "Section 3, SDP complementary slackness"
  (relation := adapted)]
theorem psd_complementary_slackness {A B : SymMatrix n}
    (hA : A ∈ psdCone n) (hB : B ∈ psdCone n) (h0 : ⟪A, B⟫_ℝ = 0) :
    A.val * B.val = 0 := by
  classical
  rw [mem_psdCone_iff] at hA hB
  rw [SymMatrix.inner_eq_trace] at h0
  let Q := CFC.sqrt A.val
  let R := CFC.sqrt B.val
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A.val)
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B.val)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hQQ : Qᴴ * Q = A.val := by rw [hQ_herm, ← sq, CFC.sq_sqrt A.val]
  have hRR : Rᴴ * R = B.val := by rw [hR_herm, ← sq, CFC.sq_sqrt B.val]
  have hRAR_tr : (R * A.val * Rᴴ).trace = 0 := by
    have hcycle : (A.val * B.val).trace = (R * A.val * Rᴴ).trace := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A.val * Rᴴ) R, Matrix.mul_assoc]
    linarith
  have hRAR : R * A.val * Rᴴ = 0 :=
    (hA.mul_mul_conjTranspose_same R).trace_eq_zero_iff.mp hRAR_tr
  let M : Matrix n n ℝ := Q * Rᴴ
  have hQR_sq : (Mᴴ * M).trace = 0 := by
    have heq : Mᴴ * M = R * A.val * Rᴴ := by
      simp only [M]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        Matrix.mul_assoc R Qᴴ Q, hQQ]
    rw [heq, hRAR, Matrix.trace_zero]
  have hQR_zero : Q * Rᴴ = 0 := by
    ext i j
    have htr : ∑ i' : n, ∑ j' : n, M j' i' * M j' i' = 0 := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] using hQR_sq
    have hi : ∑ j' : n, M j' j * M j' j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _).mp htr j (mem_univ j)
    have hij : M i j * M i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg _).mp hi i (mem_univ i)
    exact mul_self_eq_zero.mp hij
  calc A.val * B.val = (Qᴴ * Q) * (Rᴴ * R) := by rw [hQQ, hRR]
    _ = Qᴴ * (Q * Rᴴ) * R := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hQR_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Interior of the positive semidefinite cone.**
A symmetric matrix `A` lies in `interior (psdCone n)` if and only if `A.val.PosDef`. -/
@[main_result, folklore]
theorem mem_interior_psdCone_iff {A : SymMatrix n} :
    A ∈ interior (psdCone n : Set (SymMatrix n)) ↔ A.val.PosDef := by
  classical
  by_cases hn : IsEmpty n
  · constructor
    · intro _
      exact ⟨A.symm, fun _ hx ↦ (hx (Subsingleton.elim _ 0)).elim⟩
    · intro _
      have huniv : (psdCone n : Set (SymMatrix n)) = Set.univ := by
        ext B
        simp only [SetLike.mem_coe, mem_psdCone_iff, Set.mem_univ, iff_true,
          Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨B.symm, fun x ↦ by simp⟩
      rw [huniv, interior_univ]
      trivial
  have : Nonempty n := not_isEmpty_iff.mp hn
  let S : Set (EuclideanSpace ℝ n) := Metric.sphere (0 : EuclideanSpace ℝ n) 1
  have hSne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)), ?_⟩
    simp [S, PiLp.norm_single]
  have hS_cpct : IsCompact S := isCompact_sphere 0 1
  constructor
  · intro hA
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hA
    obtain ⟨ε, hε, hball⟩ := hA
    let r : ℝ := ε / (2 * (Real.sqrt (Fintype.card n : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    let B : SymMatrix n := A - r • SymMatrix.one
    have hnorm1 : ‖(SymMatrix.one : SymMatrix n)‖ = Real.sqrt (Fintype.card n : ℝ) := by
      have hsq : ‖(SymMatrix.one : SymMatrix n)‖ ^ 2 = (Fintype.card n : ℝ) := by
        rw [SymMatrix.norm_sq_eq_inner]
        simp [SymMatrix.one, Matrix.one_apply, apply_ite (fun t : ℝ ↦ t ^ 2)]
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdist : B ∈ Metric.ball A ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : B - A = -(r • (SymMatrix.one : SymMatrix n)) := by
        simp [B, sub_eq_add_neg]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm1]
      have hlt : Real.sqrt (Fintype.card n : ℝ) < 2 * (Real.sqrt (Fintype.card n : ℝ) + 1) := by
        linarith [Real.sqrt_nonneg (Fintype.card n : ℝ)]
      calc r * Real.sqrt (Fintype.card n : ℝ)
          < r * (2 * (Real.sqrt (Fintype.card n : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hlt hr_pos
        _ = ε := by
            dsimp [r]
            field_simp [show (2 : ℝ) * (Real.sqrt (Fintype.card n : ℝ) + 1) ≠ 0 by positivity]
    have hB_psd : B.val.PosSemidef := hball hdist
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨A.symm, fun x hx ↦ ?_⟩
    have hxB : 0 ≤ x ⬝ᵥ (B.val *ᵥ x) := hB_psd.dotProduct_mulVec_nonneg x
    have hB_eq : x ⬝ᵥ (B.val *ᵥ x) = x ⬝ᵥ (A.val *ᵥ x) - r * (x ⬝ᵥ x) := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, SymMatrix.one, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hsum : ∀ j : n, 0 ≤ x j * x j := fun j ↦ mul_self_nonneg (x j)
      have hle : x i * x i ≤ ∑ j : n, x j * x j :=
        Finset.single_le_sum (fun j _ ↦ hsum j) (mem_univ i)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
    simp only [star_trivial]
    linarith [mul_pos hr_pos hxx]
  · intro hA
    let U : Set (SymMatrix n) := {M | M.val.PosDef}
    have hU_sub : U ⊆ (psdCone n : Set (SymMatrix n)) := fun _ hM ↦ hM.posSemidef
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro M hM
      let q : EuclideanSpace ℝ n → ℝ := fun u ↦ WithLp.ofLp u ⬝ᵥ (M.val *ᵥ WithLp.ofLp u)
      have hq_cont : Continuous q := by
        refine Continuous.dotProduct (PiLp.continuous_ofLp 2 _) ?_
        exact (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 _ j)))
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_cpct.exists_isMinOn hSne hq_cont.continuousOn
      have hδ_pos : 0 < q u₀ := by
        refine hM.dotProduct_mulVec_pos ?_
        intro hu₀
        have hn1 : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
        have h0 : u₀ = 0 := by apply WithLp.ofLp_injective; exact hu₀
        rw [h0, norm_zero] at hn1
        norm_num at hn1
      refine ⟨q u₀, hδ_pos, fun N hN ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hN
      rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨N.symm, fun x hx ↦ ?_⟩
      let x' : EuclideanSpace ℝ n := WithLp.toLp 2 x
      have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
      let u : EuclideanSpace ℝ n := ‖x'‖⁻¹ • x'
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hx'_pos.ne']
      have hmin_u : q u₀ ≤ q u := hu₀_min hu_mem
      have hnorm_u_sq : ∑ i : n, (WithLp.ofLp u i) ^ 2 = 1 := by
        have h1 : ‖u‖ = 1 := by simpa [S] using hu_mem
        have hsq : ‖u‖ ^ 2 = 1 := by rw [h1, one_pow]
        simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hsq
      have hr1_norm : ‖SymMatrix.rankOne (WithLp.ofLp u)‖ = 1 := by
        rw [SymMatrix.norm_rankOne, hnorm_u_sq]
      have hdiff_bd : |⟪SymMatrix.rankOne (WithLp.ofLp u), N - M⟫_ℝ| < q u₀ := by
        calc |⟪SymMatrix.rankOne (WithLp.ofLp u), N - M⟫_ℝ|
            ≤ ‖SymMatrix.rankOne (WithLp.ofLp u)‖ * ‖N - M‖ := abs_real_inner_le_norm _ _
          _ = ‖N - M‖ := by rw [hr1_norm, one_mul]
          _ < q u₀ := hN
      have hinner_diff : ⟪SymMatrix.rankOne (WithLp.ofLp u), N - M⟫_ℝ =
          (WithLp.ofLp u ⬝ᵥ (N.val *ᵥ WithLp.ofLp u)) - q u := by
        rw [SymMatrix.inner_rankOne]
        simp [q, Matrix.sub_mulVec, dotProduct_sub]
      have hu_pos : 0 < WithLp.ofLp u ⬝ᵥ (N.val *ᵥ WithLp.ofLp u) := by
        linarith [(neg_abs_le (⟪SymMatrix.rankOne (WithLp.ofLp u), N - M⟫_ℝ))]
      have hx_scale : x ⬝ᵥ (N.val *ᵥ x) =
          ‖x'‖ ^ 2 * (WithLp.ofLp u ⬝ᵥ (N.val *ᵥ WithLp.ofLp u)) := by
        have hx_eq : x = ‖x'‖ • WithLp.ofLp u := by
          simp [u, x', smul_smul, mul_inv_cancel₀ hx'_pos.ne']
        conv_lhs => rw [hx_eq]
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      simp only [star_trivial, hx_scale]
      exact mul_pos (sq_pos_of_pos hx'_pos) hu_pos
    exact interior_maximal hU_sub hU_open hA

end PSDCone

section SDPDuality

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **SDP strong duality under primal Slater (finite-dimensional dual space).**
This statement differs from [vandenberghe1996] Theorem 3.1 by deriving dual attainment over any
finite-dimensional Hilbert constraint space `Y` via abstract conic Slater duality rather than
requiring surjectivity of `A`. -/
@[main_result, cite vandenberghe1996 "Theorem 3.1, SDP strong duality under Slater's condition"
  (relation := adapted)]
theorem sdp_strong_duality_of_primalSlater [FiniteDimensional ℝ Y]
    (A : SymMatrix n →L[ℝ] Y) (b : Y) (c : SymMatrix n)
    {X₀ : SymMatrix n} (hX₀ : X₀.val.PosDef) (hAX₀ : A X₀ = b)
    (hbd : ∃ M : ℝ, ∀ X, IsConicPrimalFeasible (psdCone n) A b X → M ≤ ⟪c, X⟫_ℝ) :
    ∃ y : Y, IsConicDualOptimal (psdCone n) A b c y ∧
      (c - A.adjoint y).val.PosSemidef ∧
      (⟪b, y⟫_ℝ : EReal) = conicPrimalValue (psdCone n) A b c ∧
      conicDualValue (psdCone n) A b c = conicPrimalValue (psdCone n) A b c := by
  obtain ⟨y, hy_opt, hby, hgap⟩ :=
    conic_strong_duality_of_primalSlater_finiteDimensional (K := psdCone n)
      (mem_interior_psdCone_iff.mpr hX₀) hAX₀ hbd
  have hmem : c - A.adjoint y ∈ psdCone n := by
    rw [← (isSelfDualCone_psdCone (n := n)).innerDual_eq]
    exact hy_opt.1
  exact ⟨y, hy_opt, mem_psdCone_iff.mp hmem, hby, hgap⟩

/-- **SDP strong duality and primal attainment under dual Slater.**
This statement differs from [vandenberghe1996] Theorem 3.1 by deducing primal attainment under
dual strict feasibility directly from `conic_primal_attainment_of_dualSlater` without assuming
primal Slater feasibility. -/
@[main_result, cite vandenberghe1996 "Theorem 3.1, SDP primal attainment under dual Slater"
  (relation := adapted)]
theorem sdp_primal_attainment_of_dualSlater
    (A : SymMatrix n →L[ℝ] Y) (b : Y) (c : SymMatrix n)
    {X₁ : SymMatrix n} (hX₁ : IsConicPrimalFeasible (psdCone n) A b X₁)
    {y₀ : Y} (hy₀ : (c - A.adjoint y₀).val.PosDef) :
    ∃ X : SymMatrix n, IsConicPrimalOptimal (psdCone n) A b c X ∧
      X.val.PosSemidef ∧
      (⟪c, X⟫_ℝ : EReal) = conicDualValue (psdCone n) A b c ∧
      conicDualValue (psdCone n) A b c = conicPrimalValue (psdCone n) A b c := by
  have hy₀_int : c - A.adjoint y₀ ∈
      interior (ProperCone.innerDual (psdCone n : Set (SymMatrix n)) : Set (SymMatrix n)) := by
    rw [(isSelfDualCone_psdCone (n := n)).innerDual_eq]
    exact mem_interior_psdCone_iff.mpr hy₀
  obtain ⟨X, hX_opt, hcX, hgap⟩ := conic_primal_attainment_of_dualSlater hX₁ hy₀_int
  exact ⟨X, hX_opt, mem_psdCone_iff.mp hX_opt.1.1, hcX, hgap⟩

/-- **Linear matrix inequality (LMI) strong duality under Slater.** Given a convex objective `f`
on `s ⊆ E` and an affine LMI `B - A x ∈ psdCone n` (equivalently `(B - A x).val.PosSemidef`),
if there exists `x₀ ∈ s` with `(B - A x₀).val.PosDef`, then a PSD dual matrix multiplier
`Z ∈ psdCone n` attains the primal infimum.

This theorem differs from [vandenberghe1996] Section 3 by supporting an arbitrary convex objective
`f` on a normed space `E` rather than a linear objective on `ℝⁿ`. -/
@[main_result, cite vandenberghe1996 "Section 3, LMI Lagrangian strong duality"
  (relation := adapted)]
theorem sdp_ineq_strong_duality_of_slater {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (A : E →L[ℝ] SymMatrix n) (B : SymMatrix n)
    {x₀ : E} (hx₀ : x₀ ∈ s) (hslater : (B - A x₀).val.PosDef) :
    ∃ Z : SymMatrix n, Z.val.PosSemidef ∧
      conicIneqDualValue f s A B Z = conicIneqPrimalValue f s (psdCone n) A B := by
  obtain ⟨Z, hZ_mem, hgap⟩ :=
    conicIneq_strong_duality_of_slater hf (psdCone n) A B hx₀
      (mem_interior_psdCone_iff.mpr hslater)
  rw [(isSelfDualCone_psdCone (n := n)).innerDual_eq] at hZ_mem
  exact ⟨Z, mem_psdCone_iff.mp hZ_mem, hgap⟩

end SDPDuality

end OptimizationDynamics.ConvexDuality
