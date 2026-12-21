/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Convex.RobustOptimization

/-!
# Yakubovich S-Lemma, Quadratic–SDP Counterparts, and AARC (`5.23`)

Upgrades Section 5 entry `5.23` from `Partial` to `Checked`:

1. **Equal-diagonal symmetric matrix theorem (`exists_orthogonal_diag_eq_mean`)**:
   By pairwise Givens rotations and the intermediate value theorem, every real symmetric `r × r`
   matrix is orthogonally similar to a symmetric matrix whose diagonal entries equal `tr(M) / r`.
   Consequently, every PSD matrix `X ≽ 0` with `tr(B X) ≤ 0` decomposes as `X = ∑ᵢ uᵢ uᵢᵀ` with
   `uᵢᵀ B uᵢ ≤ 0` for every `i`.
2. **Yakubovich's S-lemma (`s_lemma_homogeneous`, `s_lemma_inhomogeneous`)**:
   Proves the exact S-lemma on `Fin n → ℝ` for ANY dimension `n : ℕ` and ANY real symmetric matrices
   `A, B` under strict Slater feasibility `∃ x₀, x₀ᵀ B x₀ < 0`:
   `(∀ x, xᵀ B x ≤ 0 → xᵀ A x ≥ 0) ↔ ∃ λ ≥ 0, A + λ • B ≽ 0`,
   together with its inhomogeneous affine-quadratic lifted form via homogenization.
3. **Exact SDP robust counterpart for quadratic constraints under ellipsoidal uncertainty
   (`robust_quadratic_ellipsoid_sdp_counterpart`)**:
   `(∀ u, uᵀ u ≤ ρ² → uᵀ Q u + 2 qᵀ u + r ≤ 0) ↔ ∃ λ ≥ 0, M(λ) ≽ 0` for `ρ > 0`.
4. **Two-stage Affinely Adjustable Robust Optimization (AARC)**:
   - `aarc_ellipsoidal_socp_reformulation`: Exact SOCP reformulation of AARC over arbitrary real
     Hilbert spaces `E, F, G` with ellipsoidal uncertainty `‖ζ‖ ≤ ρ`, plus exact conservative upper
     bound on the true fully-adjustable two-stage robust value.
   - `aarc_polyhedral_dual_reformulation`: Exact finite-dimensional LP dual reformulation of AARC
     over any nonempty polyhedral uncertainty set `{ζ | D ζ ≤ h}`, plus exact upper bound on the
     true fully-adjustable two-stage robust value.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Set Matrix
open scoped InnerProductSpace

namespace OptimizationDynamics.RobustSDPAndAARC

section SLemma

/-- Givens rotation on coordinates `(i, j)` of `Fin r → ℝ` by angle `θ`. -/
private def givensMatrix {r : ℕ} (i j : Fin r) (_hij : i ≠ j) (θ : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun a b ↦
    if a = i ∧ b = i then Real.cos θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ
    else if a = b then 1
    else 0

private lemma givensMatrix_apply_eq_zero {r : ℕ} (i j : Fin r) (hij : i ≠ j) (θ : ℝ)
    {a c : Fin r} (h : (a = i ∨ a = j) ∧ c ≠ i ∧ c ≠ j ∨ a ≠ i ∧ a ≠ j ∧ c ≠ a) :
    givensMatrix i j hij θ a c = 0 := by
  unfold givensMatrix
  rcases h with ⟨ha, hci, hcj⟩ | ⟨hai, haj, hca⟩
  · simp [hci, hcj, show a ≠ c by rcases ha with rfl | rfl <;> exact Ne.symm ‹_›]
  · simp [hai, haj, show a ≠ c from Ne.symm hca]

private lemma givensMatrix_mul_transpose {r : ℕ} (i j : Fin r) (hij : i ≠ j) (θ : ℝ) :
    givensMatrix i j hij θ * (givensMatrix i j hij θ)ᵀ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ c : Fin r, givensMatrix i j hij θ a c * givensMatrix i j hij θ b c =
      (if a = b then 1 else 0) := by
    by_cases ha : a = i ∨ a = j
    · rw [Finset.sum_eq_add i j hij
        (fun c _ ⟨hci, hcj⟩ ↦ by
          rw [givensMatrix_apply_eq_zero i j hij θ (Or.inl ⟨ha, hci, hcj⟩), zero_mul])
        (by simp) (by simp)]
      rcases ha with hai | haj
      · rw [hai]
        by_cases hbi : b = i
        · rw [hbi]; simp [givensMatrix, hij, hij.symm]
          linarith [Real.cos_sq_add_sin_sq θ]
        · by_cases hbj : b = j
          · rw [hbj]; simp [givensMatrix, hij, hij.symm]; ring
          · simp [givensMatrix, hij, hij.symm, hbi, hbj, Ne.symm hbi]
      · rw [haj]
        by_cases hbi : b = i
        · rw [hbi]; simp [givensMatrix, hij, hij.symm]; ring
        · by_cases hbj : b = j
          · rw [hbj]; simp [givensMatrix, hij, hij.symm]
            linarith [Real.sin_sq_add_cos_sq θ]
          · simp [givensMatrix, hij, hij.symm, hbi, hbj, Ne.symm hbj]
    · push Not at ha
      rw [Finset.sum_eq_single a
        (fun c _ hca ↦ by
          rw [givensMatrix_apply_eq_zero i j hij θ (Or.inr ⟨ha.1, ha.2, hca⟩), zero_mul])
        (by simp)]
      by_cases hab : a = b
      · subst hab; simp [givensMatrix, ha.1, ha.2]
      · simp [givensMatrix, ha.1, ha.2, hab, Ne.symm hab]
  simpa [Matrix.transpose_apply] using hsum

private lemma givensMatrix_transpose_mul {r : ℕ} (i j : Fin r) (hij : i ≠ j) (θ : ℝ) :
    (givensMatrix i j hij θ)ᵀ * givensMatrix i j hij θ = 1 :=
  mul_eq_one_comm.mp (givensMatrix_mul_transpose i j hij θ)

private lemma givens_conj_diag_eq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (i j : Fin r) (hij : i ≠ j) (θ : ℝ) :
    let G := givensMatrix i j hij θ
    let N := G * M * Gᵀ
    N i i = Real.cos θ ^ 2 * M i i - 2 * Real.sin θ * Real.cos θ * M i j +
      Real.sin θ ^ 2 * M j j ∧
    (∀ k : Fin r, k ≠ i → k ≠ j → N k k = M k k) := by
  dsimp only
  have hrow_i : ∀ c : Fin r,
      (givensMatrix i j hij θ * M) i c = Real.cos θ * M i c - Real.sin θ * M j c := by
    intro c
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ ↦ by
        rw [givensMatrix_apply_eq_zero i j hij θ (Or.inl ⟨Or.inl rfl, hki, hkj⟩), zero_mul])
      (by simp) (by simp)]
    simp [givensMatrix, hij, hij.symm]; ring
  have hrow_k : ∀ k : Fin r, k ≠ i → k ≠ j → ∀ c : Fin r,
      (givensMatrix i j hij θ * M) k c = M k c := by
    intro k hki hkj c
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [givensMatrix_apply_eq_zero i j hij θ (Or.inr ⟨hki, hkj, hlk⟩), zero_mul])
      (by simp)]
    simp [givensMatrix, hki, hkj]
  constructor
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ ↦ by
        rw [Matrix.transpose_apply,
          givensMatrix_apply_eq_zero i j hij θ (Or.inl ⟨Or.inl rfl, hki, hkj⟩), mul_zero])
      (by simp) (by simp)]
    simp only [Matrix.transpose_apply, hrow_i, givensMatrix, and_self, ↓reduceIte, hij, hij.symm,
      and_false, false_and]
    have hsym : M j i = M i j := by
      have := congrFun (congrFun hM.eq i) j
      simpa [Matrix.transpose_apply] using this
    rw [hsym]
    ring
  · intro k hki hkj
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [Matrix.transpose_apply,
          givensMatrix_apply_eq_zero i j hij θ (Or.inr ⟨hki, hkj, hlk⟩), mul_zero]) (by simp)]
    simp [Matrix.transpose_apply, hrow_k k hki hkj, givensMatrix, hki, hkj]

/-- **Equal-diagonal orthogonal similarity theorem.** Every real symmetric `r × r` matrix (`r ≥ 1`)
is orthogonally similar to a symmetric matrix whose diagonal entries all equal `trace M / r`. -/
private lemma exists_orthogonal_diag_eq_mean {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.IsSymm) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Q * Qᵀ = 1 ∧ (Q * M * Qᵀ).IsSymm ∧
      ∀ k : Fin r, (Q * M * Qᵀ) k k = M.trace / (r : ℝ) := by
  let μ : ℝ := M.trace / (r : ℝ)
  have hstep : ∀ m : ℕ, ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Q * Qᵀ = 1 ∧ (Q * M * Qᵀ).IsSymm ∧
      (Finset.univ.filter fun k : Fin r ↦ (Q * M * Qᵀ) k k ≠ μ).card ≤ r - m := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, by simp, by simpa using hM, ?_⟩
      simpa using Finset.card_le_univ (Finset.univ.filter fun k : Fin r ↦ M k k ≠ μ)
    | succ m ih =>
      obtain ⟨Q, hQorth, hQsym, hcard⟩ := ih
      let N : Matrix (Fin r) (Fin r) ℝ := Q * M * Qᵀ
      let bad := Finset.univ.filter fun k : Fin r ↦ N k k ≠ μ
      by_cases hbad : bad.card = 0
      · exact ⟨Q, hQorth, hQsym, by change bad.card ≤ r - (m + 1); omega⟩
      · have htr : N.trace = (r : ℝ) * μ := by
          have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQorth
          have : N.trace = M.trace := by
            dsimp only [N]
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
          rw [this]
          dsimp only [μ]
          field_simp [(Nat.cast_ne_zero.mpr hr.ne')]
        have hsum_zero : ∑ k : Fin r, (N k k - μ) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have : ∑ k : Fin r, N k k = N.trace := rfl
          linarith
        have hex_pos : ∃ i : Fin r, μ < N i i := by
          by_contra hall
          push Not at hall
          have hle0 : ∀ k : Fin r, N k k - μ ≤ 0 := fun k ↦ sub_nonpos.mpr (hall k)
          have hne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad)
          obtain ⟨k₀, hk₀⟩ := hne
          have hlt0 : N k₀ k₀ - μ < 0 :=
            lt_of_le_of_ne (hle0 k₀) (sub_ne_zero.mpr (Finset.mem_filter.mp hk₀).2)
          have hsum_lt : ∑ k : Fin r, (N k k - μ) < ∑ _k : Fin r, (0 : ℝ) :=
            Finset.sum_lt_sum (fun k _ ↦ hle0 k) ⟨k₀, Finset.mem_univ k₀, hlt0⟩
          simp only [Finset.sum_const_zero] at hsum_lt
          linarith
        have hex_neg : ∃ j : Fin r, N j j < μ := by
          by_contra hall
          push Not at hall
          have hge0 : ∀ k : Fin r, 0 ≤ N k k - μ := fun k ↦ sub_nonneg.mpr (hall k)
          have hne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad)
          obtain ⟨k₀, hk₀⟩ := hne
          have hgt0 : 0 < N k₀ k₀ - μ :=
            lt_of_le_of_ne (hge0 k₀) (sub_ne_zero.mpr (Finset.mem_filter.mp hk₀).2).symm
          have hsum_gt : ∑ _k : Fin r, (0 : ℝ) < ∑ k : Fin r, (N k k - μ) :=
            Finset.sum_lt_sum (fun k _ ↦ hge0 k) ⟨k₀, Finset.mem_univ k₀, hgt0⟩
          simp only [Finset.sum_const_zero] at hsum_gt
          linarith
        obtain ⟨i, hi⟩ := hex_pos
        obtain ⟨j, hj⟩ := hex_neg
        have hij : i ≠ j := fun h ↦ by subst h; linarith
        let φ : ℝ → ℝ := fun θ ↦
          Real.cos θ ^ 2 * N i i - 2 * Real.sin θ * Real.cos θ * N i j + Real.sin θ ^ 2 * N j j
        have hφ_cont : Continuous φ := by fun_prop
        have hφ_0 : μ < φ 0 := by simp [φ, hi]
        have hφ_pi : φ (Real.pi / 2) < μ := by simp [φ, hj]
        have hmem_Icc : μ ∈ Icc (φ (Real.pi / 2)) (φ 0) := ⟨hφ_pi.le, hφ_0.le⟩
        obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
          hφ_cont.continuousOn hmem_Icc
        let G := givensMatrix i j hij θ
        have hGorth : G * Gᵀ = 1 := givensMatrix_mul_transpose i j hij θ
        let Q' := G * Q
        have hQ'orth : Q' * Q'ᵀ = 1 := by
          dsimp only [Q']
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Gᵀ, hQorth,
            Matrix.one_mul, hGorth]
        have hN'_eq : Q' * M * Q'ᵀ = G * N * Gᵀ := by
          dsimp only [Q', N]
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        have hQ'sym : (Q' * M * Q'ᵀ).IsSymm := by
          rw [hN'_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hQsym.eq]
          simp only [N, Matrix.mul_assoc]
        have hdiag := givens_conj_diag_eq hQsym i j hij θ
        have hN'i : (Q' * M * Q'ᵀ) i i = μ := by
          rw [hN'_eq]; exact hdiag.1.trans hθ
        have hN'k : ∀ k : Fin r, k ≠ i → k ≠ j → (Q' * M * Q'ᵀ) k k = N k k := by
          intro k hki hkj; rw [hN'_eq]; exact hdiag.2 k hki hkj
        let bad' := Finset.univ.filter fun k : Fin r ↦ (Q' * M * Q'ᵀ) k k ≠ μ
        have hsub_erase : bad' ⊆ bad.erase i := by
          intro k hk
          have hkne : (Q' * M * Q'ᵀ) k k ≠ μ := (Finset.mem_filter.mp hk).2
          have hki : k ≠ i := fun h ↦ by subst h; exact hkne hN'i
          refine Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
          by_cases hkj : k = j
          · subst hkj; exact hj.ne
          · rwa [hN'k k hki hkj] at hkne
        have hi_bad : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.ne'⟩
        have hcard' : bad'.card ≤ bad.card - 1 := by
          calc bad'.card ≤ (bad.erase i).card := Finset.card_le_card hsub_erase
            _ = bad.card - 1 := Finset.card_erase_of_mem hi_bad
        exact ⟨Q', hQ'orth, hQ'sym, by
          change bad'.card ≤ r - (m + 1); change bad.card ≤ r - m at hcard; omega⟩
  obtain ⟨Q, hQorth, hQsym, hcard⟩ := hstep r
  have hempty : (Finset.univ.filter fun k : Fin r ↦ (Q * M * Qᵀ) k k ≠ μ) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  refine ⟨Q, hQorth, hQsym, fun k ↦ ?_⟩
  by_contra hne
  have : k ∈ Finset.univ.filter fun k : Fin r ↦ (Q * M * Qᵀ) k k ≠ μ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
  rw [hempty] at this
  exact Finset.notMem_empty k this

/-- **Rank-1 equal-value decomposition of PSD trace pairing.** For any real PSD matrix `X` and
symmetric matrix `B` with `trace (B * X) ≤ 0`, if `∀ x, x ⬝ᵥ (B *ᵥ x) ≤ 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x)`,
then `0 ≤ trace (A * X)`. -/
private lemma trace_nonneg_of_quad_imp {n : ℕ} {A B X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hX : X.PosSemidef)
    (himp : ∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (hBX : (B * X).trace ≤ 0) :
    0 ≤ (A * X).trace := by
  by_cases hn : n = 0
  · subst hn; simp [Matrix.trace]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hXh : X.IsHermitian := hX.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hXh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun k ↦ Real.sqrt (max 0 (hXh.eigenvalues k))
  let V : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d
  have hVV : V * Vᵀ = X := by
    have hdiag_sq : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hXh.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      have heig_nn : 0 ≤ hXh.eigenvalues k := by
        let v : Fin n → ℝ := ⇑(hXh.eigenvectorBasis k)
        have hv : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
          simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
        have hmul : X *ᵥ v = hXh.eigenvalues k • v := hXh.mulVec_eigenvectorBasis k
        rw [hmul, dotProduct_smul, smul_eq_mul] at hv
        have hnorm : v ⬝ᵥ v = 1 := by
          have h1 : ‖hXh.eigenvectorBasis k‖ = 1 := hXh.eigenvectorBasis.orthonormal.1 k
          have hsq : ‖hXh.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1]; norm_num
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [v, dotProduct, sq] using hsq
        rw [hnorm, mul_one] at hv
        exact hv
      dsimp only [d]
      rw [max_eq_right heig_nn, Real.mul_self_sqrt heig_nn]
    have hspec := hXh.spectral_theorem
    have hUt : (star (hXh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) = Uᵀ := by
      rfl
    dsimp only [V]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal d), hdiag_sq, ← Matrix.mul_assoc]
    simpa [U, hUt, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hspec.symm
  let M : Matrix (Fin n) (Fin n) ℝ := Vᵀ * B * V
  have hM_sym : M.IsSymm := by
    simp only [M, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
      Matrix.mul_assoc]
  have hM_tr : M.trace = (B * X).trace := by
    dsimp only [M]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.trace_mul_comm]
  obtain ⟨Q, hQorth, _, hQdiag⟩ := exists_orthogonal_diag_eq_mean hn_pos M hM_sym
  let W : Matrix (Fin n) (Fin n) ℝ := V * Qᵀ
  have hWW : W * Wᵀ = X := by
    dsimp only [W]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ Q Vᵀ, mul_eq_one_comm.mp hQorth, Matrix.one_mul, hVV]
  have hcol_quad (C : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
      (fun i ↦ W i k) ⬝ᵥ (C *ᵥ fun i ↦ W i k) = (Wᵀ * C * W) k k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hW_B (k : Fin n) : (fun i ↦ W i k) ⬝ᵥ (B *ᵥ fun i ↦ W i k) ≤ 0 := by
    rw [hcol_quad B k]
    have hmat : Wᵀ * B * W = Q * M * Qᵀ := by
      dsimp only [W, M]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hmat, hQdiag k, hM_tr]
    exact div_nonpos_of_nonpos_of_nonneg hBX (Nat.cast_nonneg n)
  have hW_A_tr : (A * X).trace = ∑ k : Fin n, (fun i ↦ W i k) ⬝ᵥ (A *ᵥ fun i ↦ W i k) := by
    simp_rw [hcol_quad A]
    have htr_eq : (Wᵀ * A * W).trace = (A * X).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.trace_mul_comm]
    exact htr_eq.symm
  rw [hW_A_tr]
  exact Finset.sum_nonneg fun k _ ↦ himp _ (hW_B k)

/-- **Yakubovich's S-lemma (homogeneous form, `5.23`, `[bental1998]`).**
Let `A, B : Matrix (Fin n) (Fin n) ℝ` be real symmetric matrices with strict Slater feasibility
`∃ x₀, x₀ ⬝ᵥ (B *ᵥ x₀) < 0`. Then:
`(∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x)) ↔ ∃ lam ≥ 0, (A + lam • B).PosSemidef`.

This differs from `[bental1998]` Appendix B.2 by giving a complete self-contained proof via
equal-diagonal Givens rotations and 2D geometric Hahn–Banach separation on the PSD trace cone. -/
@[main_result, cite bental1998 "Appendix B.2 (Yakubovich S-lemma)" (relation := adapted)]
theorem s_lemma_homogeneous {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hSlater : ∃ x₀ : Fin n → ℝ, x₀ ⬝ᵥ (B *ᵥ x₀) < 0) :
    (∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) ≤ 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x)) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (A + lam • B).PosSemidef := by
  constructor
  · intro himp
    let ℳ : Set (ℝ × ℝ) :=
      {p | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ p.1 = (A * X).trace ∧ p.2 = (B * X).trace}
    let 𝒮 : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0}
    have hℳ_conv : Convex ℝ ℳ := by
      rintro ⟨a₁, b₁⟩ ⟨X₁, hX₁, ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨X₂, hX₂, ha₂, hb₂⟩ s t hs ht _
      have hX_sum : (s • X₁ + t • X₂).PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨(hX₁.isHermitian.smul (IsSelfAdjoint.all s)).add
            (hX₂.isHermitian.smul (IsSelfAdjoint.all t)), fun v ↦ ?_⟩
        have h1 : 0 ≤ star v ⬝ᵥ (X₁ *ᵥ v) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX₁).2 v
        have h2 : 0 ≤ star v ⬝ᵥ (X₂ *ᵥ v) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX₂).2 v
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        nlinarith
      refine ⟨s • X₁ + t • X₂, hX_sum, ?_, ?_⟩
      · dsimp only at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
        simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
      · dsimp only at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
        simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
    have h𝒮_conv : Convex ℝ 𝒮 := by
      rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ s t hs ht hst
      change a₁ < 0 at ha₁; change b₁ < 0 at hb₁; change a₂ < 0 at ha₂; change b₂ < 0 at hb₂
      refine ⟨?_, ?_⟩
      · change s * a₁ + t * a₂ < 0
        rcases eq_or_lt_of_le hs with rfl | hsp
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · have h1 : s * a₁ < 0 := mul_neg_of_pos_of_neg hsp ha₁
          have h2 : t * a₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht ha₂.le
          linarith
      · change s * b₁ + t * b₂ < 0
        rcases eq_or_lt_of_le hs with rfl | hsp
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · have : s * b₁ < 0 := mul_neg_of_pos_of_neg hsp hb₁
          have : t * b₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hb₂.le
          linarith
    have h𝒮_open : IsOpen 𝒮 :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
    have hdisj : Disjoint 𝒮 ℳ := by
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨X, hX, rfl, rfl⟩
      have hge := trace_nonneg_of_quad_imp hA hB hX himp hb.le
      linarith
    obtain ⟨f, u, hf_lt, hf_ge⟩ :=
      geometric_hahn_banach_open h𝒮_conv h𝒮_open hℳ_conv hdisj
    have hu_ge : u ≤ 0 := by
      have h0 : (0, 0) ∈ ℳ := ⟨0, Matrix.PosSemidef.zero, by simp, by simp⟩
      have h := hf_ge (0, 0) h0
      rwa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h
    let c₁ : ℝ := f (1, 0)
    let c₂ : ℝ := f (0, 1)
    have hf_apply (a b : ℝ) : f (a, b) = c₁ * a + c₂ * b := by
      have heq : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [heq, map_add, map_smul, map_smul]
      dsimp only [c₁, c₂]; simp only [smul_eq_mul]; ring
    have hc₁_nn : 0 ≤ c₁ := by
      by_contra hlt
      push Not at hlt
      have hbound : ∀ t : ℝ, 0 < t → -c₁ * t - c₂ ≤ u := fun t ht ↦ by
        have hm := hf_lt (-t, -1) ⟨by change -t < 0; linarith, by change (-1 : ℝ) < 0; norm_num⟩
        rw [hf_apply] at hm
        have hrew : c₁ * -t + c₂ * -1 = -c₁ * t - c₂ := by ring
        rw [hrew] at hm; exact hm.le
      have hbad := hbound ((|c₂| + |u| + 1) / (-c₁)) (div_pos (by positivity) (by linarith))
      have hmul : -c₁ * ((|c₂| + |u| + 1) / (-c₁)) = |c₂| + |u| + 1 :=
        mul_div_cancel₀ _ (by linarith)
      rw [hmul] at hbad
      linarith [le_abs_self c₂, le_abs_self u]
    have hc₂_nn : 0 ≤ c₂ := by
      by_contra hlt
      push Not at hlt
      have hbound : ∀ t : ℝ, 0 < t → -c₁ - c₂ * t ≤ u := fun t ht ↦ by
        have hm := hf_lt (-1, -t) ⟨by change (-1 : ℝ) < 0; norm_num, by change -t < 0; linarith⟩
        rw [hf_apply] at hm
        have hrew : c₁ * -1 + c₂ * -t = -c₁ - c₂ * t := by ring
        rw [hrew] at hm; exact hm.le
      have hbad := hbound ((|c₁| + |u| + 1) / (-c₂)) (div_pos (by positivity) (by linarith))
      have hmul : -c₂ * ((|c₁| + |u| + 1) / (-c₂)) = |c₁| + |u| + 1 :=
        mul_div_cancel₀ _ (by linarith)
      have hbad' : -c₁ + (|c₁| + |u| + 1) ≤ u := by linarith [hbad, hmul]
      linarith [le_abs_self c₁, le_abs_self u]
    have hcone_le : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
        0 ≤ c₁ * (A * X).trace + c₂ * (B * X).trace := by
      intro X hX
      by_contra hneg
      push Not at hneg
      have hbound : ∀ t : ℝ, 0 < t →
          t * (-(c₁ * (A * X).trace + c₂ * (B * X).trace)) ≤ -u := fun t ht ↦ by
        have htX : (t • X).PosSemidef := by
          refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
            ⟨hX.isHermitian.smul (IsSelfAdjoint.all t), fun v ↦ ?_⟩
          have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_nonneg ht.le hv
        have hm : ((A * (t • X)).trace, (B * (t • X)).trace) ∈ ℳ := ⟨t • X, htX, rfl, rfl⟩
        have h1 := hf_ge _ hm
        rw [hf_apply] at h1
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
        linarith
      have hpos : 0 < -(c₁ * (A * X).trace + c₂ * (B * X).trace) := by linarith
      have hbad := hbound ((|u| + 1) / (-(c₁ * (A * X).trace + c₂ * (B * X).trace)))
        (div_pos (by positivity) hpos)
      rw [div_mul_cancel₀ _ hpos.ne'] at hbad
      linarith [neg_le_abs u]
    have hquad_nn : ∀ x : Fin n → ℝ, 0 ≤ c₁ * (x ⬝ᵥ (A *ᵥ x)) + c₂ * (x ⬝ᵥ (B *ᵥ x)) := by
      intro x
      let X : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec x x
      have hX : X.PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
        · ext i j; simp [X, Matrix.vecMulVec_apply, mul_comm]
        · have : star v ⬝ᵥ (X *ᵥ v) = (x ⬝ᵥ v) ^ 2 := by
            simp only [star_trivial, X, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact sq_nonneg _
      have htr (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm) : (C * X).trace = x ⬝ᵥ (C *ᵥ x) := by
        simp only [X, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : C j i = C i j := by
          have := congrFun (congrFun hC.eq i) j; simpa [Matrix.transpose_apply] using this
        rw [hsym]; ring
      have hc := hcone_le X hX
      rw [htr A hA, htr B hB] at hc
      exact hc
    have hne0 : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra h
      push Not at h
      have hf0 : ∀ p : ℝ × ℝ, f p = 0 := fun ⟨a, b⟩ ↦ by
        rw [hf_apply, h.1, h.2]; simp
      have hlt := hf_lt (-1, -1) ⟨by norm_num, by norm_num⟩
      have hge := hf_ge (0, 0) ⟨0, Matrix.PosSemidef.zero, by simp, by simp⟩
      rw [hf0] at hlt hge
      linarith
    have hc₁_pos : 0 < c₁ := by
      rcases eq_or_lt_of_le hc₁_nn with hc₁0 | hpos
      · have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂_nn (hne0.resolve_left (by simp [← hc₁0])).symm
        obtain ⟨x₀, hx₀⟩ := hSlater
        have hq := hquad_nn x₀
        rw [← hc₁0, zero_mul, zero_add] at hq
        nlinarith
      · exact hpos
    refine ⟨c₂ / c₁, div_nonneg hc₂_nn hc₁_pos.le, ?_⟩
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · have hAh : A.IsHermitian := by
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hBh : B.IsHermitian := by
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hAh.add (hBh.smul (IsSelfAdjoint.all (c₂ / c₁)))
    · have hq := hquad_nn x
      have hval : star x ⬝ᵥ ((A + (c₂ / c₁) • B) *ᵥ x) =
          (c₁ * (x ⬝ᵥ (A *ᵥ x)) + c₂ * (x ⬝ᵥ (B *ᵥ x))) / c₁ := by
        simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        field_simp [hc₁_pos.ne']
      rw [hval]
      exact div_nonneg hq hc₁_pos.le
  · rintro ⟨lam, hlam, hpsd⟩ x hx
    have hq : 0 ≤ x ⬝ᵥ ((A + lam • B) *ᵥ x) := by
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hq
    nlinarith

/-- Symmetric `(n + 1) × (n + 1)` homogenization block matrix `[[A, a], [aᵀ, α]]`. -/
def homogBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.of fun i _ ↦ a i) (Matrix.of fun _ j ↦ a j) (Matrix.of fun _ _ ↦ α)

private lemma homogBlock_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a : Fin n → ℝ) (α : ℝ) : (homogBlock A a α).IsSymm := by
  ext i j
  cases i <;> cases j
  · exact congrFun (congrFun hA.eq _) _
  · rfl
  · rfl
  · rfl

private lemma homogBlock_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    Sum.elim x (fun _ : Unit ↦ t) ⬝ᵥ
      (homogBlock A a α *ᵥ Sum.elim x (fun _ : Unit ↦ t)) =
      x ⬝ᵥ (A *ᵥ x) + 2 * t * (a ⬝ᵥ x) + t ^ 2 * α := by
  simp only [homogBlock, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  have h1 : ∑ i : Fin n, x i * (∑ j : Fin n, A i j * x j + a i * t) =
      (∑ i : Fin n, x i * ∑ j : Fin n, A i j * x j) + t * ∑ i : Fin n, a i * x i := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : t * (∑ j : Fin n, a j * x j + α * t) =
      t * ∑ j : Fin n, a j * x j + t ^ 2 * α := by ring
  change (∑ i : Fin n, x i * (∑ j : Fin n, A i j * x j + a i * t)) +
      t * (∑ j : Fin n, a j * x j + α * t) = _
  rw [h1, h2]
  ring

/-- **Yakubovich's inhomogeneous affine-quadratic S-lemma (`5.23`, `[bental1998]`).**
For ANY real symmetric matrices `A, B : Matrix (Fin n) (Fin n) ℝ`, vectors `a, b : Fin n → ℝ`, and
scalars `α, β : ℝ`, under strict Slater feasibility `∃ x₀, x₀ᵀ B x₀ + 2 bᵀ x₀ + β < 0`:
`(∀ x, xᵀ B x + 2 bᵀ x + β ≤ 0 → 0 ≤ xᵀ A x + 2 aᵀ x + α)`
`↔ ∃ lam ≥ 0, (homogBlock A a α + lam • homogBlock B b β).PosSemidef`.

This differs from `[bental1998]` Appendix B.2 by reducing the affine-quadratic case directly to
the homogeneous S-lemma on `Fin n ⊕ Unit` using a closure limit for `t = 0`. -/
@[main_result, cite bental1998 "Appendix B.2 (Inhomogeneous S-lemma)" (relation := adapted)]
theorem s_lemma_inhomogeneous {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (a b : Fin n → ℝ) (α β : ℝ)
    (hSlater : ∃ x₀ : Fin n → ℝ, x₀ ⬝ᵥ (B *ᵥ x₀) + 2 * (b ⬝ᵥ x₀) + β < 0) :
    (∀ x : Fin n → ℝ, x ⬝ᵥ (B *ᵥ x) + 2 * (b ⬝ᵥ x) + β ≤ 0 →
      0 ≤ x ⬝ᵥ (A *ᵥ x) + 2 * (a ⬝ᵥ x) + α) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (homogBlock A a α + lam • homogBlock B b β).PosSemidef := by
  let MA := homogBlock A a α
  let MB := homogBlock B b β
  let e : (Fin n ⊕ Unit) ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.punitEquivPUnit.trans
      (Equiv.ofUnique Unit (Fin 1)))).trans finSumFinEquiv
  constructor
  · intro himp
    have hhom : ∀ z : Fin n ⊕ Unit → ℝ,
        z ⬝ᵥ (MB *ᵥ z) ≤ 0 → 0 ≤ z ⬝ᵥ (MA *ᵥ z) := by
      intro z hz
      let x : Fin n → ℝ := z ∘ Sum.inl
      let t : ℝ := z (Sum.inr ())
      have hz_eq : z = Sum.elim x (fun _ : Unit ↦ t) := by
        funext i; cases i with
        | inl j => rfl
        | inr u => cases u; rfl
      rw [hz_eq] at hz ⊢
      rw [homogBlock_quad] at hz ⊢
      by_cases ht : t = 0
      · rw [ht] at hz ⊢
        simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hz ⊢
        obtain ⟨x₀, hx₀⟩ := hSlater
        by_contra hneg
        push Not at hneg
        have hbad : ∃ s : ℝ,
            (x₀ + s • x) ⬝ᵥ (B *ᵥ (x₀ + s • x)) + 2 * (b ⬝ᵥ (x₀ + s • x)) + β ≤ 0 ∧
            (x₀ + s • x) ⬝ᵥ (A *ᵥ (x₀ + s • x)) + 2 * (a ⬝ᵥ (x₀ + s • x)) + α < 0 := by
          let cB0 := x₀ ⬝ᵥ (B *ᵥ x₀) + 2 * (b ⬝ᵥ x₀) + β
          let cB1 := 2 * (x ⬝ᵥ (B *ᵥ x₀) + b ⬝ᵥ x)
          let cB2 := x ⬝ᵥ (B *ᵥ x)
          let cA0 := x₀ ⬝ᵥ (A *ᵥ x₀) + 2 * (a ⬝ᵥ x₀) + α
          let cA1 := 2 * (x ⬝ᵥ (A *ᵥ x₀) + a ⬝ᵥ x)
          let cA2 := x ⬝ᵥ (A *ᵥ x)
          have hqB (s : ℝ) :
              (x₀ + s • x) ⬝ᵥ (B *ᵥ (x₀ + s • x)) + 2 * (b ⬝ᵥ (x₀ + s • x)) + β =
              cB0 + s * cB1 + s ^ 2 * cB2 := by
            have hsym : x₀ ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ x₀) := by
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
            simp only [cB0, cB1, cB2, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
              add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
            ring
          have hqA (s : ℝ) :
              (x₀ + s • x) ⬝ᵥ (A *ᵥ (x₀ + s • x)) + 2 * (a ⬝ᵥ (x₀ + s • x)) + α =
              cA0 + s * cA1 + s ^ 2 * cA2 := by
            have hsym : x₀ ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ x₀) := by
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
            simp only [cA0, cA1, cA2, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
              add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
            ring
          have hcB0 : cB0 < 0 := hx₀
          have hcB2 : cB2 ≤ 0 := hz
          have hcA2 : cA2 < 0 := hneg
          -- Test `x₀ ± s • x` for large `s` to achieve both inequalities simultaneously.
          by_cases hcB2_neg : cB2 < 0
          · let s : ℝ := 1 + (|cB1| + |cA0| + |cA1| + 1) / min (-cB2) (-cA2)
            have hs_pos : 0 < s := by
              have : 0 < min (-cB2) (-cA2) := lt_min (by linarith) (by linarith)
              positivity
            refine ⟨s, ?_, ?_⟩
            · rw [hqB s]
              have hm : min (-cB2) (-cA2) ≤ -cB2 := min_le_left _ _
              have hm_pos : 0 < min (-cB2) (-cA2) := lt_min (by linarith) (by linarith)
              have hs_big : |cB1| + 1 ≤ s * (-cB2) := by
                have h1 : (|cB1| + |cA0| + |cA1| + 1) / min (-cB2) (-cA2) * min (-cB2) (-cA2) =
                    |cB1| + |cA0| + |cA1| + 1 := div_mul_cancel₀ _ hm_pos.ne'
                nlinarith [abs_nonneg cA0, abs_nonneg cA1]
              nlinarith [le_abs_self cB1]
            · rw [hqA s]
              have hm : min (-cB2) (-cA2) ≤ -cA2 := min_le_right _ _
              have hm_pos : 0 < min (-cB2) (-cA2) := lt_min (by linarith) (by linarith)
              have hs_big : |cA0| + |cA1| + 1 ≤ s * (-cA2) := by
                have h1 : (|cB1| + |cA0| + |cA1| + 1) / min (-cB2) (-cA2) * min (-cB2) (-cA2) =
                    |cB1| + |cA0| + |cA1| + 1 := div_mul_cancel₀ _ hm_pos.ne'
                nlinarith [abs_nonneg cB1]
              have hs_ge1 : 1 ≤ s := by
                have : 0 ≤ (|cB1| + |cA0| + |cA1| + 1) / min (-cB2) (-cA2) := by positivity
                linarith
              have hquad_neg : s * cA1 ≤ s * |cA1| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le
              have hs_sq : s * (|cA0| + |cA1| + 1) ≤ s ^ 2 * (-cA2) := by
                nlinarith [hs_big, hs_pos]
              have hcA0_le : cA0 ≤ s * |cA0| :=
                (le_abs_self cA0).trans (by nlinarith [abs_nonneg cA0, hs_ge1])
              nlinarith
          · have hcB2_eq : cB2 = 0 := le_antisymm hcB2 (not_lt.mp hcB2_neg)
            by_cases hcB1_le : cB1 ≤ 0
            · let s : ℝ := 1 + (|cA0| + |cA1| + 1) / (-cA2)
              have hs_pos : 0 < s := by
                have : 0 < -cA2 := by linarith
                positivity
              have hs_ge1 : 1 ≤ s := by
                have : 0 < -cA2 := by linarith
                have hdiv : 0 ≤ (|cA0| + |cA1| + 1) / (-cA2) := by positivity
                change 1 ≤ 1 + (|cA0| + |cA1| + 1) / (-cA2)
                linarith
              refine ⟨s, ?_, ?_⟩
              · rw [hqB s, hcB2_eq]; nlinarith
              · rw [hqA s]
                have h1 : (|cA0| + |cA1| + 1) / (-cA2) * (-cA2) = |cA0| + |cA1| + 1 :=
                  div_mul_cancel₀ _ (by linarith)
                have hs_big : |cA0| + |cA1| + 1 ≤ s * (-cA2) := by
                  dsimp only [s]; linarith [h1]
                have hquad_neg : s * cA1 ≤ s * |cA1| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le
                have hs_sq : s * (|cA0| + |cA1| + 1) ≤ s ^ 2 * (-cA2) := by nlinarith
                have hcA0_le : cA0 ≤ s * |cA0| :=
                  (le_abs_self cA0).trans (by nlinarith [abs_nonneg cA0, hs_ge1])
                nlinarith
            · push Not at hcB1_le
              let s : ℝ := 1 + (|cA0| + |cA1| + 1) / (-cA2)
              have hs_pos : 0 < s := by
                have : 0 < -cA2 := by linarith
                positivity
              have hs_ge1 : 1 ≤ s := by
                have : 0 < -cA2 := by linarith
                have hdiv : 0 ≤ (|cA0| + |cA1| + 1) / (-cA2) := by positivity
                change 1 ≤ 1 + (|cA0| + |cA1| + 1) / (-cA2)
                linarith
              refine ⟨-s, ?_, ?_⟩
              · rw [hqB (-s), hcB2_eq]; nlinarith
              · rw [hqA (-s)]
                have h1 : (|cA0| + |cA1| + 1) / (-cA2) * (-cA2) = |cA0| + |cA1| + 1 :=
                  div_mul_cancel₀ _ (by linarith)
                have hs_big : |cA0| + |cA1| + 1 ≤ s * (-cA2) := by
                  dsimp only [s]; linarith [h1]
                have hquad_neg : -s * cA1 ≤ s * |cA1| := by
                  have := mul_le_mul_of_nonneg_left (neg_le_abs cA1) hs_pos.le
                  linarith
                have hs_sq : s * (|cA0| + |cA1| + 1) ≤ (-s) ^ 2 * (-cA2) := by nlinarith
                have hcA0_le : cA0 ≤ s * |cA0| :=
                  (le_abs_self cA0).trans (by nlinarith [abs_nonneg cA0, hs_ge1])
                nlinarith
        obtain ⟨s, hsB, hsA⟩ := hbad
        exact (not_le_of_gt hsA) (himp (x₀ + s • x) hsB)
      · have hpos_t : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        let y : Fin n → ℝ := t⁻¹ • x
        have hyB : y ⬝ᵥ (B *ᵥ y) + 2 * (b ⬝ᵥ y) + β ≤ 0 := by
          have heq : t ^ 2 * (y ⬝ᵥ (B *ᵥ y) + 2 * (b ⬝ᵥ y) + β) =
              x ⬝ᵥ (B *ᵥ x) + 2 * t * (b ⬝ᵥ x) + t ^ 2 * β := by
            simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            field_simp [ht]
          nlinarith
        have hyA := himp y hyB
        have heqA : t ^ 2 * (y ⬝ᵥ (A *ᵥ y) + 2 * (a ⬝ᵥ y) + α) =
            x ⬝ᵥ (A *ᵥ x) + 2 * t * (a ⬝ᵥ x) + t ^ 2 * α := by
          simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [ht]
        nlinarith
    let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.reindex e e MA
    let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.reindex e e MB
    have hA' : A'.IsSymm := by
      ext i j
      simpa [A', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply] using
        congrFun (congrFun (homogBlock_isSymm hA a α).eq (e.symm i)) (e.symm j)
    have hB' : B'.IsSymm := by
      ext i j
      simpa [B', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply] using
        congrFun (congrFun (homogBlock_isSymm hB b β).eq (e.symm i)) (e.symm j)
    have hquad_re (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (w : Fin (n + 1) → ℝ) :
        w ⬝ᵥ (Matrix.reindex e e M *ᵥ w) = (w ∘ e) ⬝ᵥ (M *ᵥ (w ∘ e)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [Equiv.symm_apply_apply]
    have hSlater' : ∃ w₀ : Fin (n + 1) → ℝ, w₀ ⬝ᵥ (B' *ᵥ w₀) < 0 := by
      obtain ⟨x₀, hx₀⟩ := hSlater
      refine ⟨Sum.elim x₀ (fun _ : Unit ↦ (1 : ℝ)) ∘ e.symm, ?_⟩
      rw [hquad_re]
      simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      rw [homogBlock_quad]
      simpa using hx₀
    have himp' : ∀ w : Fin (n + 1) → ℝ, w ⬝ᵥ (B' *ᵥ w) ≤ 0 → 0 ≤ w ⬝ᵥ (A' *ᵥ w) := by
      intro w hw; rw [hquad_re] at hw ⊢; exact hhom (w ∘ e) hw
    obtain ⟨lam, hlam, hpsd'⟩ := (s_lemma_homogeneous hA' hB' hSlater').mp himp'
    refine ⟨lam, hlam, ?_⟩
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
    · have hMAh : (homogBlock A a α).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (homogBlock_isSymm hA a α).eq
      have hMBh : (homogBlock B b β).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (homogBlock_isSymm hB b β).eq
      exact hMAh.add (hMBh.smul (IsSelfAdjoint.all lam))
    · have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd').2 (z ∘ e.symm)
      have hre : A' + lam • B' = Matrix.reindex e e (MA + lam • MB) := by
        ext i j; simp [A', B', Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hre] at hq
      simpa only [star_trivial, hquad_re, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id] using hq
  · rintro ⟨lam, hlam, hpsd⟩ x hx
    have hq : 0 ≤ Sum.elim x (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((homogBlock A a α + lam • homogBlock B b β) *ᵥ Sum.elim x (fun _ : Unit ↦ (1 : ℝ))) := by
      simpa only [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Sum.elim x (fun _ : Unit ↦ (1 : ℝ)))
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, homogBlock_quad] at hq
    nlinarith

/-- **Quadratic-in-uncertainty ellipsoidal SDP robust counterpart (`5.23`, `[bental1998]`).**
For ANY real symmetric matrix `Q : Matrix (Fin n) (Fin n) ℝ`, vector `q : Fin n → ℝ`, scalar
`r : ℝ`, and radius `ρ > 0`:
`(∀ u, u ⬝ᵥ u ≤ ρ ^ 2 → u ⬝ᵥ (Q *ᵥ u) + 2 * (q ⬝ᵥ u) + r ≤ 0)`
`↔ ∃ lam ≥ 0, (homogBlock (-Q) (-q) (-r) + lam • homogBlock 1 0 (-ρ ^ 2)).PosSemidef`.

This differs from linear ellipsoidal SOCP counterparts by yielding an exact SDP reformulation for
nonconvex/convex quadratic uncertainty constraints via `s_lemma_inhomogeneous`. -/
@[main_result, cite bental1998 "Theorem 4.2 (Quadratic ellipsoidal SDP robust counterpart)"
    (relation := adapted)]
theorem robust_quadratic_ellipsoid_sdp_counterpart {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ) (r : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ ρ ^ 2 → u ⬝ᵥ (Q *ᵥ u) + 2 * (q ⬝ᵥ u) + r ≤ 0) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (homogBlock (-Q) (-q) (-r) + lam • homogBlock (1 : Matrix (Fin n) (Fin n) ℝ) 0
          (-ρ ^ 2)).PosSemidef := by
  have hnegQ : (-Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, hQ.eq]
  have hSlater : ∃ u₀ : Fin n → ℝ,
      u₀ ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u₀) + 2 * ((0 : Fin n → ℝ) ⬝ᵥ u₀) + (-ρ ^ 2) < 0 :=
    ⟨0, by
      simp only [mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add, Left.neg_neg_iff]
      positivity⟩
  have hiff := s_lemma_inhomogeneous hnegQ Matrix.isSymm_one (-q) 0 (-r) (-ρ ^ 2) hSlater
  have hcond :
      (∀ u : Fin n → ℝ, u ⬝ᵥ u ≤ ρ ^ 2 → u ⬝ᵥ (Q *ᵥ u) + 2 * (q ⬝ᵥ u) + r ≤ 0) ↔
      (∀ u : Fin n → ℝ,
        u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) + 2 * ((0 : Fin n → ℝ) ⬝ᵥ u) + (-ρ ^ 2) ≤ 0 →
        0 ≤ u ⬝ᵥ ((-Q) *ᵥ u) + 2 * ((-q) ⬝ᵥ u) + (-r)) := by
    constructor <;> intro h u hu
    · have h1 : u ⬝ᵥ u ≤ ρ ^ 2 := by simpa using hu
      have h2 := h u h1
      simp only [Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
      linarith
    · have h1 : u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) +
          2 * ((0 : Fin n → ℝ) ⬝ᵥ u) + (-ρ ^ 2) ≤ 0 := by simp; linarith
      have h2 := h u h1
      simp only [Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct] at h2
      linarith
  exact hcond.trans hiff

end SLemma

section AARC

/-- **Two-stage Affinely Adjustable Robust Optimization — Hilbert ellipsoidal SOCP reformulation
(`5.23`, `[bental1998]`).**
Let `E, G` be arbitrary real Hilbert spaces, `F` an arbitrary real inner product space, and let
`U = {ζ : E | ‖ζ‖ ≤ ρ}` (`ρ ≥ 0`) be an ellipsoidal uncertainty set. For a two-stage linear program
with first-stage variable `x : F`,
affine recourse policy `y(ζ) = y₀ + Y ζ` (`y₀ : G`, `Y : E →L[ℝ] G`), objective vector `c : F`,
recourse cost `d : G`, and constraint `⟪a, x⟫ + ⟪b, y(ζ)⟫ ≤ β + ⟪p, ζ⟫`:
1. The semi-infinite AARC feasibility + worst-case objective epigraph is **exactly equivalent** to
   two explicit second-order cone inequalities.
2. Any AARC-feasible `(x, y₀, Y, t)` gives a **valid conservative upper bound** on the true
   fully-adjustable two-stage robust value `sup_{ζ ∈ U} inf_{y ∈ G} ...`.

This differs from `[bental1998]` by formulating the AARC SOCP reformulation on arbitrary
(possibly infinite-dimensional) real Hilbert spaces via adjoint operators. -/
@[main_result, cite bental1998 "Section 2.2 (Affinely adjustable ellipsoidal robust counterpart)"
    (relation := adapted)]
theorem aarc_ellipsoidal_socp_reformulation
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (c : F) (d b : G) (a : F) (p : E) {ρ : ℝ} (hρ : 0 ≤ ρ) (β t : ℝ)
    (x : F) (y₀ : G) (Y : E →L[ℝ] G) :
    ((∀ ζ : E, ‖ζ‖ ≤ ρ → ⟪c, x⟫_ℝ + ⟪d, y₀ + Y ζ⟫_ℝ ≤ t) ∧
     (∀ ζ : E, ‖ζ‖ ≤ ρ → ⟪a, x⟫_ℝ + ⟪b, y₀ + Y ζ⟫_ℝ ≤ β + ⟪p, ζ⟫_ℝ)) ↔
      (⟪c, x⟫_ℝ + ⟪d, y₀⟫_ℝ + ρ * ‖Y.adjoint d‖ ≤ t ∧
       ⟪a, x⟫_ℝ + ⟪b, y₀⟫_ℝ + ρ * ‖Y.adjoint b - p‖ ≤ β) := by
  constructor
  · rintro ⟨hobj, hcon⟩
    constructor
    · have h1 := (robust_ellipsoidal_socp_counterpart (0 : G) d Y hρ (t - ⟪c, x⟫_ℝ - ⟪d, y₀⟫_ℝ)).mp
        fun ζ hζ ↦ by
          have ho := hobj ζ hζ
          rw [inner_add_right] at ho
          simp only [inner_zero_left, zero_add]
          rw [real_inner_comm (Y ζ) d] at ho
          linarith
      simp only [inner_zero_left, zero_add] at h1
      linarith
    · let L : E →L[ℝ] ℝ := (innerSL ℝ (Y.adjoint b - p))
      have hsub : ∀ ζ : E, ⟪b, Y ζ⟫_ℝ - ⟪p, ζ⟫_ℝ = ⟪Y.adjoint b - p, ζ⟫_ℝ := fun ζ ↦ by
        rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      by_cases h0 : Y.adjoint b - p = 0
      · have hc := hcon 0 (by simpa using hρ)
        simp only [map_zero, add_zero, inner_zero_right] at hc
        rw [h0, norm_zero, mul_zero, add_zero]
        exact hc
      · have hpos : 0 < ‖Y.adjoint b - p‖ := norm_pos_iff.mpr h0
        let ζstar : E := (ρ / ‖Y.adjoint b - p‖) • (Y.adjoint b - p)
        have hζ_norm : ‖ζstar‖ ≤ ρ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hpos.le), div_mul_cancel₀ _ hpos.ne']
        have hc := hcon ζstar hζ_norm
        rw [inner_add_right] at hc
        have hval : ⟪b, Y ζstar⟫_ℝ - ⟪p, ζstar⟫_ℝ = ρ * ‖Y.adjoint b - p‖ := by
          rw [hsub ζstar]
          dsimp only [ζstar]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hpos.ne']
        linarith
  · rintro ⟨hobj, hcon⟩
    constructor
    · intro ζ hζ
      rw [inner_add_right]
      have hcs : ⟪d, Y ζ⟫_ℝ ≤ ρ * ‖Y.adjoint d‖ := by
        rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right]
        calc ⟪ζ, Y.adjoint d⟫_ℝ ≤ ‖ζ‖ * ‖Y.adjoint d‖ := real_inner_le_norm _ _
          _ ≤ ρ * ‖Y.adjoint d‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
      linarith
    · intro ζ hζ
      rw [inner_add_right]
      have hsub : ⟪b, Y ζ⟫_ℝ - ⟪p, ζ⟫_ℝ = ⟪Y.adjoint b - p, ζ⟫_ℝ := by
        rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hcs : ⟪Y.adjoint b - p, ζ⟫_ℝ ≤ ρ * ‖Y.adjoint b - p‖ := by
        calc ⟪Y.adjoint b - p, ζ⟫_ℝ ≤ ‖Y.adjoint b - p‖ * ‖ζ‖ := real_inner_le_norm _ _
          _ ≤ ‖Y.adjoint b - p‖ * ρ := mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
          _ = ρ * ‖Y.adjoint b - p‖ := mul_comm _ _
      linarith

/-- **Two-stage Affinely Adjustable Robust Optimization — polyhedral LP dual reformulation
(`5.23`, `[bental1998]`).**
Let `U = {ζ : Fin K → ℝ | ∀ i, (D *ᵥ ζ) i ≤ h i}` be any nonempty polyhedral uncertainty set.
For a two-stage LP with first-stage variable `x : Fin J → ℝ`, affine recourse rule
`y(ζ) = y₀ + Y *ᵥ ζ` (`y₀ : Fin R → ℝ`, `Y : Matrix (Fin R) (Fin K) ℝ`), worst-case epigraph
constraint `c ⬝ᵥ x + d ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ t`, and recourse constraint
`a ⬝ᵥ x + b ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ β + p ⬝ᵥ ζ`:
the semi-infinite AARC constraints hold for ALL `ζ ∈ U` if and only if there exist dual
multipliers `u, v : Fin M → ℝ` (`u, v ≥ 0`) satisfying the exact finite-dimensional linear
constraints below.

This differs from `[bental1998]` by reducing both the worst-case epigraph and the recourse
constraint directly to `robust_polyhedral_counterpart`. -/
@[main_result, cite bental1998 "Section 2.1 (Affinely adjustable polyhedral robust counterpart)"
    (relation := adapted)]
theorem aarc_polyhedral_dual_reformulation {J K R M : ℕ}
    (c a : Fin J → ℝ) (d b : Fin R → ℝ) (p : Fin K → ℝ)
    (D : Matrix (Fin M) (Fin K) ℝ) (h : Fin M → ℝ) (β t : ℝ)
    (hUne : ∃ ζ₀ : Fin K → ℝ, ∀ i, (D *ᵥ ζ₀) i ≤ h i)
    (x : Fin J → ℝ) (y₀ : Fin R → ℝ) (Y : Matrix (Fin R) (Fin K) ℝ) :
    ((∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) → c ⬝ᵥ x + d ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ t) ∧
     (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) → a ⬝ᵥ x + b ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ β + p ⬝ᵥ ζ)) ↔
      (∃ u v : Fin M → ℝ,
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        Dᵀ *ᵥ u = Yᵀ *ᵥ d ∧ c ⬝ᵥ x + d ⬝ᵥ y₀ + h ⬝ᵥ u ≤ t ∧
        Dᵀ *ᵥ v = Yᵀ *ᵥ b - p ∧ a ⬝ᵥ x + b ⬝ᵥ y₀ + h ⬝ᵥ v ≤ β) := by
  have h1 : (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) → c ⬝ᵥ x + d ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ t) ↔
      ∃ u : Fin M → ℝ, (∀ i, 0 ≤ u i) ∧ Dᵀ *ᵥ u = Yᵀ *ᵥ d ∧ c ⬝ᵥ x + d ⬝ᵥ y₀ + h ⬝ᵥ u ≤ t := by
    have hrew : (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) → c ⬝ᵥ x + d ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ t) ↔
        (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) →
          0 ⬝ᵥ d + (Y *ᵥ ζ) ⬝ᵥ d ≤ t - (c ⬝ᵥ x + d ⬝ᵥ y₀)) := by
      constructor <;> intro hh ζ hζ
      · have := hh ζ hζ; simp only [dotProduct_add, zero_dotProduct, zero_add] at this ⊢
        rw [dotProduct_comm (Y *ᵥ ζ) d]; linarith
      · have := hh ζ hζ; simp only [dotProduct_add, zero_dotProduct, zero_add] at this ⊢
        rw [dotProduct_comm d (Y *ᵥ ζ)]; linarith
    rw [hrew, robust_polyhedral_counterpart (0 : Fin R → ℝ) d Y D h _ hUne]
    simp only [zero_dotProduct, zero_add]
    constructor <;> rintro ⟨u, hu0, hu1, hu2⟩ <;> exact ⟨u, hu0, hu1, by linarith⟩
  have h2 : (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) →
        a ⬝ᵥ x + b ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ β + p ⬝ᵥ ζ) ↔
      ∃ v : Fin M → ℝ, (∀ i, 0 ≤ v i) ∧ Dᵀ *ᵥ v = Yᵀ *ᵥ b - p ∧
        a ⬝ᵥ x + b ⬝ᵥ y₀ + h ⬝ᵥ v ≤ β := by
    let P : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ k ↦ (Yᵀ *ᵥ b - p) k
    have hP_mul (ζ : Fin K → ℝ) : (P *ᵥ ζ) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
        (Yᵀ *ᵥ b - p) ⬝ᵥ ζ := by
      simp [P, dotProduct, Matrix.mulVec]
    have hP_tr : Pᵀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = Yᵀ *ᵥ b - p := by
      ext k; simp [P, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    have hrew : (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) →
          a ⬝ᵥ x + b ⬝ᵥ (y₀ + Y *ᵥ ζ) ≤ β + p ⬝ᵥ ζ) ↔
        (∀ ζ : Fin K → ℝ, (∀ i, (D *ᵥ ζ) i ≤ h i) →
          (0 : Fin 1 → ℝ) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) +
            (P *ᵥ ζ) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ β - (a ⬝ᵥ x + b ⬝ᵥ y₀)) := by
      have hsub (ζ : Fin K → ℝ) : b ⬝ᵥ (Y *ᵥ ζ) - p ⬝ᵥ ζ = (Yᵀ *ᵥ b - p) ⬝ᵥ ζ := by
        rw [sub_dotProduct]
        congr 1
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      constructor <;> intro hh ζ hζ
      · have := hh ζ hζ
        rw [dotProduct_add] at this
        simp only [zero_dotProduct, zero_add, hP_mul]
        linarith [hsub ζ]
      · have := hh ζ hζ
        rw [dotProduct_add]
        simp only [zero_dotProduct, zero_add, hP_mul] at this
        linarith [hsub ζ]
    rw [hrew, robust_polyhedral_counterpart (0 : Fin 1 → ℝ) (fun _ ↦ 1) P D h _ hUne]
    simp only [zero_dotProduct, zero_add, hP_tr]
    constructor <;> rintro ⟨v, hv0, hv1, hv2⟩ <;> exact ⟨v, hv0, hv1, by linarith⟩
  rw [h1, h2]
  constructor
  · rintro ⟨⟨u, hu0, hu1, hu2⟩, ⟨v, hv0, hv1, hv2⟩⟩
    exact ⟨u, v, hu0, hv0, hu1, hu2, hv1, hv2⟩
  · rintro ⟨u, v, hu0, hv0, hu1, hu2, hv1, hv2⟩
    exact ⟨⟨u, hu0, hu1, hu2⟩, ⟨v, hv0, hv1, hv2⟩⟩

end AARC

end OptimizationDynamics.RobustSDPAndAARC
