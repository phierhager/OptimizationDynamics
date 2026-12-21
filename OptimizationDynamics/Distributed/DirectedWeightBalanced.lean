/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
public import OptimizationDynamics.Distributed.TimeVaryingGraph
import OptimizationDynamics.Meta.Provenance

/-!
# Directed weight-balanced communication graphs and dynamic reconfiguration

This module extends undirected communication models to directed weight-balanced graphs
(`IsWeightBalanced`), directed graph Laplacians `L = D_out - W`, non-symmetric Hilbert-space
spectral mixing contraction, and dynamic topology reconfiguration over arbitrary real inner
product spaces.

## Main results

* `IsWeightBalanced.directed_laplacian_quad_form`: mirror quadratic form identity
  `xᵀ L x = (1 / 2) ∑_{i,j} w_{ij} (x_i - x_j)²` and agreement with `symPart L`.
* `IsWeightBalanced.weaklyConnected_iff_stronglyConnected`: a weight-balanced directed graph is
  weakly connected if and only if it is strongly connected.
* `IsWeightBalanced.directed_laplacian_quad_form_eq_zero_iff`: on a weakly (equivalently strongly)
  connected weight-balanced digraph, the kernel of `symPart L` consists exactly of constants.
* `directed_laplacian_mixing_spectral_gap`: for a weakly connected weight-balanced digraph and
  stepsize `0 < α < 2 λ₂(Sym(L)) / λ_max(Lᵀ L)`, the (possibly non-symmetric) mixing matrix
  `I - α L` is doubly stochastic and contracts consensus energy on any real inner product space.
* `reconfig_consensus_energy_antitone`: any sequence of doubly stochastic matrices preserves
  `avgVec` and never increases `consensusEnergy` on any real inner product space.
* `dynamic_reconfig_epoch_contraction`: under epoch-wise directed spectral mixing gaps, the
  reconfigured trajectory converges geometrically to `avgVec x₀` on any real inner product space.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Distributed

section DirectedWeightBalanced

variable {V : Type*} [Fintype V]

/-- A nonnegative directed weight matrix `w` is weight-balanced if every node's total outgoing
weight equals its total incoming weight. -/
def IsWeightBalanced (w : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ ∀ i, ∑ j : V, w i j = ∑ j : V, w j i

/-- Out-degree vector of a directed weight matrix `w`. -/
def outDeg (w : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j : V, w i j

/-- Directed graph Laplacian `L = D_out - w`. -/
def directedLaplacian [DecidableEq V] (w : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (outDeg w) - w

/-- Symmetric part `Sym(L) = (1 / 2) • (L + Lᵀ)` of a real square matrix. -/
noncomputable def symPart (L : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (L + Lᵀ)

/-- Directed Laplacian-based mixing matrix `W = I - α L`. -/
def directedMixingMatrix [DecidableEq V] (w : Matrix V V ℝ) (α : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - α • directedLaplacian w

/-- Underlying symmetrized simple graph of a directed weight matrix `w`: an undirected edge joins
distinct vertices `i ≠ j` whenever `0 < w i j` or `0 < w j i`. -/
def mirrorSymGraph (w : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (0 < w i j ∨ 0 < w j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Directed support adjacency relation `0 < w i j`. -/
def posSupportAdj (w : Matrix V V ℝ) (i j : V) : Prop :=
  0 < w i j

omit [Fintype V] in
theorem symPart_isHermitian (L : Matrix V V ℝ) : (symPart L).IsHermitian := by
  ext i j
  simp only [symPart, conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    transpose_apply, smul_eq_mul]
  ring

theorem directedLaplacian_mulVec_one [DecidableEq V] (w : Matrix V V ℝ) :
    directedLaplacian w *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [directedLaplacian, outDeg, mulVec, dotProduct, diagonal_apply]

theorem IsWeightBalanced.col_sum_directedLaplacian [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (j : V) : ∑ i : V, directedLaplacian w i j = 0 := by
  have hdiag : ∑ i : V, diagonal (outDeg w) i j = outDeg w j := by
    simp [diagonal_apply]
  simp only [directedLaplacian, Matrix.sub_apply, sum_sub_distrib, hdiag, outDeg]
  rw [hw.2 j, sub_self]

theorem IsWeightBalanced.transpose_mulVec_one [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) : (directedLaplacian w)ᵀ *ᵥ (1 : V → ℝ) = 0 := by
  ext j
  have h := hw.col_sum_directedLaplacian j
  simpa [mulVec, dotProduct, transpose_apply] using h

theorem symPart_directedLaplacian_mulVec_one [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) : symPart (directedLaplacian w) *ᵥ (1 : V → ℝ) = 0 := by
  rw [symPart, Matrix.smul_mulVec, add_mulVec, directedLaplacian_mulVec_one,
    hw.transpose_mulVec_one, add_zero, smul_zero]

theorem dotProduct_symPart_mulVec (L : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (symPart L *ᵥ x) = x ⬝ᵥ (L *ᵥ x) := by
  have htr : x ⬝ᵥ (Lᵀ *ᵥ x) = x ⬝ᵥ (L *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [symPart, Matrix.smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr]
  simp only [smul_eq_mul]
  ring

/-- Mirror quadratic form identity for a weight-balanced directed Laplacian (`[olfatisaber2004]`):
`xᵀ L x = (1 / 2) ∑_{i,j} w_{ij} (x_i - x_j)²`. -/
@[main_result, cite olfatisaber2004 "Section II, mirror graph quadratic form" (relation := exact)]
theorem IsWeightBalanced.directed_laplacian_quad_form [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (x : V → ℝ) :
    x ⬝ᵥ (directedLaplacian w *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
  have hLHS : x ⬝ᵥ (directedLaplacian w *ᵥ x) =
      ∑ i : V, outDeg w i * x i ^ 2 - ∑ i : V, ∑ j : V, w i j * x i * x j := by
    simp only [directedLaplacian, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ↓reduceIte]
      refine sum_congr rfl fun i _ ↦ by ring
    · simp only [dotProduct, mulVec]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
  have hRHS : ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 =
      ∑ i : V, outDeg w i * x i ^ 2 + ∑ j : V, outDeg w j * x j ^ 2 -
        2 * ∑ i : V, ∑ j : V, w i j * x i * x j := by
    have hexp : ∀ i j : V,
        w i j * (x i - x j) ^ 2 =
          w i j * x i ^ 2 + w i j * x j ^ 2 - 2 * (w i j * x i * x j) := fun i j ↦ by ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    congr 1
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_mul]; rfl
    · rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul, ← hw.2 j]; rfl
  rw [hLHS, hRHS]
  ring

theorem IsWeightBalanced.directed_laplacian_quad_form_nonneg [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (directedLaplacian w *ᵥ x) := by
  rw [hw.directed_laplacian_quad_form]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hw.1 i j) (sq_nonneg _)

/-- On a weight-balanced digraph, weak connectivity (connectivity of `mirrorSymGraph w`) is
equivalent to strong connectivity (`IsStronglyConnected (posSupportAdj w)`). -/
theorem IsWeightBalanced.weaklyConnected_iff_stronglyConnected [Nonempty V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) :
    (mirrorSymGraph w).Connected ↔ IsStronglyConnected (posSupportAdj w) := by
  classical
  constructor
  · intro hconn u v
    by_cases huv : u = v
    · exact huv ▸ Relation.ReflTransGen.refl
    · let S : Finset V := univ.filter fun x ↦ Relation.ReflTransGen (posSupportAdj w) u x
      have hu : u ∈ S := mem_filter.mpr ⟨mem_univ u, Relation.ReflTransGen.refl⟩
      by_contra hnot
      have hv : v ∉ S := by simp [S, hnot]
      have hno_out : ∀ i ∈ S, ∀ j ∉ S, w i j = 0 := by
        intro i hi j hj
        by_contra hne
        have hpos : 0 < w i j := lt_of_le_of_ne (hw.1 i j) (Ne.symm hne)
        have hreach : Relation.ReflTransGen (posSupportAdj w) u j :=
          Relation.ReflTransGen.tail ((mem_filter.mp hi).2) hpos
        exact hj (mem_filter.mpr ⟨mem_univ j, hreach⟩)
      have hsum_out : ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j = 0 :=
        sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ hno_out i hi j (mem_compl.mp hj)
      have hbal_S : ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j = ∑ i ∈ S, ∑ j ∈ Sᶜ, w j i := by
        have h1 : ∀ i ∈ S, ∑ j ∈ S, w i j + ∑ j ∈ Sᶜ, w i j = ∑ j : V, w i j :=
          fun i _ ↦ sum_add_sum_compl S (fun j ↦ w i j)
        have h2 : ∀ i ∈ S, ∑ j ∈ S, w j i + ∑ j ∈ Sᶜ, w j i = ∑ j : V, w j i :=
          fun i _ ↦ sum_add_sum_compl S (fun j ↦ w j i)
        have htot : ∑ i ∈ S, ∑ j : V, w i j = ∑ i ∈ S, ∑ j : V, w j i :=
          sum_congr rfl fun i _ ↦ hw.2 i
        have hSS : ∑ i ∈ S, ∑ j ∈ S, w i j = ∑ i ∈ S, ∑ j ∈ S, w j i := sum_comm
        have hL : ∑ i ∈ S, ∑ j ∈ S, w i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j =
            ∑ i ∈ S, ∑ j : V, w i j := by
          rw [← sum_add_distrib]
          exact sum_congr rfl h1
        have hR : ∑ i ∈ S, ∑ j ∈ S, w j i + ∑ i ∈ S, ∑ j ∈ Sᶜ, w j i =
            ∑ i ∈ S, ∑ j : V, w j i := by
          rw [← sum_add_distrib]
          exact sum_congr rfl h2
        linarith
      have hsum_in : ∑ i ∈ S, ∑ j ∈ Sᶜ, w j i = 0 := by linarith
      have hno_in : ∀ i ∈ S, ∀ j ∉ S, w j i = 0 := by
        intro i hi j hj
        have hrow0 := (sum_eq_zero_iff_of_nonneg fun a _ ↦
          sum_nonneg fun b _ ↦ hw.1 b a).mp hsum_in i hi
        exact (sum_eq_zero_iff_of_nonneg fun b _ ↦ hw.1 b i).mp hrow0 j (mem_compl.mpr hj)
      have hwalk := (hconn.preconnected u v).some
      have hstay : ∀ {a b : V}, (mirrorSymGraph w).Walk a b → a ∈ S → b ∈ S := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          apply ih
          by_contra hb
          rcases hab.2 with h1 | h2
          · linarith [hno_out a ha b hb]
          · linarith [hno_in a ha b hb]
      exact hv (hstay hwalk hu)
  · intro hstrong
    refine ⟨fun u v ↦ ?_⟩
    have hreach : Relation.ReflTransGen (posSupportAdj w) u v := hstrong u v
    induction hreach with
    | refl => exact SimpleGraph.Reachable.refl u
    | @tail b c _ hbc ih =>
      by_cases hEq : b = c
      · exact hEq ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hEq, Or.inl hbc⟩)

/-- For a weakly (equivalently strongly) connected weight-balanced digraph, the quadratic form
`xᵀ L x = 0` holds if and only if `x` is constant. -/
theorem IsWeightBalanced.directed_laplacian_quad_form_eq_zero_iff [DecidableEq V]
    {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (hconn : (mirrorSymGraph w).Connected) (x : V → ℝ) :
    x ⬝ᵥ (directedLaplacian w *ᵥ x) = 0 ↔ ∀ i j : V, x i = x j := by
  constructor
  · intro h0
    rw [hw.directed_laplacian_quad_form] at h0
    have hsum0 : ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 = 0 := by linarith
    have hedge : ∀ i j : V, 0 < w i j → x i = x j := by
      intro i j hpos
      have hrow0 := (sum_eq_zero_iff_of_nonneg fun a _ ↦
        sum_nonneg fun b _ ↦ mul_nonneg (hw.1 a b) (sq_nonneg _)).mp hsum0 i (mem_univ i)
      have hterm0 := (sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hw.1 i b) (sq_nonneg _)).mp hrow0 j (mem_univ j)
      have hsq : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hwalk_eq : ∀ {i j : V}, (mirrorSymGraph w).Walk i j → x i = x j := by
      intro i j p
      induction p with
      | nil => rfl
      | @cons a b c hab _ ih =>
        have hstep : x a = x b := by
          rcases hab.2 with h1 | h2
          · exact hedge a b h1
          · exact (hedge b a h2).symm
        exact hstep.trans ih
    intro i j
    exact hwalk_eq (hconn.preconnected i j).some
  · intro hconst
    rw [hw.directed_laplacian_quad_form]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_)
    rw [hconst i j, sub_self]
    ring

/-- A real matrix `W` (not necessarily symmetric!) is doubly stochastic with a directed spectral
mixing gap `ρ ∈ [0, 1)` on mean-zero vectors. -/
def HasDirectedSpectralMixingGap (W : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  W *ᵥ (1 : V → ℝ) = 1 ∧ (∀ j : V, ∑ i : V, W i j = 1) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ y : V → ℝ, (∑ i : V, y i = 0) → ∑ i : V, (W *ᵥ y) i ^ 2 ≤ ρ ^ 2 * ∑ i : V, y i ^ 2

theorem HasSpectralMixingGap.toDirected {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) : HasDirectedSpectralMixingGap W ρ :=
  ⟨hW.2.1, hW.col_sum, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2⟩

/-- Spectral decomposition identity for the Hilbert-space quadratic form of any symmetric matrix
`M` on an arbitrary real inner product space `H`. -/
theorem symm_hilbert_quadForm_eq_eigensum [DecidableEq V] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Matrix V V ℝ} (hM : M.IsHermitian) (z : V → H) :
    ∑ i : V, ∑ j : V, M i j * ⟪z i, z j⟫_ℝ =
      ∑ a : V, hM.eigenvalues a *
        ‖∑ i : V, (hM.eigenvectorBasis a).ofLp i • z i‖ ^ 2 := by
  classical
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  have hM_eq (i j : V) : M i j = ∑ a : V, μ a * ((b a).ofLp i * (b a).ofLp j) := by
    have hsp := hM.spectral_theorem
    have hij := congrFun (congrFun hsp i) j
    rw [Unitary.conjStarAlgAut_apply] at hij
    rw [hij]
    simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    refine sum_congr rfl fun a _ ↦ ?_
    have hU : (hM.eigenvectorUnitary : Matrix V V ℝ) i a = (b a).ofLp i := by
      simp [b, IsHermitian.eigenvectorUnitary_apply]
    have hUj : star (hM.eigenvectorUnitary : Matrix V V ℝ) a j = (b a).ofLp j := by
      change conjTranspose (hM.eigenvectorUnitary : Matrix V V ℝ) a j = (b a).ofLp j
      simp [b, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply]
    rw [hU, hUj]
    ring
  have hRHS_term (a : V) :
      μ a * ‖∑ i : V, (b a).ofLp i • z i‖ ^ 2 =
        ∑ i : V, ∑ j : V, (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  calc
    ∑ i : V, ∑ j : V, M i j * ⟪z i, z j⟫_ℝ
      = ∑ i : V, ∑ j : V,
          (∑ a : V, μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hM_eq i j]
    _ = ∑ i : V, ∑ j : V, ∑ a : V,
          (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_mul _ _ _
    _ = ∑ a : V, ∑ i : V, ∑ j : V,
          (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ := by
        calc
          ∑ i : V, ∑ j : V, ∑ a : V, (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ
            = ∑ i : V, ∑ a : V, ∑ j : V, (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ :=
                sum_congr rfl fun _ _ ↦ sum_comm
          _ = ∑ a : V, ∑ i : V, ∑ j : V, (μ a * ((b a).ofLp i * (b a).ofLp j)) * ⟪z i, z j⟫_ℝ :=
                sum_comm
    _ = ∑ a : V, μ a * ‖∑ i : V, (b a).ofLp i • z i‖ ^ 2 := by
        refine sum_congr rfl fun a _ ↦ (hRHS_term a).symm

/-- Hilbert-space contraction for any symmetric PSD matrix `M` with `M *ᵥ 1 = 1` and Rayleigh upper
bound `yᵀ M y ≤ ρ * ‖y‖²` on mean-zero vectors (arbitrary real inner product space `H`). -/
theorem symm_psd_hilbert_contraction [Nonempty V] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (h1 : M *ᵥ (1 : V → ℝ) = 1) {ρ : ℝ} (hρ1 : ρ < 1)
    (hbd : ∀ y : V → ℝ, (∑ i : V, y i = 0) → y ⬝ᵥ (M *ᵥ y) ≤ ρ * ∑ i : V, y i ^ 2)
    {z : V → H} (hz : ∑ i : V, z i = 0) :
    ∑ i : V, ∑ j : V, M i j * ⟪z i, z j⟫_ℝ ≤ ρ * ∑ i : V, ‖z i‖ ^ 2 := by
  classical
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  have hcol (j : V) : ∑ i : V, M i j = 1 := by
    have hrow := congrFun h1 j
    have hsym : ∀ i, M i j = M j i := fun i ↦ by
      have := congrFun (congrFun hM.eq i) j
      simpa [conjTranspose_apply] using this.symm
    simp_rw [hsym]
    simpa [mulVec, dotProduct] using hrow
  have hnorm_ba (a : V) : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
    have hn := b.orthonormal.1 a
    rw [EuclideanSpace.norm_eq] at hn
    have hsq := congrArg (· ^ 2) hn
    simpa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs] using hsq
  have hquad_ba (a : V) : (b a).ofLp ⬝ᵥ (M *ᵥ (b a).ofLp) = μ a := by
    have heig := hM.mulVec_eigenvectorBasis a
    change M *ᵥ (b a).ofLp = μ a • (b a).ofLp at heig
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hdot : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by
      simpa [dotProduct, sq] using hnorm_ba a
    rw [hdot, mul_one]
  have hμ_one (a : V) (hne : ∑ i : V, (b a).ofLp i ≠ 0) : μ a = 1 := by
    have hsum1 : ∑ i : V, (M *ᵥ (b a).ofLp) i = ∑ i : V, (b a).ofLp i := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul, hcol j, one_mul]
    have hsum2 : ∑ i : V, (M *ᵥ (b a).ofLp) i = μ a * ∑ i : V, (b a).ofLp i := by
      have heig := hM.mulVec_eigenvectorBasis a
      change M *ᵥ (b a).ofLp = μ a • (b a).ofLp at heig
      calc
        ∑ i : V, (M *ᵥ (b a).ofLp) i = ∑ i : V, (μ a * (b a).ofLp i) :=
          sum_congr rfl fun i _ ↦ by simpa [smul_eq_mul] using congrFun heig i
        _ = μ a * ∑ i : V, (b a).ofLp i := by rw [mul_sum]
    exact mul_right_cancel₀ hne (hsum2.symm.trans hsum1 |>.trans (one_mul _).symm)
  rw [symm_hilbert_quadForm_eq_eigensum hM z, ← sum_norm_sq_eq_basis_sum b z, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases hsum0 : ∑ i : V, (b a).ofLp i = 0
  · have hμ_le : μ a ≤ ρ := by
      have h := hbd (b a).ofLp hsum0
      rw [hquad_ba a, hnorm_ba a, mul_one] at h
      exact h
    exact mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
  · have hconst : ∃ c : ℝ, (b a).ofLp = fun _ ↦ c := by
      let c := (∑ i : V, (b a).ofLp i) / Fintype.card V
      let u : V → ℝ := fun i ↦ (b a).ofLp i - c
      have hu_sum : ∑ i : V, u i = 0 := by
        have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        simp only [u, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        dsimp [c]; field_simp [hc]; ring
      have hMu : M *ᵥ u = u := by
        have hba : M *ᵥ (b a).ofLp = (b a).ofLp := by
          have heig := hM.mulVec_eigenvectorBasis a
          change M *ᵥ (b a).ofLp = μ a • (b a).ofLp at heig
          rw [heig, hμ_one a hsum0, one_smul]
        ext i
        have h1i := congrFun h1 i
        have hbai := congrFun hba i
        simp only [u, mulVec, dotProduct, mul_sub, sum_sub_distrib] at *
        have hsum_c : ∑ x : V, M i x * c = c := by
          rw [← sum_mul]
          have : ∑ x : V, M i x = 1 := by simpa [mulVec, dotProduct] using h1i
          rw [this, one_mul]
        linarith
      have hu_bd := hbd u hu_sum
      rw [hMu] at hu_bd
      have hu_dot : u ⬝ᵥ u = ∑ i : V, u i ^ 2 := by simp [dotProduct, sq]
      rw [hu_dot] at hu_bd
      have hu_zero : ∑ i : V, u i ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i : V, u i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
        nlinarith
      have hu_eq : ∀ i, u i = 0 := fun i ↦
        sq_eq_zero_iff.mp
          ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u j)).mp hu_zero i (mem_univ i))
      exact ⟨c, funext fun i ↦ sub_eq_zero.mp (hu_eq i)⟩
    obtain ⟨c, hc⟩ := hconst
    have hz0 : ∑ i : V, (hM.eigenvectorBasis a).ofLp i • z i = 0 := by
      simp [show (hM.eigenvectorBasis a).ofLp = fun _ ↦ c from hc, ← smul_sum, hz]
    rw [hz0]
    simp

/-- Non-symmetric Hilbert-space contraction: if `W` is doubly stochastic and contracts real
mean-zero vectors by `ρ ∈ [0, 1)`, then `mixVec W` contracts mean-zero Hilbert-space vectors by
the exact same factor `ρ` in any real inner product space `H`. -/
theorem HasDirectedSpectralMixingGap.hilbert_contraction [Nonempty V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasDirectedSpectralMixingGap W ρ)
    {z : V → H} (hz : ∑ i : V, z i = 0) :
    ∑ i : V, ‖mixVec W z i‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖z i‖ ^ 2 := by
  let M : Matrix V V ℝ := Wᵀ * W
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [M, conjTranspose_apply, star_trivial, mul_apply, transpose_apply]
    refine sum_congr rfl fun k _ ↦ mul_comm _ _
  have hM_one : M *ᵥ (1 : V → ℝ) = 1 := by
    change (Wᵀ * W) *ᵥ 1 = 1
    rw [← mulVec_mulVec, hW.1]
    ext j
    simpa [mulVec, dotProduct, transpose_apply] using hW.2.1 j
  have hM_quad (y : V → ℝ) : y ⬝ᵥ (M *ᵥ y) = ∑ i : V, (W *ᵥ y) i ^ 2 := by
    change y ⬝ᵥ ((Wᵀ * W) *ᵥ y) = _
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, sq]
  have hLHS : ∑ i : V, ‖mixVec W z i‖ ^ 2 = ∑ j : V, ∑ k : V, M j k * ⟪z j, z k⟫_ℝ := by
    have hterm (i : V) :
        ‖mixVec W z i‖ ^ 2 = ∑ j : V, ∑ k : V, (W i j * W i k) * ⟪z j, z k⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, mixVec, sum_inner]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hterm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_mul]
    rfl
  rw [hLHS]
  exact symm_psd_hilbert_contraction hM_herm hM_one
    (by nlinarith [hW.2.2.1, hW.2.2.2.1])
    (fun y hy ↦ by rw [hM_quad y]; exact hW.2.2.2.2 y hy) hz

theorem HasDirectedSpectralMixingGap.consensusEnergy_mixVec_le [Nonempty V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasDirectedSpectralMixingGap W ρ) (x : V → H) :
    consensusEnergy (mixVec W x) ≤ ρ ^ 2 * consensusEnergy x := by
  have havg : avgVec (mixVec W x) = avgVec x := avgVec_mixVec hW.2.1 x
  have hdiff : ∀ i, mixVec W x i - avgVec (mixVec W x) =
      mixVec W (fun j ↦ x j - avgVec x) i := fun i ↦ by
    calc
      mixVec W x i - avgVec (mixVec W x)
        = mixVec W x i - mixVec W (fun _ ↦ avgVec x) i := by
            rw [havg, mixVec_const hW.1 (avgVec x)]
      _ = mixVec W (fun j ↦ x j - avgVec x) i :=
          congrFun (mixVec_sub W x (fun _ ↦ avgVec x)).symm i
  simp only [consensusEnergy]
  simp_rw [hdiff]
  exact hW.hilbert_contraction (sum_sub_avgVec x)

theorem directedMixingMatrix_isDoublyStochastic [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) {α : ℝ} (hα : 0 ≤ α) (hdeg : ∀ i, α * outDeg w i ≤ 1) :
    IsDoublyStochastic (directedMixingMatrix w α) := by
  have hnonneg : ∀ i j, 0 ≤ directedMixingMatrix w α i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [directedMixingMatrix, directedLaplacian, Matrix.sub_apply, one_apply_eq,
        Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
      have hsub : α * (outDeg w i - w i i) ≤ α * outDeg w i :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (hw.1 i i)) hα
      linarith [hdeg i]
    · simp only [directedMixingMatrix, directedLaplacian, Matrix.sub_apply, one_apply_ne hij,
        Matrix.smul_apply, smul_eq_mul, diagonal_apply_ne _ hij]
      nlinarith [hw.1 i j]
  have hrow : ∀ i, ∑ j : V, directedMixingMatrix w α i j = 1 := fun i ↦ by
    have hL := congrFun (directedLaplacian_mulVec_one w) i
    simp only [directedMixingMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sum_sub_distrib, ← mul_sum, one_apply, sum_ite_eq, mem_univ, ↓reduceIte]
    have hL' : ∑ j : V, directedLaplacian w i j = 0 := by simpa [mulVec, dotProduct] using hL
    rw [hL', mul_zero, sub_zero]
  have hcol : ∀ j, ∑ i : V, directedMixingMatrix w α i j = 1 := fun j ↦ by
    simp only [directedMixingMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sum_sub_distrib, ← mul_sum, one_apply, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hw.col_sum_directedLaplacian j, mul_zero, sub_zero]
  exact ⟨⟨hnonneg, hrow⟩, hcol⟩

/-- Second smallest eigenvalue of the symmetrized directed Laplacian `Sym(L)`. -/
noncomputable def directedSymAlgebraicConnectivity [DecidableEq V]
    (w : Matrix V V ℝ) : ℝ :=
  if h : 1 < Fintype.card V then
    (symPart_isHermitian (directedLaplacian w)).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- Largest eigenvalue of `Lᵀ L` for a directed graph Laplacian `L`. -/
noncomputable def directedLaplacianNormSq [Nonempty V] [DecidableEq V]
    (w : Matrix V V ℝ) : ℝ :=
  let L := directedLaplacian w
  have hH : (Lᵀ * L).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, mul_apply, transpose_apply]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩

private theorem sym_lap_rayleigh_bounds [Nonempty V] [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (hconn : (mirrorSymGraph w).Connected)
    (hcard : 1 < Fintype.card V) :
    0 < directedSymAlgebraicConnectivity w ∧
      ∀ y : V → ℝ, (∑ i : V, y i = 0) →
        directedSymAlgebraicConnectivity w * ∑ i : V, y i ^ 2 ≤
          y ⬝ᵥ (directedLaplacian w *ᵥ y) := by
  classical
  let L := directedLaplacian w
  let S := symPart L
  have hS : S.IsHermitian := symPart_isHermitian L
  let e := hS.eigenvalues
  let b := hS.eigenvectorBasis
  let ef := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx (k : Fin (Fintype.card V)) : V := ef ⟨Fintype.card V - 1 - k.1, by omega⟩
  have he_idx (k : Fin (Fintype.card V)) :
      e (idx k) = hS.eigenvalues₀ ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
    simp [e, idx, IsHermitian.eigenvalues, ef]
  have hmono : Monotone (fun k ↦ e (idx k)) := fun i j hij ↦ by
    dsimp only
    rw [he_idx i, he_idx j]
    exact hS.eigenvalues₀_antitone (show Fintype.card V - 1 - j.1 ≤ Fintype.card V - 1 - i.1
      by omega)
  have hnn : ∀ a : V, 0 ≤ e a := by
    intro a
    have heig := hS.mulVec_eigenvectorBasis a
    change S *ᵥ (b a).ofLp = e a • (b a).ofLp at heig
    have hq : (b a).ofLp ⬝ᵥ (S *ᵥ (b a).ofLp) = e a := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hn := b.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hn
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h1
        rwa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
      have hdot : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by simpa [dotProduct, sq] using hsq
      rw [hdot, mul_one]
    rw [← hq, dotProduct_symPart_mulVec]
    exact hw.directed_laplacian_quad_form_nonneg (b a).ofLp
  have hpos_iff_nonconst (a : V) : 0 < e a ↔ ¬ ∀ i j : V, (b a).ofLp i = (b a).ofLp j := by
    have heig := hS.mulVec_eigenvectorBasis a
    change S *ᵥ (b a).ofLp = e a • (b a).ofLp at heig
    have hq : (b a).ofLp ⬝ᵥ (L *ᵥ (b a).ofLp) = e a := by
      rw [← dotProduct_symPart_mulVec, heig, dotProduct_smul, smul_eq_mul]
      have hn := b.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hn
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h1
        rwa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
      have hdot : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by simpa [dotProduct, sq] using hsq
      rw [hdot, mul_one]
    constructor
    · intro hpos hconst
      have h0 := (hw.directed_laplacian_quad_form_eq_zero_iff hconn (b a).ofLp).mpr hconst
      linarith
    · intro hnc
      refine lt_of_le_of_ne (hnn a) (Ne.symm fun h0 ↦ hnc ?_)
      exact (hw.directed_laplacian_quad_form_eq_zero_iff hconn (b a).ofLp).mp (hq.trans h0)
  have hconst_unique (a a' : V) (h1 : e a = 0) (h2 : e a' = 0) : a = a' := by
    by_contra hne
    have hc1 : ∀ i j, (b a).ofLp i = (b a).ofLp j := by
      by_contra hn; exact ne_of_gt ((hpos_iff_nonconst a).mpr hn) h1
    have hc2 : ∀ i j, (b a').ofLp i = (b a').ofLp j := by
      by_contra hn; exact ne_of_gt ((hpos_iff_nonconst a').mpr hn) h2
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hinner0 : ⟪b a, b a'⟫_ℝ = 0 := b.orthonormal.2 hne
    have hsum : ⟪b a, b a'⟫_ℝ = (Fintype.card V : ℝ) * ((b a).ofLp v0 * (b a').ofLp v0) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc
        ∑ i : V, (b a').ofLp i * (b a).ofLp i
          = ∑ _i : V, (b a).ofLp v0 * (b a').ofLp v0 :=
              sum_congr rfl fun i _ ↦ by rw [hc1 i v0, hc2 i v0, mul_comm]
        _ = (Fintype.card V : ℝ) * ((b a).ofLp v0 * (b a').ofLp v0) := by
              simp [nsmul_eq_mul]
    rw [hsum] at hinner0
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hprod0 : (b a).ofLp v0 * (b a').ofLp v0 = 0 :=
      (mul_eq_zero.mp hinner0).resolve_left hcard_ne
    have hn1 := b.orthonormal.1 a
    have hn2 := b.orthonormal.1 a'
    rcases mul_eq_zero.mp hprod0 with ha0 | ha'0
    · have : b a = 0 := by ext i; exact (hc1 i v0).trans ha0
      simp [this] at hn1
    · have : b a' = 0 := by ext i; exact (hc2 i v0).trans ha'0
      simp [this] at hn2
  have h1_eig : ∃ a0 : V, e a0 = 0 ∧ ∀ i j, (b a0).ofLp i = (b a0).ofLp j := by
    let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    have hu_ne : u ≠ 0 := by
      intro h0
      obtain ⟨v0⟩ := ‹Nonempty V›
      have := congrFun (congrArg WithLp.ofLp h0) v0
      simp [u] at this
    have hu_nz : ∃ a0 : V, ⟪b a0, u⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      have := b.sum_repr' u
      simp_rw [hall, zero_smul, sum_const_zero] at this
      exact hu_ne this.symm
    obtain ⟨a0, ha0⟩ := hu_nz
    have he0 : e a0 = 0 := by
      have hSu : S *ᵥ u.ofLp = 0 := symPart_directedLaplacian_mulVec_one hw
      have hleft : (b a0).ofLp ⬝ᵥ (S *ᵥ u.ofLp) = 0 := by simp [hSu]
      have hright : (b a0).ofLp ⬝ᵥ (S *ᵥ u.ofLp) = e a0 * ⟪b a0, u⟫_ℝ := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
        have hSt : Sᵀ = S := by
          ext i j; have := congrFun (congrFun hS.eq i) j; simpa [conjTranspose_apply] using this
        rw [hSt]
        have heig := hS.mulVec_eigenvectorBasis a0
        change S *ᵥ (b a0).ofLp = e a0 • (b a0).ofLp at heig
        rw [heig, smul_dotProduct, smul_eq_mul]
        congr 1
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      exact (mul_eq_zero.mp (hright.symm.trans hleft)).resolve_right ha0
    refine ⟨a0, he0, ?_⟩
    by_contra hn; exact ne_of_gt ((hpos_iff_nonconst a0).mpr hn) he0
  obtain ⟨a0, ha0_zero, ha0_const⟩ := h1_eig
  let invIdx (a : V) : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1 - (ef.symm a).1, by omega⟩
  have hidx_inv (a : V) : idx (invIdx a) = a := by
    have h1 : Fintype.card V - 1 - (Fintype.card V - 1 - (ef.symm a).1) = (ef.symm a).1 := by omega
    simp [idx, invIdx, h1]
  have hidx0 : idx ⟨0, Nat.zero_lt_of_lt hcard⟩ = a0 := by
    have hle : e (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) ≤ e a0 := by
      have hinv := hmono (show (⟨0, Nat.zero_lt_of_lt hcard⟩ : Fin (Fintype.card V)) ≤
        invIdx a0 from Fin.zero_le _)
      simpa [hidx_inv] using hinv
    have hz : e (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) = 0 :=
      le_antisymm (hle.trans ha0_zero.le) (hnn _)
    exact hconst_unique _ _ hz ha0_zero
  have hlam2_eq : directedSymAlgebraicConnectivity w = e (idx ⟨1, hcard⟩) := by
    rw [he_idx ⟨1, hcard⟩]
    simp only [directedSymAlgebraicConnectivity, hcard, ↓reduceDIte]
    exact congrArg hS.eigenvalues₀ (Fin.ext (by dsimp; omega))
  have hlam2_pos : 0 < directedSymAlgebraicConnectivity w := by
    rw [hlam2_eq]
    have hne : idx ⟨1, hcard⟩ ≠ a0 := by
      rw [← hidx0]
      intro hEq
      have hval := congrArg Fin.val (ef.injective hEq)
      dsimp at hval; omega
    exact lt_of_le_of_ne (hnn _) (Ne.symm fun hz ↦ hne (hconst_unique _ _ hz ha0_zero))
  refine ⟨hlam2_pos, fun y hy ↦ ?_⟩
  rw [← dotProduct_symPart_mulVec, hlam2_eq]
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hnorm_eq : ∑ i : V, y i ^ 2 = ∑ a : V, ⟪b a, yE⟫_ℝ ^ 2 := by
    have hp := b.sum_sq_inner_right yE
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at hp
    simpa [yE, Real.norm_eq_abs, sq_abs] using hp.symm
  have hquad_eq : y ⬝ᵥ (S *ᵥ y) = ∑ a : V, e a * ⟪b a, yE⟫_ℝ ^ 2 := by
    have h1 := symm_hilbert_quadForm_eq_eigensum (H := ℝ) hS y
    have hL : y ⬝ᵥ (S *ᵥ y) = ∑ i : V, ∑ j : V, S i j * ⟪y i, y j⟫_ℝ := by
      simp only [dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    rw [hL, h1]
    refine sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hcoeff : ∑ i : V, (b a).ofLp i • y i = ⟪b a, yE⟫_ℝ := by
      simp [yE, PiLp.inner_apply, smul_eq_mul, mul_comm]
    rw [hcoeff, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, hquad_eq, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  by_cases ha : a = a0
  · subst ha
    have h0 : ⟪b a, yE⟫_ℝ = 0 := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      simp only [yE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc
        ∑ i : V, y i * (b a).ofLp i = ∑ i : V, y i * (b a).ofLp v0 :=
          sum_congr rfl fun i _ ↦ by rw [ha0_const i v0]
        _ = (∑ i : V, y i) * (b a).ofLp v0 := (sum_mul _ _ _).symm
        _ = 0 := by rw [hy, zero_mul]
    rw [h0]
    simp
  · have hge : e (idx ⟨1, hcard⟩) ≤ e a := by
      have hk_ne : invIdx a ≠ ⟨0, Nat.zero_lt_of_lt hcard⟩ := fun hEq ↦ by
        apply ha
        have := congrArg idx hEq
        rwa [hidx_inv, hidx0] at this
      have hk_ge : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ invIdx a := by
        change 1 ≤ (invIdx a).val
        have hpos : (invIdx a).val ≠ 0 := fun h0 ↦ hk_ne (Fin.ext h0)
        omega
      simpa [hidx_inv] using hmono hk_ge
    exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)

private theorem lap_norm_sq_bound [Nonempty V] [DecidableEq V] (w : Matrix V V ℝ) (y : V → ℝ) :
    ∑ i : V, (directedLaplacian w *ᵥ y) i ^ 2 ≤
      directedLaplacianNormSq w * ∑ i : V, y i ^ 2 := by
  classical
  let L := directedLaplacian w
  let G := Lᵀ * L
  have hG : G.IsHermitian := by
    ext i j
    simp only [G, conjTranspose_apply, star_trivial, mul_apply, transpose_apply]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  let e := hG.eigenvalues
  let b := hG.eigenvectorBasis
  let ef := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have htop : ∀ a : V, e a ≤ directedLaplacianNormSq w := by
    intro a
    have ha : e a = hG.eigenvalues₀ (ef.symm a) := by
      simp [e, IsHermitian.eigenvalues, ef]
    rw [ha]
    exact hG.eigenvalues₀_antitone (Fin.zero_le _)
  have hLHS : ∑ i : V, (L *ᵥ y) i ^ 2 = y ⬝ᵥ (G *ᵥ y) := by
    change _ = y ⬝ᵥ ((Lᵀ * L) *ᵥ y)
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, sq]
  rw [hLHS]
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hnorm_eq : ∑ i : V, y i ^ 2 = ∑ a : V, ⟪b a, yE⟫_ℝ ^ 2 := by
    have hp := b.sum_sq_inner_right yE
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at hp
    simpa [yE, Real.norm_eq_abs, sq_abs] using hp.symm
  have hquad_eq : y ⬝ᵥ (G *ᵥ y) = ∑ a : V, e a * ⟪b a, yE⟫_ℝ ^ 2 := by
    have h1 := symm_hilbert_quadForm_eq_eigensum (H := ℝ) hG y
    have hL : y ⬝ᵥ (G *ᵥ y) = ∑ i : V, ∑ j : V, G i j * ⟪y i, y j⟫_ℝ := by
      simp only [dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    rw [hL, h1]
    refine sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hcoeff : ∑ i : V, (b a).ofLp i • y i = ⟪b a, yE⟫_ℝ := by
      simp [yE, PiLp.inner_apply, smul_eq_mul, mul_comm]
    rw [hcoeff, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, hquad_eq, mul_sum]
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (htop a) (sq_nonneg _)

/-- **Directed weight-balanced spectral mixing gap (`[olfatisaber2004]`).** For a weakly
(equivalently strongly) connected weight-balanced directed graph with `|V| ≥ 2` and stepsize
`0 < α` satisfying `α * λ_max(Lᵀ L) < 2 * λ₂(Sym(L))`, the (possibly non-symmetric) mixing matrix
`W = I - α L` satisfies `HasDirectedSpectralMixingGap W ρ` with explicit factor
`ρ = √(1 - α * (2 * λ₂(Sym(L)) - α * λ_max(Lᵀ L))) < 1`. This differs from Theorem 2 in
`[olfatisaber2004]` by giving an explicit discrete-time Hilbert-space contraction factor for
`I - α L` on possibly non-symmetric weight-balanced digraphs. -/
@[main_result, cite olfatisaber2004 "Theorem 2, weight-balanced digraph consensus"
  (relation := adapted)]
theorem directed_laplacian_mixing_spectral_gap [Nonempty V] [DecidableEq V] {w : Matrix V V ℝ}
    (hw : IsWeightBalanced w) (hconn : (mirrorSymGraph w).Connected)
    (hcard : 1 < Fintype.card V) {α : ℝ} (hα : 0 < α)
    (hstep : α * directedLaplacianNormSq w < 2 * directedSymAlgebraicConnectivity w) :
    HasDirectedSpectralMixingGap (directedMixingMatrix w α)
      (Real.sqrt (1 - α * (2 * directedSymAlgebraicConnectivity w -
        α * directedLaplacianNormSq w))) := by
  obtain ⟨hlam2_pos, hrayleigh⟩ := sym_lap_rayleigh_bounds hw hconn hcard
  have hρ_sq_lt : 1 - α * (2 * directedSymAlgebraicConnectivity w -
      α * directedLaplacianNormSq w) < 1 := by
    have hpos : 0 < 2 * directedSymAlgebraicConnectivity w - α * directedLaplacianNormSq w := by
      linarith
    nlinarith
  have hρ_sq_nn : 0 ≤ 1 - α * (2 * directedSymAlgebraicConnectivity w -
      α * directedLaplacianNormSq w) := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    let e0 : Fin (Fintype.card V) := ⟨0, Nat.zero_lt_of_lt hcard⟩
    let e1 : Fin (Fintype.card V) := ⟨1, hcard⟩
    let u0 := (Fintype.equivFin V).symm e0
    let u1 := (Fintype.equivFin V).symm e1
    have hne : u0 ≠ u1 := fun h ↦ by
      have := congrArg Fin.val ((Fintype.equivFin V).symm.injective h)
      exact Nat.zero_ne_one this
    let y : V → ℝ := fun i ↦ if i = u0 then 1 else if i = u1 then -1 else 0
    have hy_sum : ∑ i : V, y i = 0 := by
      have hsub : ({u0, u1} : Finset V) ⊆ univ := subset_univ _
      rw [← sum_subset hsub]
      · simp [y, hne, hne.symm]
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [y, hi.1, hi.2]
    have hy_norm : ∑ i : V, y i ^ 2 = 2 := by
      have hsub : ({u0, u1} : Finset V) ⊆ univ := subset_univ _
      rw [← sum_subset hsub]
      · simp [y, hne, hne.symm]; norm_num
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [y, hi.1, hi.2]
    have hWy_nn : 0 ≤ ∑ i : V, (directedMixingMatrix w α *ᵥ y) i ^ 2 :=
      sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : ∑ i : V, (directedMixingMatrix w α *ᵥ y) i ^ 2 =
        ∑ i : V, y i ^ 2 - 2 * α * (y ⬝ᵥ (directedLaplacian w *ᵥ y)) +
          α ^ 2 * ∑ i : V, (directedLaplacian w *ᵥ y) i ^ 2 := by
      have hstep_i (i : V) :
          (directedMixingMatrix w α *ᵥ y) i ^ 2 =
            y i ^ 2 - 2 * α * (y i * (directedLaplacian w *ᵥ y) i) +
              α ^ 2 * (directedLaplacian w *ᵥ y) i ^ 2 := by
        have h1 : (directedMixingMatrix w α *ᵥ y) i = y i - α * (directedLaplacian w *ᵥ y) i := by
          simp [directedMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec]
        rw [h1]; ring
      simp_rw [hstep_i, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rfl
    have h1 := hrayleigh y hy_sum
    have h2 := lap_norm_sq_bound w y
    rw [hexp] at hWy_nn
    rw [hy_norm] at h1 h2 hWy_nn
    nlinarith
  have hrow1 : directedMixingMatrix w α *ᵥ (1 : V → ℝ) = 1 := by
    rw [directedMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec,
      directedLaplacian_mulVec_one, smul_zero, sub_zero]
  have hcol1 : ∀ j : V, ∑ i : V, directedMixingMatrix w α i j = 1 := fun j ↦ by
    simp only [directedMixingMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sum_sub_distrib, ← mul_sum, one_apply, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hw.col_sum_directedLaplacian j, mul_zero, sub_zero]
  refine ⟨hrow1, hcol1, Real.sqrt_nonneg _, ?_, fun y hy ↦ ?_⟩
  · exact (Real.sqrt_lt' one_pos).mpr (by simpa using hρ_sq_lt)
  · rw [Real.sq_sqrt hρ_sq_nn]
    have hexp : ∑ i : V, (directedMixingMatrix w α *ᵥ y) i ^ 2 =
        ∑ i : V, y i ^ 2 - 2 * α * (y ⬝ᵥ (directedLaplacian w *ᵥ y)) +
          α ^ 2 * ∑ i : V, (directedLaplacian w *ᵥ y) i ^ 2 := by
      have hstep_i (i : V) :
          (directedMixingMatrix w α *ᵥ y) i ^ 2 =
            y i ^ 2 - 2 * α * (y i * (directedLaplacian w *ᵥ y) i) +
              α ^ 2 * (directedLaplacian w *ᵥ y) i ^ 2 := by
        have h1 : (directedMixingMatrix w α *ᵥ y) i = y i - α * (directedLaplacian w *ᵥ y) i := by
          simp [directedMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec]
        rw [h1]; ring
      simp_rw [hstep_i, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rfl
    have h1 := hrayleigh y hy
    have h2 := lap_norm_sq_bound w y
    rw [hexp]
    nlinarith

end DirectedWeightBalanced

section DynamicReconfiguration

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Reconfigured consensus trajectory driven by an arbitrary sequence of mixing matrices `W`. -/
def reconfigTrajectory (W : ℕ → Matrix V V ℝ) (x₀ : V → H) : ℕ → V → H
  | 0 => x₀
  | t + 1 => mixVec (W t) (reconfigTrajectory W x₀ t)

theorem reconfigTrajectory_eq_transitionMatrix (W : ℕ → Matrix V V ℝ) (x₀ : V → H) (t : ℕ) :
    reconfigTrajectory W x₀ t = mixVec (transitionMatrix W 0 t) x₀ := by
  induction t with
  | zero =>
    ext i
    simp [reconfigTrajectory, transitionMatrix, mixVec, one_apply]
  | succ t ih =>
    rw [reconfigTrajectory, ih]
    ext i
    simp only [mixVec, transitionMatrix, zero_add, mul_apply, sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm (s := univ) (t := univ)

omit [DecidableEq V] in
/-- Average conservation under any sequence of column-stochastic matrices. -/
theorem avgVec_reconfigTrajectory {W : ℕ → Matrix V V ℝ}
    (hcol : ∀ t j, ∑ i : V, W t i j = 1) (x₀ : V → H) (t : ℕ) :
    avgVec (reconfigTrajectory W x₀ t) = avgVec x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [reconfigTrajectory, avgVec_mixVec (hcol t), ih]

omit [DecidableEq V] in
/-- Nonexpansiveness of `consensusEnergy` for every doubly stochastic matrix (possibly
non-symmetric) on any real inner product space `H`. -/
theorem doublyStochastic_consensusEnergy_mixVec_le {W : Matrix V V ℝ}
    (hW : IsDoublyStochastic W) (x : V → H) :
    consensusEnergy (mixVec W x) ≤ consensusEnergy x := by
  have havg : avgVec (mixVec W x) = avgVec x := avgVec_mixVec hW.2 x
  have hrow1 : W *ᵥ (1 : V → ℝ) = 1 := funext fun i ↦ by
    simpa [mulVec, dotProduct] using hW.1.2 i
  have hnorm_le (i : V) :
      ‖mixVec W x i - avgVec x‖ ^ 2 ≤ ∑ j : V, W i j * ‖x j - avgVec x‖ ^ 2 := by
    have hdiff : mixVec W x i - avgVec x = ∑ j : V, W i j • (x j - avgVec x) := by
      have hc := congrFun (mixVec_const hrow1 (avgVec x)) i
      have hs := congrFun (mixVec_sub W x (fun _ ↦ avgVec x)) i
      change mixVec W x i - avgVec x = mixVec W (fun j ↦ x j - avgVec x) i
      calc
        mixVec W x i - avgVec x = mixVec W x i - mixVec W (fun _ ↦ avgVec x) i := by rw [hc]
        _ = mixVec W (fun j ↦ x j - avgVec x) i := hs.symm
    rw [hdiff]
    have htri : ‖∑ j : V, W i j • (x j - avgVec x)‖ ≤
        ∑ j : V, W i j * ‖x j - avgVec x‖ := by
      calc
        ‖∑ j : V, W i j • (x j - avgVec x)‖
          ≤ ∑ j : V, ‖W i j • (x j - avgVec x)‖ := norm_sum_le _ _
        _ = ∑ j : V, W i j * ‖x j - avgVec x‖ := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hW.1.1 i j)]
    have hcs : (∑ j : V, W i j * ‖x j - avgVec x‖) ^ 2 ≤
        (∑ j : V, W i j) * ∑ j : V, W i j * ‖x j - avgVec x‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun j : V ↦ Real.sqrt (W i j))
        (fun j : V ↦ Real.sqrt (W i j) * ‖x j - avgVec x‖)
      have hL : ∀ j : V, Real.sqrt (W i j) * (Real.sqrt (W i j) * ‖x j - avgVec x‖) =
          W i j * ‖x j - avgVec x‖ := fun j ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hW.1.1 i j)]
      have hR1 : ∀ j : V, Real.sqrt (W i j) ^ 2 = W i j := fun j ↦
        Real.sq_sqrt (hW.1.1 i j)
      have hR2 : ∀ j : V, (Real.sqrt (W i j) * ‖x j - avgVec x‖) ^ 2 =
          W i j * ‖x j - avgVec x‖ ^ 2 := fun j ↦ by
        rw [mul_pow, Real.sq_sqrt (hW.1.1 i j)]
      simpa [hL, hR1, hR2] using h
    calc
      ‖∑ j : V, W i j • (x j - avgVec x)‖ ^ 2
        ≤ (∑ j : V, W i j * ‖x j - avgVec x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : V, W i j) * ∑ j : V, W i j * ‖x j - avgVec x‖ ^ 2 := hcs
      _ = ∑ j : V, W i j * ‖x j - avgVec x‖ ^ 2 := by rw [hW.1.2 i, one_mul]
  calc
    consensusEnergy (mixVec W x) = ∑ i : V, ‖mixVec W x i - avgVec x‖ ^ 2 := by
      simp [consensusEnergy, havg]
    _ ≤ ∑ i : V, ∑ j : V, W i j * ‖x j - avgVec x‖ ^ 2 := sum_le_sum fun i _ ↦ hnorm_le i
    _ = ∑ j : V, (∑ i : V, W i j) * ‖x j - avgVec x‖ ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun j _ ↦ (sum_mul _ _ _).symm
    _ = consensusEnergy x := by
        simp [consensusEnergy, hW.2]

omit [DecidableEq V] in
/-- **Reconfiguration monotonicity invariance.** Under arbitrary switching among doubly stochastic
(possibly directed non-symmetric) topologies, `consensusEnergy` is monotonically nonincreasing. -/
theorem reconfig_consensus_energy_antitone {W : ℕ → Matrix V V ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t)) (x₀ : V → H) :
    Antitone (fun t ↦ consensusEnergy (reconfigTrajectory W x₀ t)) :=
  antitone_nat_of_succ_le fun t ↦ doublyStochastic_consensusEnergy_mixVec_le (hW t) _

/-- **Dynamic topology reconfiguration with epoch spectral gaps (`[olfatisaber2004]`).**
Suppose a time-varying network switches among doubly stochastic (possibly directed non-symmetric)
matrices `W t`, and over every reconfiguration epoch `[k * L, (k + 1) * L)` (of dwell length
`L ≥ 1`) the epoch transition matrix `transitionMatrix W (k * L) L` satisfies a directed spectral
mixing gap with factor `ρ ∈ [0, 1)`. Then on any real inner product space `H`, `consensusEnergy`
decays geometrically as `ρ ^ (2 * (t / L)) * consensusEnergy x₀` and `x t → fun _ ↦ avgVec x₀`.
This differs from `[olfatisaber2004]` by handling arbitrary real inner product spaces and
epoch-level non-symmetric reconfiguration products. -/
@[main_result, cite olfatisaber2004 "Section VI, switching topology consensus"
  (relation := adapted)]
theorem dynamic_reconfig_epoch_contraction [Nonempty V] {W : ℕ → Matrix V V ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t)) {L : ℕ} {ρ : ℝ}
    (hepoch : ∀ k : ℕ, HasDirectedSpectralMixingGap (transitionMatrix W (k * L) L) ρ)
    (x₀ : V → H) (t : ℕ) :
    consensusEnergy (reconfigTrajectory W x₀ t) ≤
      ρ ^ (2 * (t / L)) * consensusEnergy x₀ := by
  have hshift (s n : ℕ) :
      reconfigTrajectory W x₀ (s + n) =
        mixVec (transitionMatrix W s n) (reconfigTrajectory W x₀ s) := by
    induction n with
    | zero =>
      ext i; simp [transitionMatrix, mixVec, one_apply]
    | succ n ih =>
      rw [show s + (n + 1) = (s + n) + 1 by omega, reconfigTrajectory, ih]
      ext i
      simp only [mixVec, transitionMatrix, mul_apply, sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm (s := univ) (t := univ)
  have hblock (k : ℕ) :
      consensusEnergy (reconfigTrajectory W x₀ (k * L)) ≤
        ρ ^ (2 * k) * consensusEnergy x₀ := by
    induction k with
    | zero => simp [reconfigTrajectory]
    | succ k ih =>
      have hstep : consensusEnergy (reconfigTrajectory W x₀ ((k + 1) * L)) ≤
          ρ ^ 2 * consensusEnergy (reconfigTrajectory W x₀ (k * L)) := by
        rw [show (k + 1) * L = k * L + L by ring, hshift (k * L) L]
        exact (hepoch k).consensusEnergy_mixVec_le _
      have hρ_nn : 0 ≤ ρ := (hepoch 0).2.2.1
      calc
        consensusEnergy (reconfigTrajectory W x₀ ((k + 1) * L))
          ≤ ρ ^ 2 * (ρ ^ (2 * k) * consensusEnergy x₀) :=
              hstep.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg ρ))
        _ = ρ ^ (2 * (k + 1)) * consensusEnergy x₀ := by
              rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]; ring
  have hanti := reconfig_consensus_energy_antitone hW x₀
  have hle : (t / L) * L ≤ t := Nat.div_mul_le_self t L
  exact (hanti hle).trans (hblock (t / L))

end DynamicReconfiguration

end OptimizationDynamics.Distributed
