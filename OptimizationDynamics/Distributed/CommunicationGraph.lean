/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Consensus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Matrix.PosDef

/-!
# Graph-based communication models and Laplacian spectral theory

This module formalizes undirected graph communication matrices (Metropolis–Hastings weights
and Laplacian-based mixing matrices), spectral mixing bounds on arbitrary real inner product
spaces, and the Fiedler spectral theory of the graph Laplacian `L = D - A`.

## Main results

* `metropolisWeights_isDoublyStochastic`: Metropolis–Hastings weights on any simple graph form a
  symmetric doubly stochastic matrix.
* `laplacian_eigenvalues_nonneg`: every eigenvalue of the graph Laplacian is nonnegative, and the
  smallest eigenvalue is zero.
* `algebraic_connectivity_pos_iff_connected`: Fiedler's theorem characterizing graph connectivity
  by strict positivity of the second smallest Laplacian eigenvalue `λ₂`.
* `laplacian_rayleigh_quotient_lower_bound`: `λ₂ ‖x‖² ≤ xᵀ L x` on mean-zero vectors.
* `laplacian_mixing_spectral_gap`: for a connected graph and `0 < α < 2 / λ_max`, the Laplacian
  mixing matrix `I - α L` contracts consensus energy on any real inner product space.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Distributed

section CommunicationMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric Metropolis–Hastings edge weights on a simple graph `G`:
off-diagonal entries are `1 / (1 + max (degree i) (degree j))` along edges, and
diagonal entries balance each row to sum to `1`. -/
noncomputable def metropolisWeights (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j ↦
    if i = j then 1 - ∑ k ∈ G.neighborFinset i, (1 : ℝ) / (1 + max (G.degree i) (G.degree k))
    else if G.Adj i j then (1 : ℝ) / (1 + max (G.degree i) (G.degree j))
    else 0

theorem metropolisWeights_symm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (metropolisWeights G).IsSymm := by
  ext i j
  dsimp [metropolisWeights]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji, G.adj_comm, max_comm]

theorem metropolisWeights_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ metropolisWeights G i j := by
  dsimp [metropolisWeights]
  split_ifs with hij hadj
  · rw [sub_nonneg]
    calc
      ∑ k ∈ G.neighborFinset i, (1 : ℝ) / (1 + max (G.degree i) (G.degree k))
        ≤ ∑ _k ∈ G.neighborFinset i, (1 : ℝ) / (1 + G.degree i) := by
          refine sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (by positivity) ?_
          exact add_le_add_right (by exact_mod_cast le_max_left (G.degree i) (G.degree k)) 1
      _ = (G.degree i : ℝ) / (1 + G.degree i) := by
          simp [SimpleGraph.card_neighborFinset_eq_degree, div_eq_mul_inv]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
  · positivity
  · exact le_rfl

theorem metropolisWeights_row_sum (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j : V, metropolisWeights G i j = 1 := by
  rw [← add_sum_erase univ (fun j ↦ metropolisWeights G i j) (mem_univ i)]
  have hdiag : metropolisWeights G i i =
      1 - ∑ k ∈ G.neighborFinset i, (1 : ℝ) / (1 + max (G.degree i) (G.degree k)) := by
    simp [metropolisWeights]
  have hoff : ∑ j ∈ univ.erase i, metropolisWeights G i j =
      ∑ k ∈ G.neighborFinset i, (1 : ℝ) / (1 + max (G.degree i) (G.degree k)) := by
    have hsub : G.neighborFinset i ⊆ univ.erase i := fun k hk ↦
      mem_erase.mpr ⟨((G.mem_neighborFinset i k).mp hk).ne', mem_univ k⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun k hk ↦ ?_
      have hadj : G.Adj i k := (G.mem_neighborFinset i k).mp hk
      simp [metropolisWeights, hadj.ne, hadj]
    · intro k hk hnot
      have hne : i ≠ k := (mem_erase.mp hk).1.symm
      have hnot_adj : ¬ G.Adj i k := fun hadj ↦ hnot ((G.mem_neighborFinset i k).mpr hadj)
      simp [metropolisWeights, hne, hnot_adj]
  rw [hdiag, hoff]
  ring

/-- Metropolis–Hastings weights on any simple graph form a symmetric doubly stochastic matrix
(`[xiao2004]`). -/
@[main_result, cite xiao2004 "Section 2.2, Metropolis weights" (relation := exact)]
theorem metropolisWeights_isDoublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDoublyStochastic (metropolisWeights G) := by
  refine ⟨⟨metropolisWeights_nonneg G, metropolisWeights_row_sum G⟩, fun j ↦ ?_⟩
  have hsym := metropolisWeights_symm G
  simpa only [← hsym.apply] using metropolisWeights_row_sum G j

/-- Laplacian-based mixing matrix `W = I - α L` for stepsize `α`. -/
noncomputable def laplacianMixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - α • G.lapMatrix ℝ

theorem laplacianMixingMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (laplacianMixingMatrix G α).IsHermitian := by
  rw [laplacianMixingMatrix, IsHermitian, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, star_trivial, (G.isHermitian_lapMatrix (R := ℝ)).eq]

theorem laplacianMixingMatrix_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    laplacianMixingMatrix G α *ᵥ (1 : V → ℝ) = 1 := by
  rw [laplacianMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec,
    G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]

theorem laplacianMixingMatrix_isDoublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 0 ≤ α) (hdeg : ∀ i, α * G.degree i ≤ 1) :
    IsDoublyStochastic (laplacianMixingMatrix G α) := by
  have hnonneg : ∀ i j, 0 ≤ laplacianMixingMatrix G α i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h : laplacianMixingMatrix G α i i = 1 - α * (G.degree i : ℝ) := by
        simp [laplacianMixingMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix]
      rw [h]
      linarith [hdeg i]
    · have h : laplacianMixingMatrix G α i j = if G.Adj i j then α else 0 := by
        simp [laplacianMixingMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hij]
      rw [h]
      split_ifs
      · exact hα
      · exact le_rfl
  have hrow : ∀ i, ∑ j, laplacianMixingMatrix G α i j = 1 := fun i ↦ by
    have h := congrFun (laplacianMixingMatrix_mulVec_one G α) i
    simpa [mulVec, dotProduct] using h
  refine ⟨⟨hnonneg, hrow⟩, fun j ↦ ?_⟩
  have hsym := (laplacianMixingMatrix_isHermitian G α).eq
  have hcongr : ∀ i, laplacianMixingMatrix G α i j = laplacianMixingMatrix G α j i := fun i ↦ by
    have := congrFun (congrFun hsym i) j
    simpa [conjTranspose_apply] using this.symm
  simp_rw [hcongr]
  exact hrow j

end CommunicationMatrices

section HilbertMixing

variable {V : Type*} [Fintype V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Matrix-vector mixing on Hilbert-valued agent states `(mixVec W x) i = ∑ j, W i j • x j`. -/
def mixVec (W : Matrix V V ℝ) (x : V → H) : V → H :=
  fun i ↦ ∑ j : V, W i j • x j

/-- Arithmetic average of agent states across the network. -/
noncomputable def avgVec (x : V → H) : H :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x i

/-- Total squared consensus discrepancy `∑ i, ‖x i - avgVec x‖²`. -/
noncomputable def consensusEnergy (x : V → H) : ℝ :=
  ∑ i : V, ‖x i - avgVec x‖ ^ 2

theorem avgVec_mixVec {W : Matrix V V ℝ} (hcol : ∀ j, ∑ i : V, W i j = 1) (x : V → H) :
    avgVec (mixVec W x) = avgVec x := by
  simp only [avgVec, mixVec]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_smul, hcol j, one_smul]

theorem mixVec_const {W : Matrix V V ℝ} (hrow : W *ᵥ (1 : V → ℝ) = 1) (c : H) :
    mixVec W (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  have hi : ∑ j : V, W i j = 1 := by
    have h := congrFun hrow i
    simpa [mulVec, dotProduct] using h
  simp [mixVec, ← sum_smul, hi]

theorem mixVec_sub (W : Matrix V V ℝ) (x y : V → H) :
    mixVec W (x - y) = mixVec W x - mixVec W y := by
  ext i
  simp [mixVec, smul_sub, sum_sub_distrib]

theorem mixVec_add (W : Matrix V V ℝ) (x y : V → H) :
    mixVec W (x + y) = mixVec W x + mixVec W y := by
  ext i
  simp [mixVec, smul_add, sum_add_distrib]

theorem sum_sub_avgVec [Nonempty V] (x : V → H) : ∑ i : V, (x i - avgVec x) = 0 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, avgVec,
    ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V)]
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]

/-- Parseval identity for Hilbert-valued vectors along an orthonormal basis of
`EuclideanSpace ℝ V`. -/
theorem sum_norm_sq_eq_basis_sum (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (z : V → H) :
    ∑ a : V, ‖∑ i : V, (b a).ofLp i • z i‖ ^ 2 = ∑ i : V, ‖z i‖ ^ 2 := by
  classical
  have hterm (a : V) :
      ‖∑ i : V, (b a).ofLp i • z i‖ ^ 2 =
        ∑ i : V, ∑ j : V, ((b a).ofLp i * (b a).ofLp j) * ⟪z i, z j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hterm]
  rw [sum_comm]
  have hinner : ∑ i : V, ∑ a : V, ∑ j : V, ((b a).ofLp i * (b a).ofLp j) * ⟪z i, z j⟫_ℝ =
      ∑ i : V, ∑ j : V, (∑ a : V, (b a).ofLp i * (b a).ofLp j) * ⟪z i, z j⟫_ℝ := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_mul]
  rw [hinner]
  refine sum_congr rfl fun i _ ↦ ?_
  have horth (j : V) :
      ∑ a : V, (b a).ofLp i * (b a).ofLp j = if i = j then 1 else 0 := by
    let ei : EuclideanSpace ℝ V := PiLp.single 2 i (1 : ℝ)
    let ej : EuclideanSpace ℝ V := PiLp.single 2 j (1 : ℝ)
    have hparse := b.sum_inner_mul_inner ei ej
    have hcoeff (a : V) : ⟪ei, b a⟫_ℝ * ⟪b a, ej⟫_ℝ = (b a).ofLp i * (b a).ofLp j := by
      have h1 : ⟪ei, b a⟫_ℝ = (b a).ofLp i := by
        simp [ei, PiLp.inner_apply, PiLp.single_apply]
      have h2 : ⟪b a, ej⟫_ℝ = (b a).ofLp j := by
        simp [ej, PiLp.inner_apply, PiLp.single_apply]
      rw [h1, h2]
    have hLHS : ⟪ei, ej⟫_ℝ = if i = j then 1 else 0 := by
      simp [ei, ej, PiLp.inner_apply, PiLp.single_apply, eq_comm]
    simp_rw [← hcoeff]
    rw [hparse, hLHS]
  simp_rw [horth]
  simp

/-- A symmetric matrix `W` with `W *ᵥ 1 = 1` has spectral contraction factor `ρ ∈ [0, 1)` on
mean-zero vectors. -/
def HasSpectralMixingGap (W : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  W.IsHermitian ∧ W *ᵥ (1 : V → ℝ) = 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ y : V → ℝ, (∑ i : V, y i = 0) → ∑ i : V, (W *ᵥ y) i ^ 2 ≤ ρ ^ 2 * ∑ i : V, y i ^ 2

theorem HasSpectralMixingGap.col_sum {W : Matrix V V ℝ} {ρ : ℝ}
    (hW : HasSpectralMixingGap W ρ) (j : V) : ∑ i : V, W i j = 1 := by
  have hrow := congrFun hW.2.1 j
  have hsym := hW.1.eq
  have hcongr : ∀ i, W i j = W j i := fun i ↦ by
    have := congrFun (congrFun hsym i) j
    simpa [conjTranspose_apply] using this.symm
  simp_rw [hcongr]
  simpa [mulVec, dotProduct] using hrow

theorem HasSpectralMixingGap.hilbert_contraction [Nonempty V]
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {z : V → H} (hz : ∑ i : V, z i = 0) :
    ∑ i : V, ‖mixVec W z i‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖z i‖ ^ 2 := by
  classical
  let b := hW.1.eigenvectorBasis
  let μ := hW.1.eigenvalues
  have hsym : ∀ i j, W i j = W j i := fun i j ↦ by
    have := congrFun (congrFun hW.1.eq i) j
    simpa [conjTranspose_apply] using this.symm
  have hcoeff (a : V) :
      ∑ i : V, (b a).ofLp i • mixVec W z i =
        μ a • ∑ j : V, (b a).ofLp j • z j := by
    simp only [mixVec, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have heig := congrFun (hW.1.mulVec_eigenvectorBasis a) j
    have hdot : ∑ i : V, (b a).ofLp i * W i j = μ a * (b a).ofLp j := by
      calc
        ∑ i : V, (b a).ofLp i * W i j = ∑ i : V, W j i * (b a).ofLp i := by
          refine sum_congr rfl fun i _ ↦ by rw [hsym i j, mul_comm]
        _ = (W *ᵥ (b a).ofLp) j := rfl
        _ = μ a * (b a).ofLp j := by simpa [smul_eq_mul] using heig
    calc
      ∑ i : V, (b a).ofLp i • W i j • z j = (∑ i : V, (b a).ofLp i * W i j) • z j := by
        simp [smul_smul, ← sum_smul]
      _ = (μ a * (b a).ofLp j) • z j := by rw [hdot]
      _ = μ a • ((b a).ofLp j • z j) := smul_assoc (μ a) ((b a).ofLp j) (z j)
  have hμ_le (a : V) (hne : ∑ i : V, (b a).ofLp i ≠ 0) : μ a = 1 := by
    have h1 : ∑ i : V, (W *ᵥ (b a).ofLp) i = ∑ i : V, (b a).ofLp i := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul, hW.col_sum j, one_mul]
    have h2 : ∑ i : V, (W *ᵥ (b a).ofLp) i = μ a * ∑ i : V, (b a).ofLp i := by
      have heig := hW.1.mulVec_eigenvectorBasis a
      calc
        ∑ i : V, (W *ᵥ (b a).ofLp) i = ∑ i : V, (μ a • (b a).ofLp) i := by
          refine sum_congr rfl fun i _ ↦ congrFun heig i
        _ = μ a * ∑ i : V, (b a).ofLp i := by
          simp [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact mul_right_cancel₀ hne (h2.symm.trans h1 |>.trans (one_mul _).symm)
  have hspec (a : V) (hsum0 : ∑ i : V, (b a).ofLp i = 0) : μ a ^ 2 ≤ ρ ^ 2 := by
    have hy := hW.2.2.2.2 (b a).ofLp hsum0
    have hnorm : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
      have hn := b.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at hn
      have hsq := congrArg (· ^ 2) hn
      simpa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs] using hsq
    have hLHS : ∑ i : V, (W *ᵥ (b a).ofLp) i ^ 2 = μ a ^ 2 := by
      have heig := hW.1.mulVec_eigenvectorBasis a
      calc
        ∑ i : V, (W *ᵥ (b a).ofLp) i ^ 2 = ∑ i : V, (μ a * (b a).ofLp i) ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun heig i
          simpa [smul_eq_mul] using congrArg (· ^ 2) hi
        _ = μ a ^ 2 * ∑ i : V, (b a).ofLp i ^ 2 := by simp [mul_pow, ← mul_sum]
        _ = μ a ^ 2 := by rw [hnorm, mul_one]
    rw [hLHS, hnorm, mul_one] at hy
    exact hy
  rw [← sum_norm_sq_eq_basis_sum b (mixVec W z), ← sum_norm_sq_eq_basis_sum b z, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [hcoeff a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hsum0 : ∑ i : V, (b a).ofLp i = 0
  · exact mul_le_mul_of_nonneg_right (hspec a hsum0) (sq_nonneg _)
  · have hconst_vec : ∃ c : ℝ, (b a).ofLp = fun _ ↦ c := by
      let c := (∑ i : V, (b a).ofLp i) / Fintype.card V
      let u : V → ℝ := fun i ↦ (b a).ofLp i - c
      have hu_sum : ∑ i : V, u i = 0 := by
        have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        simp only [u, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        dsimp [c]
        field_simp [hc]
        ring
      have hWu : W *ᵥ u = u := by
        have hba : W *ᵥ (b a).ofLp = (b a).ofLp := by
          have heig := hW.1.mulVec_eigenvectorBasis a
          change W *ᵥ (b a).ofLp = μ a • (b a).ofLp at heig
          rw [heig, hμ_le a hsum0, one_smul]
        ext i
        have h1i := congrFun hW.2.1 i
        have hbai := congrFun hba i
        simp only [u, mulVec, dotProduct, mul_sub, sum_sub_distrib] at *
        have hsum_c : ∑ x : V, W i x * c = c := by
          rw [← sum_mul]
          have : ∑ x : V, W i x = 1 := by simpa [mulVec, dotProduct] using h1i
          rw [this, one_mul]
        linarith
      have hu_bd := hW.2.2.2.2 u hu_sum
      rw [hWu] at hu_bd
      have hu_zero : ∑ i : V, u i ^ 2 = 0 := by
        have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hW.2.2.1, hW.2.2.2.1]
        have hle : (1 - ρ ^ 2) * ∑ i : V, u i ^ 2 ≤ 0 := by linarith
        have hnn : 0 ≤ ∑ i : V, u i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
        nlinarith
      have hu_eq : ∀ i, u i = 0 := fun i ↦ by
        have h0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u j)).mp hu_zero i (mem_univ i)
        exact sq_eq_zero_iff.mp h0
      exact ⟨c, funext fun i ↦ sub_eq_zero.mp (hu_eq i)⟩
    obtain ⟨c, hc⟩ := hconst_vec
    have hsum_z : ∑ i : V, (b a).ofLp i • z i = 0 := by
      simp [hc, ← smul_sum, hz]
    simp [hsum_z]

theorem HasSpectralMixingGap.consensusEnergy_mixVec_le [Nonempty V]
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ) (x : V → H) :
    consensusEnergy (mixVec W x) ≤ ρ ^ 2 * consensusEnergy x := by
  have havg : avgVec (mixVec W x) = avgVec x := avgVec_mixVec hW.col_sum x
  have hdiff : ∀ i, mixVec W x i - avgVec (mixVec W x) =
      mixVec W (fun j ↦ x j - avgVec x) i := fun i ↦ by
    calc
      mixVec W x i - avgVec (mixVec W x)
        = mixVec W x i - mixVec W (fun _ ↦ avgVec x) i := by
            rw [havg, mixVec_const hW.2.1 (avgVec x)]
      _ = mixVec W (fun j ↦ x j - avgVec x) i :=
          congrFun (mixVec_sub W x (fun _ ↦ avgVec x)).symm i
  simp only [consensusEnergy]
  simp_rw [hdiff]
  exact hW.hilbert_contraction (sum_sub_avgVec x)

end HilbertMixing

section LaplacianSpectral

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Eigenvalues of the graph Laplacian `G.lapMatrix ℝ` sorted in ascending order
`λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`. -/
noncomputable def laplacianEigenvaluesAsc (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  fun k ↦ (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨Fintype.card V - 1 - k.1, by omega⟩

/-- Algebraic connectivity (Fiedler value `λ₂`) of a simple graph: the second smallest eigenvalue
of its Laplacian matrix when `2 ≤ Fintype.card V`, and `0` when `Fintype.card V ≤ 1`. -/
noncomputable def algebraicConnectivity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : 2 ≤ Fintype.card V then laplacianEigenvaluesAsc G ⟨1, by omega⟩ else 0

omit [Nonempty V] in
theorem laplacianEigenvaluesAsc_monotone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (laplacianEigenvaluesAsc G) := by
  intro i j hij
  apply (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀_antitone
  change Fintype.card V - 1 - j.1 ≤ Fintype.card V - 1 - i.1
  omega

omit [Nonempty V] in
private theorem laplacian_card_zero_eigs (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] :
    Fintype.card {k : Fin (Fintype.card V) //
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ k = 0} =
      Fintype.card G.ConnectedComponent := by
  classical
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hrank := hL.rank_eq_card_non_zero_eigs
  have hnull : (G.lapMatrix ℝ).rank +
      Module.finrank ℝ (G.lapMatrix ℝ).toLin'.ker = Fintype.card V := by
    have hm := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).toLin'
    have hpi : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
    have hrk : (G.lapMatrix ℝ).rank =
        Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).toLin') := by
      rw [Matrix.rank_eq_finrank_range_toLin (G.lapMatrix ℝ) (Pi.basisFun ℝ V) (Pi.basisFun ℝ V),
        Matrix.toLin_eq_toLin']
    rw [← hrk, hpi] at hm
    exact hm
  have hcomp := G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  have hcompl : Fintype.card {i : V // hL.eigenvalues i ≠ 0} +
      Fintype.card {i : V // hL.eigenvalues i = 0} = Fintype.card V := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun i : V ↦ hL.eigenvalues i ≠ 0))
    rw [Fintype.card_sum] at hsum
    have hsub : Fintype.card {i : V // ¬hL.eigenvalues i ≠ 0} =
        Fintype.card {i : V // hL.eigenvalues i = 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ not_not)
    exact hsum.symm.trans (congrArg (· + _) rfl) |>.symm ▸ by linarith
  have heq : Fintype.card {k : Fin (Fintype.card V) // hL.eigenvalues₀ k = 0} =
      Fintype.card {i : V // hL.eigenvalues i = 0} :=
    Fintype.card_congr (Equiv.subtypeEquiv e fun k ↦ by simp [IsHermitian.eigenvalues, e])
  calc
    Fintype.card {k : Fin (Fintype.card V) // hL.eigenvalues₀ k = 0}
      = Fintype.card {i : V // hL.eigenvalues i = 0} := heq
    _ = Fintype.card V - Fintype.card {i : V // hL.eigenvalues i ≠ 0} := by
        exact eq_tsub_of_add_eq (by rw [Nat.add_comm]; exact hcompl)
    _ = Fintype.card V - (G.lapMatrix ℝ).rank := by rw [hrank]
    _ = Module.finrank ℝ (G.lapMatrix ℝ).toLin'.ker := by
        exact (eq_tsub_of_add_eq (by rw [Nat.add_comm]; exact hnull)).symm
    _ = Fintype.card G.ConnectedComponent := by convert hcomp.symm

/-- Every eigenvalue of the graph Laplacian is nonnegative, and the smallest eigenvalue is zero
(`[fiedler1973]`). -/
@[main_result, cite fiedler1973 "Section 1, Laplacian spectrum" (relation := exact)]
theorem laplacian_eigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ k, 0 ≤ laplacianEigenvaluesAsc G k) ∧
      laplacianEigenvaluesAsc G ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let hPSD := G.posSemidef_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hnonneg : ∀ k : Fin (Fintype.card V), 0 ≤ hL.eigenvalues₀ k := fun k ↦ by
    have hk := hPSD.eigenvalues_nonneg (e k)
    simpa [IsHermitian.eigenvalues, e] using hk
  refine ⟨fun k ↦ hnonneg _, ?_⟩
  have hpos_zero : 0 < Fintype.card {k : Fin (Fintype.card V) // hL.eigenvalues₀ k = 0} := by
    rw [laplacian_card_zero_eigs G]
    exact Fintype.card_pos
  let x₀ := Classical.choice (Fintype.card_pos_iff.mp hpos_zero)
  let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast : x₀.1 ≤ klast := Fin.le_def.mpr (by
    have hlt := x₀.1.isLt
    change x₀.1.1 ≤ Fintype.card V - 1; omega)
  have hle0 := hL.eigenvalues₀_antitone hlast
  have hge0 := hnonneg klast
  change hL.eigenvalues₀ ⟨Fintype.card V - 1 - 0, by omega⟩ = 0
  simp only [Nat.sub_zero]
  rw [x₀.2] at hle0
  exact le_antisymm hle0 hge0

omit [Nonempty V] in
theorem algebraicConnectivity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ algebraicConnectivity G := by
  dsimp [algebraicConnectivity]
  split_ifs
  · have hPSD := G.posSemidef_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hk := hPSD.eigenvalues_nonneg (e ⟨Fintype.card V - 1 - 1, by omega⟩)
    simpa [laplacianEigenvaluesAsc, IsHermitian.eigenvalues, e] using hk
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
private theorem connected_iff_card_connectedComponent_eq_one (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
  constructor
  · intro h
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V), fun c ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Quot.exists_rep c
    exact SimpleGraph.ConnectedComponent.eq.mpr (h.preconnected (Classical.arbitrary V) w).symm
  · intro hcard
    obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.mp hcard
    obtain ⟨v, rfl⟩ := Quot.exists_rep c₀
    exact ⟨fun u w ↦ by
      have hu := SimpleGraph.ConnectedComponent.eq.mp (hc₀ (G.connectedComponentMk u))
      have hw := SimpleGraph.ConnectedComponent.eq.mp (hc₀ (G.connectedComponentMk w))
      exact hu.trans hw.symm⟩

/-- **Fiedler's theorem (`[fiedler1973]`).** For a graph on at least two vertices, the algebraic
connectivity `λ₂` is strictly positive if and only if the graph is connected. -/
@[main_result, cite fiedler1973 "Section 3, algebraic connectivity and graph connectivity"
  (relation := exact)]
theorem algebraic_connectivity_pos_iff_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    0 < algebraicConnectivity G ↔ G.Connected := by
  classical
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  rw [connected_iff_card_connectedComponent_eq_one G, ← laplacian_card_zero_eigs G]
  dsimp [algebraicConnectivity]
  split_ifs
  · have hnonneg := (laplacian_eigenvalues_nonneg G).1
    have hzero := (laplacian_eigenvalues_nonneg G).2
    let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    let ksecond : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
    have hklast : hL.eigenvalues₀ klast = 0 := by
      simpa [laplacianEigenvaluesAsc, klast] using hzero
    have hlt : ksecond < klast := by simp [ksecond, klast]; omega
    have heq_second : laplacianEigenvaluesAsc G ⟨1, by omega⟩ = hL.eigenvalues₀ ksecond := by
      exact congrArg hL.eigenvalues₀ (Fin.ext (by simp [ksecond]; omega))
    have hnn_second : 0 ≤ hL.eigenvalues₀ ksecond := by
      rw [← heq_second]; exact hnonneg _
    rw [heq_second]
    constructor
    · intro hpos
      refine Fintype.card_eq_one_iff.mpr ⟨⟨klast, hklast⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      ext
      by_contra hne
      have hk_le : k ≤ ksecond := by
        change k.1 ≤ Fintype.card V - 2
        have hlt_k := k.2
        have hne' : k.1 ≠ Fintype.card V - 1 := fun h ↦ hne (by simpa [klast] using h)
        omega
      have hanti := hL.eigenvalues₀_antitone hk_le
      rw [hk] at hanti
      exact hpos.ne' (le_antisymm hanti hnn_second)
    · intro hcard1
      obtain ⟨⟨k₀, hk₀⟩, hk₀_uniq⟩ := Fintype.card_eq_one_iff.mp hcard1
      have hk₀_eq : k₀ = klast := by
        have := hk₀_uniq ⟨klast, hklast⟩
        exact (congrArg Subtype.val this).symm
      have hksecond_ne : hL.eigenvalues₀ ksecond ≠ 0 := by
        intro h0
        have hval : ksecond = k₀ := congrArg Subtype.val (hk₀_uniq ⟨ksecond, h0⟩)
        rw [hk₀_eq] at hval
        exact hlt.ne hval
      exact lt_of_le_of_ne hnn_second hksecond_ne.symm

private theorem laplacian_last_eigenvector_orth (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    let hL := G.isHermitian_lapMatrix (R := ℝ)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let ilast : V := e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∑ i : V, (hL.eigenvectorBasis ilast).ofLp i * x i = 0 := by
  classical
  intro hL e ilast
  let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hcard_ker : Module.finrank ℝ (G.lapMatrix ℝ).toLin'.ker = 1 := by
    rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
    exact (connected_iff_card_connectedComponent_eq_one G).mp hconn
  have hmilast : hL.eigenvalues ilast = 0 := by
    have hz := (laplacian_eigenvalues_nonneg G).2
    simp only [laplacianEigenvaluesAsc, Nat.sub_zero] at hz
    simpa [IsHermitian.eigenvalues, ilast, klast, e] using hz
  have hbilast_ker : (hL.eigenvectorBasis ilast).ofLp ∈ (G.lapMatrix ℝ).toLin'.ker := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hL.mulVec_eigenvectorBasis, hmilast, zero_smul]
  have hone_ker : (1 : V → ℝ) ∈ (G.lapMatrix ℝ).toLin'.ker := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, G.lapMatrix_mulVec_one_eq_zero ℝ]
  have hone_ne : (1 : V → ℝ) ≠ 0 := by
    intro h0; exact one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hker_span : Submodule.span ℝ {(1 : V → ℝ)} = (G.lapMatrix ℝ).toLin'.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hone_ker
    · rw [hcard_ker, finrank_span_singleton hone_ne]
  have hmem : (hL.eigenvectorBasis ilast).ofLp ∈ Submodule.span ℝ {(1 : V → ℝ)} :=
    hker_span ▸ hbilast_ker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hbc : (hL.eigenvectorBasis ilast).ofLp = fun _ ↦ c :=
    funext fun i ↦ by simpa using congrFun hc.symm i
  simp [hbc, ← mul_sum, hx]

/-- **Rayleigh quotient lower bound (`[fiedler1973]`).** For any mean-zero vector `x`,
`algebraicConnectivity G * ∑ i, x i ^ 2 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x)`. -/
@[main_result, cite fiedler1973 "Section 4, Rayleigh quotient characterization of λ₂"
  (relation := exact)]
theorem laplacian_rayleigh_quotient_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    algebraicConnectivity G * ∑ i : V, x i ^ 2 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
  by_cases hV : 2 ≤ Fintype.card V
  · by_cases hconn : G.Connected
    · let hL := G.isHermitian_lapMatrix (R := ℝ)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let b := hL.eigenvectorBasis
      let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      let ilast : V := e klast
      have hcoeff_last : ∑ i : V, (b ilast).ofLp i * x i = 0 :=
        laplacian_last_eigenvector_orth G hconn hx
      have hx_norm : ∑ i : V, x i ^ 2 =
          ∑ a : V, (∑ i : V, (b a).ofLp i * x i) ^ 2 := by
        have hp := sum_norm_sq_eq_basis_sum b x
        simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using hp.symm
      have hquad : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
          ∑ a : V, hL.eigenvalues a * (∑ i : V, (b a).ofLp i * x i) ^ 2 := by
        let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
        have hxE : xE = ∑ a : V, ⟪b a, xE⟫_ℝ • b a := (b.sum_repr' xE).symm
        have hLxE : Matrix.toEuclideanLin (G.lapMatrix ℝ) xE =
            ∑ a : V, (hL.eigenvalues a * ⟪b a, xE⟫_ℝ) • b a := by
          conv_lhs => rw [hxE]
          simp only [map_sum, map_smul]
          refine sum_congr rfl fun a _ ↦ ?_
          have heig : Matrix.toEuclideanLin (G.lapMatrix ℝ) (b a) =
              hL.eigenvalues a • b a := by
            ext i
            exact congrFun (hL.mulVec_eigenvectorBasis a) i
          rw [heig, smul_smul, mul_comm]
        have hdot : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
            ⟪xE, Matrix.toEuclideanLin (G.lapMatrix ℝ) xE⟫_ℝ := by
          simp [xE, dotProduct, PiLp.inner_apply, mul_comm]
        rw [hdot]
        have hcalc : ⟪xE, Matrix.toEuclideanLin (G.lapMatrix ℝ) xE⟫_ℝ =
            ⟪∑ a : V, ⟪b a, xE⟫_ℝ • b a,
              ∑ a : V, (hL.eigenvalues a * ⟪b a, xE⟫_ℝ) • b a⟫_ℝ := by
          rw [← hxE, ← hLxE]
        rw [hcalc]
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp b.orthonormal]
        refine sum_congr rfl fun a _ ↦ ?_
        have hinner1 : ⟪b a, xE⟫_ℝ = ∑ i : V, (b a).ofLp i * x i := by
          simp [xE, PiLp.inner_apply, mul_comm]
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, hinner1]
        ring
      rw [hx_norm, hquad, mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      by_cases ha : a = ilast
      · subst ha
        simp [hcoeff_last]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hlt_a : (e.symm a).1 < Fintype.card V - 1 := by
          have hne : e.symm a ≠ klast := fun h ↦ ha (e.symm_apply_eq.mp h)
          have hlt := (e.symm a).2
          have hne_val : (e.symm a).1 ≠ Fintype.card V - 1 := fun hv ↦ hne (Fin.ext hv)
          omega
        have hle_second : e.symm a ≤ ⟨Fintype.card V - 2, by omega⟩ := by
          change (e.symm a).1 ≤ Fintype.card V - 2; omega
        have hanti := hL.eigenvalues₀_antitone hle_second
        have halg : algebraicConnectivity G = hL.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
          simp only [algebraicConnectivity, hV, ↓reduceDIte, laplacianEigenvaluesAsc]
          exact congrArg hL.eigenvalues₀ (Fin.ext (by dsimp; omega))
        rw [halg]
        simpa [IsHermitian.eigenvalues] using hanti
    · have halg : algebraicConnectivity G = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (algebraicConnectivity_nonneg G) (Ne.symm hne)
        exact hconn ((algebraic_connectivity_pos_iff_connected G hV).mp hpos)
      rw [halg, zero_mul, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
      have hnonneg_sum : 0 ≤ ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 :=
        sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by split_ifs <;> positivity
      exact div_nonneg hnonneg_sum (by norm_num)
  · have halg : algebraicConnectivity G = 0 := by
      simp [algebraicConnectivity, hV]
    rw [halg, zero_mul, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
    have hnonneg_sum : 0 ≤ ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    exact div_nonneg hnonneg_sum (by norm_num)

/-- **Laplacian mixing spectral gap (`[xiao2004]`).** For a connected graph on at least two vertices
and stepsize `0 < α` with `α * λ_max < 2`, the Laplacian mixing matrix `I - α L` satisfies
`HasSpectralMixingGap` with explicit spectral contraction factor
`ρ = max (1 - α * algebraicConnectivity G) (α * λ_max - 1) < 1`. -/
@[main_result, cite xiao2004 "Section 2.1, Symmetric Laplacian averaging spectral gap"
  (relation := exact)]
theorem laplacian_mixing_spectral_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected) {α : ℝ} (hα : 0 < α)
    (hα_max : α * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ < 2) :
    HasSpectralMixingGap (laplacianMixingMatrix G α)
      (max (1 - α * algebraicConnectivity G)
        (α * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ - 1)) := by
  let lam2 := algebraicConnectivity G
  let lamMax := laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩
  let ρ := max (1 - α * lam2) (α * lamMax - 1)
  have hlam2_pos : 0 < lam2 := (algebraic_connectivity_pos_iff_connected G hV).mpr hconn
  have hlam2_le_max : lam2 ≤ lamMax := by
    have heq : lam2 = laplacianEigenvaluesAsc G ⟨1, by omega⟩ := by
      simp [lam2, algebraicConnectivity, hV]
    rw [heq]
    apply laplacianEigenvaluesAsc_monotone G
    change 1 ≤ Fintype.card V - 1
    omega
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]
    by_cases h : 1 ≤ α * lam2
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by linarith)
  have hρ_lt : ρ < 1 := max_lt (by nlinarith) (by linarith)
  refine ⟨laplacianMixingMatrix_isHermitian G α, laplacianMixingMatrix_mulVec_one G α,
    hρ_nn, hρ_lt, fun y hy ↦ ?_⟩
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let b := hL.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hy_norm : ∑ i : V, y i ^ 2 = ∑ a : V, (∑ i : V, (b a).ofLp i * y i) ^ 2 := by
    simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using (sum_norm_sq_eq_basis_sum b y).symm
  have hWy : laplacianMixingMatrix G α *ᵥ y = y - α • (G.lapMatrix ℝ *ᵥ y) := by
    ext i
    simp [laplacianMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec]
  have hWy_coeff (a : V) :
      ∑ i : V, (b a).ofLp i * (laplacianMixingMatrix G α *ᵥ y) i =
        (1 - α * hL.eigenvalues a) * ∑ i : V, (b a).ofLp i * y i := by
    have hdot : ∑ i : V, (b a).ofLp i * (G.lapMatrix ℝ *ᵥ y) i =
        hL.eigenvalues a * ∑ i : V, (b a).ofLp i * y i := by
      have hsym : ∀ i j, G.lapMatrix ℝ i j = G.lapMatrix ℝ j i :=
        fun i j ↦ ((G.isSymm_lapMatrix (R := ℝ)).apply i j).symm
      calc
        ∑ i : V, (b a).ofLp i * (G.lapMatrix ℝ *ᵥ y) i
          = ∑ i : V, ∑ j : V, (b a).ofLp i * G.lapMatrix ℝ i j * y j := by
            simp only [mulVec, dotProduct, mul_sum]; refine sum_congr rfl fun i _ ↦
              sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : V, (∑ i : V, G.lapMatrix ℝ j i * (b a).ofLp i) * y j := by
            rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_mul]; refine sum_congr rfl fun i _ ↦ by rw [hsym i j]; ring
        _ = ∑ j : V, (hL.eigenvalues a * (b a).ofLp j) * y j := by
            refine sum_congr rfl fun j _ ↦ ?_
            have := congrFun (hL.mulVec_eigenvectorBasis a) j
            simpa [mulVec, dotProduct, smul_eq_mul] using congrArg (· * y j) this
        _ = hL.eigenvalues a * ∑ j : V, (b a).ofLp j * y j := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
    have hα_pull : ∑ i : V, (b a).ofLp i * (α * (G.lapMatrix ℝ *ᵥ y) i) =
        α * ∑ i : V, (b a).ofLp i * (G.lapMatrix ℝ *ᵥ y) i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
    simp only [hWy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    rw [hα_pull, hdot]
    ring
  have hWy_norm : ∑ i : V, (laplacianMixingMatrix G α *ᵥ y) i ^ 2 =
      ∑ a : V, (1 - α * hL.eigenvalues a) ^ 2 * (∑ i : V, (b a).ofLp i * y i) ^ 2 := by
    have hp := sum_norm_sq_eq_basis_sum b (laplacianMixingMatrix G α *ᵥ y)
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hp
    rw [← hp]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [hWy_coeff a, mul_pow]
  rw [hWy_norm, hy_norm, mul_sum]
  let klast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let ilast : V := e klast
  have hcoeff_last : ∑ i : V, (b ilast).ofLp i * y i = 0 :=
    laplacian_last_eigenvector_orth G hconn hy
  refine sum_le_sum fun a _ ↦ ?_
  by_cases ha : a = ilast
  · subst ha; simp [hcoeff_last]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hlt_a : (e.symm a).1 < Fintype.card V - 1 := by
      have hne : e.symm a ≠ klast := fun h ↦ ha (e.symm_apply_eq.mp h)
      have hlt := (e.symm a).2
      have hne_val : (e.symm a).1 ≠ Fintype.card V - 1 := fun hv ↦ hne (Fin.ext hv)
      omega
    have hle_second : e.symm a ≤ ⟨Fintype.card V - 2, by omega⟩ := by
      change (e.symm a).1 ≤ Fintype.card V - 2; omega
    have hlam_ge : lam2 ≤ hL.eigenvalues a := by
      have hanti := hL.eigenvalues₀_antitone hle_second
      have halg : lam2 = hL.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
        simp only [lam2, algebraicConnectivity, hV, ↓reduceDIte, laplacianEigenvaluesAsc]
        exact congrArg hL.eigenvalues₀ (Fin.ext (by dsimp; omega))
      rw [halg]; simpa [IsHermitian.eigenvalues] using hanti
    have hlam_le : hL.eigenvalues a ≤ lamMax := by
      have hanti := hL.eigenvalues₀_antitone (Fin.zero_le (e.symm a))
      have hmax_eq : lamMax = hL.eigenvalues₀ 0 := by
        simp [lamMax, laplacianEigenvaluesAsc]
      rw [hmax_eq]; simpa [IsHermitian.eigenvalues] using hanti
    have habs : |1 - α * hL.eigenvalues a| ≤ ρ := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : α * hL.eigenvalues a - 1 ≤ α * lamMax - 1 := by nlinarith
        linarith [le_max_right (1 - α * lam2) (α * lamMax - 1)]
      · have : 1 - α * hL.eigenvalues a ≤ 1 - α * lam2 := by nlinarith
        linarith [le_max_left (1 - α * lam2) (α * lamMax - 1)]
    calc
      (1 - α * hL.eigenvalues a) ^ 2 = |1 - α * hL.eigenvalues a| ^ 2 := (sq_abs _).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2

end LaplacianSpectral

end OptimizationDynamics.Distributed
