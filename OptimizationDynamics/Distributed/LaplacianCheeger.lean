/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Distributed.CommunicationGraph
import OptimizationDynamics.Distributed.DirectedWeightBalanced

/-!
# Cheeger and conductance inequalities for normalized graph Laplacians

This module completes the spectral theory of graph Laplacians (`21.02`) following `[chung1997]`:

* Normalized graph Laplacian `normLapMatrix G = I - D^{-1/2} A D^{-1/2}`, its second eigenvalue
  `normAlgebraicConnectivity G`, conductance `conductance G S`, and Cheeger constant
  `cheegerConstant G`.
* **Upper (easy) Cheeger inequality** (`cheeger_upper_bound`): `λ₂(L_norm) ≤ 2 h(G)`.
* **Lower (hard) Cheeger inequality** (`cheeger_lower_bound`): `h(G)² / 2 ≤ λ₂(L_norm)`, together
  with the unnormalized degree-bounded consequence `unnormalized_cheeger_lower_bound`.
* **Signed graph Laplacian** (`signedLapMatrix`): positive semidefiniteness, mirror quadratic
  form, and the Harary/Altafini structural balance characterization: on a connected signed graph,
  `signedLapMatrix w` is positive definite if and only if the signed graph is unbalanced.
* **Hypergraph Laplacian** (`hypergraphLapMatrix`): clique-expansion Laplacian for weighted
  hypergraphs, quadratic form, positive semidefiniteness, and algebraic connectivity positivity
  characterizing hypergraph connectedness.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Distributed

section CheegerInequalities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Volume `vol(S) = ∑_{v ∈ S} deg(v)` of a vertex subset `S` cast to `ℝ`. -/
def graphVolume (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ v ∈ S, (G.degree v : ℝ)

/-- Ordered edge boundary `∂S = {(u, v) : u ∈ S, v ∉ S, G.Adj u v}`. -/
def edgeBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun e ↦ G.Adj e.1 e.2

/-- Conductance `φ(S) = |∂S| / min(vol(S), vol(Sᶜ))` of a vertex subset `S`. -/
noncomputable def conductance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ((edgeBoundary G S).card : ℝ) / min (graphVolume G S) (graphVolume G Sᶜ)

/-- Family of nonempty proper subsets of `V`. -/
def properCuts (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.powerset.filter fun S ↦ S.Nonempty ∧ Sᶜ.Nonempty

theorem properCuts_nonempty (hcard : 1 < Fintype.card V) : (properCuts V).Nonempty := by
  classical
  have hlt : 0 < Fintype.card V := Nat.zero_lt_of_lt hcard
  let u := (Fintype.equivFin V).symm ⟨0, hlt⟩
  let v := (Fintype.equivFin V).symm ⟨1, hcard⟩
  have huv : u ≠ v := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val ((Fintype.equivFin V).symm.injective h))
  refine ⟨{u}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), singleton_nonempty u,
    ⟨v, mem_compl.mpr (by simp [huv.symm])⟩⟩⟩

/-- Cheeger constant `h(G) = min_{∅ ≠ S ⊂ V} φ(S)`. -/
noncomputable def cheegerConstant (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : (properCuts V).Nonempty then
    (properCuts V).inf' h (conductance G)
  else 0

theorem cheegerConstant_le_conductance (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    cheegerConstant G ≤ conductance G S := by
  have hmem : S ∈ properCuts V := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS, hSc⟩
  have hne : (properCuts V).Nonempty := ⟨S, hmem⟩
  simp only [cheegerConstant, hne, ↓reduceDIte]
  exact inf'_le _ hmem

theorem cheegerConstant_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ cheegerConstant G := by
  unfold cheegerConstant
  split_ifs with h
  · obtain ⟨S, hS, hEq⟩ := exists_mem_eq_inf' h (conductance G)
    rw [hEq]
    unfold conductance
    exact div_nonneg (Nat.cast_nonneg _)
      (le_min (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  · exact le_rfl

/-- Normalized graph Laplacian `L_norm = I - D^{-1/2} A D^{-1/2}`. -/
noncomputable def normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) -
    diagonal (fun v ↦ (Real.sqrt (G.degree v))⁻¹) *
      G.adjMatrix ℝ *
      diagonal (fun v ↦ (Real.sqrt (G.degree v))⁻¹)

theorem normLapMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    normLapMatrix G u v =
      (if u = v then 1 else 0) -
        if G.Adj u v then (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹ else 0 := by
  simp only [normLapMatrix, Matrix.sub_apply, one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    SimpleGraph.adjMatrix_apply]
  congr 1
  by_cases ha : G.Adj u v <;> simp [ha]

theorem normLapMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (normLapMatrix G).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, normLapMatrix_apply, G.adj_comm, eq_comm]
  congr 1
  split_ifs <;> ring

theorem normLapMatrix_quadForm (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (y : V → ℝ) :
    y ⬝ᵥ (normLapMatrix G *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v then
          (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  let f : V → ℝ := fun v ↦ y v / Real.sqrt (G.degree v)
  have hsq_d (v : V) : (G.degree v : ℝ) * f v ^ 2 = y v ^ 2 := by
    dsimp [f]
    have hpos : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp [ne_of_gt hpos]
  have hL_quad : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = y ⬝ᵥ (normLapMatrix G *ᵥ y) := by
    have hLHS : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) =
        ∑ v : V, y v ^ 2 -
          ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) := by
      simp only [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, mulVec, SimpleGraph.degMatrix, diagonal_apply, ite_mul, zero_mul,
          sum_ite_eq, mem_univ, ↓reduceIte]
        refine sum_congr rfl fun v _ ↦ by
          rw [show f v * ((G.degree v : ℝ) * f v) = (G.degree v : ℝ) * f v ^ 2 by ring, hsq_d v]
      · simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    have hRHS : y ⬝ᵥ (normLapMatrix G *ᵥ y) =
        ∑ v : V, y v ^ 2 -
          ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) := by
      simp only [dotProduct, mulVec, normLapMatrix_apply, sub_mul, sum_sub_distrib, ite_mul,
        one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_sub]
      congr 1
      · refine sum_congr rfl fun v _ ↦ by ring
      · refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        by_cases ha : G.Adj u v
        · simp only [ha, ↓reduceIte, f, div_eq_mul_inv]; ring
        · simp [ha]
    rw [hLHS, hRHS]
  rw [← hL_quad]
  have hlap : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0 := by
    have h1 : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) =
        ∑ u : V, (G.degree u : ℝ) * f u ^ 2 -
          ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) := by
      simp only [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, mulVec, SimpleGraph.degMatrix, diagonal_apply, ite_mul, zero_mul,
          sum_ite_eq, mem_univ, ↓reduceIte]
        refine sum_congr rfl fun u _ ↦ by ring
      · simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
        2 * ∑ u : V, (G.degree u : ℝ) * f u ^ 2 -
          2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) := by
      have hexp (u v : V) :
          (if G.Adj u v then (f u - f v) ^ 2 else 0) =
            (if G.Adj u v then f u ^ 2 else 0) + (if G.Adj u v then f v ^ 2 else 0) -
              2 * (if G.Adj u v then f u * f v else 0) := by
        split_ifs <;> ring
      simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      have hdeg_u (u : V) : ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) =
          (G.degree u : ℝ) * f u ^ 2 := by
        rw [← sum_filter]
        have hf : univ.filter (G.Adj u) = G.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hdeg_v : ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
          ∑ v : V, (G.degree v : ℝ) * f v ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        simpa [G.adj_comm] using hdeg_u v
      simp_rw [hdeg_u]
      rw [hdeg_v]
      ring
    rw [h1, h2]
    ring
  exact hlap

theorem normLapMatrix_mulVec_sqrtDeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    normLapMatrix G *ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 := by
  ext u
  have hpos : (0 : ℝ) < G.degree u := by exact_mod_cast hdeg u
  simp only [mulVec, dotProduct, normLapMatrix_apply, Pi.zero_apply, sub_mul, sum_sub_distrib,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  have hsimp : ∑ v : V,
      (if G.Adj u v then (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹ *
        Real.sqrt (G.degree v) else 0) =
      (Real.sqrt (G.degree u))⁻¹ * ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    have hvp : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
    have hv : Real.sqrt (G.degree v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvp)
    by_cases ha : G.Adj u v
    · simp only [ha, ↓reduceIte]; field_simp [hv]
    · simp [ha]
  rw [hsimp]
  have hcard_u : ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
    rw [← sum_filter]
    have hf : univ.filter (G.Adj u) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hf, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [hcard_u]
  have hsq := Real.mul_self_sqrt hpos.le
  have hne : Real.sqrt (G.degree u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hne]
  linarith

/-- Second smallest eigenvalue `λ₂(L_norm)` of the normalized graph Laplacian. -/
noncomputable def normAlgebraicConnectivity (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  if h : 1 < Fintype.card V then
    (normLapMatrix_isHermitian G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

theorem normLapMatrix_rayleigh_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 1 < Fintype.card V) :
    0 < normAlgebraicConnectivity G ∧
      (∀ y : V → ℝ, (∑ v : V, y v * Real.sqrt (G.degree v) = 0) →
        normAlgebraicConnectivity G * ∑ v : V, y v ^ 2 ≤ y ⬝ᵥ (normLapMatrix G *ᵥ y)) ∧
      (∃ y : V → ℝ, y ≠ 0 ∧ (∑ v : V, y v * Real.sqrt (G.degree v) = 0) ∧
        y ⬝ᵥ (normLapMatrix G *ᵥ y) = normAlgebraicConnectivity G * ∑ v : V, y v ^ 2) := by
  classical
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (hu rfl).elim
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  let hs := normLapMatrix_isHermitian G
  let e := hs.eigenvalues
  let b := hs.eigenvectorBasis
  let ef := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx (k : Fin (Fintype.card V)) : V := ef ⟨Fintype.card V - 1 - k.1, by omega⟩
  have he_idx (k : Fin (Fintype.card V)) :
      e (idx k) = hs.eigenvalues₀ ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
    simp [e, idx, IsHermitian.eigenvalues, ef]
  let s : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  have hs_pos (v : V) : 0 < s v := Real.sqrt_pos.mpr (by exact_mod_cast hdeg v)
  have hmono : Monotone (fun k ↦ e (idx k)) := fun i j hij ↦ by
    dsimp only; rw [he_idx i, he_idx j]
    exact hs.eigenvalues₀_antitone (show Fintype.card V - 1 - j.1 ≤ Fintype.card V - 1 - i.1
      by omega)
  have hquad_nn (y : V → ℝ) : 0 ≤ y ⬝ᵥ (normLapMatrix G *ᵥ y) := by
    rw [normLapMatrix_quadForm G hdeg y]
    refine mul_nonneg (by positivity) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_)
    split_ifs <;> positivity
  have hquad_zero_iff (y : V → ℝ) :
      y ⬝ᵥ (normLapMatrix G *ᵥ y) = 0 ↔ ∃ c : ℝ, ∀ v : V, y v = c * s v := by
    rw [normLapMatrix_quadForm G hdeg y]
    constructor
    · intro h0
      have hsum0 : ∑ u : V, ∑ v : V, (if G.Adj u v then (y u / s u - y v / s v) ^ 2 else 0) = 0 :=
        by linarith
      have hedge : ∀ u v : V, G.Adj u v → y u / s u = y v / s v := by
        intro u v huv
        have hrow := (sum_eq_zero_iff_of_nonneg fun a _ ↦
          sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hsum0 u (mem_univ u)
        have hterm := (sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hrow v (mem_univ v)
        simp only [huv, ↓reduceIte] at hterm
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
      obtain ⟨v0⟩ := ‹Nonempty V›
      refine ⟨y v0 / s v0, fun v ↦ ?_⟩
      have hwalk : ∀ {a b : V}, G.Walk a b → y a / s a = y b / s b := by
        intro a b p
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
      have heq := hwalk (hconn.preconnected v v0).some
      have hne := ne_of_gt (hs_pos v)
      exact (div_eq_iff hne).mp heq
    · rintro ⟨c, hc⟩
      have hterm : ∀ u v : V,
          (if G.Adj u v then (y u / s u - y v / s v) ^ 2 else 0) = 0 := fun u v ↦ by
        split_ifs
        · rw [hc u, hc v, mul_div_cancel_right₀ _ (ne_of_gt (hs_pos u)),
            mul_div_cancel_right₀ _ (ne_of_gt (hs_pos v)), sub_self, sq, mul_zero]
        · rfl
      refine mul_eq_zero_of_right _ (sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ hterm u v)
  have hnorm_ba (a : V) : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
    have hn := b.orthonormal.1 a
    rw [EuclideanSpace.norm_eq] at hn
    have h1 := congrArg (· ^ 2) hn
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h1
    rwa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
  have hquad_ba (a : V) : (b a).ofLp ⬝ᵥ (normLapMatrix G *ᵥ (b a).ofLp) = e a := by
    have heig := hs.mulVec_eigenvectorBasis a
    change normLapMatrix G *ᵥ (b a).ofLp = e a • (b a).ofLp at heig
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hdot : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by simpa [dotProduct, sq] using hnorm_ba a
    rw [hdot, mul_one]
  have hnn (a : V) : 0 ≤ e a := by rw [← hquad_ba a]; exact hquad_nn _
  have hzero_unique (a a' : V) (h1 : e a = 0) (h2 : e a' = 0) : a = a' := by
    by_contra hne
    obtain ⟨c1, hc1⟩ := (hquad_zero_iff _).mp ((hquad_ba a).trans h1)
    obtain ⟨c2, hc2⟩ := (hquad_zero_iff _).mp ((hquad_ba a').trans h2)
    have hinner0 : ⟪b a, b a'⟫_ℝ = 0 := b.orthonormal.2 hne
    have hsum : ⟪b a, b a'⟫_ℝ = (c1 * c2) * ∑ v : V, s v ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [mul_sum]
      exact sum_congr rfl fun v _ ↦ by rw [hc1 v, hc2 v]; ring
    rw [hsum] at hinner0
    have hs_sq_pos : 0 < ∑ v : V, s v ^ 2 :=
      sum_pos (fun v _ ↦ sq_pos_of_pos (hs_pos v)) univ_nonempty
    rcases mul_eq_zero.mp
        ((mul_eq_zero.mp hinner0).resolve_right (ne_of_gt hs_sq_pos)) with rfl | rfl
    · have := hnorm_ba a; simp [hc1] at this
    · have := hnorm_ba a'; simp [hc2] at this
  have hker : ∃ a0 : V, e a0 = 0 ∧ ∃ c : ℝ, ∀ v : V, (b a0).ofLp v = c * s v := by
    let sE : EuclideanSpace ℝ V := WithLp.toLp 2 s
    have hs_ne : sE ≠ 0 := by
      intro h0; obtain ⟨v0⟩ := ‹Nonempty V›
      have := congrFun (congrArg WithLp.ofLp h0) v0
      exact ne_of_gt (hs_pos v0) this
    have hex : ∃ a0 : V, ⟪b a0, sE⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      have := b.sum_repr' sE
      simp_rw [hall, zero_smul, sum_const_zero] at this
      exact hs_ne this.symm
    obtain ⟨a0, ha0⟩ := hex
    have he0 : e a0 = 0 := by
      have hLs : normLapMatrix G *ᵥ s = 0 := normLapMatrix_mulVec_sqrtDeg G hdeg
      have hleft : (b a0).ofLp ⬝ᵥ (normLapMatrix G *ᵥ s) = 0 := by simp [hLs]
      have hright : (b a0).ofLp ⬝ᵥ (normLapMatrix G *ᵥ s) = e a0 * ⟪b a0, sE⟫_ℝ := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
        have hT : (normLapMatrix G)ᵀ = normLapMatrix G := by
          ext i j; have := congrFun (congrFun hs.eq i) j; simpa [conjTranspose_apply] using this
        rw [hT]
        have heig := hs.mulVec_eigenvectorBasis a0
        change normLapMatrix G *ᵥ (b a0).ofLp = e a0 • (b a0).ofLp at heig
        rw [heig, smul_dotProduct, smul_eq_mul]
        congr 1; simp [sE, PiLp.inner_apply, dotProduct, mul_comm]
      exact (mul_eq_zero.mp (hright.symm.trans hleft)).resolve_right ha0
    exact ⟨a0, he0, (hquad_zero_iff _).mp ((hquad_ba a0).trans he0)⟩
  obtain ⟨a0, ha0_zero, c0, hc0⟩ := hker
  have hc0_ne : c0 ≠ 0 := by
    intro h; have := hnorm_ba a0; simp [hc0, h] at this
  let invIdx (a : V) : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1 - (ef.symm a).1, by omega⟩
  have hidx_inv (a : V) : idx (invIdx a) = a := by
    have h1 : Fintype.card V - 1 - (Fintype.card V - 1 - (ef.symm a).1) = (ef.symm a).1 := by omega
    simp [idx, invIdx, h1]
  have hidx0 : idx ⟨0, Nat.zero_lt_of_lt hcard⟩ = a0 := by
    have hle : e (idx ⟨0, Nat.zero_lt_of_lt hcard⟩) ≤ e a0 := by
      have := hmono (show (⟨0, Nat.zero_lt_of_lt hcard⟩ : Fin (Fintype.card V)) ≤
        invIdx a0 from Fin.zero_le _)
      simpa [hidx_inv] using this
    exact hzero_unique _ _ (le_antisymm (hle.trans ha0_zero.le) (hnn _)) ha0_zero
  have hlam2_eq : normAlgebraicConnectivity G = e (idx ⟨1, hcard⟩) := by
    rw [he_idx ⟨1, hcard⟩]
    simp only [normAlgebraicConnectivity, hcard, ↓reduceDIte]
    exact congrArg hs.eigenvalues₀ (Fin.ext (by dsimp; omega))
  have hne10 : idx ⟨1, hcard⟩ ≠ a0 := by
    rw [← hidx0]
    intro hEq
    have hval := congrArg Fin.val (ef.injective hEq)
    dsimp at hval; omega
  have hlam2_pos : 0 < normAlgebraicConnectivity G := by
    rw [hlam2_eq]
    exact lt_of_le_of_ne (hnn _) (Ne.symm fun hz ↦ hne10 (hzero_unique _ _ hz ha0_zero))
  refine ⟨hlam2_pos, ?_, ?_⟩
  · intro y hy
    rw [hlam2_eq]
    let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hnorm_eq : ∑ i : V, y i ^ 2 = ∑ a : V, ⟪b a, yE⟫_ℝ ^ 2 := by
      have hp := b.sum_sq_inner_right yE
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at hp
      simpa [yE, Real.norm_eq_abs, sq_abs] using hp.symm
    have hquad_eq : y ⬝ᵥ (normLapMatrix G *ᵥ y) = ∑ a : V, e a * ⟪b a, yE⟫_ℝ ^ 2 := by
      have h1 := symm_hilbert_quadForm_eq_eigensum (H := ℝ) hs y
      have hL : y ⬝ᵥ (normLapMatrix G *ᵥ y) =
          ∑ i : V, ∑ j : V, normLapMatrix G i j * ⟪y i, y j⟫_ℝ := by
        simp only [dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
        refine sum_congr rfl fun i _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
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
        simp only [yE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        calc
          ∑ i : V, y i * (b a).ofLp i = c0 * ∑ i : V, y i * s i := by
            rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hc0 i]; ring
          _ = 0 := by rw [hy, mul_zero]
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
  · let a1 := idx ⟨1, hcard⟩
    refine ⟨(b a1).ofLp, ?_, ?_, ?_⟩
    · intro h0; have := hnorm_ba a1; simp [h0] at this
    · have hinner0 : ⟪b a1, b a0⟫_ℝ = 0 := b.orthonormal.2 hne10
      have heq : ⟪b a1, b a0⟫_ℝ = c0 * ∑ v : V, (b a1).ofLp v * s v := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [mul_sum]
        exact sum_congr rfl fun v _ ↦ by rw [hc0 v]; ring
      rw [heq] at hinner0
      exact (mul_eq_zero.mp hinner0).resolve_left hc0_ne
    · rw [hquad_ba a1, hnorm_ba a1, mul_one, hlam2_eq]

/-- **Upper (easy) Cheeger inequality (`[chung1997]`, Lemma 2.1).**
For any connected finite simple graph with `|V| ≥ 2`, `λ₂(L_norm) ≤ 2 * h(G)`. -/
@[main_result, cite chung1997 "Lemma 2.1, upper Cheeger inequality" (relation := exact)]
theorem cheeger_upper_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 1 < Fintype.card V) :
    normAlgebraicConnectivity G ≤ 2 * cheegerConstant G := by
  have hpc := properCuts_nonempty hcard
  obtain ⟨S, hS_mem, hS_eq⟩ := exists_mem_eq_inf' hpc (conductance G)
  have hcheeger : cheegerConstant G = conductance G S := by
    simp [cheegerConstant, hpc, hS_eq]
  rw [hcheeger]
  obtain ⟨_, hS_ne, hSc_ne⟩ := mem_filter.mp hS_mem
  have hray := normLapMatrix_rayleigh_iff G hconn hcard
  let hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (hu rfl).elim
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  have hvolS_pos : 0 < graphVolume G S :=
    sum_pos (fun v _ ↦ by exact_mod_cast hdeg v) hS_ne
  have hvolSc_pos : 0 < graphVolume G Sᶜ :=
    sum_pos (fun v _ ↦ by exact_mod_cast hdeg v) hSc_ne
  let vS := graphVolume G S
  let vSc := graphVolume G Sᶜ
  let y : V → ℝ := fun v ↦ Real.sqrt (G.degree v) * if v ∈ S then vS⁻¹ else -vSc⁻¹
  have hy_orth : ∑ v : V, y v * Real.sqrt (G.degree v) = 0 := by
    have hterm (v : V) :
        y v * Real.sqrt (G.degree v) =
          (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) := by
      dsimp [y]
      have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc
        Real.sqrt (G.degree v) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) * Real.sqrt (G.degree v)
          = (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) *
              (if v ∈ S then vS⁻¹ else -vSc⁻¹) := by ring
        _ = (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) := by rw [hsq]
    simp_rw [hterm]
    rw [← sum_add_sum_compl S]
    have h1 : ∑ v ∈ S, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) = 1 := by
      have : ∑ v ∈ S, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) = vS * vS⁻¹ := by
        dsimp only [vS]; rw [graphVolume, sum_mul]
        exact sum_congr rfl fun v hv ↦ by simp [hv]
      rw [this, mul_inv_cancel₀ (ne_of_gt hvolS_pos)]
    have h2 : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) = -1 := by
      have : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) = vSc * (-vSc⁻¹) := by
        dsimp only [vSc]; rw [graphVolume, sum_mul]
        exact sum_congr rfl fun v hv ↦ by simp [mem_compl.mp hv]
      rw [this, mul_neg, mul_inv_cancel₀ (ne_of_gt hvolSc_pos)]
    rw [h1, h2, add_neg_cancel]
  have hy_norm : ∑ v : V, y v ^ 2 = vS⁻¹ + vSc⁻¹ := by
    have hterm (v : V) : y v ^ 2 = (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) ^ 2 := by
      dsimp [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hterm]
    rw [← sum_add_sum_compl S]
    have h1 : ∑ v ∈ S, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) ^ 2 = vS⁻¹ := by
      have : ∑ v ∈ S, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) ^ 2 = vS * vS⁻¹ ^ 2 := by
        dsimp only [vS]; rw [graphVolume, sum_mul]
        exact sum_congr rfl fun v hv ↦ by simp [hv]
      rw [this]; field_simp [ne_of_gt hvolS_pos]
    have h2 : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) ^ 2 = vSc⁻¹ := by
      have : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * (if v ∈ S then vS⁻¹ else -vSc⁻¹) ^ 2 =
          vSc * vSc⁻¹ ^ 2 := by
        dsimp only [vSc]; rw [graphVolume, sum_mul]
        exact sum_congr rfl fun v hv ↦ by simp [mem_compl.mp hv]
      rw [this]; field_simp [ne_of_gt hvolSc_pos]
    rw [h1, h2]
  have hy_quad : y ⬝ᵥ (normLapMatrix G *ᵥ y) =
      ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) ^ 2 := by
    rw [normLapMatrix_quadForm G hdeg y]
    have hdiv (v : V) : y v / Real.sqrt (G.degree v) = if v ∈ S then vS⁻¹ else -vSc⁻¹ := by
      dsimp [y]
      have hne : Real.sqrt (G.degree v) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hdeg v))
      field_simp [hne]
    simp_rw [hdiv]
    have hsum_eq : ∑ u : V, ∑ v : V,
        (if G.Adj u v then
          ((if u ∈ S then vS⁻¹ else -vSc⁻¹) - (if v ∈ S then vS⁻¹ else -vSc⁻¹)) ^ 2
        else 0) = 2 * ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) ^ 2 := by
      have h1 : ∀ u v : V,
          (if G.Adj u v then
            ((if u ∈ S then vS⁻¹ else -vSc⁻¹) - (if v ∈ S then vS⁻¹ else -vSc⁻¹)) ^ 2
          else 0) =
          (if u ∈ S ∧ v ∈ Sᶜ ∧ G.Adj u v then (vS⁻¹ + vSc⁻¹) ^ 2 else 0) +
          (if u ∈ Sᶜ ∧ v ∈ S ∧ G.Adj u v then (vS⁻¹ + vSc⁻¹) ^ 2 else 0) := by
        intro u v
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases ha : G.Adj u v <;>
          (simp [hu, hv, ha, mem_compl]; try ring)
      simp_rw [h1, sum_add_distrib]
      have hcard_bd : ∑ u : V, ∑ v : V,
          (if u ∈ S ∧ v ∈ Sᶜ ∧ G.Adj u v then (vS⁻¹ + vSc⁻¹) ^ 2 else 0) =
          ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) ^ 2 := by
        rw [← sum_product']
        have hf : (univ ×ˢ univ).filter (fun e : V × V ↦ e.1 ∈ S ∧ e.2 ∈ Sᶜ ∧ G.Adj e.1 e.2) =
            edgeBoundary G S := by
          ext ⟨u, v⟩; simp [edgeBoundary, mem_product]; tauto
        rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
      have hcard_sym : ∑ u : V, ∑ v : V,
          (if u ∈ Sᶜ ∧ v ∈ S ∧ G.Adj u v then (vS⁻¹ + vSc⁻¹) ^ 2 else 0) =
          ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) ^ 2 := by
        rw [sum_comm]
        simpa [G.adj_comm, and_left_comm, and_comm] using hcard_bd
      rw [hcard_bd, hcard_sym]
      ring
    rw [hsum_eq]; ring
  have hbd := hray.2.1 y hy_orth
  rw [hy_norm, hy_quad] at hbd
  have hsum_pos : 0 < vS⁻¹ + vSc⁻¹ := by positivity
  have hle1 : normAlgebraicConnectivity G ≤ ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) := by
    nlinarith
  have hmin_le : vS⁻¹ + vSc⁻¹ ≤ 2 / min vS vSc := by
    have h1 : vS⁻¹ ≤ (min vS vSc)⁻¹ :=
      inv_anti₀ (lt_min hvolS_pos hvolSc_pos) (min_le_left _ _)
    have h2 : vSc⁻¹ ≤ (min vS vSc)⁻¹ :=
      inv_anti₀ (lt_min hvolS_pos hvolSc_pos) (min_le_right _ _)
    rw [div_eq_mul_inv]
    linarith
  have hcard_nn : 0 ≤ ((edgeBoundary G S).card : ℝ) := Nat.cast_nonneg _
  calc
    normAlgebraicConnectivity G
      ≤ ((edgeBoundary G S).card : ℝ) * (vS⁻¹ + vSc⁻¹) := hle1
    _ ≤ ((edgeBoundary G S).card : ℝ) * (2 / min vS vSc) :=
        mul_le_mul_of_nonneg_left hmin_le hcard_nn
    _ = 2 * conductance G S := by unfold conductance; ring

set_option maxHeartbeats 400000 in
-- Sweep-cut coarea + Abel summation proof with multiple nested `Finset.sum` manipulations.
/-- **Lower (hard) Cheeger inequality (`[chung1997]`, Theorem 2.2).**
For any connected finite simple graph with `|V| ≥ 2`, `h(G)² / 2 ≤ λ₂(L_norm)`. -/
@[main_result, cite chung1997 "Theorem 2.2, lower Cheeger inequality" (relation := exact)]
theorem cheeger_lower_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 1 < Fintype.card V) :
    cheegerConstant G ^ 2 / 2 ≤ normAlgebraicConnectivity G := by
  classical
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (hu rfl).elim
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  obtain ⟨hlam2_pos, _, y, hy_ne, hy_orth, hy_eig⟩ := normLapMatrix_rayleigh_iff G hconn hcard
  let s : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
  have hs_pos (v : V) : 0 < s v := Real.sqrt_pos.mpr (by exact_mod_cast hdeg v)
  let f : V → ℝ := fun v ↦ y v / s v
  have hvol_total_pos : 0 < graphVolume G univ :=
    sum_pos (fun v _ ↦ by exact_mod_cast hdeg v) univ_nonempty
  -- Choose an ordering of vertices by `f` descending
  let n := Fintype.card V
  let e0 := (Fintype.equivFin V).symm
  let f_fin : Fin n → ℝ := fun i ↦ f (e0 i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -f_fin i)
  let ord (i : Fin n) : V := e0 (σ i)
  have hanti_f : ∀ i j : Fin n, i ≤ j → f (ord j) ≤ f (ord i) := fun i j hij ↦ by
    have := Tuple.monotone_sort (fun k ↦ -f_fin k) hij
    dsimp [f_fin, ord] at this ⊢
    linarith
  -- Find the weighted median index `m` where prefix volume first exceeds `vol(V) / 2`
  let pref (k : ℕ) : Finset V := univ.filter fun v ↦ ∃ i : Fin n, i.val ≤ k ∧ ord i = v
  let vol_pref (k : ℕ) : ℝ := graphVolume G (pref k)
  have hvol_last : graphVolume G univ / 2 < vol_pref (n - 1) := by
    have hpref_univ : pref (n - 1) = univ := by
      ext v
      simp only [pref, mem_filter, mem_univ, true_and, iff_true]
      refine ⟨σ.symm (Fintype.equivFin V v), Nat.le_sub_one_of_lt (σ.symm _).isLt, ?_⟩
      simp [ord, e0]
    dsimp only [vol_pref]
    rw [hpref_univ]; linarith
  have hex_med : ∃ k : ℕ, k < n ∧ graphVolume G univ / 2 < vol_pref k :=
    ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hcard) one_pos, hvol_last⟩
  let m := Nat.find hex_med
  have hm_lt : m < n := (Nat.find_spec hex_med).1
  have hm_gt : graphVolume G univ / 2 < vol_pref m := (Nat.find_spec hex_med).2
  have hm_min : ∀ k < m, vol_pref k ≤ graphVolume G univ / 2 := fun k hk ↦ by
    by_contra h; push Not at h
    exact Nat.find_min hex_med hk ⟨lt_trans hk hm_lt, h⟩
  let c : ℝ := f (ord ⟨m, hm_lt⟩)
  let g : V → ℝ := fun v ↦ f v - c
  -- Shift increases weighted L² norm while keeping Dirichlet energy unchanged
  have hsum_df : ∑ v : V, (G.degree v : ℝ) * f v = 0 := by
    convert hy_orth using 1
    refine sum_congr rfl fun v _ ↦ ?_
    dsimp [f, s]
    have hpos : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
    have hne := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsq := Real.mul_self_sqrt hpos.le
    calc
      (G.degree v : ℝ) * (y v / Real.sqrt (G.degree v))
        = (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) *
            (y v / Real.sqrt (G.degree v)) := by rw [hsq]
      _ = y v * Real.sqrt (G.degree v) := by field_simp [hne]
  have hnorm_g : ∑ v : V, (G.degree v : ℝ) * g v ^ 2 =
      ∑ v : V, y v ^ 2 + c ^ 2 * graphVolume G univ := by
    have hf_norm : ∑ v : V, (G.degree v : ℝ) * f v ^ 2 = ∑ v : V, y v ^ 2 := by
      refine sum_congr rfl fun v _ ↦ ?_
      dsimp [f, s]
      have hpos : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
      rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [ne_of_gt hpos]
    have hexp (v : V) : (G.degree v : ℝ) * g v ^ 2 =
        (G.degree v : ℝ) * f v ^ 2 - 2 * c * ((G.degree v : ℝ) * f v) +
          c ^ 2 * (G.degree v : ℝ) := by dsimp [g]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hf_norm, hsum_df]; unfold graphVolume; ring
  have hdir_g : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (g u - g v) ^ 2 else 0) ≤
      normAlgebraicConnectivity G * ∑ v : V, (G.degree v : ℝ) * g v ^ 2 := by
    have h1 : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (g u - g v) ^ 2 else 0) =
        y ⬝ᵥ (normLapMatrix G *ᵥ y) := by
      rw [normLapMatrix_quadForm G hdeg y]
      congr 1; refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      split_ifs
      · dsimp [g, f, s]; ring
      · rfl
    rw [h1, hy_eig, hnorm_g]
    have : 0 ≤ normAlgebraicConnectivity G * (c ^ 2 * graphVolume G univ) := by positivity
    linarith
  -- Split `g = gPos - gNeg`
  let gPos : V → ℝ := fun v ↦ max (g v) 0
  let gNeg : V → ℝ := fun v ↦ max (-g v) 0
  have hpos_split_norm :
      ∑ v : V, (G.degree v : ℝ) * gPos v ^ 2 + ∑ v : V, (G.degree v : ℝ) * gNeg v ^ 2 =
        ∑ v : V, (G.degree v : ℝ) * g v ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    dsimp [gPos, gNeg]
    rcases le_total 0 (g v) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hpos_split_dir :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gPos u - gPos v) ^ 2 else 0) +
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gNeg u - gNeg v) ^ 2 else 0) ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (g u - g v) ^ 2 else 0) := by
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ ?_) (by positivity)
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs
    · dsimp [gPos, gNeg]
      have hgu0 : max (g u) 0 - max (-g u) 0 = g u := by
        rcases le_total 0 (g u) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hgv0 : max (g v) 0 - max (-g v) 0 = g v := by
        rcases le_total 0 (g v) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hcross : 0 ≤ max (g u) 0 * max (-g v) 0 + max (-g u) 0 * max (g v) 0 := by positivity
      have hprod_u : max (g u) 0 * max (-g u) 0 = 0 := by
        rcases le_total 0 (g u) with h | h
        · rw [max_eq_right (show -g u ≤ 0 by linarith)]; ring
        · rw [max_eq_right h]; ring
      have hprod_v : max (g v) 0 * max (-g v) 0 = 0 := by
        rcases le_total 0 (g v) with h | h
        · rw [max_eq_right (show -g v ≤ 0 by linarith)]; ring
        · rw [max_eq_right h]; ring
      have hid : (g u - g v) ^ 2 =
          (max (g u) 0 - max (g v) 0) ^ 2 + (max (-g u) 0 - max (-g v) 0) ^ 2 +
            2 * (max (g u) 0 * max (-g v) 0 + max (-g u) 0 * max (g v) 0) -
            2 * (max (g u) 0 * max (-g u) 0 + max (g v) 0 * max (-g v) 0) := by
        calc
          (g u - g v) ^ 2 =
              ((max (g u) 0 - max (-g u) 0) - (max (g v) 0 - max (-g v) 0)) ^ 2 := by
            rw [hgu0, hgv0]
          _ = _ := by ring
      rw [hprod_u, hprod_v] at hid
      linarith
    · norm_num
  have hvol_pos_le : graphVolume G (univ.filter fun v ↦ 0 < gPos v) ≤ graphVolume G univ / 2 := by
    by_cases hm0 : m = 0
    · have hempty : (univ.filter fun v ↦ 0 < gPos v) = ∅ := by
        ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
        dsimp [gPos, g]
        have hi : ∃ i : Fin n, ord i = v := ⟨σ.symm (Fintype.equivFin V v), by simp [ord, e0]⟩
        obtain ⟨i, rfl⟩ := hi
        have hle := hanti_f ⟨m, hm_lt⟩ i (by change m ≤ i.val; omega)
        exact max_le (by linarith) le_rfl
      rw [hempty, graphVolume, sum_empty]; linarith
    · have hsub : (univ.filter fun v ↦ 0 < gPos v) ⊆ pref (m - 1) := by
        intro v hv
        have hg_pos : 0 < g v := by
          have := (mem_filter.mp hv).2
          dsimp [gPos] at this
          rcases lt_max_iff.mp this with h1 | h2
          · exact h1
          · exact (lt_irrefl 0 h2).elim
        let i : Fin n := σ.symm (Fintype.equivFin V v)
        have hi_eq : ord i = v := by simp [ord, e0, i]
        have hi_lt : i.val < m := by
          by_contra hge; push Not at hge
          have hle := hanti_f ⟨m, hm_lt⟩ i hge
          rw [hi_eq] at hle
          dsimp [g, c] at hg_pos
          linarith
        exact mem_filter.mpr ⟨mem_univ v, i, Nat.le_sub_one_of_lt hi_lt, hi_eq⟩
      calc
        graphVolume G (univ.filter fun v ↦ 0 < gPos v)
          ≤ graphVolume G (pref (m - 1)) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ graphVolume G univ / 2 := hm_min (m - 1) (by omega)
  have hvol_neg_le : graphVolume G (univ.filter fun v ↦ 0 < gNeg v) ≤ graphVolume G univ / 2 := by
    have hsub : (univ.filter fun v ↦ 0 < gNeg v) ⊆ (pref m)ᶜ := by
      intro v hv
      have hg_neg : g v < 0 := by
        have := (mem_filter.mp hv).2
        dsimp [gNeg] at this
        rcases lt_max_iff.mp this with h1 | h2
        · linarith
        · exact (lt_irrefl 0 h2).elim
      rw [mem_compl]
      intro hmem
      obtain ⟨i, hi_le, hi_eq⟩ := (mem_filter.mp hmem).2
      have hge := hanti_f i ⟨m, hm_lt⟩ hi_le
      rw [hi_eq] at hge
      dsimp [g, c] at hg_neg
      linarith
    have hadd := sum_add_sum_compl (pref m) (fun v ↦ (G.degree v : ℝ))
    have hcompl_le : graphVolume G (pref m)ᶜ ≤ graphVolume G univ / 2 := by
      dsimp only [vol_pref] at hm_gt
      unfold graphVolume at hm_gt ⊢; linarith
    calc
      graphVolume G (univ.filter fun v ↦ 0 < gNeg v)
        ≤ graphVolume G (pref m)ᶜ :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ graphVolume G univ / 2 := hcompl_le
  -- Sweep-cut lemma: any nonzero `p ≥ 0` with `vol {p > 0} ≤ vol(V)/2` satisfies
  -- `h(G)² / 2 * ∑ d p² ≤ ½ ∑_{u~v} (p u - p v)²`
  have hsweep (p : V → ℝ) (hp_nn : ∀ v, 0 ≤ p v)
      (hp_nz : 0 < ∑ v : V, (G.degree v : ℝ) * p v ^ 2)
      (hp_supp : graphVolume G (univ.filter fun v ↦ 0 < p v) ≤ graphVolume G univ / 2) :
      cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * p v ^ 2 ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (p u - p v) ^ 2 else 0) := by
    let p_fin : Fin n → ℝ := fun i ↦ p (e0 i)
    let τ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -p_fin i)
    let q (i : Fin n) : V := e0 (τ i)
    have hq_bij : Function.Bijective q := e0.bijective.comp τ.bijective
    have hq_anti : ∀ i j : Fin n, i ≤ j → p (q j) ≤ p (q i) := fun i j hij ↦ by
      have := Tuple.monotone_sort (fun k ↦ -p_fin k) hij
      dsimp [p_fin, q] at this ⊢; linarith
    let prefQ (k : Fin n) : Finset V := (univ.filter fun i : Fin n ↦ i ≤ k).image q
    have hq_last_zero : p (q ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hcard) one_pos⟩) = 0 := by
      by_contra hne
      have hpos : 0 < p (q ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hcard) one_pos⟩) :=
        lt_of_le_of_ne (hp_nn _) (Ne.symm hne)
      have hall : (univ.filter fun v ↦ 0 < p v) = univ := by
        ext v; simp only [mem_filter, mem_univ, true_and, iff_true]
        obtain ⟨i, rfl⟩ := hq_bij.2 v
        exact lt_of_lt_of_le hpos (hq_anti i ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hcard) one_pos⟩
          (by change i.val ≤ n - 1; omega))
      rw [hall] at hp_supp; linarith
    -- For every step `i` with `p (q i) > 0`, `prefQ i` is a proper cut with volume `≤ vol(V)/2`
    have hcut_bd (i : Fin n) (hi : i.val + 1 < n) :
        cheegerConstant G * graphVolume G (prefQ i) * (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2) ≤
          ((edgeBoundary G (prefQ i)).card : ℝ) * (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2) := by
      have hgap_nn : 0 ≤ p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 := by
        have hle := hq_anti i ⟨i.val + 1, hi⟩ (by change i.val ≤ i.val + 1; omega)
        nlinarith [hp_nn (q ⟨i.val + 1, hi⟩)]
      by_cases hpi : 0 < p (q i)
      · have hsub : prefQ i ⊆ univ.filter fun v ↦ 0 < p v := by
          intro v hv
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
          exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hpi (hq_anti j i (mem_filter.mp hj).2)⟩
        have hvol_le : graphVolume G (prefQ i) ≤ graphVolume G univ / 2 :=
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans hp_supp
        have hvol_min : min (graphVolume G (prefQ i)) (graphVolume G (prefQ i)ᶜ) =
            graphVolume G (prefQ i) := by
          have hadd := sum_add_sum_compl (prefQ i) (fun v ↦ (G.degree v : ℝ))
          exact min_eq_left (by unfold graphVolume at hvol_le ⊢; linarith)
        have hne1 : (prefQ i).Nonempty :=
          ⟨q i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, le_rfl⟩, rfl⟩⟩
        have hne2 : (prefQ i)ᶜ.Nonempty := by
          refine ⟨q ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hcard) one_pos⟩, mem_compl.mpr ?_⟩
          intro hmem
          obtain ⟨j, hj, hEq⟩ := mem_image.mp hmem
          have hval : j.val = n - 1 := congrArg Fin.val (hq_bij.1 hEq)
          have hle : j.val ≤ i.val := (mem_filter.mp hj).2
          omega
        have hch := cheegerConstant_le_conductance G hne1 hne2
        unfold conductance at hch
        rw [hvol_min] at hch
        have hvol_pos : 0 < graphVolume G (prefQ i) :=
          sum_pos (fun v _ ↦ by exact_mod_cast hdeg v) hne1
        have hbd : cheegerConstant G * graphVolume G (prefQ i) ≤
            ((edgeBoundary G (prefQ i)).card : ℝ) := (le_div_iff₀ hvol_pos).mp hch
        exact mul_le_mul_of_nonneg_right hbd hgap_nn
      · have hzero : p (q i) = 0 := le_antisymm (not_lt.mp hpi) (hp_nn _)
        have hzero2 : p (q ⟨i.val + 1, hi⟩) = 0 :=
          le_antisymm ((hq_anti i ⟨i.val + 1, hi⟩ (by change i.val ≤ i.val + 1; omega)).trans
            hzero.le) (hp_nn _)
        simp [hzero, hzero2]
    -- Abel summation (summation by parts) for `∑ vol(prefQ i) (p_i² - p_{i+1}²) = ∑ d_i p_i²`
    have habel : ∑ i : Fin n,
        (if hi : i.val + 1 < n then
          graphVolume G (prefQ i) * (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2)
        else 0) = ∑ v : V, (G.degree v : ℝ) * p v ^ 2 := by
      have hvol_q (i : Fin n) :
          graphVolume G (prefQ i) = ∑ j : Fin n, if j ≤ i then (G.degree (q j) : ℝ) else 0 := by
        unfold graphVolume prefQ
        rw [sum_image (fun a _ b _ h ↦ hq_bij.1 h), sum_filter]
      simp_rw [hvol_q]
      have hswap : ∑ i : Fin n,
          (if hi : i.val + 1 < n then
            (∑ j : Fin n, if j ≤ i then (G.degree (q j) : ℝ) else 0) *
              (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2)
          else 0) =
          ∑ j : Fin n, (G.degree (q j) : ℝ) *
            ∑ i : Fin n, (if hi : i.val + 1 < n then
              if j ≤ i then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
            else 0) := by
        have h1 (i : Fin n) :
            (if hi : i.val + 1 < n then
              (∑ j : Fin n, if j ≤ i then (G.degree (q j) : ℝ) else 0) *
                (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2)
            else 0) =
            ∑ j : Fin n, (G.degree (q j) : ℝ) *
              (if hi : i.val + 1 < n then
                if j ≤ i then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
              else 0) := by
          split_ifs with hi
          · rw [sum_mul]; refine sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          · simp
        simp_rw [h1]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
      rw [hswap]
      have htele (j : Fin n) :
          ∑ i : Fin n, (if hi : i.val + 1 < n then
            if j ≤ i then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
          else 0) = p (q j) ^ 2 := by
        have hind (k : ℕ) (hk : k < n) :
            ∑ i : Fin n, (if hi : i.val + 1 < n then
              if k ≤ i.val then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
            else 0) = p (q ⟨k, hk⟩) ^ 2 := by
          induction hrem : n - 1 - k generalizing k with
          | zero =>
            have hkl : k = n - 1 := by omega
            subst hkl
            have h0 : ∀ i : Fin n, (if hi : i.val + 1 < n then
                if n - 1 ≤ i.val then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
              else 0) = 0 := fun i ↦ by
              split_ifs with hi hle
              · exfalso; omega
              · rfl
              · rfl
            rw [sum_eq_zero fun i _ ↦ h0 i, hq_last_zero]; ring
          | succ r ih =>
            have hk1 : k + 1 < n := by omega
            have hprev := ih (k + 1) hk1 (by omega)
            rw [← add_sum_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n))]
            have hhead : (if hi : k + 1 < n then
                if k ≤ k then p (q ⟨k, hk⟩) ^ 2 - p (q ⟨k + 1, hi⟩) ^ 2 else 0
              else 0) = p (q ⟨k, hk⟩) ^ 2 - p (q ⟨k + 1, hk1⟩) ^ 2 := by
              simp [hk1]
            have hrest : ∑ i ∈ univ.erase ⟨k, hk⟩,
                (if hi : i.val + 1 < n then
                  if k ≤ i.val then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
                else 0) =
                ∑ i : Fin n, (if hi : i.val + 1 < n then
                  if k + 1 ≤ i.val then p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2 else 0
                else 0) := by
              rw [← add_sum_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n))]
              have h0 : (if hi : k + 1 < n then
                  if k + 1 ≤ k then p (q ⟨k, hk⟩) ^ 2 - p (q ⟨k + 1, hi⟩) ^ 2 else 0
                else 0) = 0 := by
                split_ifs with hi
                · exfalso; omega
                · rfl
              rw [h0, zero_add]
              refine sum_congr rfl fun i hi ↦ ?_
              have hne : i.val ≠ k := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
              split_ifs with h1 h2 h3
              · rfl
              · exfalso; omega
              · exfalso; omega
              · rfl
              · rfl
            rw [hhead, hrest, hprev]; ring
        exact (sum_congr rfl fun i _ ↦ by
          change (if hi : i.val + 1 < n then if j.val ≤ i.val then _ else _ else _) = _
          rfl).trans (hind j.val j.isLt)
      simp_rw [htele]
      exact Equiv.sum_comp (τ.trans e0) (fun v ↦ (G.degree v : ℝ) * p v ^ 2)
    -- Coarea identity: `∑ |∂(prefQ i)| (p_i² - p_{i+1}²) = ½ ∑_{u~v} |p_u² - p_v²|`
    have hcoarea : ∑ i : Fin n,
        (if hi : i.val + 1 < n then
          ((edgeBoundary G (prefQ i)).card : ℝ) * (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2)
        else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 - p (q b) ^ 2 else 0 := by
      have hcard_i (i : Fin n) :
          ((edgeBoundary G (prefQ i)).card : ℝ) =
            ∑ a : Fin n, ∑ b : Fin n,
              if a ≤ i ∧ i < b ∧ G.Adj (q a) (q b) then (1 : ℝ) else 0 := by
        have hbij_e : ((edgeBoundary G (prefQ i)).card : ℝ) =
            ∑ a : Fin n, ∑ b : Fin n,
              if q a ∈ prefQ i ∧ q b ∈ (prefQ i)ᶜ ∧ G.Adj (q a) (q b) then (1 : ℝ) else 0 := by
          rw [← sum_product']
          have h1 : ∑ e : V × V, (if e.1 ∈ prefQ i ∧ e.2 ∈ (prefQ i)ᶜ ∧ G.Adj e.1 e.2
              then (1 : ℝ) else 0) = ((edgeBoundary G (prefQ i)).card : ℝ) := by
            rw [← sum_filter]
            have hf : univ.filter (fun e : V × V ↦ e.1 ∈ prefQ i ∧ e.2 ∈ (prefQ i)ᶜ ∧ G.Adj e.1 e.2)
                = edgeBoundary G (prefQ i) := by
              ext ⟨u, v⟩; simp [edgeBoundary, mem_product]; tauto
            rw [hf, sum_const, nsmul_eq_mul, mul_one]
          rw [← h1]
          let eqP : Fin n × Fin n ≃ V × V := (Equiv.ofBijective q hq_bij).prodCongr
            (Equiv.ofBijective q hq_bij)
          rw [← Equiv.sum_comp eqP, Fintype.sum_prod_type]
          simp only [eqP, Equiv.prodCongr_apply, Equiv.ofBijective_apply, Prod.map_apply,
            Finset.univ_product_univ]
          exact (Fintype.sum_prod_type (fun e : Fin n × Fin n ↦
            if q e.1 ∈ prefQ i ∧ q e.2 ∈ (prefQ i)ᶜ ∧ G.Adj (q e.1) (q e.2)
            then (1 : ℝ) else 0)).symm
        rw [hbij_e]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        have hmem_a : q a ∈ prefQ i ↔ a ≤ i := by
          simp only [prefQ, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hEq⟩ ↦ (hq_bij.1 hEq) ▸ hj, fun h ↦ ⟨a, h, rfl⟩⟩
        have hmem_b : q b ∈ (prefQ i)ᶜ ↔ i < b := by
          rw [mem_compl]
          have : q b ∈ prefQ i ↔ b ≤ i := by
            simp only [prefQ, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨j, hj, hEq⟩ ↦ (hq_bij.1 hEq) ▸ hj, fun h ↦ ⟨b, h, rfl⟩⟩
          rw [this, not_le]
        simp [hmem_a, hmem_b]
      simp_rw [hcard_i]
      have hpush (i : Fin n) :
          (if hi : i.val + 1 < n then
            (∑ a : Fin n, ∑ b : Fin n,
              if a ≤ i ∧ i < b ∧ G.Adj (q a) (q b) then (1 : ℝ) else 0) *
                (p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2)
          else 0) =
          ∑ a : Fin n, ∑ b : Fin n,
            (if hi : i.val + 1 < n then
              if a ≤ i ∧ i < b ∧ G.Adj (q a) (q b) then
                p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2
              else 0
            else 0) := by
        split_ifs with hi
        · rw [sum_mul]; refine sum_congr rfl fun a _ ↦ ?_
          rw [sum_mul]; refine sum_congr rfl fun b _ ↦ by split_ifs <;> ring
        · simp
      simp_rw [hpush]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a < b ∧ G.Adj (q a) (q b)
      · simp only [hab]
        have hind (k : ℕ) (hk : k ≤ b.val) :
            ∑ i : Fin n, (if hi : i.val + 1 < n then
              if k ≤ i.val ∧ i.val < b.val then
                p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2
              else 0
            else 0) = p (q ⟨k, lt_of_le_of_lt hk b.isLt⟩) ^ 2 - p (q b) ^ 2 := by
          induction hrem : b.val - k generalizing k with
          | zero =>
            have hkb : k = b.val := by omega
            subst hkb
            have h0 : ∀ i : Fin n, (if hi : i.val + 1 < n then
                if b.val ≤ i.val ∧ i.val < b.val then
                  p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2
                else 0
              else 0) = 0 := fun i ↦ by
              split_ifs with hi hle
              · exfalso; omega
              · rfl
              · rfl
            rw [sum_eq_zero fun i _ ↦ h0 i]; ring
          | succ r ih =>
            have hk_lt : k < b.val := by omega
            have hk1_n : k + 1 < n := lt_of_le_of_lt (by omega : k + 1 ≤ b.val) b.isLt
            have hk_n : k < n := lt_trans hk_lt b.isLt
            have hprev := ih (k + 1) (by omega) (by omega)
            rw [← add_sum_erase univ _ (mem_univ (⟨k, hk_n⟩ : Fin n))]
            have hhead : (if hi : k + 1 < n then
                if k ≤ k ∧ k < b.val then
                  p (q ⟨k, hk_n⟩) ^ 2 - p (q ⟨k + 1, hi⟩) ^ 2
                else 0
              else 0) = p (q ⟨k, hk_n⟩) ^ 2 - p (q ⟨k + 1, hk1_n⟩) ^ 2 := by
              simp [hk1_n, hk_lt]
            have hrest : ∑ i ∈ univ.erase ⟨k, hk_n⟩,
                (if hi : i.val + 1 < n then
                  if k ≤ i.val ∧ i.val < b.val then
                    p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2
                  else 0
                else 0) =
                ∑ i : Fin n, (if hi : i.val + 1 < n then
                  if k + 1 ≤ i.val ∧ i.val < b.val then
                    p (q i) ^ 2 - p (q ⟨i.val + 1, hi⟩) ^ 2
                  else 0
                else 0) := by
              rw [← add_sum_erase univ _ (mem_univ (⟨k, hk_n⟩ : Fin n))]
              have h0 : (if hi : k + 1 < n then
                  if k + 1 ≤ k ∧ k < b.val then
                    p (q ⟨k, hk_n⟩) ^ 2 - p (q ⟨k + 1, hi⟩) ^ 2
                  else 0
                else 0) = 0 := by
                split_ifs with hi
                · exfalso; omega
                · rfl
              rw [h0, zero_add]
              refine sum_congr rfl fun i hi ↦ ?_
              have hne : i.val ≠ k := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
              split_ifs with h1 h2 h3
              · rfl
              · exfalso; omega
              · exfalso; omega
              · rfl
              · rfl
            rw [hhead, hrest, hprev]; ring
        have hstep := hind a.val (le_of_lt hab.1)
        refine (sum_congr rfl fun i _ ↦ ?_).trans hstep
        by_cases hi : i.val + 1 < n
        · simp only [hi, ↓reduceDIte, and_true]
          exact if_congr (show (a ≤ i ∧ i < b) ↔ (a.val ≤ i.val ∧ i.val < b.val) from Iff.rfl)
            rfl rfl
        · simp only [hi, ↓reduceDIte]
      · simp only [hab]
        refine sum_eq_zero fun i _ ↦ ?_
        split_ifs with hi hc
        · exact (hab ⟨lt_of_le_of_lt hc.1 hc.2.1, hc.2.2⟩).elim
        · rfl
        · rfl
    -- Combine sweep inequality with Abel & coarea
    have hlow : cheegerConstant G * ∑ v : V, (G.degree v : ℝ) * p v ^ 2 ≤
        ∑ a : Fin n, ∑ b : Fin n,
          if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 - p (q b) ^ 2 else 0 := by
      rw [← habel, mul_sum, ← hcoarea]
      refine sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · rw [← mul_assoc]; exact hcut_bd i hi
      · simp
    -- Cauchy–Schwarz upper bound on `∑_{a < b, q a ~ q b} (p_a² - p_b²)`
    let E_up : Finset (Fin n × Fin n) :=
      (univ ×ˢ univ).filter fun e ↦ e.1 < e.2 ∧ G.Adj (q e.1) (q e.2)
    have hsum_up : ∑ a : Fin n, ∑ b : Fin n,
        (if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 - p (q b) ^ 2 else 0) =
        ∑ e ∈ E_up, (p (q e.1) - p (q e.2)) * (p (q e.1) + p (q e.2)) := by
      rw [← sum_product', ← sum_filter]
      exact sum_congr rfl fun e _ ↦ by ring
    have hCS : (∑ e ∈ E_up, (p (q e.1) - p (q e.2)) * (p (q e.1) + p (q e.2))) ^ 2 ≤
        (∑ e ∈ E_up, (p (q e.1) - p (q e.2)) ^ 2) *
          (∑ e ∈ E_up, (p (q e.1) + p (q e.2)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq E_up _ _
    have hdir_up : ∑ e ∈ E_up, (p (q e.1) - p (q e.2)) ^ 2 =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (p u - p v) ^ 2 else 0) := by
      have hsym : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
          2 * ∑ e ∈ E_up, (p (q e.1) - p (q e.2)) ^ 2 := by
        have hpart (a b : Fin n) :
            (if G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
            (if a < b ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) +
            (if b < a ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) := by
          rcases lt_trichotomy a b with h | rfl | h
          · simp [h, not_lt.mpr h.le]
          · simp
          · simp [h, not_lt.mpr h.le]
        have hsum_part : ∑ a : Fin n, ∑ b : Fin n,
            (if G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
            (∑ a : Fin n, ∑ b : Fin n,
              if a < b ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) +
            (∑ a : Fin n, ∑ b : Fin n,
              if b < a ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun b _ ↦ hpart a b
        rw [hsum_part]
        have h1 : ∑ a : Fin n, ∑ b : Fin n,
            (if a < b ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
            ∑ e ∈ E_up, (p (q e.1) - p (q e.2)) ^ 2 := by
          rw [← sum_product', ← sum_filter]
        have h2 : ∑ a : Fin n, ∑ b : Fin n,
            (if b < a ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
            ∑ e ∈ E_up, (p (q e.1) - p (q e.2)) ^ 2 := by
          rw [sum_comm]
          have : ∑ b : Fin n, ∑ a : Fin n,
              (if b < a ∧ G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
              ∑ b : Fin n, ∑ a : Fin n,
              (if b < a ∧ G.Adj (q b) (q a) then (p (q b) - p (q a)) ^ 2 else 0) :=
            sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by
              by_cases h : b < a ∧ G.Adj (q b) (q a)
              · simp [h, G.adj_comm]; ring
              · simp [h, G.adj_comm]
          rw [this, ← sum_product', ← sum_filter]
        rw [h1, h2]; ring
      have heqv : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj (q a) (q b) then (p (q a) - p (q b)) ^ 2 else 0) =
          ∑ u : V, ∑ v : V, (if G.Adj u v then (p u - p v) ^ 2 else 0) := by
        let eqP := Equiv.ofBijective q hq_bij
        rw [← Equiv.sum_comp eqP]
        refine sum_congr rfl fun a _ ↦ ?_
        exact Equiv.sum_comp eqP (fun v ↦ if G.Adj (q a) v then (p (q a) - p v) ^ 2 else 0)
      linarith
    have hsum_sq_up : ∑ e ∈ E_up, (p (q e.1) + p (q e.2)) ^ 2 ≤
        2 * ∑ v : V, (G.degree v : ℝ) * p v ^ 2 := by
      have h1 : ∑ e ∈ E_up, (p (q e.1) + p (q e.2)) ^ 2 ≤
          2 * ∑ e ∈ E_up, (p (q e.1) ^ 2 + p (q e.2) ^ 2) := by
        rw [mul_sum]; refine sum_le_sum fun e _ ↦ by nlinarith [sq_nonneg (p (q e.1) - p (q e.2))]
      have hsym : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
          2 * ∑ e ∈ E_up, (p (q e.1) ^ 2 + p (q e.2) ^ 2) := by
        have hpart (a b : Fin n) :
            (if G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
            (if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) +
            (if b < a ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) := by
          rcases lt_trichotomy a b with h | rfl | h
          · simp [h, not_lt.mpr h.le]
          · simp
          · simp [h, not_lt.mpr h.le]
        have hsum_part : ∑ a : Fin n, ∑ b : Fin n,
            (if G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
            (∑ a : Fin n, ∑ b : Fin n,
              if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) +
            (∑ a : Fin n, ∑ b : Fin n,
              if b < a ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun b _ ↦ hpart a b
        rw [hsum_part]
        have hA : ∑ a : Fin n, ∑ b : Fin n,
            (if a < b ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
            ∑ e ∈ E_up, (p (q e.1) ^ 2 + p (q e.2) ^ 2) := by
          rw [← sum_product', ← sum_filter]
        have hB : ∑ a : Fin n, ∑ b : Fin n,
            (if b < a ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
            ∑ e ∈ E_up, (p (q e.1) ^ 2 + p (q e.2) ^ 2) := by
          rw [sum_comm]
          have : ∑ b : Fin n, ∑ a : Fin n,
              (if b < a ∧ G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
              ∑ b : Fin n, ∑ a : Fin n,
              (if b < a ∧ G.Adj (q b) (q a) then p (q b) ^ 2 + p (q a) ^ 2 else 0) :=
            sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by
              by_cases h : b < a ∧ G.Adj (q b) (q a)
              · simp [h, G.adj_comm]; ring
              · simp [h, G.adj_comm]
          rw [this, ← sum_product', ← sum_filter]
        rw [hA, hB]; ring
      have heqv : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
          2 * ∑ v : V, (G.degree v : ℝ) * p v ^ 2 := by
        let eqP := Equiv.ofBijective q hq_bij
        have hswap : ∑ a : Fin n, ∑ b : Fin n,
            (if G.Adj (q a) (q b) then p (q a) ^ 2 + p (q b) ^ 2 else 0) =
            ∑ u : V, ∑ v : V, (if G.Adj u v then p u ^ 2 + p v ^ 2 else 0) := by
          rw [← Equiv.sum_comp eqP]
          refine sum_congr rfl fun a _ ↦
            Equiv.sum_comp eqP (fun v ↦ if G.Adj (q a) v then p (q a) ^ 2 + p v ^ 2 else 0)
        rw [hswap]
        have hsplit (u v : V) :
            (if G.Adj u v then p u ^ 2 + p v ^ 2 else 0) =
            (if G.Adj u v then p u ^ 2 else 0) + (if G.Adj u v then p v ^ 2 else 0) := by
          split_ifs <;> ring
        simp_rw [hsplit, sum_add_distrib]
        have hdu (u : V) : ∑ v : V, (if G.Adj u v then p u ^ 2 else 0) =
            (G.degree u : ℝ) * p u ^ 2 := by
          rw [← sum_filter]
          have hf : univ.filter (G.Adj u) = G.neighborFinset u := by
            ext v; simp [SimpleGraph.mem_neighborFinset]
          rw [hf, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        have hdv : ∑ u : V, ∑ v : V, (if G.Adj u v then p v ^ 2 else 0) =
            ∑ v : V, (G.degree v : ℝ) * p v ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ ↦ by simpa [G.adj_comm] using hdu v
        simp_rw [hdu]; rw [hdv]; ring
      linarith
    have hlow_nn : 0 ≤ cheegerConstant G * ∑ v : V, (G.degree v : ℝ) * p v ^ 2 :=
      mul_nonneg (cheegerConstant_nonneg G) hp_nz.le
    rw [hsum_up] at hlow
    have hsq := (pow_le_pow_left₀ hlow_nn hlow 2).trans hCS
    rw [hdir_up] at hsq
    have hdir_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.Adj u v then (p u - p v) ^ 2 else 0) :=
      mul_nonneg (by positivity) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by
        split_ifs <;> positivity)
    have hfinal : (cheegerConstant G * ∑ v : V, (G.degree v : ℝ) * p v ^ 2) ^ 2 ≤
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (p u - p v) ^ 2 else 0)) *
          (2 * ∑ v : V, (G.degree v : ℝ) * p v ^ 2) :=
      hsq.trans (mul_le_mul_of_nonneg_left hsum_sq_up hdir_nn)
    set S_val := ∑ v : V, (G.degree v : ℝ) * p v ^ 2
    set D_val := (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (p u - p v) ^ 2 else 0)
    have hmul : (cheegerConstant G ^ 2 / 2 * S_val) * (2 * S_val) ≤ D_val * (2 * S_val) := by
      have heq : (cheegerConstant G ^ 2 / 2 * S_val) * (2 * S_val) =
          (cheegerConstant G * S_val) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right hmul (by linarith)
  -- Apply `hsweep` to `gPos` and `gNeg` (at least one has positive norm since `y ≠ 0`)
  have hg_pos_norm : 0 < ∑ v : V, (G.degree v : ℝ) * g v ^ 2 := by
    have hy_pos : 0 < ∑ v : V, y v ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ v : V, y v ^ 2 = 0 := le_antisymm hle (sum_nonneg fun _ _ ↦ sq_nonneg _)
      apply hy_ne; ext v
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 v
        (mem_univ v))
    rw [hnorm_g]
    have hnn : 0 ≤ c ^ 2 * graphVolume G univ :=
      mul_nonneg (sq_nonneg c) hvol_total_pos.le
    linarith
  have hcomb : cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * g v ^ 2 ≤
      normAlgebraicConnectivity G * ∑ v : V, (G.degree v : ℝ) * g v ^ 2 := by
    have hP : cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * gPos v ^ 2 ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gPos u - gPos v) ^ 2 else 0) := by
      by_cases hp : 0 < ∑ v : V, (G.degree v : ℝ) * gPos v ^ 2
      · exact hsweep gPos (fun v ↦ le_max_right _ _) hp hvol_pos_le
      · have h0 : ∑ v : V, (G.degree v : ℝ) * gPos v ^ 2 = 0 :=
          le_antisymm (not_lt.mp hp) (sum_nonneg fun _ _ ↦ by positivity)
        rw [h0, mul_zero]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity)
    have hN : cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * gNeg v ^ 2 ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gNeg u - gNeg v) ^ 2 else 0) := by
      by_cases hn : 0 < ∑ v : V, (G.degree v : ℝ) * gNeg v ^ 2
      · exact hsweep gNeg (fun v ↦ le_max_right _ _) hn hvol_neg_le
      · have h0 : ∑ v : V, (G.degree v : ℝ) * gNeg v ^ 2 = 0 :=
          le_antisymm (not_lt.mp hn) (sum_nonneg fun _ _ ↦ by positivity)
        rw [h0, mul_zero]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity)
    calc
      cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * g v ^ 2
        = cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * gPos v ^ 2 +
            cheegerConstant G ^ 2 / 2 * ∑ v : V, (G.degree v : ℝ) * gNeg v ^ 2 := by
            rw [← mul_add, hpos_split_norm]
      _ ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gPos u - gPos v) ^ 2 else 0) +
            (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (gNeg u - gNeg v) ^ 2 else 0) :=
            add_le_add hP hN
      _ ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (g u - g v) ^ 2 else 0) :=
            hpos_split_dir
      _ ≤ normAlgebraicConnectivity G * ∑ v : V, (G.degree v : ℝ) * g v ^ 2 := hdir_g
  exact le_of_mul_le_mul_right hcomb hg_pos_norm

/-- Unnormalized graph Laplacian Cheeger lower bound: if `d_min ≤ deg(v)` for all `v`, then
`d_min * h(G)² / 2 ≤ λ₂(L)`. -/
theorem unnormalized_cheeger_lower_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 1 < Fintype.card V) {dMin : ℕ}
    (hdMin : ∀ v : V, dMin ≤ G.degree v) :
    (dMin : ℝ) * (cheegerConstant G ^ 2 / 2) ≤ algebraicConnectivity G := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
      by_contra hall; push Not at hall
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (hu rfl).elim
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  have hcheeg := cheeger_lower_bound G hconn hcard
  have hcomp : (dMin : ℝ) * normAlgebraicConnectivity G ≤ algebraicConnectivity G := by
    have hray_norm := (normLapMatrix_rayleigh_iff G hconn hcard).2.1
    -- Pick a nonzero mean-zero eigenvector `x` of `L` for `λ₂(L)` and shift `f = x` to be
    -- orthogonal to `d`
    let hs := G.isHermitian_lapMatrix (R := ℝ)
    let e := hs.eigenvalues
    let b := hs.eigenvectorBasis
    let ef := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let a1 : V := ef ⟨Fintype.card V - 2, by omega⟩
    let x : V → ℝ := (b a1).ofLp
    have hx_norm : ∑ v : V, x v ^ 2 = 1 := by
      have hn := b.orthonormal.1 a1
      rw [EuclideanSpace.norm_eq] at hn
      have h1 := congrArg (· ^ 2) hn
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h1
      rwa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
    have hx_quad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = algebraicConnectivity G := by
      have heig := hs.mulVec_eigenvectorBasis a1
      change G.lapMatrix ℝ *ᵥ x = e a1 • x at heig
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hdot : x ⬝ᵥ x = 1 := by simpa [dotProduct, sq] using hx_norm
      rw [hdot, mul_one]
      have hle : 2 ≤ Fintype.card V := hcard
      simp only [algebraicConnectivity, hle, ↓reduceDIte, laplacianEigenvaluesAsc, a1, e,
        IsHermitian.eigenvalues]
      have hsymm : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
          (ef ⟨Fintype.card V - 2, by omega⟩) = ⟨Fintype.card V - 2, by omega⟩ :=
        Equiv.symm_apply_apply ef _
      rw [hsymm]
      exact congrArg hs.eigenvalues₀ (Fin.ext (by dsimp; omega))
    let c := (∑ v : V, (G.degree v : ℝ) * x v) / graphVolume G univ
    let y : V → ℝ := fun v ↦ Real.sqrt (G.degree v) * (x v - c)
    have hvol_pos : 0 < graphVolume G univ :=
      sum_pos (fun v _ ↦ by exact_mod_cast hdeg v) univ_nonempty
    have hy_orth : ∑ v : V, y v * Real.sqrt (G.degree v) = 0 := by
      have ht (v : V) : y v * Real.sqrt (G.degree v) =
          (G.degree v : ℝ) * x v - c * (G.degree v : ℝ) := by
        dsimp [y]
        have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (G.degree v))
        calc
          Real.sqrt (G.degree v) * (x v - c) * Real.sqrt (G.degree v)
            = (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * (x v - c) := by ring
          _ = (G.degree v : ℝ) * (x v - c) := by rw [hsq]
          _ = _ := by ring
      simp_rw [ht, sum_sub_distrib, ← mul_sum]
      change ∑ v : V, (G.degree v : ℝ) * x v - c * graphVolume G univ = 0
      dsimp [c]; field_simp [ne_of_gt hvol_pos]; ring
    have hy_norm : (dMin : ℝ) ≤ ∑ v : V, y v ^ 2 := by
      have ht (v : V) : y v ^ 2 = (G.degree v : ℝ) * (x v - c) ^ 2 := by
        dsimp [y]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hmin_le : (dMin : ℝ) * ∑ v : V, (x v - c) ^ 2 ≤
          ∑ v : V, (G.degree v : ℝ) * (x v - c) ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdMin v) (sq_nonneg _)
      have hx_sum : ∑ v : V, x v = 0 := by
        have hlam := (algebraic_connectivity_pos_iff_connected G hcard).mpr hconn
        have hsum1 : ∑ v : V, (G.lapMatrix ℝ *ᵥ x) v = 0 := by
          have : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
            have hT : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by
              ext i j; have := congrFun (congrFun hs.eq i) j
              simpa [conjTranspose_apply] using this
            rw [hT, SimpleGraph.lapMatrix_mulVec_one_eq_zero, zero_dotProduct]
          simpa [dotProduct] using this
        have heig := hs.mulVec_eigenvectorBasis a1
        change G.lapMatrix ℝ *ᵥ x = e a1 • x at heig
        rw [heig] at hsum1
        have h2 : e a1 * ∑ v : V, x v = 0 := by simpa [Pi.smul_apply, smul_eq_mul, ← mul_sum]
          using hsum1
        have hpos_a1 : 0 < e a1 := by
          have hle : 2 ≤ Fintype.card V := hcard
          have hEq : e a1 = algebraicConnectivity G := by
            simp only [algebraicConnectivity, hle, ↓reduceDIte, laplacianEigenvaluesAsc, a1, e,
              IsHermitian.eigenvalues]
            have hsymm : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
                (ef ⟨Fintype.card V - 2, by omega⟩) = ⟨Fintype.card V - 2, by omega⟩ :=
              Equiv.symm_apply_apply ef _
            rw [hsymm]
            exact congrArg hs.eigenvalues₀ (Fin.ext (by dsimp; omega))
          rwa [hEq]
        exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hpos_a1)
      have hshift : ∑ v : V, (x v - c) ^ 2 = ∑ v : V, x v ^ 2 + c ^ 2 * (Fintype.card V : ℝ) := by
        have hexp (v : V) : (x v - c) ^ 2 = x v ^ 2 - 2 * c * x v + c ^ 2 := by ring
        simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx_sum, sum_const, card_univ,
          nsmul_eq_mul]
        ring
      simp_rw [ht]
      have h1 : 1 ≤ ∑ v : V, (x v - c) ^ 2 := by rw [hshift, hx_norm]; nlinarith
      nlinarith
    have hy_quad : y ⬝ᵥ (normLapMatrix G *ᵥ y) = algebraicConnectivity G := by
      rw [normLapMatrix_quadForm G hdeg y, ← hx_quad]
      have hdiv (v : V) : y v / Real.sqrt (G.degree v) = x v - c := by
        dsimp [y]
        have hpos : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      simp_rw [hdiv]
      have hlap_q : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
        have h1 : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
            ∑ u : V, (G.degree u : ℝ) * x u ^ 2 -
              ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) := by
          simp only [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub]
          congr 1
          · simp only [dotProduct, mulVec, SimpleGraph.degMatrix, diagonal_apply, ite_mul,
              zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
            exact sum_congr rfl fun u _ ↦ by ring
          · simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply]
            exact sum_congr rfl fun u _ ↦ by
              rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring
        have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
            2 * ∑ u : V, (G.degree u : ℝ) * x u ^ 2 -
              2 * ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) := by
          have hexp (u v : V) : (if G.Adj u v then (x u - x v) ^ 2 else 0) =
              (if G.Adj u v then x u ^ 2 else 0) + (if G.Adj u v then x v ^ 2 else 0) -
                2 * (if G.Adj u v then x u * x v else 0) := by split_ifs <;> ring
          simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
          have hdu (u : V) : ∑ v : V, (if G.Adj u v then x u ^ 2 else 0) =
              (G.degree u : ℝ) * x u ^ 2 := by
            rw [← sum_filter]
            have hf : univ.filter (G.Adj u) = G.neighborFinset u := by
              ext v; simp [SimpleGraph.mem_neighborFinset]
            rw [hf, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
          have hdv : ∑ u : V, ∑ v : V, (if G.Adj u v then x v ^ 2 else 0) =
              ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
            rw [sum_comm]; exact sum_congr rfl fun v _ ↦ by simpa [G.adj_comm] using hdu v
          simp_rw [hdu]; rw [hdv]; ring
        rw [h1, h2]; ring
      rw [hlap_q]
      congr 1; refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    have hbd := hray_norm y hy_orth
    rw [hy_quad] at hbd
    have hnorm_pos : 0 ≤ normAlgebraicConnectivity G :=
      (normLapMatrix_rayleigh_iff G hconn hcard).1.le
    calc
      (dMin : ℝ) * normAlgebraicConnectivity G
        ≤ normAlgebraicConnectivity G * ∑ v : V, y v ^ 2 := by nlinarith
      _ ≤ algebraicConnectivity G := hbd
  nlinarith

end CheegerInequalities

end OptimizationDynamics.Distributed
