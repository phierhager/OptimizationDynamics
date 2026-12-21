/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Interpolation.Gram
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef

/-!
# Dimension and rank constraints for Gram matrices

This module establishes the exact rank characterization of finite-dimensional Gram realizability:
a real matrix `G : Matrix I I ℝ` is the Gram matrix of vectors in `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`) if and only if `G` is positive semidefinite and `G.rank ≤ d`.
The explicit ambient dimension `d` is mathematically essential here because it matches the rank
constraint `G.rank ≤ d`.

We also prove:
* Exact realizability in any real inner product space `H`: `G.rank ≤ Module.finrank ℝ H` in
  finite dimensions and unconstrained PSD realizability when `¬ FiniteDimensional ℝ H`.
* Exact dimension-`d` realizability of smooth convex interpolation data, together with
  dimension-freeness whenever `2 * Fintype.card I ≤ d` and strict non-realizability whenever
  `d < G.rank`.
* Exact rank-`r` positive rank-1 spectral decomposition (Carathéodory-type conical representation
  with `r = G.rank` extreme rays) and an optimal spectral low-rank truncation error bound
  `(G - G_d).trace ≤ ((card I - d : ℝ) / card I) * G.trace`.
-/

public section

open Set Matrix Finset
open scoped InnerProductSpace

namespace OptimizationDynamics

section RankFactorization

variable {I : Type*} [Fintype I]

/-- **Rank-constrained PSD factorization.** A real matrix `G` is positive semidefinite with rank
at most `d` if and only if `G = Xᵀ * X` for some `d × |I|` matrix `X`.

This theorem differs from [taylor2017] Section 3 by characterizing exact rank-`d` factorization
`X : Matrix (Fin d) I ℝ` rather than only full-dimension Gram realizability. -/
@[main_result, cite taylor2017 "Section 3, rank-constrained Gram factorization"
  (relation := adapted)]
theorem pos_semidef_rank_le_iff_exists_factor (G : Matrix I I ℝ) (d : ℕ) :
    (G.PosSemidef ∧ G.rank ≤ d) ↔ ∃ X : Matrix (Fin d) I ℝ, Xᵀ * X = G := by
  classical
  constructor
  · rintro ⟨hG, hrank⟩
    let S := {i : I // hG.isHermitian.eigenvalues i ≠ 0}
    have hcard : Fintype.card S ≤ d := by
      rw [← hG.isHermitian.rank_eq_card_non_zero_eigs]
      exact hrank
    let e : S ↪ Fin d :=
      (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hcard)
    let U : Matrix I I ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix I I ℝ)
    let X : Matrix (Fin d) I ℝ := Matrix.of fun k j ↦
      if hk : ∃ s : S, e s = k then
        let s := Classical.choose hk
        Real.sqrt (hG.isHermitian.eigenvalues s.1) * U j s.1
      else 0
    refine ⟨X, ?_⟩
    have hspec : G = U * Matrix.diagonal hG.isHermitian.eigenvalues * Uᵀ := by
      have hs := hG.isHermitian.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    ext i j
    rw [hspec, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum_X : ∑ k : Fin d, X k i * X k j =
        ∑ s : S, hG.isHermitian.eigenvalues s.1 * U i s.1 * U j s.1 := by
      have hterm (k : Fin d) : X k i * X k j =
          if hk : ∃ s : S, e s = k then
            let s := Classical.choose hk
            hG.isHermitian.eigenvalues s.1 * U i s.1 * U j s.1
          else 0 := by
        dsimp only [X, Matrix.of_apply]
        split_ifs with hk
        · have hnn : 0 ≤ hG.isHermitian.eigenvalues (Classical.choose hk).1 :=
            hG.eigenvalues_nonneg _
          have hsq : Real.sqrt (hG.isHermitian.eigenvalues (Classical.choose hk).1) *
              Real.sqrt (hG.isHermitian.eigenvalues (Classical.choose hk).1) =
              hG.isHermitian.eigenvalues (Classical.choose hk).1 :=
            Real.mul_self_sqrt hnn
          linear_combination U i (Classical.choose hk).1 * U j (Classical.choose hk).1 * hsq
        · simp
      have hsum_filt : ∑ k : Fin d, X k i * X k j =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ∃ s : S, e s = k), X k i * X k j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hnot : ¬ ∃ s : S, e s = k := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hterm, hnot, ↓reduceDIte]
      rw [hsum_filt]
      symm
      refine Finset.sum_bij (fun s _ ↦ e s)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, rfl⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun k hk ↦ by
          obtain ⟨s, rfl⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨s, Finset.mem_univ _, rfl⟩)
        (fun s _ ↦ ?_)
      have hex : ∃ s' : S, e s' = e s := ⟨s, rfl⟩
      rw [hterm, dite_eq_left hex]
      have hch : Classical.choose hex = s := e.injective (Classical.choose_spec hex)
      rw [hch]
    rw [hsum_X]
    have hsum_I : ∑ l : I, U i l * hG.isHermitian.eigenvalues l * U j l =
        ∑ s : S, hG.isHermitian.eigenvalues s.1 * U i s.1 * U j s.1 := by
      have hf : ∑ s : S, hG.isHermitian.eigenvalues s.1 * U i s.1 * U j s.1 =
          ∑ l ∈ Finset.univ.filter (fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0),
            hG.isHermitian.eigenvalues l * U i l * U j l :=
        (Finset.sum_subtype (Finset.univ.filter fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0)
          (p := fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0) (fun _ ↦ by simp)
          (fun l ↦ hG.isHermitian.eigenvalues l * U i l * U j l)).symm
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · ring
      · push Not at hl; simp [hl]
    rw [← hsum_I]
  · rintro ⟨X, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self X
    · rw [Matrix.rank_transpose_mul_self]
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_height X

/-- **Rank-constrained Gram realizability in `ℝ^d`.** A real matrix `G` is the Gram matrix of
vectors in `EuclideanSpace ℝ (Fin d)` if and only if `G` is PSD and `G.rank ≤ d`.
The explicit `EuclideanSpace ℝ (Fin d)` is essential because `d` is the rank constraint.

This theorem differs from [taylor2017] Section 3 by establishing the exact finite-dimension
realizability threshold `G.rank ≤ d` for `ℝ^d`. -/
@[main_result, cite taylor2017 "Section 3, finite-dimension Gram realizability"
  (relation := adapted)]
theorem pos_semidef_rank_le_iff_exists_gram_euclidean (G : Matrix I I ℝ) (d : ℕ) :
    (G.PosSemidef ∧ G.rank ≤ d) ↔
      ∃ v : I → EuclideanSpace ℝ (Fin d), Matrix.gram ℝ v = G := by
  rw [pos_semidef_rank_le_iff_exists_factor]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨fun j ↦ WithLp.toLp 2 (fun k ↦ X k j), ?_⟩
    ext i j
    rw [← hX, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.mul_apply]
    simp only [dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rintro ⟨v, hv⟩
    let X : Matrix (Fin d) I ℝ := Matrix.of fun k j ↦ v j k
    refine ⟨X, ?_⟩
    ext i j
    rw [← hv, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.mul_apply]
    simp only [X, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Necessary rank lower bound in any finite-dimensional real inner product space.**
If `v : I → H`, then `(Matrix.gram ℝ v).rank ≤ Module.finrank ℝ H`. -/
@[main_result, folklore]
theorem gram_rank_le_finrank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (v : I → H) : (Matrix.gram ℝ v).rank ≤ Module.finrank ℝ H := by
  let b := stdOrthonormalBasis ℝ H
  let X : Matrix (Fin (Module.finrank ℝ H)) I ℝ := Matrix.of fun k j ↦ b.repr (v j) k
  have hG : Matrix.gram ℝ v = Xᵀ * X := by
    have h := Matrix.gram_eq_conjTranspose_mul b v
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hG, Matrix.rank_transpose_mul_self]
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_height X

/-- **Exact Gram realizability in an arbitrary finite-dimensional real inner product space.**
A real matrix `G` is the Gram matrix of vectors in `H` if and only if `G` is PSD and
`G.rank ≤ Module.finrank ℝ H`. -/
@[main_result, folklore]
theorem pos_semidef_rank_le_finrank_iff_exists_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (G : Matrix I I ℝ) :
    (G.PosSemidef ∧ G.rank ≤ Module.finrank ℝ H) ↔
      ∃ v : I → H, Matrix.gram ℝ v = G := by
  constructor
  · intro h
    obtain ⟨v₀, hv₀⟩ := (pos_semidef_rank_le_iff_exists_gram_euclidean G
      (Module.finrank ℝ H)).mp h
    let b := stdOrthonormalBasis ℝ H
    refine ⟨b.repr.symm ∘ v₀, ?_⟩
    ext i j
    simp only [Matrix.gram_apply, Function.comp_apply, LinearIsometryEquiv.inner_map_map]
    exact congrFun (congrFun hv₀ i) j
  · rintro ⟨v, rfl⟩
    exact ⟨Matrix.posSemidef_gram ℝ v, gram_rank_le_finrank v⟩

/-- **Strict non-realizability below the Gram rank.** No family of vectors in any real inner
product space of dimension strictly less than `G.rank` can realize `G`. -/
@[main_result, folklore]
theorem not_exists_gram_of_finrank_lt_rank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {G : Matrix I I ℝ} (hlt : Module.finrank ℝ H < G.rank) :
    ¬ ∃ v : I → H, Matrix.gram ℝ v = G := by
  rintro ⟨v, rfl⟩
  exact not_le_of_gt hlt (gram_rank_le_finrank v)

end RankFactorization

section InterpolationDimension

variable {I : Type*} [Fintype I]

/-- **Exact dimension-`d` smooth convex Gram realizability.** Data `(G, v)` are realizable by an
`L`-smooth convex function on `EuclideanSpace ℝ (Fin d)` if and only if `G` is PSD,
`G.rank ≤ d`, and all pairwise smooth convex Gram inequalities hold. The explicit
`EuclideanSpace ℝ (Fin d)` is essential because `d` is the ambient dimension constraint.

This theorem differs from [taylor2017] Theorem 4 by making the ambient dimension constraint
`G.rank ≤ d` exact and bidirectional. -/
@[main_result, cite taylor2017 "Section 3 and Theorem 4, dimension-constrained interpolation"
  (relation := adapted)]
theorem smooth_convex_gram_realization_dim_iff [Nonempty I]
    {L : NNReal} (hL : 0 < (L : ℝ)) (v : I → ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (d : ℕ) :
    (G.PosSemidef ∧ G.rank ≤ d ∧ ∀ i j, SmoothInterpolationGramConstraint L v G i j) ↔
      ∃ (x g : I → EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Matrix.gram ℝ (Sum.elim x g) = G ∧
        ConvexOn ℝ univ f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
        LipschitzWith L F ∧
        (∀ i, f (x i) = v i ∧ F (x i) = g i) := by
  constructor
  · rintro ⟨hG, hrank, hC⟩
    obtain ⟨w, hw⟩ := (pos_semidef_rank_le_iff_exists_gram_euclidean G d).mp ⟨hG, hrank⟩
    let x : I → EuclideanSpace ℝ (Fin d) := fun i ↦ w (.inl i)
    let g : I → EuclideanSpace ℝ (Fin d) := fun i ↦ w (.inr i)
    have hsum : Sum.elim x g = w := by ext s; cases s <;> rfl
    rw [← hsum] at hw
    have hC' : ∀ i j,
        SmoothInterpolationGramConstraint L v (Matrix.gram ℝ (Sum.elim x g)) i j :=
      fun i j ↦ hw.symm ▸ hC i j
    obtain ⟨f, F, hf, hF, hLip, hval⟩ := (smoothConvex_gramInterpolation_iff hL x g v).mpr hC'
    exact ⟨x, g, f, F, hw, hf, hF, hLip, hval⟩
  · rintro ⟨x, g, f, F, rfl, hf, hF, hLip, hval⟩
    have hrank : (Matrix.gram ℝ (Sum.elim x g)).rank ≤ d := by
      simpa only [finrank_euclideanSpace_fin] using gram_rank_le_finrank (Sum.elim x g)
    exact ⟨Matrix.posSemidef_gram ℝ (Sum.elim x g), hrank,
      (smoothConvex_gramInterpolation_iff hL x g v).mp ⟨f, F, hf, hF, hLip, hval⟩⟩

/-- **Dimension-free threshold for smooth convex Gram realizability.** Whenever
`2 * Fintype.card I ≤ d`, the rank constraint `G.rank ≤ d` is vacuous, so realizability in
`ℝ^d` coincides with unconstrained Gram realizability. -/
@[main_result, folklore]
theorem smooth_convex_gram_realization_dim_free_of_card_le [Nonempty I]
    {L : NNReal} (hL : 0 < (L : ℝ)) (v : I → ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    {d : ℕ} (hd : 2 * Fintype.card I ≤ d) :
    (G.PosSemidef ∧ ∀ i j, SmoothInterpolationGramConstraint L v G i j) ↔
      ∃ (x g : I → EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Matrix.gram ℝ (Sum.elim x g) = G ∧
        ConvexOn ℝ univ f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
        LipschitzWith L F ∧
        (∀ i, f (x i) = v i ∧ F (x i) = g i) := by
  rw [← smooth_convex_gram_realization_dim_iff hL v G d]
  have hrank : G.rank ≤ d := (Matrix.rank_le_card_height G).trans (by
    simpa only [Fintype.card_sum, two_mul] using hd)
  exact ⟨fun ⟨hG, hC⟩ ↦ ⟨hG, hrank, hC⟩, fun ⟨hG, _, hC⟩ ↦ ⟨hG, hC⟩⟩

end InterpolationDimension

section SpectralAndLowRankBounds

variable {I : Type*} [Fintype I]

/-- **Spectral rank-1 decomposition of a PSD matrix (conical Carathéodory form).** Every real
positive semidefinite matrix `G` of rank `r = G.rank` decomposes as a sum of `r` strictly positive
scalar multiples of orthonormal rank-1 outer products. -/
@[main_result, folklore]
theorem exists_pos_rank_one_sum_of_pos_semidef {G : Matrix I I ℝ} (hG : G.PosSemidef) :
    ∃ (w : Fin G.rank → ℝ) (u : Fin G.rank → I → ℝ),
      (∀ k, 0 < w k) ∧
      (∀ k l, u k ⬝ᵥ u l = if k = l then 1 else 0) ∧
      G = ∑ k : Fin G.rank, w k • Matrix.of fun i j ↦ u k i * u k j := by
  classical
  let S := {i : I // hG.isHermitian.eigenvalues i ≠ 0}
  have hcard : Fintype.card S = G.rank := hG.isHermitian.rank_eq_card_non_zero_eigs.symm
  let e : Fin G.rank ≃ S := ((Fintype.equivFin S).trans (finCongr hcard)).symm
  let U : Matrix I I ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix I I ℝ)
  let w : Fin G.rank → ℝ := fun k ↦ hG.isHermitian.eigenvalues (e k).1
  let u : Fin G.rank → I → ℝ := fun k i ↦ U i (e k).1
  refine ⟨w, u, ?_, ?_, ?_⟩
  · intro k
    exact lt_of_le_of_ne (hG.eigenvalues_nonneg _) (e k).2.symm
  · intro k l
    have hUU : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
      simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hentry := congrFun (congrFun hUU (e k).1) (e l).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
    change ∑ i : I, U i (e k).1 * U i (e l).1 = if k = l then 1 else 0
    rw [hentry]
    by_cases hkl : k = l
    · simp [hkl]
    · have hne : (e k).1 ≠ (e l).1 := fun heq ↦ hkl (e.injective (Subtype.ext heq))
      simp [hkl, hne]
  · have hspec : G = U * Matrix.diagonal hG.isHermitian.eigenvalues * Uᵀ := by
      have hs := hG.isHermitian.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    ext i j
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    rw [show (∑ l : I, U i l * hG.isHermitian.eigenvalues l * U j l) =
        ∑ s : S, hG.isHermitian.eigenvalues s.1 * (U i s.1 * U j s.1) by
      have hf : ∑ s : S, hG.isHermitian.eigenvalues s.1 * (U i s.1 * U j s.1) =
          ∑ l ∈ Finset.univ.filter (fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0),
            hG.isHermitian.eigenvalues l * (U i l * U j l) :=
        (Finset.sum_subtype (Finset.univ.filter fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0)
          (p := fun l : I ↦ hG.isHermitian.eigenvalues l ≠ 0) (fun _ ↦ by simp)
          (fun l ↦ hG.isHermitian.eigenvalues l * (U i l * U j l))).symm
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · ring
      · push Not at hl; simp [hl]]
    exact (e.sum_comp fun s : S ↦ hG.isHermitian.eigenvalues s.1 * (U i s.1 * U j s.1)).symm

/-- **Low-rank PSD spectral truncation bound.** For every real PSD matrix `G` indexed by `I` and
every target rank `d : ℕ`, there exists a PSD matrix `G_d` with `G_d.rank ≤ d` such that
`G - G_d` is PSD and its trace approximation error satisfies
`Fintype.card I * (G - G_d).trace ≤ (Fintype.card I - d) * G.trace` (equivalently,
`(G - G_d).trace ≤ ((card I - d) / card I) * G.trace` for nonempty `I`). -/
@[main_result, folklore]
theorem exists_low_rank_psd_truncation_trace_le {G : Matrix I I ℝ} (hG : G.PosSemidef) (d : ℕ) :
    ∃ G_d : Matrix I I ℝ,
      G_d.PosSemidef ∧
      G_d.rank ≤ d ∧
      (G - G_d).PosSemidef ∧
      (Fintype.card I : ℝ) * (G - G_d).trace ≤
        ((Fintype.card I - d : ℕ) : ℝ) * G.trace := by
  classical
  let n := Fintype.card I
  let μ : Fin n → ℝ := hG.isHermitian.eigenvalues₀
  let e' : I ≃ Fin n := (Fintype.equivOfCardEq (Fintype.card_fin n)).symm
  let U : Matrix I I ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix I I ℝ)
  let ev : I → ℝ := hG.isHermitian.eigenvalues
  have hev_eq (i : I) : ev i = μ (e' i) := rfl
  let ev_d : I → ℝ := fun i ↦ if (e' i).val < d then ev i else 0
  let ev_r : I → ℝ := fun i ↦ if (e' i).val < d then 0 else ev i
  let G_d : Matrix I I ℝ := U * Matrix.diagonal ev_d * Uᵀ
  have hspec : G = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hG.isHermitian.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hsub : G - G_d = U * Matrix.diagonal ev_r * Uᵀ := by
    rw [hspec]
    simp only [G_d, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ev_d, ev_r]
      split_ifs <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hev_nn (i : I) : 0 ≤ ev i := hG.eigenvalues_nonneg i
  have hGd_psd : G_d.PosSemidef := by
    have hdiag : (Matrix.diagonal ev_d).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; dsimp [ev_d]; split_ifs <;> [exact hev_nn i; exact le_rfl]
    have hc : G_d = U * Matrix.diagonal ev_d * Uᴴ := by
      simp [G_d, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hc]
    exact hdiag.mul_mul_conjTranspose_same U
  have hGr_psd : (G - G_d).PosSemidef := by
    have hdiag : (Matrix.diagonal ev_r).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; dsimp [ev_r]; split_ifs <;> [exact le_rfl; exact hev_nn i]
    have hc : G - G_d = U * Matrix.diagonal ev_r * Uᴴ := by
      rw [hsub]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hc]
    exact hdiag.mul_mul_conjTranspose_same U
  have hGd_rank : G_d.rank ≤ d := by
    have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    have hUt_det : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
    rw [show G_d = U * (Matrix.diagonal ev_d * Uᵀ) by simp [G_d, Matrix.mul_assoc],
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hU_det,
      Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ _ hUt_det,
      Matrix.rank_diagonal]
    calc Fintype.card {i : I // ev_d i ≠ 0}
        ≤ Fintype.card {k : Fin n // k.val < d} := by
          refine Fintype.card_le_of_injective (fun x ↦ ⟨e' x.1, by
            by_contra h
            exact x.2 (by simp [ev_d, h])⟩) fun x y h ↦ ?_
          exact Subtype.ext (e'.injective (congrArg Subtype.val h))
      _ ≤ d := by
          have : Fintype.card {k : Fin n // k.val < d} ≤ Fintype.card (Fin d) :=
            Fintype.card_le_of_injective (fun k ↦ ⟨k.1.val, k.2⟩)
              fun a b h ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin d ↦ x.val) h))
          simpa only [Fintype.card_fin] using this
  have htr_eq (f : I → ℝ) : (U * Matrix.diagonal f * Uᵀ).trace = ∑ i : I, f i := by
    rw [Matrix.trace_mul_cycle, hU_orth, one_mul, Matrix.trace_diagonal]
  have htr_G : G.trace = ∑ k : Fin n, μ k := by
    rw [hspec, htr_eq]
    simpa only [hev_eq] using e'.sum_comp μ
  have htr_r : (G - G_d).trace = ∑ k : Fin n, if k.val < d then 0 else μ k := by
    rw [hsub, htr_eq]
    simpa only [ev_r, hev_eq] using e'.sum_comp (fun k : Fin n ↦ if k.val < d then 0 else μ k)
  refine ⟨G_d, hGd_psd, hGd_rank, hGr_psd, ?_⟩
  rw [htr_G, htr_r]
  by_cases hdn : n ≤ d
  · have hzero : (∑ k : Fin n, if k.val < d then 0 else μ k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [k.isLt.trans_le hdn]
    have hsub0 : n - d = 0 := Nat.sub_eq_zero_of_le hdn
    rw [hzero, mul_zero, hsub0, Nat.cast_zero, zero_mul]
  · push Not at hdn
    let A := Finset.univ.filter fun k : Fin n ↦ k.val < d
    let B := Finset.univ.filter fun k : Fin n ↦ ¬ k.val < d
    have hA_card : A.card = d := by
      rw [← Fintype.card_subtype]
      have heq : {k : Fin n // k.val < d} ≃ Fin d :=
        { toFun := fun k ↦ ⟨k.1.val, k.2⟩
          invFun := fun j ↦ ⟨⟨j.1, j.2.trans hdn⟩, j.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have hB_card : B.card = n - d := by
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : A ∪ B = Finset.univ := by
        ext k
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hA_card] at this
      omega
    have hsum_all : ∑ k : Fin n, μ k = (∑ k ∈ A, μ k) + ∑ k ∈ B, μ k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < d) μ]
    have hsum_B : (∑ k : Fin n, if k.val < d then 0 else μ k) = ∑ k ∈ B, μ k := by
      simp_rw [show ∀ k : Fin n, (if k.val < d then (0 : ℝ) else μ k) =
          (if ¬ k.val < d then μ k else 0) from fun k ↦ by split_ifs <;> simp]
      rw [← Finset.sum_filter]
    rw [hsum_all, hsum_B]
    have hanti : ∀ a ∈ A, ∀ b ∈ B, μ b ≤ μ a := by
      intro a ha b hb
      have hab : a ≤ b := by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      exact hG.isHermitian.eigenvalues₀_antitone hab
    have hcross : (A.card : ℝ) * ∑ b ∈ B, μ b ≤ (B.card : ℝ) * ∑ a ∈ A, μ a := by
      have h1 : (A.card : ℝ) * ∑ b ∈ B, μ b = ∑ a ∈ A, ∑ b ∈ B, μ b := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (B.card : ℝ) * ∑ a ∈ A, μ a = ∑ a ∈ A, ∑ b ∈ B, μ a := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [h1, h2]
      exact Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hanti a ha b hb
    rw [hA_card, hB_card] at hcross
    have hn_eq : (n : ℝ) = (d : ℝ) + ((n - d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_cancel' hdn.le).symm
    change (n : ℝ) * ∑ b ∈ B, μ b ≤
      ((n - d : ℕ) : ℝ) * (∑ a ∈ A, μ a + ∑ b ∈ B, μ b)
    nlinarith only [hcross, congrArg (fun t : ℝ ↦ t * ∑ b ∈ B, μ b) hn_eq]

end SpectralAndLowRankBounds

end OptimizationDynamics
