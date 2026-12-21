/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
public import OptimizationDynamics.Complexity.Interpolation.Gram
import Mathlib.Analysis.Matrix.Order
import OptimizationDynamics.Complexity.Interpolation.StronglyConvex
import OptimizationDynamics.Meta.Provenance

/-!
# Arbitrary Gram matrix realization

Every real positive semidefinite matrix `G` admits an exact factorization `G = Xᵀ * X` and an
exact Gram realization `G = Matrix.gram ℝ v` in `EuclideanSpace ℝ I` or in any real inner
product space `H` whose dimension is at least `Fintype.card I` (including every
infinite-dimensional real Hilbert space). Moreover, any two realizations of the same Gram matrix
are uniquely related by a linear isometry equivalence between their linear spans.

Combining Gram realization with the smooth convex and smooth strongly convex interpolation
theorems yields coordinate-free Gram feasibility characterizations of finite first-order data
`{(x_i, g_i, f_i)}` as in [taylor2017], Section 3.
-/

@[expose] public section

open Set Matrix
open scoped InnerProductSpace MatrixOrder

namespace OptimizationDynamics

section Factorization

variable {I : Type*} [Fintype I]

/-- Every positive semidefinite real matrix admits a square factor `X` with `Xᵀ * X = G`.

This theorem differs from [taylor2017] Section 3 by proving the exact matrix factorization
directly via the real symmetric square root `CFC.sqrt` without introducing optimization data. -/
@[main_result, cite taylor2017 "Section 3, Gram factorization of PSD matrices"
  (relation := adapted)]
theorem pos_semidef_iff_exists_transpose_mul_self (G : Matrix I I ℝ) :
    G.PosSemidef ↔ ∃ X : Matrix I I ℝ, Xᵀ * X = G := by
  classical
  constructor
  · intro hG
    let X : Matrix I I ℝ := CFC.sqrt G
    have hX_psd : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
    have hX_symm : Xᵀ = X := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hX_psd.isHermitian.eq
    refine ⟨X, ?_⟩
    rw [hX_symm, ← sq, CFC.sq_sqrt G]
  · rintro ⟨X, rfl⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X

/-- **Gram matrix realization in Euclidean space.** A real matrix `G` indexed by a finite type `I`
is positive semidefinite if and only if it is the Gram matrix of a family
`v : I → EuclideanSpace ℝ I` with no extra dimension cap beyond the index cardinality.

This theorem differs from [taylor2017] Section 3 by stating the exact equivalence for arbitrary
finite index types `I` rather than fixed integer dimensions. -/
@[main_result, cite taylor2017 "Section 3, PSD Gram matrix realizability"
  (relation := adapted)]
theorem pos_semidef_iff_exists_gram (G : Matrix I I ℝ) :
    G.PosSemidef ↔ ∃ v : I → EuclideanSpace ℝ I, Matrix.gram ℝ v = G := by
  constructor
  · intro hG
    obtain ⟨X, hX⟩ := (pos_semidef_iff_exists_transpose_mul_self G).mp hG
    refine ⟨fun j ↦ WithLp.toLp 2 (fun k ↦ X k j), ?_⟩
    ext i j
    rw [← hX, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.mul_apply]
    simp only [dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rintro ⟨v, rfl⟩
    exact Matrix.posSemidef_gram ℝ v

private theorem exists_submodule_finrank_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℕ) (hk : k ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H) :
    ∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ Module.finrank ℝ S = k := by
  induction k with
  | zero => exact ⟨⊥, inferInstance, by simp⟩
  | succ k ih =>
    have hk' : k ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H :=
      hk.imp (fun h ↦ Nat.le_of_succ_le h) id
    obtain ⟨S, hfinS, hS⟩ := ih hk'
    have hne : S ≠ ⊤ := fun htop ↦ by
      rcases hk with hle | hinf
      · have htop_dim : Module.finrank ℝ S = Module.finrank ℝ H := by
          rw [htop]
          exact LinearEquiv.finrank_eq Submodule.topEquiv
        omega
      · have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfinS
        exact hinf (Module.Finite.equiv (Submodule.topEquiv : ↥(⊤ : Submodule ℝ H) ≃ₗ[ℝ] H))
    obtain ⟨w, hw⟩ : ∃ w : H, w ∉ S := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ ↦ h x)
    have hdisj : Disjoint S (Submodule.span ℝ {w}) := by
      rw [Submodule.disjoint_def]
      intro x hxS hxw
      rw [Submodule.mem_span_singleton] at hxw
      obtain ⟨c, rfl⟩ := hxw
      by_cases hc : c = 0
      · simp [hc]
      · exact (hw (by simpa [hc] using S.smul_mem c⁻¹ hxS)).elim
    have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ S.zero_mem)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℝ {w})
    have hinf0 : Module.finrank ℝ ↥(S ⊓ Submodule.span ℝ {w}) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    refine ⟨S ⊔ Submodule.span ℝ {w}, inferInstance, ?_⟩
    rw [hinf0, add_zero, hS, finrank_span_singleton hw0] at hadd
    exact hadd

/-- **Gram matrix realization in a real inner product space of sufficient dimension.** Whenever
`Fintype.card I ≤ Module.finrank ℝ H`, every real PSD matrix indexed by `I` is realized as the
Gram matrix of vectors in `H`. -/
@[main_result, folklore]
theorem exists_gram_eq_of_pos_semidef_of_card_le_finrank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : Fintype.card I ≤ Module.finrank ℝ H) {G : Matrix I I ℝ} (hG : G.PosSemidef) :
    ∃ v : I → H, Matrix.gram ℝ v = G := by
  obtain ⟨S, hfinS, hS⟩ := exists_submodule_finrank_eq (H := H) (Fintype.card I) (Or.inl hdim)
  obtain ⟨v₀, hv₀⟩ := (pos_semidef_iff_exists_gram G).mp hG
  let b : OrthonormalBasis I ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hS]))
  let U : EuclideanSpace ℝ I →ₗᵢ[ℝ] H := S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨U ∘ v₀, ?_⟩
  ext i j
  simp only [Matrix.gram_apply, Function.comp_apply, LinearIsometry.inner_map_map]
  exact congrFun (congrFun hv₀ i) j

/-- **Gram matrix realization in an infinite-dimensional real inner product space.** Every real
PSD matrix of any finite size is realized as the Gram matrix of vectors in any infinite-dimensional
real inner product space `H`, with no finite-dimension or completeness hypothesis. -/
@[main_result, folklore]
theorem exists_gram_eq_of_pos_semidef_of_not_finite_dimensional
    {J H : Type*} [Finite J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) {G : Matrix J J ℝ} (hG : G.PosSemidef) :
    ∃ v : J → H, Matrix.gram ℝ v = G := by
  let := Fintype.ofFinite J
  obtain ⟨S, hfinS, hS⟩ := exists_submodule_finrank_eq (H := H) (Fintype.card J) (Or.inr hinf)
  obtain ⟨v₀, hv₀⟩ := (pos_semidef_iff_exists_gram G).mp hG
  let b : OrthonormalBasis J ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hS]))
  let U : EuclideanSpace ℝ J →ₗᵢ[ℝ] H := S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨U ∘ v₀, ?_⟩
  ext i j
  simp only [Matrix.gram_apply, Function.comp_apply, LinearIsometry.inner_map_map]
  exact congrFun (congrFun hv₀ i) j

end Factorization

section IsometryUniqueness

/-- Two finite families in arbitrary real inner product spaces have identical Gram matrices if and
only if they induce the same norm on every finite linear combination, which holds if and only if
there is a linear isometry equivalence between their linear spans mapping one family to the
other. -/
@[main_result, folklore]
theorem gram_eq_iff_exists_linear_isometry_equiv
    {I H₁ H₂ : Type*} [Finite I]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (v₁ : I → H₁) (v₂ : I → H₂) :
    Matrix.gram ℝ v₁ = Matrix.gram ℝ v₂ ↔
      ∃ U : Submodule.span ℝ (Set.range v₁) ≃ₗᵢ[ℝ]
          Submodule.span ℝ (Set.range v₂),
        ∀ i, U ⟨v₁ i, Submodule.subset_span (Set.mem_range_self i)⟩ =
          ⟨v₂ i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
  let := Fintype.ofFinite I
  constructor
  · intro hG
    have hnorm (c : I → ℝ) : ‖∑ i, c i • v₁ i‖ = ‖∑ i, c i • v₂ i‖ := by
      have hsq : ‖∑ i, c i • v₁ i‖ ^ 2 = ‖∑ i, c i • v₂ i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        have h1 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v₁ c c
        have h2 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v₂ c c
        rw [← h1, ← h2, hG]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hker (c d : I → ℝ) (h : ∑ i, c i • v₁ i = ∑ i, d i • v₁ i) :
        ∑ i, c i • v₂ i = ∑ i, d i • v₂ i := by
      have hsub : ∑ i, (c i - d i) • v₁ i = 0 := by
        simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
      have hn : ‖∑ i, (c i - d i) • v₂ i‖ = 0 := by
        rw [← hnorm (fun i ↦ c i - d i), hsub, norm_zero]
      have hsub₂ : ∑ i, (c i - d i) • v₂ i = 0 := norm_eq_zero.mp hn
      simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsub₂
    have hmem_comb (x : Submodule.span ℝ (Set.range v₁)) :
        ∃ c : I → ℝ, (x : H₁) = ∑ i, c i • v₁ i := by
      have hx := x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, hc.symm⟩
    have hmem_comb₂ (y : Submodule.span ℝ (Set.range v₂)) :
        ∃ c : I → ℝ, (y : H₂) = ∑ i, c i • v₂ i := by
      have hy := y.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, hc⟩ := hy
      exact ⟨c, hc.symm⟩
    let toFun (x : Submodule.span ℝ (Set.range v₁)) : Submodule.span ℝ (Set.range v₂) :=
      ⟨∑ i, (Classical.choose (hmem_comb x)) i • v₂ i,
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩
    have htoFun (x : Submodule.span ℝ (Set.range v₁)) (c : I → ℝ)
        (hc : (x : H₁) = ∑ i, c i • v₁ i) :
        (toFun x : H₂) = ∑ i, c i • v₂ i :=
      hker _ _ (by rw [← Classical.choose_spec (hmem_comb x), hc])
    let invFun (y : Submodule.span ℝ (Set.range v₂)) : Submodule.span ℝ (Set.range v₁) :=
      ⟨∑ i, (Classical.choose (hmem_comb₂ y)) i • v₁ i,
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩
    have hker₂ (c d : I → ℝ) (h : ∑ i, c i • v₂ i = ∑ i, d i • v₂ i) :
        ∑ i, c i • v₁ i = ∑ i, d i • v₁ i := by
      have hsub : ∑ i, (c i - d i) • v₂ i = 0 := by
        simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
      have hn : ‖∑ i, (c i - d i) • v₁ i‖ = 0 := by
        rw [hnorm (fun i ↦ c i - d i), hsub, norm_zero]
      have hsub₁ : ∑ i, (c i - d i) • v₁ i = 0 := norm_eq_zero.mp hn
      simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsub₁
    have hinvFun (y : Submodule.span ℝ (Set.range v₂)) (c : I → ℝ)
        (hc : (y : H₂) = ∑ i, c i • v₂ i) :
        (invFun y : H₁) = ∑ i, c i • v₁ i :=
      hker₂ _ _ (by rw [← Classical.choose_spec (hmem_comb₂ y), hc])
    let U : Submodule.span ℝ (Set.range v₁) ≃ₗᵢ[ℝ]
        Submodule.span ℝ (Set.range v₂) :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ by
          ext
          obtain ⟨c, hc⟩ := hmem_comb x
          rw [hinvFun (toFun x) c (htoFun x c hc), hc]
        right_inv := fun y ↦ by
          ext
          obtain ⟨c, hc⟩ := hmem_comb₂ y
          rw [htoFun (invFun y) c (hinvFun y c hc), hc]
        map_add' := fun x y ↦ by
          ext
          obtain ⟨c, hc⟩ := hmem_comb x
          obtain ⟨d, hd⟩ := hmem_comb y
          have hxy : ((x + y : Submodule.span ℝ (Set.range v₁)) : H₁) =
              ∑ i, (c i + d i) • v₁ i := by
            simp only [Submodule.coe_add, hc, hd, add_smul, Finset.sum_add_distrib]
          rw [htoFun (x + y) _ hxy, Submodule.coe_add, htoFun x c hc, htoFun y d hd]
          simp only [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          ext
          obtain ⟨c, hc⟩ := hmem_comb x
          have hrx : ((r • x : Submodule.span ℝ (Set.range v₁)) : H₁) =
              ∑ i, (r * c i) • v₁ i := by
            simp only [Submodule.coe_smul, hc, Finset.smul_sum, mul_smul]
          rw [htoFun (r • x) _ hrx, RingHom.id_apply, Submodule.coe_smul, htoFun x c hc]
          simp only [Finset.smul_sum, mul_smul]
        norm_map' := fun x ↦ by
          obtain ⟨c, hc⟩ := hmem_comb x
          change ‖(toFun x : H₂)‖ = ‖(x : H₁)‖
          rw [htoFun x c hc, hc, hnorm c] }
    refine ⟨U, fun i ↦ ?_⟩
    classical
    ext
    have hi : ((⟨v₁ i, Submodule.subset_span (Set.mem_range_self i)⟩ :
        Submodule.span ℝ (Set.range v₁)) : H₁) =
        ∑ j, ((Pi.single i (1 : ℝ) : I → ℝ) j) • v₁ j := by
      simp [Pi.single_apply]
    change (toFun ⟨v₁ i, _⟩ : H₂) = v₂ i
    rw [htoFun _ (Pi.single i (1 : ℝ) : I → ℝ) hi]
    simp [Pi.single_apply]
  · rintro ⟨U, hU⟩
    ext i j
    simp only [Matrix.gram_apply]
    have hinner := U.inner_map_map
      ⟨v₁ i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨v₁ j, Submodule.subset_span (Set.mem_range_self j)⟩
    rw [hU i, hU j] at hinner
    exact hinner.symm

end IsometryUniqueness

section InterpolationRealization

variable {I : Type*} [Fintype I]

/-- The smooth strongly convex interpolation inequality written in an indexed Gram matrix for
`0 ≤ μ < L`. Left indices refer to query points `x_i` and right indices to gradients `g_i`. -/
def SmoothStronglyConvexGramConstraint (μ L : ℝ) (v : I → ℝ)
    (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (i j : I) : Prop :=
  v i + (G (.inr i) (.inl j) - G (.inr i) (.inl i)) +
    μ / 2 * (G (.inl j) (.inl j) - 2 * G (.inl j) (.inl i) + G (.inl i) (.inl i)) +
    (L - μ)⁻¹ / 2 *
      ((G (.inr j) (.inr j) - 2 * G (.inr j) (.inr i) + G (.inr i) (.inr i)) -
        2 * μ * (G (.inr j) (.inl j) - G (.inr j) (.inl i) -
          G (.inr i) (.inl j) + G (.inr i) (.inl i)) +
        μ ^ 2 * (G (.inl j) (.inl j) - 2 * G (.inl j) (.inl i) + G (.inl i) (.inl i))) ≤ v j

omit [Fintype I] in
/-- Expanding `SmoothStronglyConvexGramConstraint` on an actual Gram matrix recovers the exact
pairwise interpolation inequality of [taylor2017], Theorem 4. -/
theorem smooth_strongly_convex_gram_constraint_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ L : ℝ) (x g : I → H) (v : I → ℝ) (i j : I) :
    SmoothStronglyConvexGramConstraint μ L v (Matrix.gram ℝ (Sum.elim x g)) i j ↔
      v j ≥ v i + ⟪g i, x j - x i⟫_ℝ + μ / 2 * ‖x j - x i‖ ^ 2 +
        (L - μ)⁻¹ * ‖g j - g i - μ • (x j - x i)‖ ^ 2 / 2 := by
  have hx : ‖x j - x i‖ ^ 2 =
      ⟪x j, x j⟫_ℝ - 2 * ⟪x j, x i⟫_ℝ + ⟪x i, x i⟫_ℝ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hg : ‖g j - g i‖ ^ 2 =
      ⟪g j, g j⟫_ℝ - 2 * ⟪g j, g i⟫_ℝ + ⟪g i, g i⟫_ℝ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hgx : ⟪g j - g i, x j - x i⟫_ℝ =
      ⟪g j, x j⟫_ℝ - ⟪g j, x i⟫_ℝ - ⟪g i, x j⟫_ℝ + ⟪g i, x i⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hshift : ‖g j - g i - μ • (x j - x i)‖ ^ 2 =
      ‖g j - g i‖ ^ 2 - 2 * μ * ⟪g j - g i, x j - x i⟫_ℝ +
        μ ^ 2 * ‖x j - x i‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [SmoothStronglyConvexGramConstraint, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
    inner_sub_right, hshift, hx, hg, hgx, ge_iff_le]
  constructor <;> intro h <;> linarith only [h]

/-- **Gram realizability of finite smooth convex data.** A matrix `G` and values `v` represent an
`L`-smooth convex function on `EuclideanSpace ℝ (I ⊕ I)` if and only if `G` is PSD and satisfies
every pairwise smooth convex Gram inequality.

This theorem differs from [taylor2017] Theorem 4 by packaging the PSD Gram existence step and
the coordinate-free interpolation condition into a single iff over arbitrary finite types `I`. -/
@[main_result, cite taylor2017 "Section 3 and Theorem 4, Gram realizability (μ = 0)"
  (relation := adapted)]
theorem smooth_convex_gram_realization_iff [Nonempty I]
    {L : NNReal} (hL : 0 < (L : ℝ)) (v : I → ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    (G.PosSemidef ∧ ∀ i j, SmoothInterpolationGramConstraint L v G i j) ↔
      ∃ (x g : I → EuclideanSpace ℝ (I ⊕ I))
        (f : EuclideanSpace ℝ (I ⊕ I) → ℝ)
        (F : EuclideanSpace ℝ (I ⊕ I) → EuclideanSpace ℝ (I ⊕ I)),
        Matrix.gram ℝ (Sum.elim x g) = G ∧
        ConvexOn ℝ univ f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
        LipschitzWith L F ∧
        (∀ i, f (x i) = v i ∧ F (x i) = g i) := by
  constructor
  · rintro ⟨hG, hC⟩
    obtain ⟨w, hw⟩ := (pos_semidef_iff_exists_gram G).mp hG
    let x : I → EuclideanSpace ℝ (I ⊕ I) := fun i ↦ w (.inl i)
    let g : I → EuclideanSpace ℝ (I ⊕ I) := fun i ↦ w (.inr i)
    have hsum : Sum.elim x g = w := by ext s; cases s <;> rfl
    rw [← hsum] at hw
    have hC' : ∀ i j,
        SmoothInterpolationGramConstraint L v (Matrix.gram ℝ (Sum.elim x g)) i j :=
      fun i j ↦ hw.symm ▸ hC i j
    obtain ⟨f, F, hf, hF, hLip, hval⟩ := (smoothConvex_gramInterpolation_iff hL x g v).mpr hC'
    exact ⟨x, g, f, F, hw, hf, hF, hLip, hval⟩
  · rintro ⟨x, g, f, F, rfl, hf, hF, hLip, hval⟩
    exact ⟨Matrix.posSemidef_gram ℝ (Sum.elim x g),
      (smoothConvex_gramInterpolation_iff hL x g v).mp ⟨f, F, hf, hF, hLip, hval⟩⟩

/-- **Hilbert-space Gram realizability of finite smooth convex data.** On any complete real inner
product space `H` that is either infinite-dimensional or has `2 * Fintype.card I ≤ finrank H`,
every PSD Gram matrix satisfying the pairwise constraints is realized by an `L`-smooth convex
function on `H`.

This theorem differs from [taylor2017] Theorem 4 by lifting the realization to arbitrary
sufficiently large or infinite-dimensional real Hilbert spaces. -/
@[main_result, cite taylor2017 "Section 3 and Theorem 4, Hilbert-space Gram realizability"
  (relation := adapted)]
theorem smooth_convex_hilbert_gram_realization_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nonempty I]
    (hdim : 2 * Fintype.card I ≤ Module.finrank ℝ H ∨ ¬ FiniteDimensional ℝ H)
    {L : NNReal} (hL : 0 < (L : ℝ)) (v : I → ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    (G.PosSemidef ∧ ∀ i j, SmoothInterpolationGramConstraint L v G i j) ↔
      ∃ (x g : I → H) (f : H → ℝ) (F : H → H),
        Matrix.gram ℝ (Sum.elim x g) = G ∧
        ConvexOn ℝ univ f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
        LipschitzWith L F ∧
        (∀ i, f (x i) = v i ∧ F (x i) = g i) := by
  constructor
  · rintro ⟨hG, hC⟩
    have hex : ∃ w : I ⊕ I → H, Matrix.gram ℝ w = G := by
      rcases hdim with hfin | hinf
      · exact exists_gram_eq_of_pos_semidef_of_card_le_finrank
          (by simpa only [Fintype.card_sum, two_mul] using hfin) hG
      · exact exists_gram_eq_of_pos_semidef_of_not_finite_dimensional hinf hG
    obtain ⟨w, hw⟩ := hex
    let x : I → H := fun i ↦ w (.inl i)
    let g : I → H := fun i ↦ w (.inr i)
    have hsum : Sum.elim x g = w := by ext s; cases s <;> rfl
    rw [← hsum] at hw
    have hC' : ∀ i j,
        SmoothInterpolationGramConstraint L v (Matrix.gram ℝ (Sum.elim x g)) i j :=
      fun i j ↦ hw.symm ▸ hC i j
    obtain ⟨f, F, hf, hF, hLip, hval⟩ := (smoothConvex_gramInterpolation_iff hL x g v).mpr hC'
    exact ⟨x, g, f, F, hw, hf, hF, hLip, hval⟩
  · rintro ⟨x, g, f, F, rfl, hf, hF, hLip, hval⟩
    exact ⟨Matrix.posSemidef_gram ℝ (Sum.elim x g),
      (smoothConvex_gramInterpolation_iff hL x g v).mp ⟨f, F, hf, hF, hLip, hval⟩⟩

/-- **Gram realizability of finite smooth strongly convex data.** For `0 ≤ μ < L`, a matrix `G`
and values `v` represent a `μ`-strongly convex `L`-smooth function on
`EuclideanSpace ℝ (I ⊕ I)` if and only if `G` is PSD and satisfies every pairwise strongly
convex smooth Gram inequality.

This theorem differs from [taylor2017] Theorem 4 by combining Gram PSD realization with the
shifted strongly convex interpolation criterion over arbitrary finite index types `I`. -/
@[main_result, cite taylor2017 "Theorem 4, strongly convex smooth Gram realizability"
  (relation := adapted)]
theorem smooth_strongly_convex_gram_realization_iff [Nonempty I]
    {μ L : NNReal} (hμL : μ < L) (v : I → ℝ) (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    (G.PosSemidef ∧ ∀ i j, SmoothStronglyConvexGramConstraint μ L v G i j) ↔
      ∃ (x g : I → EuclideanSpace ℝ (I ⊕ I))
        (f : EuclideanSpace ℝ (I ⊕ I) → ℝ)
        (F : EuclideanSpace ℝ (I ⊕ I) → EuclideanSpace ℝ (I ⊕ I)),
        Matrix.gram ℝ (Sum.elim x g) = G ∧
        StrongConvexOn univ (μ : ℝ) f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
        LipschitzWith L F ∧
        (∀ i, f (x i) = v i ∧ F (x i) = g i) := by
  constructor
  · rintro ⟨hG, hC⟩
    obtain ⟨w, hw⟩ := (pos_semidef_iff_exists_gram G).mp hG
    let x : I → EuclideanSpace ℝ (I ⊕ I) := fun i ↦ w (.inl i)
    let g : I → EuclideanSpace ℝ (I ⊕ I) := fun i ↦ w (.inr i)
    have hsum : Sum.elim x g = w := by ext s; cases s <;> rfl
    rw [← hsum] at hw
    have hC' : ∀ i j,
        v j ≥ v i + ⟪g i, x j - x i⟫_ℝ + (μ : ℝ) / 2 * ‖x j - x i‖ ^ 2 +
          ((L : ℝ) - μ)⁻¹ * ‖g j - g i - (μ : ℝ) • (x j - x i)‖ ^ 2 / 2 :=
      fun i j ↦ (smooth_strongly_convex_gram_constraint_iff μ L x g v i j).mp
        (hw.symm ▸ hC i j)
    obtain ⟨f, F, hf, hF, hLip, hval⟩ :=
      (smoothStronglyConvex_interpolation_iff hμL x g v).mpr hC'
    exact ⟨x, g, f, F, hw, hf, hF, hLip, hval⟩
  · rintro ⟨x, g, f, F, rfl, hf, hF, hLip, hval⟩
    refine ⟨Matrix.posSemidef_gram ℝ (Sum.elim x g), fun i j ↦ ?_⟩
    exact (smooth_strongly_convex_gram_constraint_iff μ L x g v i j).mpr
      ((smoothStronglyConvex_interpolation_iff hμL x g v).mp ⟨f, F, hf, hF, hLip, hval⟩ i j)

end InterpolationRealization

end OptimizationDynamics
