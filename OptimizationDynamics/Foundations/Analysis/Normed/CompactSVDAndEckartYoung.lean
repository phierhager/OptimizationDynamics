/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Compact SVD, Polar Decomposition, Eckart–Young–Mirsky, and Weyl Perturbation

Building directly on `CompactSelfAdjointSpectral`, formalizes the singular value theory of
arbitrary compact operators `T : H₁ →L[𝕜] H₂` between complete Hilbert spaces over `𝕜`
(`[RCLike 𝕜]`, covering `ℝ` and `ℂ`, with no separability or finite-rank assumptions):

1. **Gram Operator, Modulus `|T| = (T† T)^{1/2}`, and Polar Decomposition**:
   - `gramOp`, `opAbs`, `opAbs_norm_eq`, `ker_opAbs_eq_ker`.
   - `polar_decomposition`: constructs the unique partial isometry `U : H₁ →L[𝕜] H₂` directly
     from the right and left singular `HilbertBasis`es, with `T = U.comp (opAbs T)`,
     `U.adjoint.comp U = (ker T)ᗮ.starProjection`,
     `U.comp U.adjoint = (closure (range T)).starProjection`, isometric on `(ker T)ᗮ`, and zero
     on `ker T`.
2. **Compact Singular Value Decomposition (`compact_svd`, Schmidt 1907)**:
   - `singValSeq`, `singIdx`, `singVal`, `rightSingVec`, `leftSingVec`.
   - Orthonormal `v : I → H₁` and `u : I → H₂`, `T (v i) = (σ i : 𝕜) • u i`,
     `T† (u i) = (σ i : 𝕜) • v i`, exact Schmidt expansion of `T x` and adjoint expansion of
     `T† y`, kernel characterization `T x = 0 ↔ ∀ i, ⟪v i, x⟫ = 0`, `Tendsto σ_k → 0`,
     and `singValSeq T 0 = ‖T‖`.
3. **Approximation Numbers, Eckart–Young–Mirsky, Weyl, and Ideal Properties**:
   - `truncSVD`, `finrank_range_truncSVD_le`, `norm_sub_truncSVD`.
   - `singVal_eq_inf_rank_le`: exact approximation-number characterization for all `k : ℕ`.
   - `eckart_young_opNorm`: optimal rank-`≤ k` approximation in operator norm.
   - `isCompactOperator_adjoint`, `singValSeq_adjoint`: `singValSeq T† k = singValSeq T k`.
   - `weyl_singVal_diff_le`: `|singValSeq T k - singValSeq S k| ≤ ‖T - S‖` for all `k : ℕ`.
   - `singValSeq_comp_left_le`, `singValSeq_comp_right_le`, `singValSeq_add_rank_le`.
   - `hsNormSqENN`, `hsNormSqENN_eq_tsum_basis` (basis independence in `ℝ≥0∞` for any
     `HilbertBasis`).
   - `eckart_young_hilbertSchmidt`: optimal rank-`≤ k` approximation in Hilbert–Schmidt norm.

Adapts the compact-operator singular value theory of [brezis2011] and [evans2010].
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators InnerProductSpace ENNReal

namespace OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung

open OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral

/-! ### Section 1: Gram operator, modulus `|T|`, and Compact SVD (Schmidt 1907) -/

section GramAndSVD

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The Gram operator `T† ∘ T : H₁ →L[𝕜] H₁`. -/
def gramOp (T : H₁ →L[𝕜] H₂) : H₁ →L[𝕜] H₁ :=
  T.adjoint.comp T

lemma isSelfAdjoint_gramOp (T : H₁ →L[𝕜] H₂) : IsSelfAdjoint (gramOp T) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change inner 𝕜 (T.adjoint (T x)) y = inner 𝕜 x (T.adjoint (T y))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

lemma re_inner_gramOp (T : H₁ →L[𝕜] H₂) (x : H₁) :
    RCLike.re (inner 𝕜 (gramOp T x) x) = ‖T x‖ ^ 2 := by
  change RCLike.re (inner 𝕜 (T.adjoint (T x)) x) = _
  rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

lemma gramOp_pos (T : H₁ →L[𝕜] H₂) (x : H₁) :
    0 ≤ RCLike.re (inner 𝕜 (gramOp T x) x) := by
  rw [re_inner_gramOp]; exact sq_nonneg _

lemma isCompactOperator_gramOp {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) :
    IsCompactOperator (gramOp T) :=
  hT.clm_comp T.adjoint

lemma norm_gramOp (T : H₁ →L[𝕜] H₂) : ‖gramOp T‖ = ‖T‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖T.adjoint.comp T‖ ≤ ‖T.adjoint‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖T‖ * ‖T‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ = ‖T‖ ^ 2 := by ring
  · have hbound : ‖T‖ ≤ Real.sqrt ‖gramOp T‖ :=
      ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ by
        have hx : ‖T x‖ ^ 2 ≤ ‖gramOp T‖ * ‖x‖ ^ 2 := by
          rw [← re_inner_gramOp]
          calc RCLike.re (inner 𝕜 (gramOp T x) x)
              ≤ ‖inner 𝕜 (gramOp T x) x‖ := RCLike.re_le_norm _
            _ ≤ ‖gramOp T x‖ * ‖x‖ := norm_inner_le_norm _ _
            _ ≤ (‖gramOp T‖ * ‖x‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right ((gramOp T).le_opNorm x) (norm_nonneg x)
            _ = ‖gramOp T‖ * ‖x‖ ^ 2 := by ring
        have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt ‖gramOp T‖ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact hx
        nlinarith [norm_nonneg (T x), mul_nonneg (Real.sqrt_nonneg ‖gramOp T‖) (norm_nonneg x)]
    have hsq := pow_le_pow_left₀ (norm_nonneg T) hbound 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq

/-- The operator modulus `|T| := (T† T)^{1/2} : H₁ →L[𝕜] H₁`. -/
def opAbs (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : H₁ →L[𝕜] H₁ :=
  spectralSqrt (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)

lemma opAbs_spec {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) :
    IsSelfAdjoint (opAbs T hT) ∧
      (∀ x : H₁, 0 ≤ RCLike.re (inner 𝕜 (opAbs T hT x) x)) ∧
      opAbs T hT * opAbs T hT = gramOp T :=
  spectralSqrt_spec (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) (gramOp_pos T)

lemma opAbs_norm_eq {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) (x : H₁) :
    ‖opAbs T hT x‖ = ‖T x‖ := by
  have ⟨hSA, _, hsq⟩ := opAbs_spec hT
  have h1 : ‖opAbs T hT x‖ ^ 2 = ‖T x‖ ^ 2 := by
    have hinner : RCLike.re (inner 𝕜 (opAbs T hT x) (opAbs T hT x)) =
        RCLike.re (inner 𝕜 ((opAbs T hT * opAbs T hT) x) x) := by
      have hsym : inner 𝕜 (opAbs T hT (opAbs T hT x)) x =
          inner 𝕜 (opAbs T hT x) (opAbs T hT x) :=
        hSA.isSymmetric.apply_clm (opAbs T hT x) x
      exact congrArg RCLike.re hsym.symm
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, hsq,
      re_inner_gramOp] at hinner
    exact hinner
  nlinarith [norm_nonneg (opAbs T hT x), norm_nonneg (T x)]

lemma ker_opAbs_eq_ker {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) :
    LinearMap.ker (opAbs T hT).toLinearMap = LinearMap.ker T.toLinearMap := by
  ext x
  change opAbs T hT x = 0 ↔ T x = 0
  rw [← norm_eq_zero (a := opAbs T hT x), ← norm_eq_zero (a := T x), opAbs_norm_eq]

/-- The `k`-th singular value `σ_k(T) := √(λ_k(T† T))` (padded by `0` past finite rank). -/
def singValSeq (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) : ℝ :=
  Real.sqrt (eigValSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) k)

/-- Countable index type of strictly positive singular values of `T`. -/
abbrev singIdx (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : Type :=
  eigIdx (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)

/-- The `i`-th strictly positive singular value `σ_i > 0`. -/
def singVal (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) : ℝ :=
  Real.sqrt (eigVal (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) i)

/-- The `i`-th right singular vector `v_i ∈ H₁`. -/
def rightSingVec (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) : H₁ :=
  eigVec (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) i

/-- The `i`-th left singular vector `u_i := σ_i⁻¹ • T v_i ∈ H₂`. -/
def leftSingVec (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) : H₂ :=
  ((singVal T hT i)⁻¹ : 𝕜) • T (rightSingVec T hT i)

lemma singValSeq_nonneg (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    0 ≤ singValSeq T hT k :=
  Real.sqrt_nonneg _

lemma singValSeq_antitone (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    Antitone (singValSeq T hT) := fun _ _ hmn ↦
  Real.sqrt_le_sqrt (eigValSeq_antitone_of_pos _ _ _ (gramOp_pos T) hmn)

lemma tendsto_singValSeq_zero (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    Tendsto (singValSeq T hT) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_eigValSeq_zero (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T))
  rwa [Real.sqrt_zero] at h

lemma singVal_pos (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    0 < singVal T hT i := by
  have hnn := eigVal_nonneg_of_pos _ _ _ (gramOp_pos T) i
  have hne := eigVal_ne_zero _ _ _ i
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne hnn hne.symm)

lemma singVal_sq (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    singVal T hT i ^ 2 =
      eigVal (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) i :=
  Real.sq_sqrt (eigVal_nonneg_of_pos _ _ _ (gramOp_pos T) i)

lemma singValSeq_sq (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    singValSeq T hT k ^ 2 =
      eigValSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) k :=
  Real.sq_sqrt (eigValSeq_nonneg_of_pos _ _ _ (gramOp_pos T) k)

lemma singValSeq_eq_singVal (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    singValSeq T hT i.1 = singVal T hT i := by
  unfold singValSeq singVal
  rw [eigValSeq_eq_eigVal _ _ _ i]

lemma singValSeq_zero_eq_norm (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    singValSeq T hT 0 = ‖T‖ := by
  have hnn := eigValSeq_nonneg_of_pos (gramOp T) (isCompactOperator_gramOp hT)
    (isSelfAdjoint_gramOp T) (gramOp_pos T) 0
  have h0 : eigValSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) 0 =
      ‖gramOp T‖ := by
    rw [← abs_of_nonneg hnn, eigValSeq_abs_eq_norm_restrict]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hU : listOrth (𝕜 := 𝕜)
        (histList (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) 0) = ⊤ := by
      ext y; simp [histList, deflationHist, listOrth]
    exact (restrictCLM (gramOp T) _
      (histList_inv (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) 0)).le_opNorm
      ⟨x, hU ▸ trivial⟩
  rw [singValSeq, h0, norm_gramOp, Real.sqrt_sq (norm_nonneg T)]

lemma rightSingVec_orthonormal (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    Orthonormal 𝕜 (rightSingVec T hT) :=
  eigVec_orthonormal _ _ _

lemma leftSingVec_orthonormal (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    Orthonormal 𝕜 (leftSingVec T hT) := by
  have hvr := rightSingVec_orthonormal T hT
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  dsimp [leftSingVec]
  rw [inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_left]
  change ((singVal T hT i : ℝ)⁻¹ : 𝕜) *
      (((singVal T hT j : ℝ)⁻¹ : 𝕜) *
        inner 𝕜 (gramOp T (rightSingVec T hT i)) (rightSingVec T hT j)) = _
  rw [show gramOp T (rightSingVec T hT i) =
      ((singVal T hT i ^ 2 : ℝ) : 𝕜) • rightSingVec T hT i by
        rw [singVal_sq]; exact eigVec_eigen _ _ _ i,
    inner_smul_left, RCLike.conj_ofReal]
  have hrij := orthonormal_iff_ite.mp hvr i j
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl] at hrij ⊢
    rw [hrij, mul_one, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    have hpos := (singVal_pos T hT i).ne'
    have hreal : (singVal T hT i)⁻¹ * ((singVal T hT i)⁻¹ * singVal T hT i ^ 2) = 1 := by
      field_simp
    exact_mod_cast hreal
  · rw [ite_eq_right hij] at hrij ⊢
    simp [hrij]

lemma apply_rightSingVec (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    T (rightSingVec T hT i) = (singVal T hT i : 𝕜) • leftSingVec T hT i := by
  dsimp [leftSingVec]
  rw [smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ (singVal_pos T hT i).ne', RCLike.ofReal_one, one_smul]

lemma adjoint_apply_leftSingVec (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    T.adjoint (leftSingVec T hT i) = (singVal T hT i : 𝕜) • rightSingVec T hT i := by
  dsimp [leftSingVec]
  rw [map_smul]
  change ((singVal T hT i : ℝ)⁻¹ : 𝕜) • gramOp T (rightSingVec T hT i) = _
  rw [show gramOp T (rightSingVec T hT i) =
      ((singVal T hT i ^ 2 : ℝ) : 𝕜) • rightSingVec T hT i by
        rw [singVal_sq]; exact eigVec_eigen _ _ _ i,
    smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
  congr 1
  have hne := (singVal_pos T hT i).ne'
  have hreal : (singVal T hT i)⁻¹ * singVal T hT i ^ 2 = singVal T hT i := by field_simp
  exact_mod_cast hreal

lemma apply_eq_zero_iff_inner_rightSingVec (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (x : H₁) :
    T x = 0 ↔ ∀ i : singIdx T hT, inner 𝕜 (rightSingVec T hT i) x = 0 := by
  have hker : T x = 0 ↔ gramOp T x = 0 := by
    refine ⟨fun h ↦ by change T.adjoint (T x) = 0; rw [h, map_zero], fun h ↦ ?_⟩
    rw [← norm_eq_zero]
    have hsq : ‖T x‖ ^ 2 = 0 := by rw [← re_inner_gramOp, h, inner_zero_left, map_zero]
    nlinarith [norm_nonneg (T x)]
  rw [hker]
  exact apply_eq_zero_iff_inner_eigVec_eq_zero _ _ _ x

/-- Closed linear span of the left singular vectors in `H₂`. -/
def leftSingSpan (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : Submodule 𝕜 H₂ :=
  (Submodule.span 𝕜 (Set.range (leftSingVec T hT))).topologicalClosure

instance completeSpace_leftSingSpan (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    CompleteSpace (leftSingSpan T hT) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The left singular vectors form a `HilbertBasis` of `leftSingSpan T hT`. -/
def leftSingBasis (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    HilbertBasis (singIdx T hT) 𝕜 (leftSingSpan T hT) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i ↦ ⟨leftSingVec T hT i, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self i))⟩)
    (by
      have hu := leftSingVec_orthonormal T hT
      exact ⟨fun i ↦ hu.1 i, fun {i j} hij ↦ hu.2 hij⟩)
    (eq_bot_iff.mpr fun y hy ↦ Subtype.ext <| inner_self_eq_zero.mp <|
      closure_minimal
        (fun z hz ↦ Submodule.span_induction (p := fun z _ ↦ inner 𝕜 z y.1 = 0)
          (by rintro _ ⟨i, rfl⟩; exact hy _ (Submodule.subset_span (Set.mem_range_self i)))
          (by simp) (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz)
        (isClosed_singleton.preimage (continuous_id.inner continuous_const)) y.2)

@[simp]
lemma leftSingBasis_apply_coe (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT) :
    ((leftSingBasis T hT i : leftSingSpan T hT) : H₂) = leftSingVec T hT i := by
  simp [leftSingBasis]

/-- **Compact Singular Value Decomposition (Schmidt 1907)**:
for any compact operator `T : H₁ →L[𝕜] H₂` between arbitrary complete Hilbert spaces over `𝕜`
(`[RCLike 𝕜]`, zero separability assumption). Adapts [brezis2011], §6.3, and [evans2010], §D.6.
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Compact SVD / Schmidt expansion)" (relation := adapted)]
theorem compact_svd (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    let I := singIdx T hT
    let v := rightSingVec T hT
    let u := leftSingVec T hT
    let σ := singVal T hT
    Orthonormal 𝕜 v ∧
      Orthonormal 𝕜 u ∧
      (∀ i : I, 0 < σ i) ∧
      (∀ i j : I, i.1 ≤ j.1 → σ j ≤ σ i) ∧
      Tendsto (singValSeq T hT) atTop (𝓝 0) ∧
      (∀ i : I, T (v i) = (σ i : 𝕜) • u i) ∧
      (∀ i : I, T.adjoint (u i) = (σ i : 𝕜) • v i) ∧
      (∀ x : H₁, HasSum (fun i : I ↦ ((σ i : 𝕜) * inner 𝕜 (v i) x) • u i) (T x)) ∧
      (∀ y : H₂, HasSum (fun i : I ↦ ((σ i : 𝕜) * inner 𝕜 (u i) y) • v i) (T.adjoint y)) ∧
      (∀ x : H₁, T x = 0 ↔ ∀ i : I, inner 𝕜 (v i) x = 0) ∧
      singValSeq T hT 0 = ‖T‖ := by
  have hschmidt : ∀ x : H₁,
      HasSum (fun i : singIdx T hT ↦
        ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) • leftSingVec T hT i) (T x) :=
    fun x ↦ by
      set W := eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
      set p : W := W.orthogonalProjectionOnto x
      set b := eigHilbertBasis (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
      have hp_sum : HasSum (fun i : singIdx T hT ↦
          inner 𝕜 (rightSingVec T hT i) x • rightSingVec T hT i) p.1 := by
        refine ((b.hasSum_repr p).map W.subtypeL W.subtypeL.continuous).congr_fun fun i ↦ ?_
        change inner 𝕜 (rightSingVec T hT i) x • rightSingVec T hT i = b.repr p i • (b i : H₁)
        rw [b.repr_apply_apply]
        have hmem : rightSingVec T hT i ∈ W :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
        have horth : inner 𝕜 (rightSingVec T hT i) (x - W.starProjection x) = 0 :=
          Submodule.inner_right_of_mem_orthogonal hmem (W.sub_starProjection_mem_orthogonal x)
        rw [inner_sub_right, sub_eq_zero] at horth
        change _ = inner 𝕜 (b i : H₁) (W.starProjection x) • (b i : H₁)
        rw [eigHilbertBasis_apply_coe]
        exact congrArg (· • rightSingVec T hT i) horth
      have hTp : T p.1 = T x := by
        have h0 : T (x - p.1) = 0 := (apply_eq_zero_iff_inner_rightSingVec T hT _).mpr fun i ↦
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
            (W.sub_starProjection_mem_orthogonal x)
        exact (sub_eq_zero.mp (by simpa [map_sub] using h0)).symm
      have hTsum := hp_sum.map T T.continuous
      rw [hTp] at hTsum
      refine hTsum.congr_fun fun i ↦ ?_
      change ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) • leftSingVec T hT i =
        T (inner 𝕜 (rightSingVec T hT i) x • rightSingVec T hT i)
      rw [map_smul, apply_rightSingVec, smul_smul, mul_comm]
  have hadj : ∀ y : H₂,
      HasSum (fun i : singIdx T hT ↦
        ((singVal T hT i : 𝕜) * inner 𝕜 (leftSingVec T hT i) y) • rightSingVec T hT i)
        (T.adjoint y) := fun y ↦ by
    set W := eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
    set p : W := W.orthogonalProjectionOnto (T.adjoint y)
    set b := eigHilbertBasis (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
    have hp_eq : p.1 = T.adjoint y := by
      have hdiff : T (T.adjoint y - p.1) = 0 :=
        (apply_eq_zero_iff_inner_rightSingVec T hT _).mpr fun i ↦
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
            (W.sub_starProjection_mem_orthogonal (T.adjoint y))
      have horth : inner 𝕜 (T.adjoint y - p.1) (T.adjoint y) = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right, hdiff, inner_zero_left]
      have horth2 : inner 𝕜 (T.adjoint y - p.1) p.1 = 0 := by
        rw [← inner_conj_symm]
        have : inner 𝕜 p.1 (T.adjoint y - W.starProjection (T.adjoint y)) = 0 :=
          Submodule.inner_right_of_mem_orthogonal p.2
            (W.sub_starProjection_mem_orthogonal (T.adjoint y))
        change starRingEnd 𝕜 (inner 𝕜 p.1 (T.adjoint y - W.starProjection (T.adjoint y))) = 0
        rw [this, map_zero]
      have h0 : inner 𝕜 (T.adjoint y - p.1) (T.adjoint y - p.1) = 0 := by
        rw [inner_sub_right, horth, horth2, sub_self]
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
    rw [← hp_eq]
    refine ((b.hasSum_repr p).map W.subtypeL W.subtypeL.continuous).congr_fun fun i ↦ ?_
    change ((singVal T hT i : 𝕜) * inner 𝕜 (leftSingVec T hT i) y) • rightSingVec T hT i =
      b.repr p i • (b i : H₁)
    rw [b.repr_apply_apply]
    have hcoeff : inner 𝕜 (b i) p =
        (singVal T hT i : 𝕜) * inner 𝕜 (leftSingVec T hT i) y := by
      change inner 𝕜 ((b i : W) : H₁) p.1 = _
      rw [eigHilbertBasis_apply_coe, hp_eq, ContinuousLinearMap.adjoint_inner_right]
      change inner 𝕜 (T (rightSingVec T hT i)) y = _
      rw [apply_rightSingVec, inner_smul_left, RCLike.conj_ofReal]
    rw [hcoeff, eigHilbertBasis_apply_coe]; rfl
  exact ⟨rightSingVec_orthonormal T hT, leftSingVec_orthonormal T hT, singVal_pos T hT,
    fun i j hij ↦ by
      rw [← singValSeq_eq_singVal, ← singValSeq_eq_singVal]
      exact singValSeq_antitone T hT hij,
    tendsto_singValSeq_zero T hT, apply_rightSingVec T hT, adjoint_apply_leftSingVec T hT,
    hschmidt, hadj, apply_eq_zero_iff_inner_rightSingVec T hT, singValSeq_zero_eq_norm T hT⟩

lemma eigSpan_gramOp_eq_orthogonal_ker (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) =
      (LinearMap.ker T.toLinearMap)ᗮ := by
  set W := eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
  have horth : Wᗮ = LinearMap.ker T.toLinearMap := by
    ext x
    change (∀ y ∈ W, inner 𝕜 y x = 0) ↔ T x = 0
    rw [apply_eq_zero_iff_inner_rightSingVec T hT x]
    constructor
    · intro h i
      exact h _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
    · intro h y hy
      have hclosed : IsClosed {z : H₁ | inner 𝕜 z x = 0} :=
        isClosed_singleton.preimage (continuous_id.inner continuous_const)
      exact closure_minimal
        (fun z hz ↦ Submodule.span_induction (p := fun z _ ↦ inner 𝕜 z x = 0)
          (by rintro _ ⟨i, rfl⟩; exact h i) (by simp)
          (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz)
        hclosed hy
  rw [← horth, Submodule.orthogonal_orthogonal_eq_closure]
  exact SetLike.coe_injective (by
    change (W : Set H₁) = closure (W : Set H₁)
    exact (Submodule.isClosed_topologicalClosure _).closure_eq.symm)

lemma leftSingSpan_eq_closure_range (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    leftSingSpan T hT = (LinearMap.range T.toLinearMap).topologicalClosure := by
  have ⟨_, _, _, _, _, _, _, hschmidt, _, _, _⟩ := compact_svd T hT
  refine le_antisymm ?_ ?_
  · refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      rw [← hi]
      exact Submodule.le_topologicalClosure _ ⟨((singVal T hT i)⁻¹ : 𝕜) • rightSingVec T hT i, by
        change T _ = _
        rw [map_smul, apply_rightSingVec, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ (singVal_pos T hT i).ne', RCLike.ofReal_one, one_smul]⟩
  · refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x, rfl⟩
    exact (Submodule.isClosed_topologicalClosure
      (Submodule.span 𝕜 (Set.range (leftSingVec T hT)))).mem_of_tendsto (hschmidt x)
      (Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self i))))

/-- The partial isometry `U : H₁ →L[𝕜] H₂` of the polar decomposition, constructed directly from
the right and left singular Hilbert bases (`U (v_i) = u_i`, `U|_{ker T} = 0`). -/
def polarIsom (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : H₁ →L[𝕜] H₂ :=
  (leftSingSpan T hT).subtypeL.comp <|
    (leftSingBasis T hT).repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
      (eigHilbertBasis (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T)).repr.toLinearIsometry.toContinuousLinearMap.comp
        (eigSpan (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T)).orthogonalProjectionOnto

/-- **Polar Decomposition** of any compact operator `T : H₁ →L[𝕜] H₂` between arbitrary complete
Hilbert spaces over `𝕜` (`[RCLike 𝕜]`): there exists a unique partial isometry
`U : H₁ →L[𝕜] H₂` satisfying `T = U ∘ |T|`, `U|_{ker T} = 0`, isometric on `(ker T)ᗮ`,
`U† U = P_{(ker T)ᗮ}`, and `U U† = P_{closure (range T)}`.
Adapts [brezis2011], Ch. 6. Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Polar decomposition of compact operators)"
  (relation := adapted)]
theorem polar_decomposition {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) :
    ∃! U : H₁ →L[𝕜] H₂,
      T = U.comp (opAbs T hT) ∧
      (∀ x ∈ LinearMap.ker T.toLinearMap, U x = 0) ∧
      (∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, ‖U x‖ = ‖x‖) ∧
      U.adjoint.comp U = (LinearMap.ker T.toLinearMap)ᗮ.starProjection ∧
      U.comp U.adjoint = (LinearMap.range T.toLinearMap).topologicalClosure.starProjection := by
  set W₁ := eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
  set W₂ := leftSingSpan T hT
  set b₁ := eigHilbertBasis (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
  set b₂ := leftSingBasis T hT
  set U := polarIsom T hT
  have hW₁ : W₁ = (LinearMap.ker T.toLinearMap)ᗮ := eigSpan_gramOp_eq_orthogonal_ker T hT
  have hW₂ : W₂ = (LinearMap.range T.toLinearMap).topologicalClosure :=
    leftSingSpan_eq_closure_range T hT
  have hU_sum : ∀ x : H₁, HasSum (fun i : singIdx T hT ↦
      inner 𝕜 (rightSingVec T hT i) x • leftSingVec T hT i) (U x) := fun x ↦ by
    refine ((b₂.hasSum_repr_symm (b₁.repr (W₁.orthogonalProjectionOnto x))).map
      W₂.subtypeL W₂.subtypeL.continuous).congr_fun fun i ↦ ?_
    change inner 𝕜 (rightSingVec T hT i) x • leftSingVec T hT i =
      b₁.repr (W₁.orthogonalProjectionOnto x) i • (b₂ i : H₂)
    rw [b₁.repr_apply_apply, leftSingBasis_apply_coe]
    have hmem : rightSingVec T hT i ∈ W₁ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
    have horth : inner 𝕜 (rightSingVec T hT i) (x - W₁.starProjection x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem (W₁.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, sub_eq_zero] at horth
    change _ = inner 𝕜 (b₁ i : H₁) (W₁.starProjection x) • leftSingVec T hT i
    rw [eigHilbertBasis_apply_coe]
    exact congrArg (· • leftSingVec T hT i) horth
  have hU_abs : T = U.comp (opAbs T hT) := by
    ext x
    have h1 := hasSum_spectralFunc (gramOp T) (isCompactOperator_gramOp hT)
      (isSelfAdjoint_gramOp T) (fun t ↦ (Real.sqrt t : 𝕜))
      (Real.sqrt_nonneg ‖gramOp T‖) (sqrt_eigVal_le_norm _ _) x
    have h2 := h1.map U U.continuous
    refine ((compact_svd T hT).2.2.2.2.2.2.2.1 x).unique (h2.congr_fun fun i ↦ ?_)
    have hUi : U (rightSingVec T hT i) = leftSingVec T hT i := by
      have hmem : rightSingVec T hT i ∈ W₁ :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
      have hproj : W₁.orthogonalProjectionOnto (rightSingVec T hT i) = b₁ i :=
        Subtype.ext (by
          change W₁.starProjection (rightSingVec T hT i) = (b₁ i : H₁)
          exact (W₁.starProjection_eq_self_iff.mpr hmem).trans
            (eigHilbertBasis_apply_coe _ _ _ i).symm)
      change (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto (rightSingVec T hT i))) : H₂) = _
      rw [hproj, b₁.repr_self]
      have hsymm : b₂.repr.symm (lp.single 2 i (1 : 𝕜)) = b₂ i := by
        simp [b₂.repr_symm_single]
      rw [hsymm, leftSingBasis_apply_coe]
    change ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) • leftSingVec T hT i =
      U (((Real.sqrt (eigVal (gramOp T) _ _ i) : 𝕜) *
        inner 𝕜 (rightSingVec T hT i) x) • rightSingVec T hT i)
    rw [map_smul, hUi]; rfl
  have hker : ∀ x ∈ LinearMap.ker T.toLinearMap, U x = 0 := fun x hx ↦ by
    have hx_orth : x ∈ W₁ᗮ := by rw [hW₁, Submodule.orthogonal_orthogonal]; exact hx
    change (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)) : H₂) = 0
    rw [W₁.orthogonalProjectionOnto_eq_zero_iff.mpr hx_orth, map_zero, map_zero]; rfl
  have hisom : ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, ‖U x‖ = ‖x‖ := fun x hx ↦ by
    have hmem : x ∈ W₁ := hW₁.symm ▸ hx
    calc ‖U x‖ = ‖b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x))‖ := rfl
      _ = ‖W₁.orthogonalProjectionOnto x‖ := by rw [b₂.repr.symm.norm_map, b₁.repr.norm_map]
      _ = ‖x‖ := by
          rw [W₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hmem⟩]; rfl
  have hUU_left : U.adjoint.comp U = (LinearMap.ker T.toLinearMap)ᗮ.starProjection := by
    ext x
    apply ext_inner_right 𝕜; intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hinner : inner 𝕜 (U x) (U y) =
        inner 𝕜 (W₁.orthogonalProjectionOnto x) (W₁.orthogonalProjectionOnto y) := by
      change inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)))
        (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto y))) = _
      rw [b₂.repr.symm.inner_map_map, b₁.repr.inner_map_map]
    rw [hinner]
    change inner 𝕜 (W₁.starProjection x) (W₁.starProjection y) = _
    have horth : inner 𝕜 (W₁.starProjection x) (y - W₁.starProjection y) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (W₁.starProjection_apply_mem x)
        (W₁.sub_starProjection_mem_orthogonal y)
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [← horth]
    have hsp : W₁.starProjection x = (LinearMap.ker T.toLinearMap)ᗮ.starProjection x := by
      simp only [hW₁]
    rw [hsp]
  have hUU_right : U.comp U.adjoint =
      (LinearMap.range T.toLinearMap).topologicalClosure.starProjection := by
    have hUadj : ∀ y : H₂, U.adjoint y =
        (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)) : H₁) := fun y ↦ by
      apply ext_inner_left 𝕜; intro x
      rw [ContinuousLinearMap.adjoint_inner_right]
      have h1 : inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)) : H₂)
          (W₂.starProjection y) =
        inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)) : H₂) y := by
        have horth : inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)) : H₂)
            (y - W₂.starProjection y) = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x))).2
            (W₂.sub_starProjection_mem_orthogonal y)
        rw [inner_sub_right, sub_eq_zero] at horth; exact horth.symm
      have h2 : inner 𝕜 (W₁.starProjection x)
          (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)) : H₁) =
        inner 𝕜 x (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)) : H₁) := by
        have horth : inner 𝕜 (x - W₁.starProjection x)
            (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)) : H₁) = 0 := by
          rw [← inner_conj_symm,
            Submodule.inner_right_of_mem_orthogonal
              (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y))).2
              (W₁.sub_starProjection_mem_orthogonal x), map_zero]
        rw [inner_sub_left, sub_eq_zero] at horth; exact horth.symm
      change inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)) : H₂) y = _
      rw [← h1, ← h2]
      change inner 𝕜 (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto x)))
          (W₂.orthogonalProjectionOnto y) =
        inner 𝕜 (W₁.orthogonalProjectionOnto x)
          (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)))
      rw [← b₂.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        ← b₁.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    ext y
    rw [ContinuousLinearMap.comp_apply, hUadj y]
    change (b₂.repr.symm (b₁.repr (W₁.orthogonalProjectionOnto
      (b₁.repr.symm (b₂.repr (W₂.orthogonalProjectionOnto y)) : H₁))) : H₂) = _
    rw [W₁.orthogonalProjectionOnto_mem_subspace_eq_self, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
    change W₂.starProjection y = _
    simp only [hW₂]
  refine ⟨U, ⟨hU_abs, hker, hisom, hUU_left, hUU_right⟩, ?_⟩
  rintro V ⟨hV_abs, hV_ker, _, _, _⟩
  ext x
  have hdec : x = W₁.starProjection x + (x - W₁.starProjection x) := by abel
  have hker_eq : V (x - W₁.starProjection x) = U (x - W₁.starProjection x) := by
    have hmem : x - W₁.starProjection x ∈ LinearMap.ker T.toLinearMap := by
      have horth : x - W₁.starProjection x ∈ W₁ᗮ := W₁.sub_starProjection_mem_orthogonal x
      have horth' : x - W₁.starProjection x ∈ (LinearMap.ker T.toLinearMap)ᗮᗮ := by
        rwa [← hW₁]
      exact (Submodule.orthogonal_orthogonal (LinearMap.ker T.toLinearMap)) ▸ horth'
    rw [hV_ker _ hmem, hker _ hmem]
  have hVi : ∀ i : singIdx T hT, V (rightSingVec T hT i) = U (rightSingVec T hT i) := fun i ↦ by
    have h1 := congrArg (fun L : H₁ →L[𝕜] H₂ ↦ L (rightSingVec T hT i)) hV_abs
    have h2 := congrArg (fun L : H₁ →L[𝕜] H₂ ↦ L (rightSingVec T hT i)) hU_abs
    have hσ := (singVal_pos T hT i).ne'
    have habs_i : opAbs T hT (rightSingVec T hT i) =
        (singVal T hT i : 𝕜) • rightSingVec T hT i := by
      have hs := hasSum_spectralFunc (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) (fun t ↦ (Real.sqrt t : 𝕜))
        (Real.sqrt_nonneg ‖gramOp T‖) (sqrt_eigVal_le_norm _ _) (rightSingVec T hT i)
      have hsingle : HasSum (fun j : singIdx T hT ↦
          ((Real.sqrt (eigVal (gramOp T) _ _ j) : 𝕜) *
            inner 𝕜 (rightSingVec T hT j) (rightSingVec T hT i)) • rightSingVec T hT j)
          ((singVal T hT i : 𝕜) • rightSingVec T hT i) := by
        refine (hasSum_ite_eq i ((singVal T hT i : 𝕜) • rightSingVec T hT i)).congr_fun fun j ↦ ?_
        have hrij := orthonormal_iff_ite.mp (rightSingVec_orthonormal T hT) j i
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl] at hrij ⊢; rw [hrij, mul_one]; rfl
        · rw [ite_eq_right hji] at hrij ⊢; simp [hrij]
      exact hs.unique hsingle
    rw [ContinuousLinearMap.comp_apply, habs_i, map_smul] at h1 h2
    have hsmul : (singVal T hT i : 𝕜) • V (rightSingVec T hT i) =
        (singVal T hT i : 𝕜) • U (rightSingVec T hT i) := h1.symm.trans h2
    exact smul_right_injective H₂ (RCLike.ofReal_ne_zero.mpr hσ) hsmul
  have hp_sum : HasSum (fun i : singIdx T hT ↦
      inner 𝕜 (rightSingVec T hT i) x • rightSingVec T hT i) (W₁.starProjection x) := by
    refine ((b₁.hasSum_repr (W₁.orthogonalProjectionOnto x)).map
      W₁.subtypeL W₁.subtypeL.continuous).congr_fun fun i ↦ ?_
    change inner 𝕜 (rightSingVec T hT i) x • rightSingVec T hT i =
      b₁.repr (W₁.orthogonalProjectionOnto x) i • (b₁ i : H₁)
    rw [b₁.repr_apply_apply]
    have hmem : rightSingVec T hT i ∈ W₁ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
    have horth : inner 𝕜 (rightSingVec T hT i) (x - W₁.starProjection x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem (W₁.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, sub_eq_zero] at horth
    change _ = inner 𝕜 (b₁ i : H₁) (W₁.starProjection x) • (b₁ i : H₁)
    rw [eigHilbertBasis_apply_coe]
    exact congrArg (· • rightSingVec T hT i) horth
  have hVU_proj : V (W₁.starProjection x) = U (W₁.starProjection x) :=
    (hp_sum.map V V.continuous).unique ((hp_sum.map U U.continuous).congr_fun fun i ↦ by
      change V (inner 𝕜 _ x • rightSingVec T hT i) = U (inner 𝕜 _ x • rightSingVec T hT i)
      rw [map_smul, map_smul, hVi i])
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  rw [map_add, map_add, hVU_proj, hker_eq]

end GramAndSVD

/-! ### Section 2: Truncated SVD, Approximation Numbers, Eckart–Young–Mirsky, Weyl, HS Norm -/

section EckartYoungAndWeyl

variable {𝕜 H₁ H₂ H₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]

/-- The `j`-th rank-1 term of the SVD (`0` if `j` exceeds the number of positive singular
values). -/
def truncSVDTerm (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (j : ℕ) : H₁ →L[𝕜] H₂ :=
  match deflationSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) j with
  | none => 0
  | some p =>
      ((Real.sqrt p.2 : 𝕜) • (innerSL 𝕜 p.1)).smulRight
        (((Real.sqrt p.2)⁻¹ : 𝕜) • T p.1)

/-- The **truncated SVD** `T_k x := ∑_{j < k} σ_j ⟪v_j, x⟫ u_j`. -/
def truncSVD (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) : H₁ →L[𝕜] H₂ :=
  ∑ j ∈ Finset.range k, truncSVDTerm T hT j

lemma truncSVDTerm_of_isSome (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (i : singIdx T hT)
    (x : H₁) :
    truncSVDTerm T hT i.1 x =
      ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) • leftSingVec T hT i := by
  unfold truncSVDTerm
  have hs := (Option.some_get i.2).symm
  rw [hs]; rfl

lemma truncSVDTerm_of_none (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {j : ℕ}
    (h : deflationSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) j = none) :
    truncSVDTerm T hT j = 0 := by
  unfold truncSVDTerm; rw [h]

lemma finrank_range_truncSVD_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ≤ k := by
  let g : Fin k → H₂ := fun j ↦
    match deflationSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) j.1 with
    | none => 0
    | some p => ((Real.sqrt p.2)⁻¹ : 𝕜) • T p.1
  have hsub : LinearMap.range (truncSVD T hT k).toLinearMap ≤ Submodule.span 𝕜 (Set.range g) := by
    rintro _ ⟨x, rfl⟩
    change (∑ j ∈ Finset.range k, truncSVDTerm T hT j) x ∈ _
    rw [sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    unfold truncSVDTerm
    cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) j.1 with
    | none => exact Submodule.zero_mem _
    | some p =>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [g, hd]⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_range g)
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans ((finrank_range_le_card g).trans_eq (Fintype.card_fin k))⟩

/-- Exact tail Schmidt expansion of `T - truncSVD T hT k`. -/
lemma hasSum_sub_truncSVD (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) (x : H₁) :
    HasSum (fun i : singIdx T hT ↦
      if k ≤ i.1 then ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) •
        leftSingVec T hT i
      else 0) ((T - truncSVD T hT k) x) := by
  have hfull := (compact_svd T hT).2.2.2.2.2.2.2.1 x
  let g : ℕ → singIdx T hT → H₂ := fun j i ↦
    if i.1 = j then ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) •
      leftSingVec T hT i
    else 0
  have hterm : ∀ j : ℕ, HasSum (g j) (truncSVDTerm T hT j x) := fun j ↦ by
    cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) j with
    | none =>
      rw [truncSVDTerm_of_none T hT hd]
      refine (hasSum_zero (α := H₂)).congr_fun fun i ↦ ?_
      have hne : i.1 ≠ j := fun h ↦ by have := i.2; simp [h, hd] at this
      simp [g, hne]
    | some p =>
      have hs : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) j).isSome := by simp [hd]
      rw [show truncSVDTerm T hT j x = truncSVDTerm T hT (⟨j, hs⟩ : singIdx T hT).1 x from rfl,
        truncSVDTerm_of_isSome T hT ⟨j, hs⟩ x]
      refine (hasSum_ite_eq (⟨j, hs⟩ : singIdx T hT) _).congr_fun fun i ↦ ?_
      by_cases hij : i = ⟨j, hs⟩
      · subst hij; simp [g]
      · have hne : i.1 ≠ j := fun h ↦ hij (Subtype.ext h)
        simp [g, hij, hne]
  have hfin : HasSum (fun i : singIdx T hT ↦
      if i.1 < k then ((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x) •
        leftSingVec T hT i
      else 0) (truncSVD T hT k x) := by
    have hsum := hasSum_sum (s := Finset.range k) fun j _ ↦ hterm j
    rw [show (∑ j ∈ Finset.range k, truncSVDTerm T hT j x) = truncSVD T hT k x by
      unfold truncSVD; rw [sum_apply]] at hsum
    refine hsum.congr_fun fun i ↦ ?_
    by_cases hi : i.1 < k
    · rw [ite_eq_left hi, Finset.sum_eq_single i.1]
      · simp [g]
      · intro j _ hji; simp [g, hji.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · rw [ite_eq_right hi, Finset.sum_eq_zero]
      intro j hj; have hne : i.1 ≠ j := fun h ↦ hi (h ▸ Finset.mem_range.mp hj); simp [g, hne]
  refine (hfull.sub hfin).congr_fun fun i ↦ ?_
  by_cases hi : i.1 < k
  · simp [hi, Nat.not_le_of_lt hi]
  · simp [hi, Nat.le_of_not_lt hi]

/-- Exact operator-norm error of the rank-`≤ k` truncated SVD: `‖T - T_k‖ = singValSeq T hT k`. -/
theorem norm_sub_truncSVD (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    ‖T - truncSVD T hT k‖ = singValSeq T hT k := by
  have hu := leftSingVec_orthonormal T hT
  have hv := rightSingVec_orthonormal T hT
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (singValSeq_nonneg T hT k) fun x ↦ ?_
    set W₁ := eigSpan (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
    set W₂ := leftSingSpan T hT
    set b₁ := eigHilbertBasis (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T)
    set b₂ := leftSingBasis T hT
    have hcoeff_eq : ∀ i : singIdx T hT,
        ‖b₁.repr (W₁.orthogonalProjectionOnto x) i‖ = ‖inner 𝕜 (rightSingVec T hT i) x‖ := by
      intro i
      rw [b₁.repr_apply_apply]
      have hmem : rightSingVec T hT i ∈ W₁ :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
      have horth : inner 𝕜 (rightSingVec T hT i) (x - W₁.starProjection x) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmem (W₁.sub_starProjection_mem_orthogonal x)
      rw [inner_sub_right, sub_eq_zero] at horth
      change ‖inner 𝕜 ((b₁ i : W₁) : H₁) (W₁.starProjection x)‖ = _
      rw [eigHilbertBasis_apply_coe]
      exact congrArg norm horth.symm
    let f : singIdx T hT → 𝕜 := fun i ↦
      if k ≤ i.1 then (singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) x else 0
    have hf_mem : Memℓp f 2 := by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [memℓp_gen_iff h2]
      have hx_sum : Summable (fun i : singIdx T hT ↦
          ‖b₁.repr (W₁.orthogonalProjectionOnto x) i‖ ^ (2 : ℝ)) := by
        simpa [h2eq] using (memℓp_gen_iff h2).mp (b₁.repr (W₁.orthogonalProjectionOnto x)).2
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
        (hx_sum.mul_left (singValSeq T hT k ^ (2 : ℝ)))
      rw [h2eq, hcoeff_eq i]
      by_cases hi : k ≤ i.1
      · simp only [f, ite_eq_left hi, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (singVal_pos T hT i), Real.mul_rpow (singVal_pos T hT i).le (norm_nonneg _)]
        have hle : singVal T hT i ≤ singValSeq T hT k := by
          rw [← singValSeq_eq_singVal]; exact singValSeq_antitone T hT hi
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (singVal_pos T hT i).le hle (by norm_num)) (by positivity)
      · rw [show f i = 0 by simp [f, hi], norm_zero, Real.zero_rpow (by norm_num)]
        exact mul_nonneg (Real.rpow_nonneg (singValSeq_nonneg T hT k) _)
          (Real.rpow_nonneg (norm_nonneg _) _)
    let flp : lp (fun _ : singIdx T hT ↦ 𝕜) 2 := ⟨f, hf_mem⟩
    have hsum_eq : (T - truncSVD T hT k) x = (b₂.repr.symm flp : H₂) := by
      refine (hasSum_sub_truncSVD T hT k x).unique
        (((b₂.hasSum_repr_symm flp).map W₂.subtypeL W₂.subtypeL.continuous).congr_fun fun i ↦ ?_)
      change (if k ≤ i.1 then _ else 0) = f i • (b₂ i : H₂)
      rw [leftSingBasis_apply_coe]
      by_cases hi : k ≤ i.1 <;> simp [f, hi]
    rw [hsum_eq, show ‖(b₂.repr.symm flp : H₂)‖ = ‖flp‖ from b₂.repr.symm.norm_map flp]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsf : Summable (fun i ↦ ‖flp.1 i‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp flp.2
    have hsb : Summable (fun i ↦ ‖b₁.repr (W₁.orthogonalProjectionOnto x) i‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp (b₁.repr (W₁.orthogonalProjectionOnto x)).2
    have hsq : ‖flp‖ ^ (2 : ℝ) ≤
        (singValSeq T hT k * ‖b₁.repr (W₁.orthogonalProjectionOnto x)‖) ^ (2 : ℝ) := by
      rw [Real.mul_rpow (singValSeq_nonneg T hT k) (norm_nonneg _), ← h2eq,
        lp.norm_rpow_eq_tsum h2 flp, lp.norm_rpow_eq_tsum h2, h2eq, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hsf (hsb.mul_left _)
      rw [hcoeff_eq i]
      by_cases hi : k ≤ i.1
      · change ‖f i‖ ^ (2 : ℝ) ≤ _
        simp only [f, ite_eq_left hi, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (singVal_pos T hT i), Real.mul_rpow (singVal_pos T hT i).le (norm_nonneg _)]
        have hle : singVal T hT i ≤ singValSeq T hT k := by
          rw [← singValSeq_eq_singVal]; exact singValSeq_antitone T hT hi
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (singVal_pos T hT i).le hle (by norm_num)) (by positivity)
      · change ‖f i‖ ^ (2 : ℝ) ≤ _
        rw [show f i = 0 by simp [f, hi], norm_zero, Real.zero_rpow (by norm_num)]
        exact mul_nonneg (Real.rpow_nonneg (singValSeq_nonneg T hT k) _)
          (Real.rpow_nonneg (norm_nonneg _) _)
    have h := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (mul_nonneg (singValSeq_nonneg T hT k) (norm_nonneg _))] at h
    norm_num at h
    have hb1_norm : ‖b₁.repr (W₁.orthogonalProjectionOnto x)‖ =
        ‖W₁.orthogonalProjectionOnto x‖ := b₁.repr.norm_map _
    calc ‖flp‖ ≤ singValSeq T hT k * ‖W₁.orthogonalProjectionOnto x‖ := hb1_norm ▸ h
      _ ≤ singValSeq T hT k * ‖x‖ :=
          mul_le_mul_of_nonneg_left (W₁.norm_orthogonalProjectionOnto_apply_le x)
            (singValSeq_nonneg T hT k)
  · cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) k with
    | none => simp [singValSeq, eigValSeq, hd]
    | some _ =>
      have hs : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) k).isSome := by simp [hd]
      let i : singIdx T hT := ⟨k, by simp [hd]⟩
      have htrunc : truncSVD T hT k (rightSingVec T hT i) = 0 := by
        unfold truncSVD
        rw [sum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        cases hdj : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
            (isSelfAdjoint_gramOp T) j with
        | none => rw [truncSVDTerm_of_none T hT hdj]; rfl
        | some _ =>
          have hsj : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
              (isSelfAdjoint_gramOp T) j).isSome := by simp [hdj]
          rw [show truncSVDTerm T hT j _ =
              truncSVDTerm T hT (⟨j, hsj⟩ : singIdx T hT).1 _ from rfl,
            truncSVDTerm_of_isSome T hT ⟨j, hsj⟩]
          have hne : (⟨j, hsj⟩ : singIdx T hT) ≠ i := fun h ↦ hjk.ne (congrArg Subtype.val h)
          simp [(orthonormal_iff_ite.mp hv ⟨j, hsj⟩ i).trans (ite_eq_right hne)]
      have h := (T - truncSVD T hT k).le_opNorm (rightSingVec T hT i)
      rw [sub_apply, htrunc, sub_zero, apply_rightSingVec, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (singVal_pos T hT i), hu.1 i, hv.1 i, mul_one, mul_one,
        ← singValSeq_eq_singVal T hT i] at h
      exact h

/-- **Lower bound for any rank-`≤ k` operator**: `singValSeq T hT k ≤ ‖T - A‖`. -/
lemma singValSeq_le_norm_sub_of_rank_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {k : ℕ}
    (A : H₁ →L[𝕜] H₂) (hA_fd : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap))
    (hA_rk : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k) :
    singValSeq T hT k ≤ ‖T - A‖ := by
  cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT) (isSelfAdjoint_gramOp T) k with
  | none => simp [singValSeq, eigValSeq, hd]
  | some _ =>
    have hsome_le : ∀ j ≤ k,
        (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) j).isSome := fun j hj ↦
      deflationSeq_isSome_of_le _ _ _ hj (by simp [hd])
    let v : Fin (k + 1) → H₁ := fun j ↦
      rightSingVec T hT ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
    have hv_orth : Orthonormal 𝕜 v := by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      have h := orthonormal_iff_ite.mp (rightSingVec_orthonormal T hT)
        ⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩
        ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
      by_cases hij : i = j
      · subst hij; simpa [v] using h
      · have hne : (⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩ : singIdx T hT) ≠
            ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩ := fun heq ↦
          hij (Fin.ext (congrArg Subtype.val heq))
        simpa [v, hij, hne] using h
    set W : Submodule 𝕜 H₁ := Submodule.span 𝕜 (Set.range v)
    have hW_fin : Module.finrank 𝕜 W = k + 1 := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    have : FiniteDimensional 𝕜 W := Module.finite_of_finrank_pos (by omega)
    let f : W →ₗ[𝕜] LinearMap.range A.toLinearMap :=
      (A.toLinearMap.rangeRestrict).comp W.subtype
    have hker_nt : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      have hrg : Module.finrank 𝕜 (LinearMap.range f) ≤ k :=
        (Submodule.finrank_le _).trans hA_rk
      rw [hbot, finrank_bot, add_zero, hW_fin] at hrn
      omega
    obtain ⟨⟨x, hxW⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
    have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hAx : A x = 0 := by simpa [f] using congrArg Subtype.val hx_ker
    set y : H₁ := ((‖x‖ : ℝ)⁻¹ : 𝕜) • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hAy : A y = 0 := by dsimp [y]; rw [map_smul, hAx, smul_zero]
    have hyW : y ∈ W := W.smul_mem _ hxW
    have hTy_ge : singValSeq T hT k ^ 2 ≤ ‖T y‖ ^ 2 := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hyW
      have hnorm_sum : ∑ j : Fin (k + 1), ‖c j‖ ^ 2 = 1 := by
        have hyy : RCLike.re (inner 𝕜 y y) = ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
          rw [← hc, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right]
          have hsimp : ∀ j : Fin (k + 1),
              ∑ l : Fin (k + 1), starRingEnd 𝕜 (c j) * (c l * inner 𝕜 (v j) (v l)) =
                ((‖c j‖ ^ 2 : ℝ) : 𝕜) := fun j ↦ by
            rw [Finset.sum_eq_single j]
            · have hvv : inner 𝕜 (v j) (v j) = 1 := by
                rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
              rw [hvv, mul_one, RCLike.conj_mul, RCLike.ofReal_pow]
            · intro l _ hlj
              simp [(orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)]
            · intro h; exact absurd (Finset.mem_univ j) h
          simp_rw [hsimp, map_sum, RCLike.ofReal_re]
        rw [inner_self_eq_norm_sq_to_K, hy_norm] at hyy
        simpa using hyy.symm
      rw [← re_inner_gramOp]
      have hGy : gramOp T y = ∑ j : Fin (k + 1),
          (c j * (singValSeq T hT j.1 ^ 2 : 𝕜)) • v j := by
        rw [← hc, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, show gramOp T (v j) = ((singValSeq T hT j.1 ^ 2 : ℝ) : 𝕜) • v j by
          dsimp [v]
          rw [singValSeq_sq,
            eigValSeq_eq_eigVal _ _ _ ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩]
          exact eigVec_eigen _ _ _ _, smul_smul]
        congr 1; push_cast; rfl
      have hinner_eq : RCLike.re (inner 𝕜 (gramOp T y) y) =
          ∑ j : Fin (k + 1), singValSeq T hT j.1 ^ 2 * ‖c j‖ ^ 2 := by
        rw [hGy, ← hc, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        have hsimp : ∀ j : Fin (k + 1),
            ∑ l : Fin (k + 1),
              starRingEnd 𝕜 (c j * (singValSeq T hT j.1 ^ 2 : 𝕜)) *
                (c l * inner 𝕜 (v j) (v l)) =
            ((singValSeq T hT j.1 ^ 2 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := fun j ↦ by
          rw [Finset.sum_eq_single j]
          · have hvv : inner 𝕜 (v j) (v j) = 1 := by
              rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
            rw [hvv, mul_one, map_mul, map_pow, RCLike.conj_ofReal]
            calc starRingEnd 𝕜 (c j) * (singValSeq T hT j.1 : 𝕜) ^ 2 * c j
                = (singValSeq T hT j.1 : 𝕜) ^ 2 * (starRingEnd 𝕜 (c j) * c j) := by ring
              _ = ((singValSeq T hT j.1 ^ 2 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := by
                  rw [RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_pow]
          · intro l _ hlj
            simp [(orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [hsimp, map_sum, RCLike.ofReal_re]
      rw [hinner_eq]
      calc singValSeq T hT k ^ 2
          = singValSeq T hT k ^ 2 * ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by rw [hnorm_sum, mul_one]
        _ = ∑ j : Fin (k + 1), singValSeq T hT k ^ 2 * ‖c j‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin (k + 1), singValSeq T hT j.1 ^ 2 * ‖c j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (singValSeq_nonneg T hT k)
                (singValSeq_antitone T hT (Nat.lt_succ_iff.mp j.2)) 2) (sq_nonneg _)
    have hnorm_le : ‖T y‖ ≤ ‖T - A‖ := by
      have h := (T - A).le_opNorm y
      rw [sub_apply, hAy, sub_zero, hy_norm, mul_one] at h
      exact h
    nlinarith [singValSeq_nonneg T hT k, norm_nonneg (T y), norm_nonneg (T - A)]

/-- **Eckart–Young–Mirsky Theorem (Operator Norm)**: the rank-`≤ k` truncated SVD attains the
exact best approximation error `singValSeq T hT k` among all bounded operators of rank `≤ k`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Best finite-rank approximation)" (relation := adapted)]
theorem eckart_young_opNorm (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ≤ k ∧
      ‖T - truncSVD T hT k‖ = singValSeq T hT k ∧
      ∀ A : H₁ →L[𝕜] H₂, FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) →
        Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k →
        singValSeq T hT k ≤ ‖T - A‖ :=
  ⟨(finrank_range_truncSVD_le T hT k).1, (finrank_range_truncSVD_le T hT k).2,
    norm_sub_truncSVD T hT k, fun A hfd hrk ↦ singValSeq_le_norm_sub_of_rank_le T hT A hfd hrk⟩

/-- **Approximation-number characterization of singular values**:
`σ_k(T) = ⨅ {A // rank A ≤ k}, ‖T - A‖` for every `k : ℕ`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Approximation numbers)" (relation := adapted)]
theorem singVal_eq_inf_rank_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    singValSeq T hT k =
      ⨅ A : {A : H₁ →L[𝕜] H₂ //
        FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) ∧
        Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k}, ‖T - A.1‖ := by
  have hbdd : BddBelow (range fun A : {A : H₁ →L[𝕜] H₂ //
      FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k} ↦ ‖T - A.1‖) :=
    ⟨0, by rintro _ ⟨A, rfl⟩; exact norm_nonneg _⟩
  have : Nonempty {A : H₁ →L[𝕜] H₂ //
      FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k} :=
    ⟨⟨truncSVD T hT k, finrank_range_truncSVD_le T hT k⟩⟩
  refine le_antisymm
    (le_ciInf fun A ↦ singValSeq_le_norm_sub_of_rank_le T hT A.1 A.2.1 A.2.2) ?_
  calc ⨅ A : {A : H₁ →L[𝕜] H₂ //
          FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) ∧
          Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k}, ‖T - A.1‖
      ≤ ‖T - truncSVD T hT k‖ :=
        ciInf_le hbdd ⟨truncSVD T hT k, finrank_range_truncSVD_le T hT k⟩
    _ = singValSeq T hT k := norm_sub_truncSVD T hT k

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Every finite-rank continuous linear operator is compact. -/
lemma isCompactOperator_of_finiteDimensional_range' {A : H₁ →L[𝕜] H₂}
    (hfd : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap)) : IsCompactOperator A := by
  have : ProperSpace (LinearMap.range A.toLinearMap) := FiniteDimensional.proper 𝕜 _
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mpr ?_
  have hsub : A '' closedBall 0 1 ⊆
      Subtype.val '' closedBall (0 : LinearMap.range A.toLinearMap) ‖A‖ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨A x, ⟨x, rfl⟩⟩, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (A.le_opNorm x).trans (by nlinarith [norm_nonneg A])
  have hcomp := (isCompact_closedBall (0 : LinearMap.range A.toLinearMap) ‖A‖).image
    continuous_subtype_val
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)

private lemma finrank_range_truncSVD_adjoint_le (A : H₁ →L[𝕜] H₂) (hA : IsCompactOperator A)
    (k : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (truncSVD A hA k).adjoint.toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (truncSVD A hA k).adjoint.toLinearMap) ≤ k := by
  let g : Fin k → H₁ := fun j ↦
    match deflationSeq (gramOp A) (isCompactOperator_gramOp hA) (isSelfAdjoint_gramOp A) j.1 with
    | none => 0
    | some p => p.1
  have hsub : LinearMap.range (truncSVD A hA k).adjoint.toLinearMap ≤
      Submodule.span 𝕜 (Set.range g) := by
    rintro _ ⟨y, rfl⟩
    change (truncSVD A hA k).adjoint y ∈ _
    unfold truncSVD
    rw [map_sum, sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    unfold truncSVDTerm
    cases hd : deflationSeq (gramOp A) (isCompactOperator_gramOp hA)
        (isSelfAdjoint_gramOp A) j.1 with
    | none => rw [map_zero]; exact Submodule.zero_mem _
    | some p =>
      have hsmul : (((Real.sqrt p.2 : 𝕜) • innerSL 𝕜 p.1).smulRight
          (((Real.sqrt p.2)⁻¹ : 𝕜) • A p.1)).adjoint y =
          (starRingEnd 𝕜 (Real.sqrt p.2 : 𝕜) *
            inner 𝕜 (((Real.sqrt p.2)⁻¹ : 𝕜) • A p.1) y) • p.1 := by
        apply ext_inner_right 𝕜; intro x
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
          inner_smul_left, inner_smul_right, algebraMap_smul, map_mul, map_inv₀,
          RCLike.conj_ofReal, inner_conj_symm]
        rw [RCLike.real_smul_eq_coe_mul]; ring
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [g, hd]⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_range g)
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans ((finrank_range_le_card g).trans_eq (Fintype.card_fin k))⟩

/-- **Schauder's Theorem for Hilbert spaces**: the adjoint of a compact operator is compact. -/
theorem isCompactOperator_adjoint {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) :
    IsCompactOperator T.adjoint := by
  have htend : Tendsto (fun k ↦ (truncSVD T hT k).adjoint) atTop (𝓝 T.adjoint) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_singValSeq_zero T hT)) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, ContinuousLinearMap.adjoint.norm_map, norm_sub_rev,
      norm_sub_truncSVD]
    simpa [Real.dist_eq, abs_of_nonneg (singValSeq_nonneg T hT k)] using hN k hk
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto htend
    (Eventually.of_forall fun k ↦
      isCompactOperator_of_finiteDimensional_range' (finrank_range_truncSVD_adjoint_le T hT k).1)

/-- **Weyl / Ky Fan Singular Value Perturbation Inequality**:
`|singValSeq T hT k - singValSeq S hS k| ≤ ‖T - S‖` for ALL compact `T, S : H₁ →L[𝕜] H₂` and
ALL `k : ℕ`. Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Singular value stability)" (relation := adapted)]
theorem weyl_singVal_diff_le (T S : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    (hS : IsCompactOperator S) (k : ℕ) :
    |singValSeq T hT k - singValSeq S hS k| ≤ ‖T - S‖ := by
  have hside : ∀ (A B : H₁ →L[𝕜] H₂) (hA : IsCompactOperator A) (hB : IsCompactOperator B),
      singValSeq A hA k - singValSeq B hB k ≤ ‖A - B‖ := fun A B hA hB ↦ by
    have ⟨hfd, hrk⟩ := finrank_range_truncSVD_le B hB k
    have h1 := singValSeq_le_norm_sub_of_rank_le A hA (truncSVD B hB k) hfd hrk
    have h2 : ‖A - truncSVD B hB k‖ ≤ ‖A - B‖ + ‖B - truncSVD B hB k‖ := by
      rw [show A - truncSVD B hB k = (A - B) + (B - truncSVD B hB k) by abel]
      exact norm_add_le _ _
    rw [norm_sub_truncSVD] at h2
    linarith
  exact abs_le.mpr
    ⟨by have h := hside S T hS hT; rw [norm_sub_rev] at h; linarith, hside T S hT hS⟩

/-- Left ideal property: `σ_k(B ∘ T) ≤ ‖B‖ * σ_k(T)`. -/
theorem singValSeq_comp_left_le (B : H₂ →L[𝕜] H₃) (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    (k : ℕ) : singValSeq (B.comp T) (hT.clm_comp B) k ≤ ‖B‖ * singValSeq T hT k := by
  have ⟨hfd, hrk⟩ := finrank_range_truncSVD_le T hT k
  have hsub : LinearMap.range (B.comp (truncSVD T hT k)).toLinearMap ≤
      Submodule.map B.toLinearMap (LinearMap.range (truncSVD T hT k).toLinearMap) := by
    rintro _ ⟨x, rfl⟩; exact ⟨truncSVD T hT k x, ⟨x, rfl⟩, rfl⟩
  have : FiniteDimensional 𝕜 (Submodule.map B.toLinearMap
      (LinearMap.range (truncSVD T hT k).toLinearMap)) := Module.Finite.map _ B.toLinearMap
  have hcomp_fd := Submodule.finiteDimensional_of_le hsub
  have hcomp_rk := (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le _ _).trans hrk)
  calc singValSeq (B.comp T) (hT.clm_comp B) k
      ≤ ‖B.comp T - B.comp (truncSVD T hT k)‖ :=
        singValSeq_le_norm_sub_of_rank_le _ _ _ hcomp_fd hcomp_rk
    _ = ‖B.comp (T - truncSVD T hT k)‖ := by rw [← ContinuousLinearMap.comp_sub]
    _ ≤ ‖B‖ * ‖T - truncSVD T hT k‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖B‖ * singValSeq T hT k := by rw [norm_sub_truncSVD]

/-- Right ideal property: `σ_k(T ∘ C) ≤ σ_k(T) * ‖C‖`. -/
theorem singValSeq_comp_right_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (C : H₃ →L[𝕜] H₁)
    (k : ℕ) : singValSeq (T.comp C) (hT.comp_clm C) k ≤ singValSeq T hT k * ‖C‖ := by
  have ⟨hfd, hrk⟩ := finrank_range_truncSVD_le T hT k
  have hsub : LinearMap.range ((truncSVD T hT k).comp C).toLinearMap ≤
      LinearMap.range (truncSVD T hT k).toLinearMap := by
    rintro _ ⟨x, rfl⟩; exact ⟨C x, rfl⟩
  calc singValSeq (T.comp C) (hT.comp_clm C) k
      ≤ ‖T.comp C - (truncSVD T hT k).comp C‖ :=
        singValSeq_le_norm_sub_of_rank_le _ _ _
          (Submodule.finiteDimensional_of_le hsub) ((Submodule.finrank_mono hsub).trans hrk)
    _ = ‖(T - truncSVD T hT k).comp C‖ := by rw [← ContinuousLinearMap.sub_comp]
    _ ≤ ‖T - truncSVD T hT k‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = singValSeq T hT k * ‖C‖ := by rw [norm_sub_truncSVD]

/-- Ky Fan additive rank inequality: if `rank A ≤ k`, then `σ_{k+j}(T) ≤ σ_j(T - A)`. -/
lemma singValSeq_add_rank_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {k : ℕ}
    (A : H₁ →L[𝕜] H₂) (hA_fd : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap))
    (hA_rk : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k) (j : ℕ) :
    singValSeq T hT (k + j) ≤
      singValSeq (T - A) (hT.sub (isCompactOperator_of_finiteDimensional_range' hA_fd)) j := by
  set hTA := hT.sub (isCompactOperator_of_finiteDimensional_range' hA_fd)
  set B := truncSVD (T - A) hTA j
  have ⟨hB_fd, hB_rk⟩ := finrank_range_truncSVD_le (T - A) hTA j
  set S_sup : Submodule 𝕜 H₂ := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  have hsub : LinearMap.range (A + B).toLinearMap ≤ S_sup := by
    rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hAB_fd : FiniteDimensional 𝕜 (LinearMap.range (A + B).toLinearMap) :=
    Submodule.finiteDimensional_of_le hsub
  have hAB_rk : Module.finrank 𝕜 (LinearMap.range (A + B).toLinearMap) ≤ k + j :=
    calc Module.finrank 𝕜 (LinearMap.range (A + B).toLinearMap)
        ≤ Module.finrank 𝕜 S_sup := Submodule.finrank_mono hsub
      _ ≤ Module.finrank 𝕜 (LinearMap.range A.toLinearMap) +
            Module.finrank 𝕜 (LinearMap.range B.toLinearMap) := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)
          change Module.finrank 𝕜 S_sup + _ = _ at hsup
          omega
      _ ≤ k + j := add_le_add hA_rk hB_rk
  calc singValSeq T hT (k + j)
      ≤ ‖T - (A + B)‖ := singValSeq_le_norm_sub_of_rank_le T hT (A + B) hAB_fd hAB_rk
    _ = ‖(T - A) - B‖ := by rw [sub_add_eq_sub_sub]
    _ = singValSeq (T - A) hTA j := norm_sub_truncSVD (T - A) hTA j

private lemma singValSeq_adjoint_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (A : E₁ →L[𝕜] E₂) (hA : IsCompactOperator A) (k : ℕ) :
    singValSeq A.adjoint (isCompactOperator_adjoint hA) k ≤ singValSeq A hA k := by
  have ⟨hfd, hrk⟩ := finrank_range_truncSVD_adjoint_le A hA k
  calc singValSeq A.adjoint (isCompactOperator_adjoint hA) k
      ≤ ‖A.adjoint - (truncSVD A hA k).adjoint‖ :=
        singValSeq_le_norm_sub_of_rank_le _ _ _ hfd hrk
    _ = ‖A - truncSVD A hA k‖ := by rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    _ = singValSeq A hA k := norm_sub_truncSVD A hA k

/-- Symmetric singular values of `T` and `T†`: `singValSeq T† k = singValSeq T k`. -/
theorem singValSeq_adjoint (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    singValSeq T.adjoint (isCompactOperator_adjoint hT) k = singValSeq T hT k := by
  refine le_antisymm (singValSeq_adjoint_le T hT k) ?_
  have h2 := singValSeq_adjoint_le T.adjoint (isCompactOperator_adjoint hT) k
  have heq : singValSeq T.adjoint.adjoint (isCompactOperator_adjoint (isCompactOperator_adjoint hT))
      k = singValSeq T hT k := by
    congr 1; exact ContinuousLinearMap.adjoint_adjoint T
  exact heq ▸ h2

/-- Extended-nonnegative **Hilbert–Schmidt squared norm** `∑' k : ℕ, (σ_k(T))²` in `ℝ≥0∞`. -/
def hsNormSqENN (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k ^ 2)

lemma hsNormSqENN_eq_tsum_singIdx (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    hsNormSqENN T hT = ∑' i : singIdx T hT, ENNReal.ofReal (singVal T hT i ^ 2) := by
  unfold hsNormSqENN
  have hsupp : Function.support (fun k : ℕ ↦ ENNReal.ofReal (singValSeq T hT k ^ 2)) ⊆
      Set.range (Subtype.val : singIdx T hT → ℕ) := fun k hk ↦ by
    cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) k with
    | none =>
      exfalso; apply hk
      change ENNReal.ofReal (singValSeq T hT k ^ 2) = 0
      simp [singValSeq, eigValSeq, hd]
    | some _ => exact ⟨⟨k, by simp [hd]⟩, rfl⟩
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e : singIdx T hT ≃ Set.range (Subtype.val : singIdx T hT → ℕ) :=
    Equiv.ofInjective Subtype.val Subtype.val_injective
  rw [← e.tsum_eq]
  exact tsum_congr fun i ↦ by
    change ENNReal.ofReal (singValSeq T hT i.1 ^ 2) = _
    rw [singValSeq_eq_singVal T hT i]

/-- **Basis Independence of the Hilbert–Schmidt Norm**: for ANY `HilbertBasis ι 𝕜 H₁` (even
uncountable), `∑' α : ι, ENNReal.ofReal (‖T (b α)‖ ^ 2) = hsNormSqENN T hT`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Hilbert–Schmidt norm)" (relation := adapted)]
theorem hsNormSqENN_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι 𝕜 H₁)
    (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    ∑' α : ι, ENNReal.ofReal (‖T (b α)‖ ^ 2) = hsNormSqENN T hT := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  set W₂ := leftSingSpan T hT
  set b₂ := leftSingBasis T hT
  have hschmidt := (compact_svd T hT).2.2.2.2.2.2.2.1
  have hterm : ∀ α : ι, ENNReal.ofReal (‖T (b α)‖ ^ 2) =
      ∑' i : singIdx T hT,
        ENNReal.ofReal (singVal T hT i ^ 2) *
          ENNReal.ofReal (‖inner 𝕜 (rightSingVec T hT i) (b α)‖ ^ 2) := fun α ↦ by
    have hmem : T (b α) ∈ W₂ :=
      (Submodule.isClosed_topologicalClosure
        (Submodule.span 𝕜 (Set.range (leftSingVec T hT)))).mem_of_tendsto (hschmidt (b α))
        (Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
            (Submodule.subset_span (Set.mem_range_self i))))
    have hsum_lp : Summable (fun i : singIdx T hT ↦ ‖b₂.repr ⟨T (b α), hmem⟩ i‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp (b₂.repr ⟨T (b α), hmem⟩).2
    have hnorm_eq : ‖T (b α)‖ ^ 2 = ∑' i : singIdx T hT, ‖b₂.repr ⟨T (b α), hmem⟩ i‖ ^ (2 : ℝ) := by
      have hlp := lp.norm_rpow_eq_tsum h2 (b₂.repr ⟨T (b α), hmem⟩)
      rw [h2eq] at hlp
      calc ‖T (b α)‖ ^ 2 = ‖b₂.repr ⟨T (b α), hmem⟩‖ ^ (2 : ℝ) := by
            rw [b₂.repr.norm_map]; exact (Real.rpow_natCast _ 2).symm
        _ = ∑' i, ‖b₂.repr ⟨T (b α), hmem⟩ i‖ ^ (2 : ℝ) := hlp
    rw [hnorm_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_lp]
    refine tsum_congr fun i ↦ ?_
    rw [b₂.repr_apply_apply]
    have hcoeff : inner 𝕜 (b₂ i) ⟨T (b α), hmem⟩ =
        (singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (b α) := by
      change inner 𝕜 ((b₂ i : W₂) : H₂) (T (b α)) = _
      rw [leftSingBasis_apply_coe, ← ContinuousLinearMap.adjoint_inner_left,
        adjoint_apply_leftSingVec, inner_smul_left, RCLike.conj_ofReal]
    rw [hcoeff, norm_mul, RCLike.norm_ofReal, abs_of_pos (singVal_pos T hT i),
      Real.rpow_two, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  rw [ENNReal.tsum_comm, hsNormSqENN_eq_tsum_singIdx]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.tsum_mul_left]
  have hb_sum : ∑' α : ι, ENNReal.ofReal (‖inner 𝕜 (rightSingVec T hT i) (b α)‖ ^ 2) = 1 := by
    have hlp := lp.norm_rpow_eq_tsum h2 (b.repr (rightSingVec T hT i))
    rw [h2eq] at hlp
    have hsum_b : Summable (fun α : ι ↦ ‖b.repr (rightSingVec T hT i) α‖ ^ (2 : ℝ)) := by
      simpa [h2eq] using (memℓp_gen_iff h2).mp (b.repr (rightSingVec T hT i)).2
    have hsum : Summable (fun α : ι ↦ ‖inner 𝕜 (rightSingVec T hT i) (b α)‖ ^ 2) :=
      hsum_b.congr fun α ↦ by
        rw [b.repr_apply_apply, Real.rpow_two, ← inner_conj_symm, RCLike.norm_conj]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    have hval : ∑' α : ι, ‖inner 𝕜 (rightSingVec T hT i) (b α)‖ ^ 2 = 1 := by
      calc ∑' α : ι, ‖inner 𝕜 (rightSingVec T hT i) (b α)‖ ^ 2
          = ∑' α : ι, ‖b.repr (rightSingVec T hT i) α‖ ^ (2 : ℝ) :=
            tsum_congr fun α ↦ by
              rw [b.repr_apply_apply, Real.rpow_two, ← inner_conj_symm, RCLike.norm_conj]
        _ = ‖b.repr (rightSingVec T hT i)‖ ^ (2 : ℝ) := hlp.symm
        _ = 1 := by rw [b.repr.norm_map, (rightSingVec_orthonormal T hT).1 i]; norm_num
    rw [hval, ENNReal.ofReal_one]
  rw [hb_sum, mul_one]

/-- **Exact tail singular values of `T - T_k`**: `singValSeq (T - T_k) j = singValSeq T (k + j)`. -/
theorem singValSeq_sub_truncSVD (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k j : ℕ) :
    singValSeq (T - truncSVD T hT k)
      (hT.sub (isCompactOperator_of_finiteDimensional_range' (finrank_range_truncSVD_le T hT k).1))
      j = singValSeq T hT (k + j) := by
  set hTk := isCompactOperator_of_finiteDimensional_range' (finrank_range_truncSVD_le T hT k).1
  refine le_antisymm ?_
    (singValSeq_add_rank_le T hT (truncSVD T hT k)
      (finrank_range_truncSVD_le T hT k).1 (finrank_range_truncSVD_le T hT k).2 j)
  let A : H₁ →L[𝕜] H₂ := ∑ r ∈ Finset.range j, truncSVDTerm T hT (k + r)
  let g : Fin j → H₂ := fun r ↦
    match deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
      (isSelfAdjoint_gramOp T) (k + r.1) with
    | none => 0
    | some p => ((Real.sqrt p.2)⁻¹ : 𝕜) • T p.1
  have hsub_A : LinearMap.range A.toLinearMap ≤ Submodule.span 𝕜 (Set.range g) := by
    rintro _ ⟨x, rfl⟩
    change (∑ r ∈ Finset.range j, truncSVDTerm T hT (k + r)) x ∈ _
    rw [sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    unfold truncSVDTerm
    cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) (k + r.1) with
    | none => exact Submodule.zero_mem _
    | some p => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, by simp [g, hd]⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_range g)
  have hA_fd := Submodule.finiteDimensional_of_le hsub_A
  have hA_rk := (Submodule.finrank_mono hsub_A).trans
    ((finrank_range_le_card g).trans_eq (Fintype.card_fin j))
  have hsum_eq : truncSVD T hT k + A = truncSVD T hT (k + j) := by
    unfold truncSVD
    exact (Finset.sum_range_add (truncSVDTerm T hT) k j).symm
  calc singValSeq (T - truncSVD T hT k) (hT.sub hTk) j
      ≤ ‖(T - truncSVD T hT k) - A‖ := singValSeq_le_norm_sub_of_rank_le _ _ A hA_fd hA_rk
    _ = ‖T - (truncSVD T hT k + A)‖ := by rw [sub_sub]
    _ = ‖T - truncSVD T hT (k + j)‖ := by rw [hsum_eq]
    _ = singValSeq T hT (k + j) := norm_sub_truncSVD T hT (k + j)

/-- **Eckart–Young–Mirsky Theorem (Hilbert–Schmidt / Frobenius Norm)**:
for any compact operator `T : H₁ →L[𝕜] H₂` and any `k : ℕ`:
1. `truncSVD T hT k` has finite-dimensional range of rank `≤ k`.
2. Its squared Hilbert–Schmidt error equals the exact tail `∑' j, (σ_{k+j}(T))²`.
3. Every bounded operator `A` with `rank A ≤ k` satisfies
   `∑' j, (σ_{k+j}(T))² ≤ hsNormSqENN (T - A)`.

Adapts the Eckart–Young–Mirsky theorem ([brezis2011], Ch. 6).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Best finite-rank approximation in HS norm)"
  (relation := adapted)]
theorem eckart_young_hilbertSchmidt (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    let hTk := isCompactOperator_of_finiteDimensional_range' (finrank_range_truncSVD_le T hT k).1
    FiniteDimensional 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ≤ k ∧
      hsNormSqENN (T - truncSVD T hT k) (hT.sub hTk) =
        ∑' j : ℕ, ENNReal.ofReal (singValSeq T hT (k + j) ^ 2) ∧
      ∀ A : H₁ →L[𝕜] H₂, (hA_fd : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap)) →
        Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k →
        ∑' j : ℕ, ENNReal.ofReal (singValSeq T hT (k + j) ^ 2) ≤
          hsNormSqENN (T - A) (hT.sub (isCompactOperator_of_finiteDimensional_range' hA_fd)) := by
  refine ⟨(finrank_range_truncSVD_le T hT k).1, (finrank_range_truncSVD_le T hT k).2, ?_, ?_⟩
  · unfold hsNormSqENN
    exact tsum_congr fun j ↦ by rw [singValSeq_sub_truncSVD T hT k j]
  · intro A hA_fd hA_rk
    unfold hsNormSqENN
    exact ENNReal.tsum_le_tsum fun j ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (singValSeq_nonneg T hT (k + j))
        (singValSeq_add_rank_le T hT A hA_fd hA_rk j) 2)

end EckartYoungAndWeyl

end OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung
