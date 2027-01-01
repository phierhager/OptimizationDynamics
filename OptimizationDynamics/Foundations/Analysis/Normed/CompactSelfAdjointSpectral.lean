/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Spectral Theory of Compact Self-Adjoint Operators on Hilbert Spaces

Formalizes the complete spectral theory of compact self-adjoint operators on an arbitrary complete
Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`, with no separability
assumption on `H`), reusing Mathlib's `IsSelfAdjoint`, `ContinuousLinearMap.rayleighQuotient`,
`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`, `IsCompactOperator`, `HilbertBasis`, and
`Orthonormal.exists_hilbertBasis_extension`:

1. **Real Spectrum, Orthogonality, and Extreme Eigenvalue**:
   - `eigenvalue_im_eq_zero`, `spectrum_im_eq_zero`: real eigenvalues and spectrum.
   - `eigenvectors_orthogonal`: orthogonality of eigenvectors for distinct eigenvalues.
   - `exists_eigenvalue_eq_norm`: every nonzero compact self-adjoint operator has a real eigenvalue
     with `|μ| = ‖T‖`.
   - `exists_eigenvalue_eq_norm_of_pos`: positive compact self-adjoint operators attain `μ = ‖T‖`.
2. **Hilbert–Schmidt Spectral Theorem (`compact_selfAdjoint_spectral`)**:
   - Constructed by structural-recursion deflation `deflationHist : ℕ → List (H × ℝ)` on
     `U_n := (span {e_0, ..., e_{n-1}})ᗮ`, yielding a countable orthonormal family of eigenvectors
     `e : I → H` and nonzero real eigenvalues `μ : I → ℝ` ordered by decreasing magnitude
     (`|μ j| ≤ |μ i|` for `i ≤ j`), tending to `0`, with finite multiplicity for every nonzero
     eigenvalue, exact expansion `HasSum (fun i ↦ (μ i : 𝕜) • ⟪e i, x⟫ • e i) (T x)` for all
     `x : H`, kernel characterization `T x = 0 ↔ ∀ i, ⟪e i, x⟫ = 0`, and exact norm
     `‖T‖ = ⨆ i, |μ i|` (for `T ≠ 0`).
   - `compact_selfAdjoint_hilbertBasis`: extension to a complete `HilbertBasis` of eigenvectors.
3. **Functional Calculus, Positive Square Root, Courant–Fischer, and Weyl Inequality**:
   - `spectralFunc`, `spectralFunc_norm_le`, `spectralFunc_mul`, `spectralFunc_id`,
     `spectralSqrt` (positive square root with `S * S = T`, `IsSelfAdjoint S`, `S ≥ 0`).
   - `courant_fischer_max_min`: exact variational formula for the `k`-th eigenvalue of any positive
     compact self-adjoint operator, using the closed unit ball `‖x‖ ≤ 1` in `Sᗮ`.
   - `weyl_eigenvalue_diff_le`: `|eigValSeq T k - eigValSeq S k| ≤ ‖T - S‖` for positive operators.
4. **General (Indefinite) Compact Self-Adjoint Courant–Fischer and Weyl**:
   - `posPart`, `negPart`: compact positive semidefinite spectral parts with
     `T = posPart T - negPart T`.
   - `posEigValSeq`, `negEigValSeq`: nonincreasing positive and nondecreasing negative eigenvalue
     sequences (padded with `0`), with `posEigValSeq_mem_eigenvalues` and
     `negEigValSeq_mem_eigenvalues`.
   - `courant_fischer_pos_max_min`, `courant_fischer_neg_min_max`: exact min-max / max-min
     variational characterizations for arbitrary compact self-adjoint operators (no positivity!).
   - `weyl_pos_eigenvalue_diff_le`, `weyl_neg_eigenvalue_diff_le`: Weyl perturbation inequalities
     for both positive and negative spectra of arbitrary compact self-adjoint operators.

Adapts the Hilbert-space compact self-adjoint spectral theory of [brezis2011] and [evans2010].
-/

@[expose] public section

set_option linter.style.longFile 2300

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators InnerProductSpace ENNReal

namespace OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral

/-! ### Section 1: Real spectrum, orthogonal eigenspaces, and extreme eigenvalue -/

section CoreProperties

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every eigenvalue of a self-adjoint operator is real. -/
lemma eigenvalue_im_eq_zero [CompleteSpace H] {T : H →L[𝕜] H} (hSA : IsSelfAdjoint T)
    {v : H} {μ : 𝕜} (hv : v ≠ 0) (heig : T v = μ • v) : RCLike.im μ = 0 := by
  have h1 : inner 𝕜 (T v) v = inner 𝕜 v (T v) := hSA.isSymmetric.apply_clm v v
  rw [heig, inner_smul_left, inner_smul_right] at h1
  have hnn : inner 𝕜 v v ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  have him := congrArg RCLike.im (mul_right_cancel₀ hnn h1)
  rw [RCLike.conj_im] at him
  linarith

/-- For a compact self-adjoint operator, every element of `spectrum 𝕜 T` is real. -/
theorem spectrum_im_eq_zero [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 T) :
    RCLike.im μ = 0 := by
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · obtain ⟨v, hv⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ).exists_hasEigenvector
    exact eigenvalue_im_eq_zero hSA hv.2 (by
      have := hv.1; rwa [Module.End.mem_genEigenspace_one] at this)

/-- Eigenvectors of a self-adjoint operator corresponding to distinct real eigenvalues are
orthogonal. -/
lemma eigenvectors_orthogonal [CompleteSpace H] {T : H →L[𝕜] H} (hSA : IsSelfAdjoint T)
    {u v : H} {μ ν : ℝ} (hu : T u = (μ : 𝕜) • u) (hv : T v = (ν : 𝕜) • v) (hμν : μ ≠ ν) :
    inner 𝕜 u v = 0 := by
  have h1 : inner 𝕜 (T u) v = inner 𝕜 u (T v) := hSA.isSymmetric.apply_clm u v
  rw [hu, hv, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
  have hsub : ((μ - ν : ℝ) : 𝕜) * inner 𝕜 u v = 0 := by
    rw [RCLike.ofReal_sub, sub_mul, sub_eq_zero]; exact h1
  exact (mul_eq_zero.mp hsub).resolve_left (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμν))

/-- Every real eigenvalue of a bounded operator is bounded in absolute value by `‖T‖`. -/
lemma abs_eigenvalue_le_norm {T : H →L[𝕜] H} {v : H} {μ : ℝ}
    (hv : v ≠ 0) (heig : T v = (μ : 𝕜) • v) : |μ| ≤ ‖T‖ := by
  have h := T.le_opNorm v
  rw [heig, norm_smul, RCLike.norm_ofReal] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

/-- **Extreme eigenvalue theorem**: every nonzero compact self-adjoint operator on a complete
Hilbert space over `𝕜` (`[RCLike 𝕜]`) attains `‖T‖` as the absolute value of a real eigenvalue.
Adapts [brezis2011], §6.3, and [evans2010], §D.6, Theorem 7.
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Compact self-adjoint operators)" (relation := adapted)]
theorem exists_eigenvalue_eq_norm [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (hT0 : T ≠ 0) :
    ∃ μ : ℝ, |μ| = ‖T‖ ∧ ∃ v : H, ‖v‖ = 1 ∧ T v = (μ : 𝕜) • v := by
  have : Nontrivial H := by
    by_contra h
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
    exact hT0 (Subsingleton.elim _ _)
  have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hspec : ((‖T‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 T ∨ (-(‖T‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 T := by
    by_contra h
    push Not at h
    have h1 : algebraMap ℝ 𝕜 ‖T‖ ∈ resolventSet 𝕜 T := by
      simpa [spectrum, Set.mem_compl_iff] using h.1
    have h2 : -algebraMap ℝ 𝕜 ‖T‖ ∈ resolventSet 𝕜 T := by
      simpa [spectrum, Set.mem_compl_iff] using h.2
    obtain ⟨ε, hε, hbd⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet h1 h2
    have hle : ⨆ x : H, |T.rayleighQuotient x| ≤ ‖T‖ - ε := ciSup_le fun x ↦ hbd x
    rw [← T.norm_eq_iSup_rayleighQuotient hSA.isSymmetric] at hle
    linarith
  rcases hspec with hpos | hneg
  · have hne : ((‖T‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnorm_pos.ne'
    obtain ⟨v, hv⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hne).mpr hpos).exists_hasEigenvector
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
    have hve : T v = ((‖T‖ : ℝ) : 𝕜) • v := by
      have := hv.1; rwa [Module.End.mem_genEigenspace_one] at this
    refine ⟨‖T‖, abs_of_pos hnorm_pos, ((‖v‖ : ℝ)⁻¹ : 𝕜) • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    · rw [map_smul, hve, smul_comm]
  · have hne : (-(‖T‖ : ℝ) : 𝕜) ≠ 0 := neg_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr hnorm_pos.ne')
    obtain ⟨v, hv⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hne).mpr hneg).exists_hasEigenvector
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
    have hve : T v = (-(‖T‖ : ℝ) : 𝕜) • v := by
      have := hv.1; rwa [Module.End.mem_genEigenspace_one] at this
    refine ⟨-‖T‖, by rw [abs_neg, abs_of_pos hnorm_pos], ((‖v‖ : ℝ)⁻¹ : 𝕜) • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    · rw [map_smul, hve, smul_comm, RCLike.ofReal_neg]

/-- For a nonzero positive compact self-adjoint operator (`∀ x, 0 ≤ re ⟪T x, x⟫`),
`‖T‖` itself is an eigenvalue with a unit eigenvector. -/
theorem exists_eigenvalue_eq_norm_of_pos [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) (hT0 : T ≠ 0) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = ((‖T‖ : ℝ) : 𝕜) • v := by
  obtain ⟨μ, hμ_abs, v, hv_norm, hve⟩ := exists_eigenvalue_eq_norm hT hSA hT0
  have hμ_nn : 0 ≤ μ := by
    have := hpos v
    rw [hve, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, hv_norm] at this
    simpa using this
  have hμ_eq : μ = ‖T‖ := by rwa [abs_of_nonneg hμ_nn] at hμ_abs
  exact ⟨v, hv_norm, hμ_eq ▸ hve⟩

/-- Restriction of a continuous linear operator to a closed invariant subspace. -/
def restrictCLM (T : H →L[𝕜] H) (U : Submodule 𝕜 H) (hinv : ∀ x ∈ U, T x ∈ U) : U →L[𝕜] U :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨T x.1, hinv x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul T c x.1) }
    ‖T‖ fun x ↦ T.le_opNorm x.1

@[simp]
lemma restrictCLM_apply_coe (T : H →L[𝕜] H) (U : Submodule 𝕜 H) (hinv : ∀ x ∈ U, T x ∈ U)
    (x : U) : ((restrictCLM T U hinv x : U) : H) = T x.1 := rfl

lemma isSelfAdjoint_restrictCLM [CompleteSpace H] {T : H →L[𝕜] H} (hSA : IsSelfAdjoint T)
    (U : Submodule 𝕜 H) [CompleteSpace U] (hinv : ∀ x ∈ U, T x ∈ U) :
    IsSelfAdjoint (restrictCLM T U hinv) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
    hSA.isSymmetric.apply_clm x.1 y.1

lemma isCompactOperator_restrictCLM {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (U : Submodule 𝕜 H) (hU : IsClosed (U : Set H)) (hinv : ∀ x ∈ U, T x ∈ U) :
    IsCompactOperator (restrictCLM T U hinv) := by
  have hKc : IsCompact (closure (T '' closedBall (0 : H) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  have hcomp_inter : IsCompact ((Subtype.val : U → H) ⁻¹' closure (T '' closedBall (0 : H) 1)) :=
    hU.isClosedEmbedding_subtypeVal.isInducing.isCompact_iff.mpr (by
      have heq : (Subtype.val : U → H) '' (Subtype.val ⁻¹' closure (T '' closedBall (0 : H) 1)) =
          closure (T '' closedBall (0 : H) 1) ∩ (U : Set H) :=
        Set.ext fun x ↦ ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨hy, y.2⟩, fun ⟨hx, hxU⟩ ↦ ⟨⟨x, hxU⟩, hx, rfl⟩⟩
      exact heq ▸ hKc.inter_right hU)
  refine ⟨Subtype.val ⁻¹' closure (T '' closedBall (0 : H) 1), hcomp_inter, ?_⟩
  refine mem_of_superset (closedBall_mem_nhds (0 : U) zero_lt_one) fun x hx ↦ ?_
  exact subset_closure ⟨x.1, by simpa [mem_closedBall, dist_zero_right] using hx, rfl⟩

lemma norm_restrictCLM_mono (T : H →L[𝕜] H) {U V : Submodule 𝕜 H}
    (hU : ∀ x ∈ U, T x ∈ U) (hV : ∀ x ∈ V, T x ∈ V) (hle : U ≤ V) :
    ‖restrictCLM T U hU‖ ≤ ‖restrictCLM T V hV‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
    (restrictCLM T V hV).le_opNorm ⟨x.1, hle x.2⟩

end CoreProperties

/-! ### Section 2: Structural-recursion deflation and Hilbert–Schmidt Spectral Theorem -/

section Deflation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Orthogonal complement of the span of vectors stored in a list `L : List (H × ℝ)`. -/
def listOrth (L : List (H × ℝ)) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 {v : H | ∃ p ∈ L, p.1 = v})ᗮ

omit [CompleteSpace H] in
lemma listOrth_inv {T : H →L[𝕜] H} [CompleteSpace H] (hSA : IsSelfAdjoint T)
    {L : List (H × ℝ)} (hL : ∀ p ∈ L, T p.1 = (p.2 : 𝕜) • p.1) :
    ∀ x ∈ listOrth (𝕜 := 𝕜) L, T x ∈ listOrth (𝕜 := 𝕜) L := fun x hx y hy ↦ by
  refine Submodule.span_induction (p := fun y _ ↦ inner 𝕜 y (T x) = 0) ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy
  rintro _ ⟨p, hp, rfl⟩
  rw [← hSA.isSymmetric.apply_clm p.1 x, hL p hp, inner_smul_left, RCLike.conj_ofReal]
  rw [hx p.1 (Submodule.subset_span ⟨p, hp, rfl⟩), mul_zero]

open scoped Classical in
/-- Single deflation step on a valid history list `L`: appends a norm-attaining unit eigenvector
in `listOrth L` if `T|_{listOrth L} ≠ 0`, otherwise leaves `L` unchanged. -/
def deflationStep (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (s : {L : List (H × ℝ) //
      (∀ p ∈ L, ‖p.1‖ = 1 ∧ T p.1 = (p.2 : 𝕜) • p.1 ∧ p.2 ≠ 0) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        inner 𝕜 L[i].1 L[j].1 = 0)}) :
    {L : List (H × ℝ) //
      (∀ p ∈ L, ‖p.1‖ = 1 ∧ T p.1 = (p.2 : 𝕜) • p.1 ∧ p.2 ≠ 0) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        inner 𝕜 L[i].1 L[j].1 = 0)} :=
  let U : Submodule 𝕜 H := listOrth (𝕜 := 𝕜) s.1
  have hinv : ∀ x ∈ U, T x ∈ U := listOrth_inv hSA fun p hp ↦ (s.2.1 p hp).2.1
  if hzero : restrictCLM T U hinv = 0 then
    s
  else
    have : CompleteSpace U := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let hex := exists_eigenvalue_eq_norm
      (isCompactOperator_restrictCLM hT U (Submodule.isClosed_orthogonal _) hinv)
      (isSelfAdjoint_restrictCLM hSA U hinv) hzero
    let μ := Classical.choose hex
    let hμ_spec := Classical.choose_spec hex
    let v := Classical.choose hμ_spec.2
    let hv_spec := Classical.choose_spec hμ_spec.2
    ⟨s.1 ++ [(v.1, μ)],
      fun p hp ↦ by
        rcases List.mem_append.mp hp with hpL | hps
        · exact s.2.1 p hpL
        · rw [List.mem_singleton.mp hps]
          refine ⟨hv_spec.1, congrArg Subtype.val hv_spec.2, fun h0 ↦ ?_⟩
          have hμ0 : Classical.choose hex = 0 := h0
          exact hzero (norm_eq_zero.mp (hμ_spec.1.symm.trans (by rw [hμ0, abs_zero]))),
      fun i j hi hj hij ↦ by
        have hj_cases : j < s.1.length ∨ j = s.1.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        rcases hj_cases with hjL | rfl
        · have hiL : i < s.1.length := lt_trans hij hjL
          simpa [List.getElem_append_left hiL, List.getElem_append_left hjL] using
            s.2.2 i j hiL hjL hij
        · have hiL : i < s.1.length := hij
          rw [List.getElem_append_left hiL, List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact v.2 s.1[i].1 (Submodule.subset_span ⟨s.1[i], List.getElem_mem hiL, rfl⟩)⟩

/-- Structural-recursion deflation history: iterates `deflationStep` starting from `[]`. -/
def deflationHist (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    ℕ → {L : List (H × ℝ) //
      (∀ p ∈ L, ‖p.1‖ = 1 ∧ T p.1 = (p.2 : 𝕜) • p.1 ∧ p.2 ≠ 0) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        inner 𝕜 L[i].1 L[j].1 = 0)}
  | 0 => ⟨[], by simp, fun _ _ hi _ _ ↦ (Nat.not_lt_zero _ hi).elim⟩
  | n + 1 => deflationStep T hT hSA (deflationHist T hT hSA n)

/-- History list at step `n`. -/
def histList (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (n : ℕ) :
    List (H × ℝ) :=
  (deflationHist T hT hSA n).1

open scoped Classical in
private lemma histList_prefix (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (n : ℕ) :
    histList T hT hSA (n + 1) = histList T hT hSA n ∨
      ∃ (p : H × ℝ)
        (hinv : ∀ x ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA n),
          T x ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA n)),
        histList T hT hSA (n + 1) = histList T hT hSA n ++ [p] ∧
        |p.2| = ‖restrictCLM T (listOrth (𝕜 := 𝕜) (histList T hT hSA n)) hinv‖ ∧
        p.2 ≠ 0 := by
  have hstep : histList T hT hSA (n + 1) =
      (deflationStep T hT hSA (deflationHist T hT hSA n)).1 := rfl
  rw [hstep]
  set s := deflationHist T hT hSA n
  have hinv : ∀ x ∈ listOrth (𝕜 := 𝕜) s.1, T x ∈ listOrth (𝕜 := 𝕜) s.1 :=
    listOrth_inv hSA fun p hp ↦ (s.2.1 p hp).2.1
  unfold deflationStep
  by_cases hzero : restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0
  · left
    change (if h : restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0 then s else _).1 = s.1
    rw [dite_eq_left hzero]
  · right
    have : CompleteSpace (listOrth (𝕜 := 𝕜) s.1) :=
      (Submodule.isClosed_orthogonal _).completeSpace_coe
    set hex := exists_eigenvalue_eq_norm
      (isCompactOperator_restrictCLM hT (listOrth (𝕜 := 𝕜) s.1)
        (Submodule.isClosed_orthogonal _) hinv)
      (isSelfAdjoint_restrictCLM hSA (listOrth (𝕜 := 𝕜) s.1) hinv) hzero
    refine ⟨((Classical.choose (Classical.choose_spec hex).2).1, Classical.choose hex),
      hinv, ?_, (Classical.choose_spec hex).1, fun h0 ↦ ?_⟩
    · change (if h : restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0 then s else _).1 = _
      rw [dite_eq_right hzero]; rfl
    · have hμ0 : Classical.choose hex = 0 := h0
      exact hzero (norm_eq_zero.mp ((Classical.choose_spec hex).1.symm.trans
        (by rw [hμ0, abs_zero])))

open scoped Classical in
private lemma histList_stop (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (n : ℕ) :
    histList T hT hSA (n + 1) = histList T hT hSA n ↔
      restrictCLM T (listOrth (𝕜 := 𝕜) (histList T hT hSA n))
        (listOrth_inv hSA fun p hp ↦ ((deflationHist T hT hSA n).2.1 p hp).2.1) = 0 := by
  have hstep : histList T hT hSA (n + 1) =
      (deflationStep T hT hSA (deflationHist T hT hSA n)).1 := rfl
  rw [hstep]
  set s := deflationHist T hT hSA n
  have hinv : ∀ x ∈ listOrth (𝕜 := 𝕜) s.1, T x ∈ listOrth (𝕜 := 𝕜) s.1 :=
    listOrth_inv hSA fun p hp ↦ (s.2.1 p hp).2.1
  unfold deflationStep
  change (if h : restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0 then s else _).1 = s.1 ↔
    restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0
  by_cases hzero : restrictCLM T (listOrth (𝕜 := 𝕜) s.1) hinv = 0
  · exact ⟨fun _ ↦ hzero, fun _ ↦ by rw [dite_eq_left hzero]⟩
  · refine ⟨fun heq ↦ ?_, fun hz ↦ absurd hz hzero⟩
    rw [dite_eq_right hzero] at heq
    have := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at this
    exact absurd this (Nat.succ_ne_self _)

private lemma histList_len_le (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (n : ℕ) : (histList T hT hSA n).length ≤ n := by
  induction n with
  | zero => simp [histList, deflationHist]
  | succ n ih =>
    rcases histList_prefix T hT hSA n with heq | ⟨_, _, heq, _, _⟩
    · rw [heq]; omega
    · rw [heq, List.length_append, List.length_singleton]; omega

private lemma histList_isPrefix_succ (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (n : ℕ) :
    histList T hT hSA n <+: histList T hT hSA (n + 1) := by
  rcases histList_prefix T hT hSA n with heq | ⟨_, _, heq, _, _⟩
  · rw [heq]
  · rw [heq]; exact List.prefix_append _ _

private lemma histList_isPrefix (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {m n : ℕ} (hmn : m ≤ n) :
    histList T hT hSA m <+: histList T hT hSA n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact List.prefix_rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (histList_isPrefix_succ T hT hSA n)

private lemma histList_stable_of_stop (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {m n : ℕ} (hmn : m ≤ n)
    (hstop : histList T hT hSA (m + 1) = histList T hT hSA m) :
    histList T hT hSA n = histList T hT hSA m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have heq : histList T hT hSA n = histList T hT hSA m := ih (Nat.lt_succ_iff.mp hlt)
      have hz := (histList_stop T hT hSA m).mp hstop
      have hz_n : restrictCLM T (listOrth (𝕜 := 𝕜) (histList T hT hSA n))
          (listOrth_inv hSA fun p hp ↦ ((deflationHist T hT hSA n).2.1 p hp).2.1) = 0 := by
        ext x
        have hx : x.1 ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA m) := heq ▸ x.2
        have := congrArg (fun L ↦ (L ⟨x.1, hx⟩ : H)) hz
        simpa using this
      rw [(histList_stop T hT hSA n).mpr hz_n, heq]

/-- Optional `(eigenvector, eigenvalue)` pair at step `n`
(`some` iff `n < (histList (n + 1)).length`). -/
def deflationSeq (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (n : ℕ) :
    Option (H × ℝ) :=
  (histList T hT hSA (n + 1))[n]?

/-- The countable index type of nonzero eigenvalues produced by deflation. -/
abbrev eigIdx (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) : Type :=
  {n : ℕ // (deflationSeq T hT hSA n).isSome}

/-- The `i`-th orthonormal eigenvector from deflation. -/
def eigVec (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : H :=
  ((deflationSeq T hT hSA i.1).get i.2).1

/-- The `i`-th nonzero real eigenvalue from deflation. -/
def eigVal (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : ℝ :=
  ((deflationSeq T hT hSA i.1).get i.2).2

/-- Padded decreasing-magnitude eigenvalue sequence (`0` after finite-rank termination). -/
def eigValSeq (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (n : ℕ) : ℝ :=
  (deflationSeq T hT hSA n).elim 0 Prod.snd

private lemma deflationSeq_isSome_iff_len (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (n : ℕ) :
    (deflationSeq T hT hSA n).isSome ↔ (histList T hT hSA (n + 1)).length = n + 1 := by
  unfold deflationSeq
  constructor
  · intro hs
    have hlt : n < (histList T hT hSA (n + 1)).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hs; simp at hs
    have hle := histList_len_le T hT hSA (n + 1)
    omega
  · intro hlen
    rw [List.getElem?_eq_getElem (by omega)]; simp

private lemma deflationSeq_some_len (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (n : ℕ) (hs : (deflationSeq T hT hSA n).isSome) :
    (histList T hT hSA n).length = n ∧
      histList T hT hSA (n + 1) =
        histList T hT hSA n ++ [(deflationSeq T hT hSA n).get hs] := by
  have hlen1 := (deflationSeq_isSome_iff_len T hT hSA n).mp hs
  have hlen0 := histList_len_le T hT hSA n
  rcases histList_prefix T hT hSA n with heq | ⟨p, _, heq, _, _⟩
  · rw [heq] at hlen1; omega
  · have hln : (histList T hT hSA n).length = n := by
      rw [heq, List.length_append, List.length_singleton] at hlen1; omega
    refine ⟨hln, ?_⟩
    have hget : (deflationSeq T hT hSA n).get hs = p := by
      have : deflationSeq T hT hSA n = some p := by
        unfold deflationSeq; rw [heq, List.getElem?_append_right (by omega)]
        simp [hln]
      simp [this]
    rw [hget, heq]

lemma histList_inv (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (n : ℕ) :
    ∀ x ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA n), T x ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA n) :=
  listOrth_inv hSA fun p hp ↦ ((deflationHist T hT hSA n).2.1 p hp).2.1

lemma eigVec_norm (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : ‖eigVec T hT hSA i‖ = 1 := by
  have ⟨_, heq⟩ := deflationSeq_some_len T hT hSA i.1 i.2
  have hmem : (deflationSeq T hT hSA i.1).get i.2 ∈ histList T hT hSA (i.1 + 1) := by
    rw [heq]; simp
  exact ((deflationHist T hT hSA (i.1 + 1)).2.1 _ hmem).1

lemma eigVec_eigen (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) :
    T (eigVec T hT hSA i) = (eigVal T hT hSA i : 𝕜) • eigVec T hT hSA i := by
  have ⟨_, heq⟩ := deflationSeq_some_len T hT hSA i.1 i.2
  have hmem : (deflationSeq T hT hSA i.1).get i.2 ∈ histList T hT hSA (i.1 + 1) := by
    rw [heq]; simp
  exact ((deflationHist T hT hSA (i.1 + 1)).2.1 _ hmem).2.1

lemma eigVal_ne_zero (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : eigVal T hT hSA i ≠ 0 := by
  have ⟨_, heq⟩ := deflationSeq_some_len T hT hSA i.1 i.2
  have hmem : (deflationSeq T hT hSA i.1).get i.2 ∈ histList T hT hSA (i.1 + 1) := by
    rw [heq]; simp
  exact ((deflationHist T hT hSA (i.1 + 1)).2.1 _ hmem).2.2

lemma eigValSeq_eq_eigVal (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : eigValSeq T hT hSA i.1 = eigVal T hT hSA i := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp i.2
  simp [eigValSeq, eigVal, hp]

private lemma histList_len_eq_of_no_stop (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {n : ℕ}
    (hall : ∀ k < n, histList T hT hSA (k + 1) ≠ histList T hT hSA k) :
    ∀ m ≤ n, (histList T hT hSA m).length = m := fun m hm ↦ by
  induction m with
  | zero => simp [histList, deflationHist]
  | succ m ihm =>
    rcases histList_prefix T hT hSA m with h1 | ⟨_, _, h2, _, _⟩
    · exact absurd h1 (hall m (by omega))
    · rw [h2, List.length_append, List.length_singleton, ihm (by omega)]

lemma eigValSeq_abs_eq_norm_restrict (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (n : ℕ) :
    |eigValSeq T hT hSA n| =
      ‖restrictCLM T (listOrth (𝕜 := 𝕜) (histList T hT hSA n))
        (histList_inv T hT hSA n)‖ := by
  rcases histList_prefix T hT hSA n with heq | ⟨p, hinv, heq, hnorm, _⟩
  · have hnone : deflationSeq T hT hSA n = none := by
      unfold deflationSeq; rw [heq]
      exact List.getElem?_eq_none (histList_len_le T hT hSA n)
    have hz := (histList_stop T hT hSA n).mp heq
    rw [show eigValSeq T hT hSA n = 0 by simp [eigValSeq, hnone], abs_zero, hz, norm_zero]
  · have hlen := histList_len_le T hT hSA n
    have hs : (histList T hT hSA n).length = n := by
      by_contra hlt
      have hst : ∃ k < n, histList T hT hSA (k + 1) = histList T hT hSA k := by
        by_contra hall; push Not at hall
        exact hlt (histList_len_eq_of_no_stop T hT hSA hall n le_rfl)
      obtain ⟨k, hk, hkst⟩ := hst
      have h1 := histList_stable_of_stop T hT hSA (by omega : k ≤ n) hkst
      have h2 := histList_stable_of_stop T hT hSA (by omega : k ≤ n + 1) hkst
      rw [h1, h2] at heq
      have := congrArg List.length heq
      simp at this
    have hsome : deflationSeq T hT hSA n = some p := by
      unfold deflationSeq; rw [heq, List.getElem?_append_right (by omega)]; simp [hs]
    simpa [eigValSeq, hsome] using hnorm

lemma eigValSeq_abs_antitone (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Antitone (fun n : ℕ ↦ |eigValSeq T hT hSA n|) := fun _ _ hmn ↦ by
  dsimp only
  rw [eigValSeq_abs_eq_norm_restrict, eigValSeq_abs_eq_norm_restrict]
  refine norm_restrictCLM_mono T _ _ ?_
  have hpre := histList_isPrefix T hT hSA hmn
  exact Submodule.orthogonal_le <| Submodule.span_mono fun _ ⟨p, hp, hpe⟩ ↦
    ⟨p, hpre.subset hp, hpe⟩

lemma eigVal_abs_antitone (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    {i j : eigIdx T hT hSA} (hij : i.1 ≤ j.1) :
    |eigVal T hT hSA j| ≤ |eigVal T hT hSA i| := by
  rw [← eigValSeq_eq_eigVal, ← eigValSeq_eq_eigVal]
  exact eigValSeq_abs_antitone T hT hSA hij

lemma deflationSeq_isSome_of_le (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    {m n : ℕ} (hmn : m ≤ n) (hn : (deflationSeq T hT hSA n).isSome) :
    (deflationSeq T hT hSA m).isSome := by
  have ⟨hln, _⟩ := deflationSeq_some_len T hT hSA n hn
  rw [deflationSeq_isSome_iff_len]
  by_contra hne
  have hst : ∃ k < m + 1, histList T hT hSA (k + 1) = histList T hT hSA k := by
    by_contra hall; push Not at hall
    exact hne (histList_len_eq_of_no_stop T hT hSA hall (m + 1) le_rfl)
  obtain ⟨k, hk, hkst⟩ := hst
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact absurd ((deflationSeq_isSome_iff_len T hT hSA m).mp hn) hne
  · have hstab := histList_stable_of_stop T hT hSA (by omega : k ≤ n) hkst
    have hlenk := histList_len_le T hT hSA k
    rw [hstab] at hln; omega

lemma eigVec_orthonormal (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Orthonormal 𝕜 (eigVec T hT hSA) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, eigVec_norm]; simp
  · rw [ite_eq_right hij]
    have hpair : ∀ {a b : eigIdx T hT hSA}, a.1 < b.1 →
        inner 𝕜 (eigVec T hT hSA a) (eigVec T hT hSA b) = 0 := fun {a b} hlt ↦ by
      have ⟨hla, hea⟩ := deflationSeq_some_len T hT hSA a.1 a.2
      have ⟨hlb, heb⟩ := deflationSeq_some_len T hT hSA b.1 b.2
      have hpre : histList T hT hSA (a.1 + 1) <+: histList T hT hSA (b.1 + 1) :=
        histList_isPrefix T hT hSA (by omega)
      have ha_lt : a.1 < (histList T hT hSA (a.1 + 1)).length := by rw [hea]; simp [hla]
      have ha_lt_b : a.1 < (histList T hT hSA (b.1 + 1)).length := by
        rw [heb, List.length_append, List.length_singleton, hlb]; omega
      have hb_lt_b : b.1 < (histList T hT hSA (b.1 + 1)).length := by rw [heb]; simp [hlb]
      have ha_eq : (histList T hT hSA (b.1 + 1))[a.1]'ha_lt_b =
          (deflationSeq T hT hSA a.1).get a.2 := by
        rw [← hpre.getElem ha_lt]; simp [hea, hla]
      have hb_eq : (histList T hT hSA (b.1 + 1))[b.1]'hb_lt_b =
          (deflationSeq T hT hSA b.1).get b.2 := by
        simp [heb, hlb]
      have h0 := (deflationHist T hT hSA (b.1 + 1)).2.2 a.1 b.1 ha_lt_b hb_lt_b hlt
      change inner 𝕜 ((deflationSeq T hT hSA a.1).get a.2).1
        ((deflationSeq T hT hSA b.1).get b.2).1 = 0
      rw [← ha_eq, ← hb_eq]
      exact h0
    rcases lt_or_gt_of_ne (fun h ↦ hij (Subtype.ext h)) with hlt | hgt
    · exact hpair hlt
    · rw [← inner_conj_symm, hpair hgt, map_zero]

lemma eigVal_nonneg_of_pos (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) (i : eigIdx T hT hSA) :
    0 ≤ eigVal T hT hSA i := by
  have h := hpos (eigVec T hT hSA i)
  rw [eigVec_eigen, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
    eigVec_norm] at h
  simpa using h

lemma eigValSeq_nonneg_of_pos (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) (n : ℕ) :
    0 ≤ eigValSeq T hT hSA n := by
  cases hd : deflationSeq T hT hSA n with
  | none => simp [eigValSeq, hd]
  | some _ =>
    have hs : (deflationSeq T hT hSA n).isSome := by simp [hd]
    rw [eigValSeq_eq_eigVal T hT hSA ⟨n, hs⟩]
    exact eigVal_nonneg_of_pos T hT hSA hpos ⟨n, hs⟩

lemma eigValSeq_antitone_of_pos (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) :
    Antitone (eigValSeq T hT hSA) := fun m n hmn ↦ by
  have h : |eigValSeq T hT hSA n| ≤ |eigValSeq T hT hSA m| :=
    eigValSeq_abs_antitone T hT hSA hmn
  rwa [abs_of_nonneg (eigValSeq_nonneg_of_pos T hT hSA hpos m),
    abs_of_nonneg (eigValSeq_nonneg_of_pos T hT hSA hpos n)] at h

/-- Only finitely many deflated eigenvalues have magnitude `≥ ε` for any `ε > 0`. -/
theorem finite_eigIdx_abs_ge (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : eigIdx T hT hSA | ε ≤ |eigVal T hT hSA i|} := by
  by_contra hinf
  have hinf' : Set.Infinite {i : eigIdx T hT hSA | ε ≤ |eigVal T hT hSA i|} := hinf
  let f : ℕ ↪ {i : eigIdx T hT hSA | ε ≤ |eigVal T hT hSA i|} := hinf'.natEmbedding
  have hKc : IsCompact (closure (T '' closedBall (0 : H) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  obtain ⟨w, _, σ, hσ_mono, hw_lim⟩ :=
    hKc.tendsto_subseq (x := fun n ↦ T (eigVec T hT hSA (f n).1)) fun n ↦
      subset_closure ⟨eigVec T hT hSA (f n).1,
        by simp [mem_closedBall, dist_zero_right, eigVec_norm], rfl⟩
  have hcauchy := hw_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hdist_lt : ‖T (eigVec T hT hSA (f (σ N)).1) -
      T (eigVec T hT hSA (f (σ (N + 1))).1)‖ < ε := by
    simpa [dist_eq_norm] using hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : (f (σ N)).1 ≠ (f (σ (N + 1))).1 := fun h ↦
    (Nat.lt_succ_self N).ne (hσ_mono.injective (f.injective (Subtype.ext h)))
  have hinner0 : inner 𝕜 (eigVec T hT hSA (f (σ N)).1) (eigVec T hT hSA (f (σ (N + 1))).1) = 0 :=
    (orthonormal_iff_ite.mp (eigVec_orthonormal T hT hSA) _ _).trans (ite_eq_right hne)
  have hsq : ‖T (eigVec T hT hSA (f (σ N)).1) - T (eigVec T hT hSA (f (σ (N + 1))).1)‖ ^ 2 =
      |eigVal T hT hSA (f (σ N)).1| ^ 2 + |eigVal T hT hSA (f (σ (N + 1))).1| ^ 2 := by
    rw [eigVec_eigen, eigVec_eigen, norm_sub_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right,
      hinner0, mul_zero, mul_zero, RCLike.zero_re, mul_zero, sub_zero,
      norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, eigVec_norm, eigVec_norm,
      mul_one, mul_one]
  have h1 : ε ≤ |eigVal T hT hSA (f (σ N)).1| := (f (σ N)).2
  have h2 : ε ≤ |eigVal T hT hSA (f (σ (N + 1))).1| := (f (σ (N + 1))).2
  nlinarith [norm_nonneg (T (eigVec T hT hSA (f (σ N)).1) -
    T (eigVec T hT hSA (f (σ (N + 1))).1))]

/-- Every nonzero eigenvalue has finite multiplicity in the deflation family. -/
theorem finite_eigIdx_eq (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Set.Finite {i : eigIdx T hT hSA | eigVal T hT hSA i = lam} :=
  (finite_eigIdx_abs_ge T hT hSA (abs_pos.mpr hlam)).subset fun _ hi ↦ by
    change |lam| ≤ |eigVal T hT hSA _|
    exact le_of_eq (congrArg abs hi.symm)

/-- The padded eigenvalue sequence converges to `0`. -/
theorem tendsto_eigValSeq_zero (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Tendsto (eigValSeq T hT hSA) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin := finite_eigIdx_abs_ge T hT hSA (half_pos hε)
  by_cases hne : {i : eigIdx T hT hSA | ε / 2 ≤ |eigVal T hT hSA i|}.Nonempty
  · have hfin_nat := hfin.image Subtype.val
    refine ⟨hfin_nat.toFinset.sup id + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_contra hge; push Not at hge
    have hsome : (deflationSeq T hT hSA n).isSome := by
      cases hd : deflationSeq T hT hSA n with
      | none => simp [eigValSeq, hd] at hge; linarith
      | some _ => simp
    have hmem : n ∈ hfin_nat.toFinset := hfin_nat.mem_toFinset.mpr
      ⟨⟨n, hsome⟩, by
        change ε / 2 ≤ |eigVal T hT hSA ⟨n, hsome⟩|
        rw [← eigValSeq_eq_eigVal]; linarith, rfl⟩
    have hle := Finset.le_sup (f := id) hmem
    dsimp [id] at hle; omega
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_contra hge; push Not at hge
    have hsome : (deflationSeq T hT hSA n).isSome := by
      cases hd : deflationSeq T hT hSA n with
      | none => simp [eigValSeq, hd] at hge; linarith
      | some _ => simp
    exact hne ⟨⟨n, hsome⟩, by
      change ε / 2 ≤ |eigVal T hT hSA ⟨n, hsome⟩|
      rw [← eigValSeq_eq_eigVal]; linarith⟩

/-- Closed linear span of the deflated eigenvectors. -/
def eigSpan (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Submodule 𝕜 H :=
  (Submodule.span 𝕜 (Set.range (eigVec T hT hSA))).topologicalClosure

instance completeSpace_eigSpan (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    CompleteSpace (eigSpan T hT hSA) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The deflated eigenvectors form a `HilbertBasis` of their closed linear span `eigSpan`. -/
def eigHilbertBasis (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    HilbertBasis (eigIdx T hT hSA) 𝕜 (eigSpan T hT hSA) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i ↦ ⟨eigVec T hT hSA i, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨i, rfl⟩)⟩)
    (by
      have horth := eigVec_orthonormal T hT hSA
      refine ⟨fun i ↦ horth.1 i, fun {i j} hij ↦ horth.2 hij⟩)
    (by
      refine eq_bot_iff.mpr fun y hy ↦ Subtype.ext ?_
      have hperp : ∀ z ∈ Submodule.span 𝕜 (Set.range (eigVec T hT hSA)), inner 𝕜 z y.1 = 0 :=
        fun z hz ↦ Submodule.span_induction (p := fun z _ ↦ inner 𝕜 z y.1 = 0)
          (by rintro _ ⟨i, rfl⟩; exact hy _ (Submodule.subset_span ⟨i, rfl⟩))
          (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz
      have hclosed : IsClosed {z : H | inner 𝕜 z y.1 = 0} :=
        isClosed_singleton.preimage (continuous_id.inner continuous_const)
      exact inner_self_eq_zero.mp (closure_minimal hperp hclosed y.2))

@[simp]
lemma eigHilbertBasis_apply_coe (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : ((eigHilbertBasis T hT hSA i : eigSpan T hT hSA) : H) =
      eigVec T hT hSA i := by
  simp [eigHilbertBasis]

/-- Every vector orthogonal to all deflated eigenvectors belongs to `ker T`. -/
lemma apply_eq_zero_of_orthogonal_eigVec (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {y : H}
    (hy : ∀ i : eigIdx T hT hSA, inner 𝕜 (eigVec T hT hSA i) y = 0) :
    T y = 0 := by
  have hmem : ∀ n : ℕ, y ∈ listOrth (𝕜 := 𝕜) (histList T hT hSA n) := fun n z hz ↦
    Submodule.span_induction (p := fun z _ ↦ inner 𝕜 z y = 0)
      (by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
        have hlen := histList_len_le T hT hSA n
        have hpre : histList T hT hSA (k + 1) <+: histList T hT hSA n :=
          histList_isPrefix T hT hSA (by omega)
        have hkl : (histList T hT hSA (k + 1)).length = k + 1 := by
          by_contra hne
          have hst : ∃ r < k + 1, histList T hT hSA (r + 1) = histList T hT hSA r := by
            by_contra hall; push Not at hall
            have hgrow : ∀ r ≤ k + 1, (histList T hT hSA r).length = r := fun r hr ↦ by
              induction r with
              | zero => simp [histList, deflationHist]
              | succ r ihr =>
                rcases histList_prefix T hT hSA r with h1 | ⟨q, _, h2, _, _⟩
                · exact absurd h1 (hall r (by omega))
                · rw [h2, List.length_append, List.length_singleton, ihr (by omega)]
            exact hne (hgrow (k + 1) le_rfl)
          obtain ⟨r, hr, hrst⟩ := hst
          have hstab := histList_stable_of_stop T hT hSA (by omega : r ≤ n) hrst
          have hlr := histList_len_le T hT hSA r
          rw [hstab] at hk; omega
        have hs : (deflationSeq T hT hSA k).isSome :=
          (deflationSeq_isSome_iff_len T hT hSA k).mpr hkl
        have heq : eigVec T hT hSA ⟨k, hs⟩ = p.1 := by
          have : deflationSeq T hT hSA k = some p := by
            unfold deflationSeq
            rw [List.getElem?_eq_getElem (by omega), hpre.getElem (by omega), hkp]
          simp [eigVec, this]
        simpa [heq] using hy ⟨k, hs⟩)
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz
  have hbd : ∀ n : ℕ, ‖T y‖ ≤ |eigValSeq T hT hSA n| * ‖y‖ := fun n ↦ by
    rw [eigValSeq_abs_eq_norm_restrict]
    exact (restrictCLM T _ (histList_inv T hT hSA n)).le_opNorm ⟨y, hmem n⟩
  have hlim : Tendsto (fun n : ℕ ↦ |eigValSeq T hT hSA n| * ‖y‖) atTop (𝓝 0) := by
    simpa using (tendsto_eigValSeq_zero T hT hSA).abs.mul_const ‖y‖
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall hbd))

/-- Kernel characterization: `T x = 0 ↔ ∀ i, ⟪e i, x⟫ = 0` (no separability needed). -/
theorem apply_eq_zero_iff_inner_eigVec_eq_zero (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (x : H) :
    T x = 0 ↔ ∀ i : eigIdx T hT hSA, inner 𝕜 (eigVec T hT hSA i) x = 0 := by
  refine ⟨fun hx i ↦ ?_, apply_eq_zero_of_orthogonal_eigVec T hT hSA⟩
  have h1 : inner 𝕜 (T (eigVec T hT hSA i)) x = inner 𝕜 (eigVec T hT hSA i) (T x) :=
    hSA.isSymmetric.apply_clm _ _
  rw [hx, inner_zero_right, eigVec_eigen, inner_smul_left, RCLike.conj_ofReal] at h1
  exact (mul_eq_zero.mp h1).resolve_left (RCLike.ofReal_ne_zero.mpr (eigVal_ne_zero T hT hSA i))

private lemma eigSpan_inner_proj (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (x : H) (i : eigIdx T hT hSA) :
    inner 𝕜 (eigHilbertBasis T hT hSA i) ((eigSpan T hT hSA).orthogonalProjectionOnto x) =
      inner 𝕜 (eigVec T hT hSA i) x := by
  set W := eigSpan T hT hSA
  have hmem : eigVec T hT hSA i ∈ W :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth : inner 𝕜 (eigVec T hT hSA i) (x - W.starProjection x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem (W.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right, sub_eq_zero] at horth
  change inner 𝕜 (eigHilbertBasis T hT hSA i : H) (W.starProjection x) = _
  rw [eigHilbertBasis_apply_coe]
  exact horth.symm

/-- Exact spectral expansion of `T x` for every `x : H`. -/
theorem hasSum_eigVec_spectral (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (x : H) :
    HasSum (fun i : eigIdx T hT hSA ↦
      ((eigVal T hT hSA i : 𝕜) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i) (T x) := by
  set W := eigSpan T hT hSA
  set p : W := W.orthogonalProjectionOnto x
  set b := eigHilbertBasis T hT hSA
  have hp_sum : HasSum (fun i : eigIdx T hT hSA ↦
      inner 𝕜 (eigVec T hT hSA i) x • eigVec T hT hSA i) p.1 := by
    refine ((b.hasSum_repr p).map W.subtypeL W.subtypeL.continuous).congr_fun fun i ↦ ?_
    change inner 𝕜 (eigVec T hT hSA i) x • eigVec T hT hSA i = b.repr p i • (b i : H)
    rw [b.repr_apply_apply, eigSpan_inner_proj, eigHilbertBasis_apply_coe]
  have hTp : T p.1 = T x := by
    have h0 : T (x - p.1) = 0 :=
      apply_eq_zero_of_orthogonal_eigVec T hT hSA fun i ↦
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
          (W.sub_starProjection_mem_orthogonal x)
    exact (sub_eq_zero.mp (by simpa [map_sub] using h0)).symm
  have hTsum := hp_sum.map T T.continuous
  rw [hTp] at hTsum
  refine hTsum.congr_fun fun i ↦ ?_
  change ((eigVal T hT hSA i : 𝕜) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i =
    T (inner 𝕜 (eigVec T hT hSA i) x • eigVec T hT hSA i)
  rw [map_smul, eigVec_eigen, smul_smul, mul_comm]

/-- **Hilbert–Schmidt Spectral Theorem** for compact self-adjoint operators on an arbitrary
complete Hilbert space over `𝕜` (`[RCLike 𝕜]`, no separability assumption). Adapts [brezis2011],
Theorem 6.11, and [evans2010], §D.6, Theorem 7.
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.11 (Hilbert–Schmidt spectral theorem)"
  (relation := adapted)]
theorem compact_selfAdjoint_spectral (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) :
    let I := eigIdx T hT hSA
    let e := eigVec T hT hSA
    let μ := eigVal T hT hSA
    Orthonormal 𝕜 e ∧
      (∀ i : I, T (e i) = (μ i : 𝕜) • e i) ∧
      (∀ i : I, μ i ≠ 0) ∧
      (∀ i j : I, i.1 ≤ j.1 → |μ j| ≤ |μ i|) ∧
      Tendsto (eigValSeq T hT hSA) atTop (𝓝 0) ∧
      (∀ lam : ℝ, lam ≠ 0 → Set.Finite {i : I | μ i = lam}) ∧
      (∀ x : H, HasSum (fun i : I ↦ ((μ i : 𝕜) * inner 𝕜 (e i) x) • e i) (T x)) ∧
      (∀ x : H, T x = 0 ↔ ∀ i : I, inner 𝕜 (e i) x = 0) ∧
      (T ≠ 0 → ‖T‖ = ⨆ i : I, |μ i|) := by
  refine ⟨eigVec_orthonormal T hT hSA, eigVec_eigen T hT hSA, eigVal_ne_zero T hT hSA,
    fun _ _ h ↦ eigVal_abs_antitone T hT hSA h, tendsto_eigValSeq_zero T hT hSA,
    fun _ h ↦ finite_eigIdx_eq T hT hSA h, hasSum_eigVec_spectral T hT hSA,
    apply_eq_zero_iff_inner_eigVec_eq_zero T hT hSA, fun hT0 ↦ ?_⟩
  have hU0 : listOrth (𝕜 := 𝕜) (histList T hT hSA 0) = ⊤ := by
    ext y; simp [histList, deflationHist, listOrth]
  have hnorm0 : |eigValSeq T hT hSA 0| = ‖T‖ := by
    rw [eigValSeq_abs_eq_norm_restrict]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦
      (restrictCLM T _ (histList_inv T hT hSA 0)).le_opNorm ⟨x, hU0 ▸ trivial⟩
  have hS0 : (deflationSeq T hT hSA 0).isSome := by
    cases hd : deflationSeq T hT hSA 0 with
    | none => simp [eigValSeq, hd] at hnorm0; exact absurd hnorm0.symm (norm_ne_zero_iff.mpr hT0)
    | some _ => simp
  have : Nonempty (eigIdx T hT hSA) := ⟨⟨0, hS0⟩⟩
  have hbdd : BddAbove (range fun i : eigIdx T hT hSA ↦ |eigVal T hT hSA i|) :=
    ⟨‖T‖, by
      rintro _ ⟨i, rfl⟩
      exact abs_eigenvalue_le_norm
        (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this)
        (eigVec_eigen T hT hSA i)⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ abs_eigenvalue_le_norm
    (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this) (eigVec_eigen T hT hSA i))
  rw [← hnorm0, eigValSeq_eq_eigVal T hT hSA ⟨0, hS0⟩]
  exact le_ciSup hbdd ⟨0, hS0⟩

/-- **Complete Hilbert Basis of Eigenvectors**: extends the orthonormal family of nonzero-eigenvalue
eigenvectors via `Orthonormal.exists_hilbertBasis_extension` to a `HilbertBasis` of `H` consisting
solely of eigenvectors of `T`. -/
theorem compact_selfAdjoint_hilbertBasis (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) :
    ∃ (w : Set H) (b : HilbertBasis w 𝕜 H),
      Set.range (eigVec T hT hSA) ⊆ w ∧
      ∀ v : w, ∃ μ : ℝ, T (b v) = (μ : 𝕜) • b v := by
  classical
  have horth := eigVec_orthonormal T hT hSA
  have hs_orth : Orthonormal 𝕜 ((↑) : Set.range (eigVec T hT hSA) → H) :=
    (orthonormal_subtype_range horth.linearIndependent.injective).mpr horth
  obtain ⟨w, bw, hsub, hbw⟩ := hs_orth.exists_hilbertBasis_extension
  refine ⟨w, bw, hsub, fun v ↦ ?_⟩
  rw [hbw]
  by_cases hv : v.1 ∈ Set.range (eigVec T hT hSA)
  · obtain ⟨i, hi⟩ := hv
    exact ⟨eigVal T hT hSA i, by rw [← hi, eigVec_eigen]⟩
  · refine ⟨0, ?_⟩
    simp only [RCLike.ofReal_zero, zero_smul]
    refine (apply_eq_zero_iff_inner_eigVec_eq_zero T hT hSA v.1).mpr fun i ↦ ?_
    have hmem : eigVec T hT hSA i ∈ w := hsub ⟨i, rfl⟩
    have hne : (⟨eigVec T hT hSA i, hmem⟩ : w) ≠ v := fun h ↦ hv ⟨i, congrArg Subtype.val h⟩
    have h0 := (orthonormal_iff_ite.mp bw.orthonormal ⟨eigVec T hT hSA i, hmem⟩ v).trans
      (ite_eq_right hne)
    simpa [hbw] using h0

end Deflation

/-! ### Section 3: Functional calculus, positive square root, Courant–Fischer, and Weyl -/

section FunctionalCalculusAndVariational

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

lemma memℓp_diagMul {T : H →L[𝕜] H} {hT : IsCompactOperator T} {hSA : IsSelfAdjoint T}
    (φ : ℝ → 𝕜) {M : ℝ} (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M)
    (f : lp (fun _ : eigIdx T hT hSA ↦ 𝕜) 2) :
    Memℓp (fun i ↦ φ (eigVal T hT hSA i) * f.1 i) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (((memℓp_gen_iff h2).mp f.2).mul_left (M ^ (2 : ℝ≥0∞).toReal))
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hbd i) h2.le) (by positivity)

/-- Bounded diagonal multiplier on `ℓ²(eigIdx, 𝕜)` associated to `φ : ℝ → 𝕜`. -/
def diagMultiplier {T : H →L[𝕜] H} (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M) :
    lp (fun _ : eigIdx T hT hSA ↦ 𝕜) 2 →L[𝕜] lp (fun _ : eigIdx T hT hSA ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ φ (eigVal T hT hSA i) * f.1 i, memℓp_diagMul φ hbd f⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun c f ↦ lp.ext (funext fun i ↦ by
        change φ (eigVal T hT hSA i) * (c * f.1 i) = c * (φ (eigVal T hT hSA i) * f.1 i); ring) }
    M fun f ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : eigIdx T hT hSA ↦ 𝕜) 2 :=
        ⟨fun i ↦ φ (eigVal T hT hSA i) * f.1 i, memℓp_diagMul φ hbd f⟩
      have hsq : ‖g‖ ^ (2 : ℝ) ≤ (M * ‖f‖) ^ (2 : ℝ) := by
        have hsum_g : Summable (fun i ↦ ‖g.1 i‖ ^ (2 : ℝ)) := by
          simpa [h2eq] using (memℓp_gen_iff h2).mp g.2
        have hsum_f : Summable (fun i ↦ ‖f.1 i‖ ^ (2 : ℝ)) := by
          simpa [h2eq] using (memℓp_gen_iff h2).mp f.2
        rw [Real.mul_rpow hM (norm_nonneg f), ← h2eq, lp.norm_rpow_eq_tsum h2 g,
          lp.norm_rpow_eq_tsum h2 f, h2eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum_g (hsum_f.mul_left (M ^ (2 : ℝ)))
        change ‖φ (eigVal T hT hSA i) * f.1 i‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖f.1 i‖ ^ (2 : ℝ)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hbd i) (by norm_num))
          (by positivity)
      have hle : ‖g‖ ≤ M * ‖f‖ := by
        have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        simpa only [← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_mul (mul_nonneg hM (norm_nonneg f)),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] using this
      exact hle

/-- **Spectral Functional Calculus** `φ(T) x := ∑' i, φ(μ_i) ⟪e_i, x⟫ e_i` for any bounded
function `φ : ℝ → 𝕜` on the nonzero eigenvalues of `T`. -/
def spectralFunc (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M) :
    H →L[𝕜] H :=
  (eigSpan T hT hSA).subtypeL.comp <|
    (eigHilbertBasis T hT hSA).repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
      (diagMultiplier hT hSA φ hM hbd).comp <|
        (eigHilbertBasis T hT hSA).repr.toLinearIsometry.toContinuousLinearMap.comp
          (eigSpan T hT hSA).orthogonalProjectionOnto

lemma spectralFunc_norm_le (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M) :
    ‖spectralFunc T hT hSA φ hM hbd‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  set W := eigSpan T hT hSA
  set b := eigHilbertBasis T hT hSA
  have hmul : ‖diagMultiplier hT hSA φ hM hbd‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM _
  calc ‖spectralFunc T hT hSA φ hM hbd x‖
      = ‖diagMultiplier hT hSA φ hM hbd (b.repr (W.orthogonalProjectionOnto x))‖ :=
        b.repr.symm.norm_map _
    _ ≤ M * ‖b.repr (W.orthogonalProjectionOnto x)‖ :=
        ((diagMultiplier hT hSA φ hM hbd).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
    _ = M * ‖W.orthogonalProjectionOnto x‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_left (W.norm_orthogonalProjectionOnto_apply_le x) hM

lemma hasSum_spectralFunc (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M)
    (x : H) :
    HasSum (fun i : eigIdx T hT hSA ↦
      (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i)
      (spectralFunc T hT hSA φ hM hbd x) := by
  set W := eigSpan T hT hSA
  set b := eigHilbertBasis T hT hSA
  set f := diagMultiplier hT hSA φ hM hbd (b.repr (W.orthogonalProjectionOnto x))
  refine ((b.hasSum_repr_symm f).map W.subtypeL W.subtypeL.continuous).congr_fun fun i ↦ ?_
  change (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i =
    (φ (eigVal T hT hSA i) * b.repr (W.orthogonalProjectionOnto x) i) • (b i : H)
  rw [b.repr_apply_apply, eigSpan_inner_proj, eigHilbertBasis_apply_coe]

lemma spectralFunc_mul (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ ψ : ℝ → 𝕜) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hbd₁ : ∀ i, ‖φ (eigVal T hT hSA i)‖ ≤ M₁)
    (hbd₂ : ∀ i, ‖ψ (eigVal T hT hSA i)‖ ≤ M₂) :
    spectralFunc T hT hSA (fun t ↦ φ t * ψ t) (mul_nonneg hM₁ hM₂)
        (fun i ↦ by rw [norm_mul]; exact mul_le_mul (hbd₁ i) (hbd₂ i) (norm_nonneg _) hM₁) =
      spectralFunc T hT hSA φ hM₁ hbd₁ * spectralFunc T hT hSA ψ hM₂ hbd₂ := by
  ext x
  set W := eigSpan T hT hSA
  set b := eigHilbertBasis T hT hSA
  set y : W := b.repr.symm
    (diagMultiplier hT hSA ψ hM₂ hbd₂ (b.repr (W.orthogonalProjectionOnto x)))
  have hproj : W.orthogonalProjectionOnto y.1 = y :=
    W.orthogonalProjectionOnto_mem_subspace_eq_self y
  have hbd_mul : ∀ i, ‖φ (eigVal T hT hSA i) * ψ (eigVal T hT hSA i)‖ ≤ M₁ * M₂ := fun i ↦ by
    rw [norm_mul]; exact mul_le_mul (hbd₁ i) (hbd₂ i) (norm_nonneg _) hM₁
  change (b.repr.symm (diagMultiplier hT hSA (fun t ↦ φ t * ψ t) (mul_nonneg hM₁ hM₂) hbd_mul
      (b.repr (W.orthogonalProjectionOnto x))) : H) =
    (b.repr.symm (diagMultiplier hT hSA φ hM₁ hbd₁ (b.repr (W.orthogonalProjectionOnto y.1))) : H)
  rw [hproj]
  dsimp only [y]
  rw [LinearIsometryEquiv.apply_symm_apply]
  congr 1; congr 1
  exact lp.ext (funext fun i ↦ by
    change φ (eigVal T hT hSA i) * ψ (eigVal T hT hSA i) * _ =
      φ (eigVal T hT hSA i) * (ψ (eigVal T hT hSA i) * _); ring)

lemma spectralFunc_id (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    spectralFunc T hT hSA (fun t : ℝ ↦ (t : 𝕜)) (norm_nonneg T)
      (fun i ↦ by
        rw [RCLike.norm_ofReal]
        exact abs_eigenvalue_le_norm
          (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this)
          (eigVec_eigen T hT hSA i)) = T := by
  ext x
  exact (hasSum_spectralFunc T hT hSA _ _ _ x).unique (hasSum_eigVec_spectral T hT hSA x)

lemma isSelfAdjoint_spectralFunc_of_real (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (φ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ i, ‖(φ (eigVal T hT hSA i) : 𝕜)‖ ≤ M) :
    IsSelfAdjoint (spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  set S := spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd
  have h1 : HasSum (fun i : eigIdx T hT hSA ↦
      inner 𝕜 (((φ (eigVal T hT hSA i) : 𝕜) * inner 𝕜 (eigVec T hT hSA i) x) •
        eigVec T hT hSA i) y) (inner 𝕜 (S x) y) := by
    have h0 := (hasSum_spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x).map
      (innerSL 𝕜 y) (innerSL 𝕜 y).continuous
    have hc := h0.map (starRingEnd 𝕜) RCLike.continuous_conj
    change HasSum _ (starRingEnd 𝕜 (inner 𝕜 y (S x))) at hc
    rw [inner_conj_symm] at hc
    exact hc.congr_fun fun i ↦ by
      change inner 𝕜 _ y = starRingEnd 𝕜 (inner 𝕜 y _)
      exact (inner_conj_symm _ _).symm
  have h2 := (hasSum_spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd y).map
    (innerSL 𝕜 x) (innerSL 𝕜 x).continuous
  refine h1.unique (h2.congr_fun fun i ↦ ?_)
  change inner 𝕜 (((φ (eigVal T hT hSA i) : 𝕜) * inner 𝕜 (eigVec T hT hSA i) x) •
      eigVec T hT hSA i) y =
    inner 𝕜 x (((φ (eigVal T hT hSA i) : 𝕜) * inner 𝕜 (eigVec T hT hSA i) y) •
      eigVec T hT hSA i)
  rw [inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  ring

lemma sqrt_eigVal_le_norm {T : H →L[𝕜] H} (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (i : eigIdx T hT hSA) : ‖(Real.sqrt (eigVal T hT hSA i) : 𝕜)‖ ≤ Real.sqrt ‖T‖ := by
  rw [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans
    (abs_eigenvalue_le_norm
      (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this)
      (eigVec_eigen T hT hSA i)))

/-- **Positive Square Root `T^{1/2}`** of a positive compact self-adjoint operator `T`. -/
def spectralSqrt (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    H →L[𝕜] H :=
  spectralFunc T hT hSA (fun t ↦ (Real.sqrt t : 𝕜)) (Real.sqrt_nonneg ‖T‖)
    (sqrt_eigVal_le_norm hT hSA)

/-- `spectralSqrt T` is self-adjoint, positive, and satisfies `S * S = T`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Positive square root via spectral theorem)"
  (relation := adapted)]
theorem spectralSqrt_spec (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) :
    let S := spectralSqrt T hT hSA
    IsSelfAdjoint S ∧
      (∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (S x) x)) ∧
      S * S = T := by
  refine ⟨isSelfAdjoint_spectralFunc_of_real T hT hSA Real.sqrt _ _, fun x ↦ ?_, ?_⟩
  · have hsum : HasSum (fun i : eigIdx T hT hSA ↦
        RCLike.re (inner 𝕜 x (((Real.sqrt (eigVal T hT hSA i) : 𝕜) *
          inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i)))
        (RCLike.re (inner 𝕜 (spectralSqrt T hT hSA x) x)) := by
      have h0 := (hasSum_spectralFunc T hT hSA (fun t ↦ (Real.sqrt t : 𝕜))
        (Real.sqrt_nonneg ‖T‖) (sqrt_eigVal_le_norm hT hSA) x).map
        (innerSL 𝕜 x) (innerSL 𝕜 x).continuous
      have h1 := h0.map RCLike.reCLM RCLike.reCLM.continuous
      rw [show RCLike.re (inner 𝕜 (spectralSqrt T hT hSA x) x) =
          RCLike.re (inner 𝕜 x (spectralSqrt T hT hSA x)) by rw [inner_re_symm]]
      exact h1
    refine hsum.nonneg fun i ↦ ?_
    rw [inner_smul_right, mul_assoc,
      show inner 𝕜 (eigVec T hT hSA i) x * inner 𝕜 x (eigVec T hT hSA i) =
        ((‖inner 𝕜 x (eigVec T hT hSA i)‖ ^ 2 : ℝ) : 𝕜) by
        rw [← inner_conj_symm x (eigVec T hT hSA i)]
        simpa [RCLike.ofReal_pow] using RCLike.conj_mul (inner 𝕜 x (eigVec T hT hSA i))]
    rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
    positivity
  · have hmul := (spectralFunc_mul T hT hSA
      (fun t ↦ (Real.sqrt t : 𝕜)) (fun t ↦ (Real.sqrt t : 𝕜))
      (Real.sqrt_nonneg ‖T‖) (Real.sqrt_nonneg ‖T‖)
      (sqrt_eigVal_le_norm hT hSA) (sqrt_eigVal_le_norm hT hSA)).symm
    rw [show spectralSqrt T hT hSA * spectralSqrt T hT hSA = _ from hmul]
    ext x
    refine (hasSum_spectralFunc T hT hSA
      (fun t ↦ (Real.sqrt t : 𝕜) * (Real.sqrt t : 𝕜)) _ _ x).unique
      ((hasSum_eigVec_spectral T hT hSA x).congr_fun fun i ↦ ?_)
    have hsq : (Real.sqrt (eigVal T hT hSA i) : 𝕜) * (Real.sqrt (eigVal T hT hSA i) : 𝕜) =
        (eigVal T hT hSA i : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (eigVal_nonneg_of_pos T hT hSA hpos i)]
    rw [hsq]

/-- Supremum of the quadratic form `re ⟪T x, x⟫` on the closed unit ball of `Sᗮ`. -/
def maxRayleigh (T : H →L[𝕜] H) (S : Submodule 𝕜 H) : ℝ :=
  ⨆ x : {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1}, RCLike.re (inner 𝕜 (T x.1) x.1)

omit [CompleteSpace H] in
private lemma maxRayleigh_bddAbove (T : H →L[𝕜] H) (S : Submodule 𝕜 H) :
    BddAbove (range fun x : {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} ↦ RCLike.re (inner 𝕜 (T x.1) x.1)) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨⟨x, _, hx1⟩, rfl⟩
  calc RCLike.re (inner 𝕜 (T x) x) ≤ ‖inner 𝕜 (T x) x‖ := RCLike.re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ ≤ ‖T‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg T)) hx1
        (norm_nonneg x) (by positivity)
    _ = ‖T‖ := by ring

omit [CompleteSpace H] in
private lemma maxRayleigh_nonneg (T : H →L[𝕜] H) (S : Submodule 𝕜 H) :
    0 ≤ maxRayleigh T S :=
  le_ciSup_of_le (maxRayleigh_bddAbove T S) ⟨0, Sᗮ.zero_mem, by simp⟩ (by simp)

/-- **Courant–Fischer Max-Min Theorem**: for any positive compact self-adjoint operator `T`
on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) and any `k : ℕ` with a finite-dimensional
`k`-dimensional subspace of `H`, the `k`-th eigenvalue equals
`⨅ (S : {S // FiniteDimensional 𝕜 S ∧ finrank 𝕜 S = k}), maxRayleigh T S.1`.
Adapts [brezis2011], §6.3, and [evans2010], §6.5.
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Min-max characterization)" (relation := adapted)]
theorem courant_fischer_max_min (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) {k : ℕ}
    (hk : ∃ S : Submodule 𝕜 H, FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k) :
    eigValSeq T hT hSA k =
      ⨅ S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k},
        maxRayleigh T S.1 := by
  have hbdd_inf : BddBelow (range fun
      S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} ↦
      maxRayleigh T S.1) := ⟨0, by rintro _ ⟨S, rfl⟩; exact maxRayleigh_nonneg T S.1⟩
  have : Nonempty {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} :=
    let ⟨S, hS⟩ := hk; ⟨⟨S, hS⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun S ↦ ?_
    cases hd : deflationSeq T hT hSA k with
    | none => simpa [eigValSeq, hd] using maxRayleigh_nonneg T S.1
    | some _ =>
      have hsome_le : ∀ j ≤ k, (deflationSeq T hT hSA j).isSome := fun j hj ↦
        deflationSeq_isSome_of_le T hT hSA hj (by simp [hd])
      let v : Fin (k + 1) → H := fun j ↦
        eigVec T hT hSA ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
      have hv_orth : Orthonormal 𝕜 v := by
        refine orthonormal_iff_ite.mpr fun i j ↦ ?_
        have h := orthonormal_iff_ite.mp (eigVec_orthonormal T hT hSA)
          ⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩
          ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
        by_cases hij : i = j
        · subst hij; simpa [v] using h
        · have hne : (⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩ : eigIdx T hT hSA) ≠
              ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩ := fun heq ↦
            hij (Fin.ext (congrArg Subtype.val heq))
          simpa [v, hij, hne] using h
      set W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range v)
      have hW_fin : Module.finrank 𝕜 W = k + 1 := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      have : FiniteDimensional 𝕜 S.1 := S.2.1
      have : FiniteDimensional 𝕜 W := Module.finite_of_finrank_pos (by omega)
      have : CompleteSpace S.1 := FiniteDimensional.complete 𝕜 S.1
      let proj : W →ₗ[𝕜] S.1 := (S.1.orthogonalProjectionOnto.toLinearMap).comp W.subtype
      have hker_nt : LinearMap.ker proj ≠ ⊥ := fun hbot ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker proj
        have hrg : Module.finrank 𝕜 (LinearMap.range proj) ≤ k :=
          (Submodule.finrank_le (LinearMap.range proj)).trans_eq S.2.2
        rw [hbot, finrank_bot, add_zero, hW_fin] at hrn
        omega
      obtain ⟨⟨x, hxW⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
      have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set y : H := ((‖x‖ : ℝ)⁻¹ : 𝕜) • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hy_orth : y ∈ S.1ᗮ := S.1ᗮ.smul_mem _
        ((S.1.orthogonalProjectionOnto_eq_zero_iff).mp (by simpa [proj] using hx_ker))
      have hyW : y ∈ W := W.smul_mem _ hxW
      have hray : eigValSeq T hT hSA k ≤ RCLike.re (inner 𝕜 (T y) y) := by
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
                have hvv : inner 𝕜 (v j) (v l) = 0 :=
                  (orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)
                simp [hvv]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hsimp, map_sum, RCLike.ofReal_re]
          rw [inner_self_eq_norm_sq_to_K, hy_norm] at hyy
          simpa using hyy.symm
        have hTy : T y = ∑ j : Fin (k + 1),
            (c j * (eigValSeq T hT hSA j.1 : 𝕜)) • v j := by
          rw [← hc, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, show T (v j) = (eigValSeq T hT hSA j.1 : 𝕜) • v j by
            dsimp [v]; rw [eigVec_eigen, ← eigValSeq_eq_eigVal], smul_smul]
        have hinner_eq : RCLike.re (inner 𝕜 (T y) y) =
            ∑ j : Fin (k + 1), eigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 := by
          rw [hTy, ← hc, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right]
          have hsimp : ∀ j : Fin (k + 1),
              ∑ l : Fin (k + 1),
                starRingEnd 𝕜 (c j * (eigValSeq T hT hSA j.1 : 𝕜)) *
                  (c l * inner 𝕜 (v j) (v l)) =
              ((eigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := fun j ↦ by
            rw [Finset.sum_eq_single j]
            · have hvv : inner 𝕜 (v j) (v j) = 1 := by
                rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
              rw [hvv, mul_one, map_mul, RCLike.conj_ofReal]
              calc starRingEnd 𝕜 (c j) * (eigValSeq T hT hSA j.1 : 𝕜) * c j
                  = (eigValSeq T hT hSA j.1 : 𝕜) * (starRingEnd 𝕜 (c j) * c j) := by ring
                _ = ((eigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := by
                    rw [RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
            · intro l _ hlj
              have hvv : inner 𝕜 (v j) (v l) = 0 :=
                (orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)
              simp [hvv]
            · intro h; exact absurd (Finset.mem_univ j) h
          simp_rw [hsimp, map_sum, RCLike.ofReal_re]
        rw [hinner_eq]
        calc eigValSeq T hT hSA k
            = eigValSeq T hT hSA k * ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by rw [hnorm_sum, mul_one]
          _ = ∑ j : Fin (k + 1), eigValSeq T hT hSA k * ‖c j‖ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ j : Fin (k + 1), eigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                (eigValSeq_antitone_of_pos T hT hSA hpos (Nat.lt_succ_iff.mp j.2)) (sq_nonneg _)
      exact hray.trans (le_ciSup (maxRayleigh_bddAbove T S.1) ⟨y, hy_orth, hy_norm.le⟩)
  · have hfin_choice : ∃ S : Submodule 𝕜 H,
        FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k ∧
        Sᗮ ≤ listOrth (𝕜 := 𝕜) (histList T hT hSA k) := by
      set L := histList T hT hSA k
      set S₀ : Submodule 𝕜 H := Submodule.span 𝕜 {v : H | ∃ p ∈ L, p.1 = v}
      let g : Fin L.length → H := fun j ↦ (L[j.1]).1
      have hsub : S₀ ≤ Submodule.span 𝕜 (Set.range g) :=
        Submodule.span_le.mpr fun _ ⟨p, hp, hpe⟩ ↦ by
          obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp
          exact Submodule.subset_span ⟨⟨j, hj⟩, by simp [g, hjp, hpe]⟩
      have hRg_fin : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range g)) :=
        Module.Finite.span_of_finite 𝕜 (Set.finite_range g)
      have hS₀_fin : FiniteDimensional 𝕜 S₀ := Submodule.finiteDimensional_of_le hsub
      have hS₀_le : Module.finrank 𝕜 S₀ ≤ k := by
        have hlen : L.length ≤ k := histList_len_le T hT hSA k
        exact (Submodule.finrank_mono hsub).trans
          ((finrank_range_le_card g).trans (by rwa [Fintype.card_fin]))
      obtain ⟨S₁, hS₁_fd, hS₁⟩ := hk
      have hstep : ∀ d : ℕ, ∀ U : Submodule 𝕜 H, FiniteDimensional 𝕜 U →
          Module.finrank 𝕜 U + d = k →
          ∃ S : Submodule 𝕜 H, U ≤ S ∧ FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k := by
        intro d
        induction d with
        | zero => intro U hUfin hU; exact ⟨U, le_rfl, hUfin, by omega⟩
        | succ d ih =>
          intro U hUfin hU
          have hne_top : U ≠ ⊤ := fun htop ↦ by
            have : FiniteDimensional 𝕜 H :=
              Module.Finite.equiv (LinearEquiv.ofTop U htop)
            have h1 : Module.finrank 𝕜 H = Module.finrank 𝕜 U := by rw [htop, finrank_top]
            have h2 : Module.finrank 𝕜 S₁ ≤ Module.finrank 𝕜 H := Submodule.finrank_le S₁
            omega
          obtain ⟨y, hy⟩ : ∃ y : H, y ∉ U := by
            by_contra h; push Not at h; exact hne_top (eq_top_iff.mpr fun y _ ↦ h y)
          let U' : Submodule 𝕜 H := U ⊔ (𝕜 ∙ y)
          have hU'_fin_inst : FiniteDimensional 𝕜 U' := inferInstance
          have hU'_fin : Module.finrank 𝕜 U' = Module.finrank 𝕜 U + 1 := by
            have hdisj : U ⊓ (𝕜 ∙ y) = ⊥ := eq_bot_iff.mpr fun z ⟨hzU, hzY⟩ ↦ by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzY
              by_cases hc : c = 0
              · simp [hc]
              · exfalso; exact hy (by
                  have := U.smul_mem c⁻¹ hzU
                  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (𝕜 ∙ y)
            have hy_ne : y ≠ 0 := fun hy0 ↦ hy (hy0.symm ▸ U.zero_mem)
            rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hy_ne] at hsup
            exact hsup
          obtain ⟨S, hUS, hSfd, hSfin⟩ := ih U' hU'_fin_inst (by omega)
          exact ⟨S, le_sup_left.trans hUS, hSfd, hSfin⟩
      obtain ⟨S, hS₀S, hSfd, hSfin⟩ := hstep (k - Module.finrank 𝕜 S₀) S₀ hS₀_fin (by omega)
      exact ⟨S, hSfd, hSfin, Submodule.orthogonal_le hS₀S⟩
    obtain ⟨S, hSfd, hSfin, hSorth⟩ := hfin_choice
    refine ciInf_le_of_le hbdd_inf ⟨S, hSfd, hSfin⟩ ?_
    have : Nonempty {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} := ⟨⟨0, Sᗮ.zero_mem, by simp⟩⟩
    refine ciSup_le fun ⟨x, hxS, hx1⟩ ↦ ?_
    have hnorm_res := (restrictCLM T _ (histList_inv T hT hSA k)).le_opNorm ⟨x, hSorth hxS⟩
    have hle : RCLike.re (inner 𝕜 (T x) x) ≤ |eigValSeq T hT hSA k| := by
      rw [eigValSeq_abs_eq_norm_restrict]
      calc RCLike.re (inner 𝕜 (T x) x)
          ≤ ‖inner 𝕜 (T x) x‖ := RCLike.re_le_norm _
        _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖restrictCLM T _ (histList_inv T hT hSA k)‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hnorm_res (norm_nonneg x)
        _ ≤ ‖restrictCLM T _ (histList_inv T hT hSA k)‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)) hx1 (norm_nonneg x)
              (by positivity)
        _ = ‖restrictCLM T _ (histList_inv T hT hSA k)‖ := by ring
    rwa [abs_of_nonneg (eigValSeq_nonneg_of_pos T hT hSA hpos k)] at hle

/-- **Weyl Eigenvalue Perturbation Inequality**: for any two positive compact self-adjoint
operators `T, S` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) and ANY `k : ℕ`,
`|eigValSeq T k - eigValSeq S k| ≤ ‖T - S‖`.
Adapts the variational perturbation inequality ([brezis2011], Ch. 6; [evans2010], §6.5).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Eigenvalue stability)" (relation := adapted)]
theorem weyl_eigenvalue_diff_le (T S : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hSA_T : IsSelfAdjoint T)
    (hpos_T : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x))
    (hS : IsCompactOperator S) (hSA_S : IsSelfAdjoint S)
    (hpos_S : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (S x) x))
    (k : ℕ) :
    |eigValSeq T hT hSA_T k - eigValSeq S hS hSA_S k| ≤ ‖T - S‖ := by
  have honeside : ∀ (A B : H →L[𝕜] H) (hA : IsCompactOperator A) (hSA_A : IsSelfAdjoint A)
      (hpos_A : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (A x) x))
      (hB : IsCompactOperator B) (hSA_B : IsSelfAdjoint B)
      (hpos_B : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (B x) x)),
      eigValSeq A hA hSA_A k - eigValSeq B hB hSA_B k ≤ ‖A - B‖ := by
    intro A B hA hSA_A hpos_A hB hSA_B hpos_B
    by_cases hk : ∃ U : Submodule 𝕜 H, FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k
    · rw [courant_fischer_max_min A hA hSA_A hpos_A hk,
        courant_fischer_max_min B hB hSA_B hpos_B hk]
      have : Nonempty {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k} :=
        let ⟨U, hU⟩ := hk; ⟨⟨U, hU⟩⟩
      have hbddA : BddBelow (range fun
          U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k} ↦
          maxRayleigh A U.1) := ⟨0, by rintro _ ⟨U, rfl⟩; exact maxRayleigh_nonneg A U.1⟩
      have hpt : ∀ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
          maxRayleigh A U.1 ≤ maxRayleigh B U.1 + ‖A - B‖ := fun U ↦ by
        have : Nonempty {x : H // x ∈ U.1ᗮ ∧ ‖x‖ ≤ 1} := ⟨⟨0, U.1ᗮ.zero_mem, by simp⟩⟩
        refine ciSup_le fun ⟨x, hxU, hx1⟩ ↦ ?_
        have hdiff : RCLike.re (inner 𝕜 (A x) x) - RCLike.re (inner 𝕜 (B x) x) ≤ ‖A - B‖ := by
          rw [← map_sub, ← inner_sub_left]
          calc RCLike.re (inner 𝕜 ((A - B) x) x)
              ≤ ‖inner 𝕜 ((A - B) x) x‖ := RCLike.re_le_norm _
            _ ≤ ‖(A - B) x‖ * ‖x‖ := norm_inner_le_norm _ _
            _ ≤ (‖A - B‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right ((A - B).le_opNorm x)
                (norm_nonneg x)
            _ ≤ ‖A - B‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _))
                hx1 (norm_nonneg x) (by positivity)
            _ = ‖A - B‖ := by ring
        have hB_le : RCLike.re (inner 𝕜 (B x) x) ≤ maxRayleigh B U.1 :=
          le_ciSup (maxRayleigh_bddAbove B U.1) ⟨x, hxU, hx1⟩
        linarith
      have hsub : (⨅ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
            maxRayleigh A U.1) - ‖A - B‖ ≤
          ⨅ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
            maxRayleigh B U.1 :=
        le_ciInf fun U ↦ by linarith [ciInf_le hbddA U, hpt U]
      linarith
    · have hzero : ∀ (C : H →L[𝕜] H) (hC : IsCompactOperator C) (hSA_C : IsSelfAdjoint C),
          eigValSeq C hC hSA_C k = 0 := fun C hC hSA_C ↦ by
        cases hd : deflationSeq C hC hSA_C k with
        | none => simp [eigValSeq, hd]
        | some _ =>
          exfalso; apply hk
          have hsome_le : ∀ j < k, (deflationSeq C hC hSA_C j).isSome := fun j hj ↦
            deflationSeq_isSome_of_le C hC hSA_C hj.le (by simp [hd])
          let v : Fin k → H := fun j ↦ eigVec C hC hSA_C ⟨j.1, hsome_le j.1 j.2⟩
          have hv_orth : Orthonormal 𝕜 v := by
            refine orthonormal_iff_ite.mpr fun i j ↦ ?_
            have h := orthonormal_iff_ite.mp (eigVec_orthonormal C hC hSA_C)
              ⟨i.1, hsome_le i.1 i.2⟩ ⟨j.1, hsome_le j.1 j.2⟩
            by_cases hij : i = j
            · subst hij; simpa [v] using h
            · have hne : (⟨i.1, hsome_le i.1 i.2⟩ : eigIdx C hC hSA_C) ≠
                  ⟨j.1, hsome_le j.1 j.2⟩ := fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))
              simpa [v, hij, hne] using h
          exact ⟨Submodule.span 𝕜 (Set.range v),
            Module.Finite.span_of_finite 𝕜 (Set.finite_range v),
            by rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]⟩
      rw [hzero A hA hSA_A, hzero B hB hSA_B, sub_self]
      exact norm_nonneg _
  exact abs_le.mpr
    ⟨by
        have h := honeside S T hS hSA_S hpos_S hT hSA_T hpos_T
        rw [norm_sub_rev] at h; linarith,
      honeside T S hT hSA_T hpos_T hS hSA_S hpos_S⟩

end FunctionalCalculusAndVariational

/-! ### Section 4: General (Indefinite) Compact Self-Adjoint Courant–Fischer and Weyl -/

section GeneralCourantFischerAndWeyl

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isCompactOperator_rankOne (v w : H) :
    IsCompactOperator ((innerSL 𝕜 v).smulRight w) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).mpr ?_
  let S : Submodule 𝕜 H := 𝕜 ∙ w
  have : FiniteDimensional 𝕜 S := Module.Finite.span_of_finite 𝕜 (Set.finite_singleton w)
  have : ProperSpace S := FiniteDimensional.proper 𝕜 S
  have hK : IsCompact (closedBall (0 : H) (‖v‖ * ‖w‖) ∩ (S : Set H)) := by
    have heq : closedBall (0 : H) (‖v‖ * ‖w‖) ∩ (S : Set H) =
        ((↑) : S → H) '' closedBall (0 : S) (‖v‖ * ‖w‖) := by
      ext y; constructor
      · rintro ⟨hy, hyS⟩
        exact ⟨⟨y, hyS⟩, by simpa [mem_closedBall, dist_zero_right] using hy, rfl⟩
      · rintro ⟨⟨y, hyS⟩, hy, rfl⟩
        exact ⟨by simpa [mem_closedBall, dist_zero_right] using hy, hyS⟩
    rw [heq]
    exact (isCompact_closedBall (0 : S) (‖v‖ * ‖w‖)).image continuous_subtype_val
  have hsub : ((innerSL 𝕜 v).smulRight w) '' closedBall 0 1 ⊆
      closedBall (0 : H) (‖v‖ * ‖w‖) ∩ (S : Set H) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    refine ⟨?_, Submodule.smul_mem S _ (Submodule.mem_span_singleton_self w)⟩
    rw [mem_closedBall, dist_zero_right, ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖innerSL 𝕜 v x‖ * ‖w‖
        ≤ (‖v‖ * ‖x‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg w)
      _ ≤ (‖v‖ * 1) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx1 (norm_nonneg v)) (norm_nonneg w)
      _ = ‖v‖ * ‖w‖ := by ring
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_closedBall.inter S.closed_of_finiteDimensional))

private def truncOp (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) (n : ℕ) : H →L[𝕜] H :=
  ∑ j ∈ Finset.range n,
    match deflationSeq T hT hSA j with
    | none => 0
    | some p => φ p.2 • (innerSL 𝕜 p.1).smulRight p.1

private lemma isCompactOperator_truncOp (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (φ : ℝ → 𝕜) (n : ℕ) :
    IsCompactOperator (truncOp T hT hSA φ n) := by
  induction n with
  | zero =>
    simpa [truncOp] using (isCompactOperator_zero : IsCompactOperator (0 : H →L[𝕜] H))
  | succ n ih =>
    have heq : truncOp T hT hSA φ (n + 1) = truncOp T hT hSA φ n +
        match deflationSeq T hT hSA n with
        | none => 0
        | some p => φ p.2 • (innerSL 𝕜 p.1).smulRight p.1 := by
      simp [truncOp, Finset.sum_range_succ]
    rw [heq]
    refine ih.add ?_
    cases deflationSeq T hT hSA n with
    | none => exact isCompactOperator_zero
    | some p => exact (isCompactOperator_rankOne p.1 p.1).smul (φ p.2)

private lemma hasSum_truncOp (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) (n : ℕ) (x : H) :
    HasSum (fun i : eigIdx T hT hSA ↦
      if i.1 < n then
        (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i
      else 0) (truncOp T hT hSA φ n x) := by
  let F : Finset (eigIdx T hT hSA) :=
    (Finset.range n).biUnion fun j ↦
      if hj : (deflationSeq T hT hSA j).isSome then {⟨j, hj⟩} else ∅
  have hmemF : ∀ i : eigIdx T hT hSA, i ∈ F ↔ i.1 < n := fun i ↦ by
    simp only [F, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hji⟩
      split_ifs at hji with hjs
      · rw [Finset.mem_singleton.mp hji]; exact hj
      · simp at hji
    · intro hi
      exact ⟨i.1, hi, by simp [i.2]⟩
  have hsum_eq : ∑ i ∈ F,
      (if i.1 < n then
        (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i
      else 0) = truncOp T hT hSA φ n x := by
    have heq_f : ∀ i ∈ F,
        (if i.1 < n then
          (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i
        else 0) =
        (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i :=
      fun i hi ↦ ite_eq_left ((hmemF i).mp hi)
    rw [Finset.sum_congr rfl heq_f]
    have hbi : ∑ i ∈ F,
        (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i =
      ∑ j ∈ Finset.range n,
        ∑ i ∈ (if hj : (deflationSeq T hT hSA j).isSome then {⟨j, hj⟩} else ∅),
          (φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i := by
      refine Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ ?_
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
      dsimp only at hi1 hi2
      split_ifs at hi1 hi2 with h1 h2
      · have he1 : i.1 = j₁ := congrArg Subtype.val (Finset.mem_singleton.mp hi1)
        have he2 : i.1 = j₂ := congrArg Subtype.val (Finset.mem_singleton.mp hi2)
        exact hne (he1.symm.trans he2)
      · simp at hi2
      · simp at hi1
      · simp at hi1
    rw [hbi]
    simp only [truncOp, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : (deflationSeq T hT hSA j).isSome
    · rw [dite_eq_left hs, Finset.sum_singleton]
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
      have hvec : eigVec T hT hSA ⟨j, hs⟩ = p.1 := by simp [eigVec, hp]
      have hval : eigVal T hT hSA ⟨j, hs⟩ = p.2 := by simp [eigVal, hp]
      rw [hvec, hval, hp]
      simp [smul_smul]
    · have hn : deflationSeq T hT hSA j = none := Option.not_isSome_iff_eq_none.mp hs
      simp [hn]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right (mt (hmemF i).mpr hi)

private lemma isCompactOperator_spectralFunc_of_eigVal_le (T : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (φ : ℝ → 𝕜) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbd : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ M)
    (hlin : ∀ i : eigIdx T hT hSA, ‖φ (eigVal T hT hSA i)‖ ≤ C * |eigVal T hT hSA i|) :
    IsCompactOperator (spectralFunc T hT hSA φ hM hbd) := by
  have hnorm_le : ∀ n : ℕ,
      ‖spectralFunc T hT hSA φ hM hbd - truncOp T hT hSA φ n‖ ≤
        C * |eigValSeq T hT hSA n| := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    set W := eigSpan T hT hSA
    set b := eigHilbertBasis T hT hSA
    let r : ℕ → ℝ := fun k ↦ C * |eigValSeq T hT hSA k|
    have htail_bd : ∀ i : eigIdx T hT hSA, n ≤ i.1 → ‖φ (eigVal T hT hSA i)‖ ≤ r n :=
      fun i hi ↦ by
        have hsn : (deflationSeq T hT hSA n).isSome :=
          deflationSeq_isSome_of_le T hT hSA hi i.2
        calc ‖φ (eigVal T hT hSA i)‖
            ≤ C * |eigVal T hT hSA i| := hlin i
          _ ≤ C * |eigVal T hT hSA ⟨n, hsn⟩| :=
              mul_le_mul_of_nonneg_left (eigVal_abs_antitone T hT hSA hi) hC
          _ = C * |eigValSeq T hT hSA n| := by rw [eigValSeq_eq_eigVal T hT hSA ⟨n, hsn⟩]
    let f_tail : eigIdx T hT hSA → 𝕜 := fun i ↦
      if n ≤ i.1 then φ (eigVal T hT hSA i) * inner 𝕜 (eigVec T hT hSA i) x else 0
    have hmem_tail : Memℓp f_tail 2 := by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hbase := (memℓp_gen_iff h2).mp (b.repr (W.orthogonalProjectionOnto x)).2
      rw [memℓp_gen_iff h2]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
        (hbase.mul_left ((r n) ^ (2 : ℝ≥0∞).toReal))
      by_cases hi : n ≤ i.1
      · simp only [f_tail, ite_eq_left hi, norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        have hrepr : b.repr (W.orthogonalProjectionOnto x) i =
            inner 𝕜 (eigVec T hT hSA i) x := by
          rw [b.repr_apply_apply, eigSpan_inner_proj]
        rw [hrepr]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (htail_bd i hi) h2.le) (by positivity)
      · simp only [f_tail, ite_eq_right hi, norm_zero,
          Real.zero_rpow (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)]
        positivity
    let g_tail : lp (fun _ : eigIdx T hT hSA ↦ 𝕜) 2 := ⟨f_tail, hmem_tail⟩
    have hsum_diff : HasSum (fun i : eigIdx T hT hSA ↦ f_tail i • eigVec T hT hSA i)
        ((spectralFunc T hT hSA φ hM hbd - truncOp T hT hSA φ n) x) := by
      have h := (hasSum_spectralFunc T hT hSA φ hM hbd x).sub
        (hasSum_truncOp T hT hSA φ n x)
      refine h.congr_fun fun i ↦ ?_
      by_cases hi : n ≤ i.1
      · have hlt : ¬ i.1 < n := not_lt_of_ge hi
        simp [f_tail, hi, hlt]
      · have hlt : i.1 < n := lt_of_not_ge hi
        simp [f_tail, hi, hlt]
    have hsum_g : HasSum (fun i : eigIdx T hT hSA ↦ f_tail i • eigVec T hT hSA i)
        (b.repr.symm g_tail : H) :=
      ((b.hasSum_repr_symm g_tail).map W.subtypeL W.subtypeL.continuous).congr_fun fun i ↦ by
        change f_tail i • eigVec T hT hSA i = g_tail.1 i • (b i : H)
        rw [eigHilbertBasis_apply_coe]
    have heq : (spectralFunc T hT hSA φ hM hbd - truncOp T hT hSA φ n) x =
        (b.repr.symm g_tail : H) := hsum_diff.unique hsum_g
    rw [heq]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖g_tail‖ ^ (2 : ℝ) ≤ (r n * ‖b.repr (W.orthogonalProjectionOnto x)‖) ^ (2 : ℝ) := by
      have hsum_g2 : Summable (fun i ↦ ‖g_tail.1 i‖ ^ (2 : ℝ)) := by
        simpa [h2eq] using (memℓp_gen_iff h2).mp g_tail.2
      have hsum_p2 : Summable (fun i ↦ ‖b.repr (W.orthogonalProjectionOnto x) i‖ ^ (2 : ℝ)) := by
        simpa [h2eq] using (memℓp_gen_iff h2).mp (b.repr (W.orthogonalProjectionOnto x)).2
      rw [Real.mul_rpow (by positivity : 0 ≤ r n) (norm_nonneg _), ← h2eq,
        lp.norm_rpow_eq_tsum h2 g_tail,
        lp.norm_rpow_eq_tsum h2 (b.repr (W.orthogonalProjectionOnto x)), h2eq, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum_g2 (hsum_p2.mul_left ((r n) ^ (2 : ℝ)))
      by_cases hi : n ≤ i.1
      · change ‖f_tail i‖ ^ (2 : ℝ) ≤ _
        simp only [f_tail, ite_eq_left hi, norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        have hrepr : b.repr (W.orthogonalProjectionOnto x) i =
            inner 𝕜 (eigVec T hT hSA i) x := by
          rw [b.repr_apply_apply, eigSpan_inner_proj]
        rw [hrepr]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (htail_bd i hi) (by norm_num)) (by positivity)
      · change ‖f_tail i‖ ^ (2 : ℝ) ≤ _
        simp only [f_tail, ite_eq_right hi, norm_zero,
          Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        positivity
    have hgn : ‖g_tail‖ ≤ r n * ‖b.repr (W.orthogonalProjectionOnto x)‖ := by
      have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      simpa only [← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (mul_nonneg (by positivity : 0 ≤ r n) (norm_nonneg _)),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] using this
    calc ‖(b.repr.symm g_tail : H)‖
        = ‖g_tail‖ := b.repr.symm.norm_map _
      _ ≤ r n * ‖b.repr (W.orthogonalProjectionOnto x)‖ := hgn
      _ = r n * ‖W.orthogonalProjectionOnto x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ r n * ‖x‖ := mul_le_mul_of_nonneg_left (W.norm_orthogonalProjectionOnto_apply_le x)
          (by positivity)
  have htend_rhs : Tendsto (fun n : ℕ ↦ C * |eigValSeq T hT hSA n|) atTop (𝓝 0) := by
    simpa using (tendsto_eigValSeq_zero T hT hSA).abs.const_mul C
  have htend_op : Tendsto (truncOp T hT hSA φ) atTop (𝓝 (spectralFunc T hT hSA φ hM hbd)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_rhs
    rw [norm_sub_rev]
    exact hnorm_le n
  exact isCompactOperator_of_tendsto htend_op
    (Eventually.of_forall fun n ↦ isCompactOperator_truncOp T hT hSA φ n)

lemma posPart_eigVal_le_norm {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (i : eigIdx T hT hSA) :
    ‖((max (eigVal T hT hSA i) 0 : ℝ) : 𝕜)‖ ≤ ‖T‖ := by
  rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_eigenvalue_le_norm
    (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this)
    (eigVec_eigen T hT hSA i))) (norm_nonneg T)

lemma negPart_eigVal_le_norm {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (i : eigIdx T hT hSA) :
    ‖((max (-(eigVal T hT hSA i)) 0 : ℝ) : 𝕜)‖ ≤ ‖T‖ := by
  rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((neg_le_abs _).trans (abs_eigenvalue_le_norm
    (fun h ↦ by have := eigVec_norm T hT hSA i; simp [h] at this)
    (eigVec_eigen T hT hSA i))) (norm_nonneg T)

/-- **Positive Part `T⁺`** of a general compact self-adjoint operator `T` via spectral calculus. -/
def posPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) : H →L[𝕜] H :=
  spectralFunc T hT hSA (fun t ↦ ((max t 0 : ℝ) : 𝕜)) (norm_nonneg T)
    (posPart_eigVal_le_norm hT hSA)

/-- **Negative Part `T⁻`** of a general compact self-adjoint operator `T` via spectral calculus. -/
def negPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) : H →L[𝕜] H :=
  spectralFunc T hT hSA (fun t ↦ ((max (-t) 0 : ℝ) : 𝕜)) (norm_nonneg T)
    (negPart_eigVal_le_norm hT hSA)

lemma isSelfAdjoint_posPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    IsSelfAdjoint (posPart T hT hSA) :=
  isSelfAdjoint_spectralFunc_of_real T hT hSA (fun t ↦ max t 0) _ _

lemma isSelfAdjoint_negPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    IsSelfAdjoint (negPart T hT hSA) :=
  isSelfAdjoint_spectralFunc_of_real T hT hSA (fun t ↦ max (-t) 0) _ _

lemma isCompactOperator_posPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    IsCompactOperator (posPart T hT hSA) :=
  isCompactOperator_spectralFunc_of_eigVal_le T hT hSA _ (norm_nonneg T) zero_le_one _ fun i ↦ by
    rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (le_abs_self _) (abs_nonneg _)

lemma isCompactOperator_negPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    IsCompactOperator (negPart T hT hSA) :=
  isCompactOperator_spectralFunc_of_eigVal_le T hT hSA _ (norm_nonneg T) zero_le_one _ fun i ↦ by
    rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (neg_le_abs _) (abs_nonneg _)

private lemma spectralFunc_nonneg_of_nonneg (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ i : eigIdx T hT hSA, ‖(φ (eigVal T hT hSA i) : 𝕜)‖ ≤ M) (x : H) :
    0 ≤ RCLike.re (inner 𝕜 (spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x) x) := by
  have hsum : HasSum (fun i : eigIdx T hT hSA ↦
      RCLike.re (inner 𝕜 x (((φ (eigVal T hT hSA i) : 𝕜) *
        inner 𝕜 (eigVec T hT hSA i) x) • eigVec T hT hSA i)))
      (RCLike.re (inner 𝕜 (spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x) x)) := by
    have h0 := (hasSum_spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x).map
      (innerSL 𝕜 x) (innerSL 𝕜 x).continuous
    have h1 := h0.map RCLike.reCLM RCLike.reCLM.continuous
    rw [show RCLike.re (inner 𝕜 (spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x) x) =
        RCLike.re (inner 𝕜 x (spectralFunc T hT hSA (fun t ↦ (φ t : 𝕜)) hM hbd x))
        by rw [inner_re_symm]]
    exact h1
  refine hsum.nonneg fun i ↦ ?_
  rw [inner_smul_right, mul_assoc,
    show inner 𝕜 (eigVec T hT hSA i) x * inner 𝕜 x (eigVec T hT hSA i) =
      ((‖inner 𝕜 x (eigVec T hT hSA i)‖ ^ 2 : ℝ) : 𝕜) by
      rw [← inner_conj_symm x (eigVec T hT hSA i)]
      simpa [RCLike.ofReal_pow] using RCLike.conj_mul (inner 𝕜 x (eigVec T hT hSA i))]
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (hφ _) (sq_nonneg _)

lemma posPart_nonneg (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (x : H) :
    0 ≤ RCLike.re (inner 𝕜 (posPart T hT hSA x) x) :=
  spectralFunc_nonneg_of_nonneg T hT hSA (fun t ↦ max t 0) (fun _ ↦ le_max_right _ _) _ _ x

lemma negPart_nonneg (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (x : H) :
    0 ≤ RCLike.re (inner 𝕜 (negPart T hT hSA x) x) :=
  spectralFunc_nonneg_of_nonneg T hT hSA (fun t ↦ max (-t) 0) (fun _ ↦ le_max_right _ _) _ _ x

lemma posPart_sub_negPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    posPart T hT hSA - negPart T hT hSA = T := by
  ext x
  have h1 := hasSum_spectralFunc T hT hSA (fun t ↦ ((max t 0 : ℝ) : 𝕜)) (norm_nonneg T)
    (posPart_eigVal_le_norm hT hSA) x
  have h2 := hasSum_spectralFunc T hT hSA (fun t ↦ ((max (-t) 0 : ℝ) : 𝕜)) (norm_nonneg T)
    (negPart_eigVal_le_norm hT hSA) x
  refine (h1.sub h2).unique ((hasSum_eigVec_spectral T hT hSA x).congr_fun fun i ↦ ?_)
  rw [← sub_smul, ← sub_mul, ← RCLike.ofReal_sub]
  have heq : max (eigVal T hT hSA i) 0 - max (-(eigVal T hT hSA i)) 0 = eigVal T hT hSA i := by
    rcases le_total (eigVal T hT hSA i) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  rw [heq]

lemma negPart_mul_posPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    negPart T hT hSA * posPart T hT hSA = 0 := by
  rw [negPart, posPart, ← spectralFunc_mul]
  ext x
  exact (hasSum_spectralFunc T hT hSA _ _ _ x).unique
    (hasSum_zero.congr_fun fun i ↦ by
      have h0 : max (-(eigVal T hT hSA i)) 0 * max (eigVal T hT hSA i) 0 = 0 := by
        rcases le_total (eigVal T hT hSA i) 0 with h | h
        · rw [max_eq_right h, mul_zero]
        · rw [max_eq_right (by linarith), zero_mul]
      rw [← RCLike.ofReal_mul, h0, RCLike.ofReal_zero, zero_mul, zero_smul])

lemma re_inner_le_posPart (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (x : H) : RCLike.re (inner 𝕜 (T x) x) ≤ RCLike.re (inner 𝕜 (posPart T hT hSA x) x) := by
  have hsub : T x = posPart T hT hSA x - negPart T hT hSA x :=
    (congrFun (congrArg DFunLike.coe (posPart_sub_negPart T hT hSA)) x).symm
  rw [hsub, inner_sub_left, map_sub]
  linarith [negPart_nonneg T hT hSA x]

lemma posPart_eq_self_of_pos (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) :
    posPart T hT hSA = T := by
  ext x
  refine (hasSum_spectralFunc T hT hSA _ _ (posPart_eigVal_le_norm hT hSA) x).unique
    ((hasSum_eigVec_spectral T hT hSA x).congr_fun fun i ↦ ?_)
  rw [max_eq_left (eigVal_nonneg_of_pos T hT hSA hpos i)]

lemma eigVec_posPart_is_eigVec_T (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {v : H} {μ : ℝ} (hμ : 0 < μ)
    (hv : posPart T hT hSA v = (μ : 𝕜) • v) :
    T v = (μ : 𝕜) • v := by
  have hzero : (μ : 𝕜) • negPart T hT hSA v = 0 := by
    calc (μ : 𝕜) • negPart T hT hSA v
        = negPart T hT hSA ((μ : 𝕜) • v) := (map_smul _ _ _).symm
      _ = (negPart T hT hSA * posPart T hT hSA) v := by rw [← hv]; rfl
      _ = 0 := by rw [negPart_mul_posPart]; rfl
  have hneg0 : negPart T hT hSA v = 0 :=
    (smul_eq_zero.mp hzero).resolve_left (RCLike.ofReal_ne_zero.mpr hμ.ne')
  calc T v = (posPart T hT hSA - negPart T hT hSA) v := by rw [posPart_sub_negPart]
    _ = posPart T hT hSA v - negPart T hT hSA v := rfl
    _ = (μ : 𝕜) • v := by rw [hv, hneg0, sub_zero]

/-- The `k`-th positive eigenvalue of a general compact self-adjoint operator `T`
(in nonincreasing order, padded with `0`s if `T` has fewer than `k + 1` positive eigenvalues). -/
def posEigValSeq (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (k : ℕ) : ℝ :=
  eigValSeq (posPart T hT hSA) (isCompactOperator_posPart T hT hSA)
    (isSelfAdjoint_posPart T hT hSA) k

/-- The `k`-th negative eigenvalue of a general compact self-adjoint operator `T`
(in nondecreasing order, padded with `0`s if `T` has fewer than `k + 1` negative eigenvalues). -/
def negEigValSeq (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) (k : ℕ) : ℝ :=
  -posEigValSeq (-T) hT.neg hSA.neg k

lemma posEigValSeq_nonneg (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (k : ℕ) : 0 ≤ posEigValSeq T hT hSA k :=
  eigValSeq_nonneg_of_pos _ _ _ (posPart_nonneg T hT hSA) k

lemma posEigValSeq_antitone (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Antitone (posEigValSeq T hT hSA) :=
  eigValSeq_antitone_of_pos _ _ _ (posPart_nonneg T hT hSA)

lemma tendsto_posEigValSeq_zero (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) : Tendsto (posEigValSeq T hT hSA) atTop (𝓝 0) :=
  tendsto_eigValSeq_zero _ _ _

lemma negEigValSeq_nonpos (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T)
    (k : ℕ) : negEigValSeq T hT hSA k ≤ 0 :=
  neg_nonpos.mpr (posEigValSeq_nonneg (-T) hT.neg hSA.neg k)

lemma negEigValSeq_monotone (T : H →L[𝕜] H) (hT : IsCompactOperator T) (hSA : IsSelfAdjoint T) :
    Monotone (negEigValSeq T hT hSA) := fun _ _ h ↦
  neg_le_neg (posEigValSeq_antitone (-T) hT.neg hSA.neg h)

lemma tendsto_negEigValSeq_zero (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) : Tendsto (negEigValSeq T hT hSA) atTop (𝓝 0) := by
  change Tendsto (fun k ↦ -posEigValSeq (-T) hT.neg hSA.neg k) atTop (𝓝 0)
  simpa using (tendsto_posEigValSeq_zero (-T) hT.neg hSA.neg).neg

lemma posEigValSeq_mem_eigenvalues (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (k : ℕ) (hpos : 0 < posEigValSeq T hT hSA k) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (posEigValSeq T hT hSA k : 𝕜) • v := by
  have hsome : (deflationSeq (posPart T hT hSA) (isCompactOperator_posPart T hT hSA)
      (isSelfAdjoint_posPart T hT hSA) k).isSome := by
    cases hd : deflationSeq (posPart T hT hSA) (isCompactOperator_posPart T hT hSA)
        (isSelfAdjoint_posPart T hT hSA) k with
    | none => simp [posEigValSeq, eigValSeq, hd] at hpos
    | some _ => simp
  let i : eigIdx (posPart T hT hSA) (isCompactOperator_posPart T hT hSA)
      (isSelfAdjoint_posPart T hT hSA) := ⟨k, hsome⟩
  have heq : posEigValSeq T hT hSA k =
      eigVal (posPart T hT hSA) (isCompactOperator_posPart T hT hSA)
        (isSelfAdjoint_posPart T hT hSA) i :=
    eigValSeq_eq_eigVal _ _ _ i
  refine ⟨eigVec _ _ _ i, eigVec_norm _ _ _ i, ?_⟩
  rw [heq]
  exact eigVec_posPart_is_eigVec_T T hT hSA (heq ▸ hpos) (eigVec_eigen _ _ _ i)

lemma negEigValSeq_mem_eigenvalues (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (k : ℕ) (hneg : negEigValSeq T hT hSA k < 0) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (negEigValSeq T hT hSA k : 𝕜) • v := by
  have hpos : 0 < posEigValSeq (-T) hT.neg hSA.neg k := by
    dsimp [negEigValSeq] at hneg; linarith
  obtain ⟨v, hvn, hv⟩ := posEigValSeq_mem_eigenvalues (-T) hT.neg hSA.neg k hpos
  refine ⟨v, hvn, ?_⟩
  have := congrArg Neg.neg hv
  simpa [negEigValSeq, RCLike.ofReal_neg, neg_smul] using this

/-- Infimum of the quadratic form `re ⟪T x, x⟫` on the closed unit ball of `Sᗮ`. -/
def minRayleigh (T : H →L[𝕜] H) (S : Submodule 𝕜 H) : ℝ :=
  ⨅ x : {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1}, RCLike.re (inner 𝕜 (T x.1) x.1)

omit [CompleteSpace H] in
lemma minRayleigh_eq_neg_maxRayleigh_neg (T : H →L[𝕜] H) (S : Submodule 𝕜 H) :
    minRayleigh T S = -maxRayleigh (-T) S := by
  have : Nonempty {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} := ⟨⟨0, Sᗮ.zero_mem, by simp⟩⟩
  have hbdd_sup := maxRayleigh_bddAbove (-T) S
  have hbdd_inf : BddBelow (range fun x : {x : H // x ∈ Sᗮ ∧ ‖x‖ ≤ 1} ↦
      RCLike.re (inner 𝕜 (T x.1) x.1)) := ⟨-‖T‖, by
    rintro _ ⟨⟨x, _, hx1⟩, rfl⟩
    have h := (abs_le.mp (show |RCLike.re (inner 𝕜 (T x) x)| ≤ ‖T‖ from
      (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans <| by
        calc ‖T x‖ * ‖x‖ ≤ (‖T‖ * ‖x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
          _ ≤ ‖T‖ * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg T)) hx1 (norm_nonneg x)
                (by positivity)
          _ = ‖T‖ := by ring))).1
    exact h⟩
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine ciSup_le fun x ↦ ?_
    have h := ciInf_le hbdd_inf x
    have hneg : RCLike.re (inner 𝕜 (T x.1) x.1) = -RCLike.re (inner 𝕜 ((-T) x.1) x.1) := by
      simp [inner_neg_left]
    dsimp only [minRayleigh]
    linarith
  · refine le_ciInf fun x ↦ ?_
    have h := le_ciSup hbdd_sup x
    have hneg : RCLike.re (inner 𝕜 (T x.1) x.1) = -RCLike.re (inner 𝕜 ((-T) x.1) x.1) := by
      simp [inner_neg_left]
    dsimp only [maxRayleigh]
    linarith

/-- **General Courant–Fischer Min-Max Theorem (Positive Spectrum)**: for ANY compact self-adjoint
operator `T` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, **no positivity assumed**!)
and any `k : ℕ` with a `k`-dimensional subspace of `H`, the `k`-th positive eigenvalue
`posEigValSeq T hT hSA k` (padded with `0`s) equals
`⨅ (S : {S // FiniteDimensional 𝕜 S ∧ finrank 𝕜 S = k}), maxRayleigh T S.1`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (General Courant–Fischer min-max)" (relation := adapted)]
theorem courant_fischer_pos_max_min (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {k : ℕ}
    (hk : ∃ S : Submodule 𝕜 H, FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k) :
    posEigValSeq T hT hSA k =
      ⨅ S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k},
        maxRayleigh T S.1 := by
  have hbdd_inf : BddBelow (range fun
      S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} ↦
      maxRayleigh T S.1) := ⟨0, by rintro _ ⟨S, rfl⟩; exact maxRayleigh_nonneg T S.1⟩
  have : Nonempty {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} :=
    let ⟨S, hS⟩ := hk; ⟨⟨S, hS⟩⟩
  set P := posPart T hT hSA
  have hP_c : IsCompactOperator P := isCompactOperator_posPart T hT hSA
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_posPart T hT hSA
  have hP_nn : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (P x) x) := posPart_nonneg T hT hSA
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun S ↦ ?_
    by_cases hpos : 0 < posEigValSeq T hT hSA k
    · have hsome : (deflationSeq P hP_c hP_sa k).isSome := by
        cases hd : deflationSeq P hP_c hP_sa k with
        | none => simp [posEigValSeq, P, eigValSeq, hd] at hpos
        | some _ => simp
      have hsome_le : ∀ j ≤ k, (deflationSeq P hP_c hP_sa j).isSome := fun j hj ↦
        deflationSeq_isSome_of_le P hP_c hP_sa hj hsome
      let v : Fin (k + 1) → H := fun j ↦
        eigVec P hP_c hP_sa ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
      have hv_orth : Orthonormal 𝕜 v := by
        refine orthonormal_iff_ite.mpr fun i j ↦ ?_
        have h := orthonormal_iff_ite.mp (eigVec_orthonormal P hP_c hP_sa)
          ⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩
          ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩
        by_cases hij : i = j
        · subst hij; simpa [v] using h
        · have hne : (⟨i.1, hsome_le i.1 (Nat.lt_succ_iff.mp i.2)⟩ : eigIdx P hP_c hP_sa) ≠
              ⟨j.1, hsome_le j.1 (Nat.lt_succ_iff.mp j.2)⟩ := fun heq ↦
            hij (Fin.ext (congrArg Subtype.val heq))
          simpa [v, hij, hne] using h
      set W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range v)
      have hW_fin : Module.finrank 𝕜 W = k + 1 := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      have : FiniteDimensional 𝕜 S.1 := S.2.1
      have : FiniteDimensional 𝕜 W := Module.finite_of_finrank_pos (by omega)
      have : CompleteSpace S.1 := FiniteDimensional.complete 𝕜 S.1
      let proj : W →ₗ[𝕜] S.1 := (S.1.orthogonalProjectionOnto.toLinearMap).comp W.subtype
      have hker_nt : LinearMap.ker proj ≠ ⊥ := fun hbot ↦ by
        have hrn := LinearMap.finrank_range_add_finrank_ker proj
        have hrg : Module.finrank 𝕜 (LinearMap.range proj) ≤ k :=
          (Submodule.finrank_le (LinearMap.range proj)).trans_eq S.2.2
        rw [hbot, finrank_bot, add_zero, hW_fin] at hrn
        omega
      obtain ⟨⟨x, hxW⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nt
      have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set y : H := ((‖x‖ : ℝ)⁻¹ : 𝕜) • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hy_orth : y ∈ S.1ᗮ := S.1ᗮ.smul_mem _
        ((S.1.orthogonalProjectionOnto_eq_zero_iff).mp (by simpa [proj] using hx_ker))
      have hyW : y ∈ W := W.smul_mem _ hxW
      have hray : posEigValSeq T hT hSA k ≤ RCLike.re (inner 𝕜 (T y) y) := by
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
                have hvv : inner 𝕜 (v j) (v l) = 0 :=
                  (orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)
                simp [hvv]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp_rw [hsimp, map_sum, RCLike.ofReal_re]
          rw [inner_self_eq_norm_sq_to_K, hy_norm] at hyy
          simpa using hyy.symm
        have hTy : T y = ∑ j : Fin (k + 1),
            (c j * (posEigValSeq T hT hSA j.1 : 𝕜)) • v j := by
          rw [← hc, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_pos : 0 < posEigValSeq T hT hSA j.1 :=
            lt_of_lt_of_le hpos (posEigValSeq_antitone T hT hSA (Nat.lt_succ_iff.mp j.2))
          have hPvj : P (v j) = (posEigValSeq T hT hSA j.1 : 𝕜) • v j := by
            dsimp [v, posEigValSeq]; rw [eigVec_eigen, ← eigValSeq_eq_eigVal]
          rw [map_smul, eigVec_posPart_is_eigVec_T T hT hSA hj_pos hPvj, smul_smul]
        have hinner_eq : RCLike.re (inner 𝕜 (T y) y) =
            ∑ j : Fin (k + 1), posEigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 := by
          rw [hTy, ← hc, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right]
          have hsimp : ∀ j : Fin (k + 1),
              ∑ l : Fin (k + 1),
                starRingEnd 𝕜 (c j * (posEigValSeq T hT hSA j.1 : 𝕜)) *
                  (c l * inner 𝕜 (v j) (v l)) =
              ((posEigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := fun j ↦ by
            rw [Finset.sum_eq_single j]
            · have hvv : inner 𝕜 (v j) (v j) = 1 := by
                rw [inner_self_eq_norm_sq_to_K, hv_orth.1 j]; simp
              rw [hvv, mul_one, map_mul, RCLike.conj_ofReal]
              calc starRingEnd 𝕜 (c j) * (posEigValSeq T hT hSA j.1 : 𝕜) * c j
                  = (posEigValSeq T hT hSA j.1 : 𝕜) * (starRingEnd 𝕜 (c j) * c j) := by ring
                _ = ((posEigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 : ℝ) : 𝕜) := by
                    rw [RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
            · intro l _ hlj
              have hvv : inner 𝕜 (v j) (v l) = 0 :=
                (orthonormal_iff_ite.mp hv_orth j l).trans (ite_eq_right hlj.symm)
              simp [hvv]
            · intro h; exact absurd (Finset.mem_univ j) h
          simp_rw [hsimp, map_sum, RCLike.ofReal_re]
        rw [hinner_eq]
        calc posEigValSeq T hT hSA k
            = posEigValSeq T hT hSA k * ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by rw [hnorm_sum, mul_one]
          _ = ∑ j : Fin (k + 1), posEigValSeq T hT hSA k * ‖c j‖ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ j : Fin (k + 1), posEigValSeq T hT hSA j.1 * ‖c j‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                (posEigValSeq_antitone T hT hSA (Nat.lt_succ_iff.mp j.2)) (sq_nonneg _)
      exact hray.trans (le_ciSup (maxRayleigh_bddAbove T S.1) ⟨y, hy_orth, hy_norm.le⟩)
    · have h0 : posEigValSeq T hT hSA k = 0 :=
        le_antisymm (not_lt.mp hpos) (posEigValSeq_nonneg T hT hSA k)
      rw [h0]; exact maxRayleigh_nonneg T S.1
  · change _ ≤ posEigValSeq T hT hSA k
    rw [posEigValSeq, courant_fischer_max_min P hP_c hP_sa hP_nn hk]
    refine le_ciInf fun S ↦ ciInf_le_of_le hbdd_inf S ?_
    have : Nonempty {x : H // x ∈ S.1ᗮ ∧ ‖x‖ ≤ 1} := ⟨⟨0, S.1ᗮ.zero_mem, by simp⟩⟩
    exact ciSup_le fun x ↦
      (re_inner_le_posPart T hT hSA x.1).trans
        (le_ciSup (maxRayleigh_bddAbove P S.1) x)

/-- **General Courant–Fischer Max-Min Theorem (Negative Spectrum)**: for ANY compact self-adjoint
operator `T` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, **no positivity assumed**!)
and any `k : ℕ` with a `k`-dimensional subspace of `H`, the `k`-th negative eigenvalue
`negEigValSeq T hT hSA k` (in nondecreasing order, padded with `0`s) equals
`⨆ (S : {S // FiniteDimensional 𝕜 S ∧ finrank 𝕜 S = k}), minRayleigh T S.1`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (General Courant–Fischer max-min, negative)"
  (relation := adapted)]
theorem courant_fischer_neg_min_max (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) {k : ℕ}
    (hk : ∃ S : Submodule 𝕜 H, FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k) :
    negEigValSeq T hT hSA k =
      ⨆ S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k},
        minRayleigh T S.1 := by
  rw [negEigValSeq, courant_fischer_pos_max_min (-T) hT.neg hSA.neg hk]
  have : Nonempty {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} :=
    let ⟨S, hS⟩ := hk; ⟨⟨S, hS⟩⟩
  have hbdd_inf : BddBelow (range fun
      S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} ↦
      maxRayleigh (-T) S.1) := ⟨0, by rintro _ ⟨S, rfl⟩; exact maxRayleigh_nonneg (-T) S.1⟩
  have hbdd_sup : BddAbove (range fun
      S : {S : Submodule 𝕜 H // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k} ↦
      minRayleigh T S.1) := ⟨0, by
    rintro _ ⟨S, rfl⟩
    dsimp only
    rw [minRayleigh_eq_neg_maxRayleigh_neg]
    exact neg_nonpos.mpr (maxRayleigh_nonneg (-T) S.1)⟩
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    refine le_ciInf fun S ↦ ?_
    have h := le_ciSup hbdd_sup S
    rw [minRayleigh_eq_neg_maxRayleigh_neg] at h
    linarith
  · refine ciSup_le fun S ↦ ?_
    rw [minRayleigh_eq_neg_maxRayleigh_neg]
    exact neg_le_neg (ciInf_le hbdd_inf S)

/-- For positive semidefinite operators, `posEigValSeq` agrees with `eigValSeq`. -/
lemma posEigValSeq_eq_eigValSeq_of_pos (T : H →L[𝕜] H) (hT : IsCompactOperator T)
    (hSA : IsSelfAdjoint T) (hpos : ∀ x : H, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) (k : ℕ) :
    posEigValSeq T hT hSA k = eigValSeq T hT hSA k := by
  by_cases hk : ∃ S : Submodule 𝕜 H, FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S = k
  · rw [courant_fischer_pos_max_min T hT hSA hk,
      courant_fischer_max_min T hT hSA hpos hk]
  · have hzero : ∀ (C : H →L[𝕜] H) (hC : IsCompactOperator C) (hSA_C : IsSelfAdjoint C),
        eigValSeq C hC hSA_C k = 0 := fun C hC hSA_C ↦ by
      cases hd : deflationSeq C hC hSA_C k with
      | none => simp [eigValSeq, hd]
      | some _ =>
        exfalso; apply hk
        have hsome_le : ∀ j < k, (deflationSeq C hC hSA_C j).isSome := fun j hj ↦
          deflationSeq_isSome_of_le C hC hSA_C hj.le (by simp [hd])
        let v : Fin k → H := fun j ↦ eigVec C hC hSA_C ⟨j.1, hsome_le j.1 j.2⟩
        have hv_orth : Orthonormal 𝕜 v := by
          refine orthonormal_iff_ite.mpr fun i j ↦ ?_
          have h := orthonormal_iff_ite.mp (eigVec_orthonormal C hC hSA_C)
            ⟨i.1, hsome_le i.1 i.2⟩ ⟨j.1, hsome_le j.1 j.2⟩
          by_cases hij : i = j
          · subst hij; simpa [v] using h
          · have hne : (⟨i.1, hsome_le i.1 i.2⟩ : eigIdx C hC hSA_C) ≠
                ⟨j.1, hsome_le j.1 j.2⟩ := fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))
            simpa [v, hij, hne] using h
        exact ⟨Submodule.span 𝕜 (Set.range v),
          Module.Finite.span_of_finite 𝕜 (Set.finite_range v),
          by rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]⟩
    rw [posEigValSeq, hzero _ _ _, hzero _ _ _]

/-- **General Weyl Eigenvalue Perturbation Inequality (Positive Spectrum)**: for ANY two compact
self-adjoint operators `T, S` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, **no
positivity assumed**!) and ANY `k : ℕ`,
`|posEigValSeq T hT hSA_T k - posEigValSeq S hS hSA_S k| ≤ ‖T - S‖`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (General Weyl eigenvalue stability)" (relation := adapted)]
theorem weyl_pos_eigenvalue_diff_le (T S : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hSA_T : IsSelfAdjoint T)
    (hS : IsCompactOperator S) (hSA_S : IsSelfAdjoint S) (k : ℕ) :
    |posEigValSeq T hT hSA_T k - posEigValSeq S hS hSA_S k| ≤ ‖T - S‖ := by
  have honeside : ∀ (A B : H →L[𝕜] H) (hA : IsCompactOperator A) (hSA_A : IsSelfAdjoint A)
      (hB : IsCompactOperator B) (hSA_B : IsSelfAdjoint B),
      posEigValSeq A hA hSA_A k - posEigValSeq B hB hSA_B k ≤ ‖A - B‖ := by
    intro A B hA hSA_A hB hSA_B
    by_cases hk : ∃ U : Submodule 𝕜 H, FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k
    · rw [courant_fischer_pos_max_min A hA hSA_A hk,
        courant_fischer_pos_max_min B hB hSA_B hk]
      have : Nonempty {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k} :=
        let ⟨U, hU⟩ := hk; ⟨⟨U, hU⟩⟩
      have hbddA : BddBelow (range fun
          U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k} ↦
          maxRayleigh A U.1) := ⟨0, by rintro _ ⟨U, rfl⟩; exact maxRayleigh_nonneg A U.1⟩
      have hpt : ∀ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
          maxRayleigh A U.1 ≤ maxRayleigh B U.1 + ‖A - B‖ := fun U ↦ by
        have : Nonempty {x : H // x ∈ U.1ᗮ ∧ ‖x‖ ≤ 1} := ⟨⟨0, U.1ᗮ.zero_mem, by simp⟩⟩
        refine ciSup_le fun ⟨x, hxU, hx1⟩ ↦ ?_
        have hdiff : RCLike.re (inner 𝕜 (A x) x) - RCLike.re (inner 𝕜 (B x) x) ≤ ‖A - B‖ := by
          rw [← map_sub, ← inner_sub_left]
          calc RCLike.re (inner 𝕜 ((A - B) x) x)
              ≤ ‖inner 𝕜 ((A - B) x) x‖ := RCLike.re_le_norm _
            _ ≤ ‖(A - B) x‖ * ‖x‖ := norm_inner_le_norm _ _
            _ ≤ (‖A - B‖ * ‖x‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right ((A - B).le_opNorm x) (norm_nonneg x)
            _ ≤ ‖A - B‖ * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)) hx1 (norm_nonneg x)
                  (by positivity)
            _ = ‖A - B‖ := by ring
        have hB_le : RCLike.re (inner 𝕜 (B x) x) ≤ maxRayleigh B U.1 :=
          le_ciSup (maxRayleigh_bddAbove B U.1) ⟨x, hxU, hx1⟩
        linarith
      have hsub : (⨅ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
            maxRayleigh A U.1) - ‖A - B‖ ≤
          ⨅ U : {U : Submodule 𝕜 H // FiniteDimensional 𝕜 U ∧ Module.finrank 𝕜 U = k},
            maxRayleigh B U.1 :=
        le_ciInf fun U ↦ by linarith [ciInf_le hbddA U, hpt U]
      linarith
    · have hzero : ∀ (C : H →L[𝕜] H) (hC : IsCompactOperator C) (hSA_C : IsSelfAdjoint C),
          eigValSeq C hC hSA_C k = 0 := fun C hC hSA_C ↦ by
        cases hd : deflationSeq C hC hSA_C k with
        | none => simp [eigValSeq, hd]
        | some _ =>
          exfalso; apply hk
          have hsome_le : ∀ j < k, (deflationSeq C hC hSA_C j).isSome := fun j hj ↦
            deflationSeq_isSome_of_le C hC hSA_C hj.le (by simp [hd])
          let v : Fin k → H := fun j ↦ eigVec C hC hSA_C ⟨j.1, hsome_le j.1 j.2⟩
          have hv_orth : Orthonormal 𝕜 v := by
            refine orthonormal_iff_ite.mpr fun i j ↦ ?_
            have h := orthonormal_iff_ite.mp (eigVec_orthonormal C hC hSA_C)
              ⟨i.1, hsome_le i.1 i.2⟩ ⟨j.1, hsome_le j.1 j.2⟩
            by_cases hij : i = j
            · subst hij; simpa [v] using h
            · have hne : (⟨i.1, hsome_le i.1 i.2⟩ : eigIdx C hC hSA_C) ≠
                  ⟨j.1, hsome_le j.1 j.2⟩ := fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))
              simpa [v, hij, hne] using h
          exact ⟨Submodule.span 𝕜 (Set.range v),
            Module.Finite.span_of_finite 𝕜 (Set.finite_range v),
            by rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]⟩
      rw [posEigValSeq, posEigValSeq, hzero _ _ _, hzero _ _ _, sub_self]
      exact norm_nonneg _
  exact abs_le.mpr
    ⟨by
        have h := honeside S T hS hSA_S hT hSA_T
        rw [norm_sub_rev] at h; linarith,
      honeside T S hT hSA_T hS hSA_S⟩

/-- **General Weyl Eigenvalue Perturbation Inequality (Negative Spectrum)**: for ANY two compact
self-adjoint operators `T, S` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, **no
positivity assumed**!) and ANY `k : ℕ`,
`|negEigValSeq T hT hSA_T k - negEigValSeq S hS hSA_S k| ≤ ‖T - S‖`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (General Weyl eigenvalue stability, negative)"
  (relation := adapted)]
theorem weyl_neg_eigenvalue_diff_le (T S : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hSA_T : IsSelfAdjoint T)
    (hS : IsCompactOperator S) (hSA_S : IsSelfAdjoint S) (k : ℕ) :
    |negEigValSeq T hT hSA_T k - negEigValSeq S hS hSA_S k| ≤ ‖T - S‖ := by
  have h := weyl_pos_eigenvalue_diff_le (-T) (-S) hT.neg hSA_T.neg hS.neg hSA_S.neg k
  rw [show (-T) - (-S) = -(T - S) by abel, norm_neg] at h
  rw [negEigValSeq, negEigValSeq,
    show -posEigValSeq (-T) hT.neg hSA_T.neg k - -posEigValSeq (-S) hS.neg hSA_S.neg k =
      -(posEigValSeq (-T) hT.neg hSA_T.neg k - posEigValSeq (-S) hS.neg hSA_S.neg k) by ring,
    abs_neg]
  exact h

end GeneralCourantFischerAndWeyl

end OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
