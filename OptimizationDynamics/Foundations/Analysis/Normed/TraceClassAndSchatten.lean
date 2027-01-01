/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Ky Fan Norms, Schatten `p`-Norms, Mirsky's Theorem, and Trace-Class Operators

Crowns the Hilbert-space compact-operator tower (`CompactSelfAdjointSpectral →
CompactSVDAndEckartYoung → TraceClassAndSchatten`) for arbitrary complete Hilbert spaces
`H, H₁, H₂, H₃` over `𝕜` (`[RCLike 𝕜]`, covering `ℝ` and `ℂ`, with no separability or
finite-rank assumptions):

1. **Ky Fan `k`-Norms and Karamata Majorization**:
   - `kyFanNorm`, `sum_re_inner_le_kyFanNorm`, `kyFanNorm_eq_sup_orthonormal`.
   - `kyFanNorm_add_le`: subadditivity `‖T + S‖_{(k)} ≤ ‖T‖_{(k)} + ‖S‖_{(k)}`.
   - `majorization_rpow_le`: Hardy–Littlewood–Pólya / Karamata majorization for `t ↦ t^p`
     (`1 ≤ p`) via Young's inequality and summation by parts.
2. **Schatten `p`-Norms (`1 ≤ p < ∞`) and Mirsky's Theorem**:
   - `schattenNormENN`, `schattenNormENN_add_le` (exact triangle inequality via Ky Fan +
     Karamata + Minkowski), `schattenNormENN_smul`, `schattenNormENN_zero`,
     `schattenNormENN_eq_zero_iff`.
   - Ideal properties: `schattenNormENN_comp_left_le`, `schattenNormENN_comp_right_le`,
     `schattenNormENN_adjoint`.
   - Monotonicity & norm comparison: `opNorm_le_schattenNormENN`, `schattenNormENN_mono`,
     `schattenNormENN_two_sq`.
   - `mirsky_eckart_young_schatten`: optimal rank-`≤ k` approximation in every Schatten-`p` norm
     (`0 < p < ∞`).
3. **Trace-Class Operators, Spectral Trace, Cyclicity, Duality, and HS Cauchy–Schwarz**:
   - `IsTraceClass`, `spectralTrace`, `isTraceClass_comp_left`, `isTraceClass_comp_right`,
     `isTraceClass_add`, `isTraceClass_smul`, `isTraceClass_adjoint`.
   - `opTrace_eq_tsum_basis`: basis independence of `Tr(T) = ∑' α, ⟪b α, T (b α)⟫` for any
     `HilbertBasis ι 𝕜 H` (even uncountable) and any `IsTraceClass T`.
   - `opTrace_add`, `opTrace_smul`, `opTrace_adjoint`, `norm_opTrace_le`,
     `norm_opTrace_comp_le`.
   - `opTrace_comp_comm`: exact cyclicity `Tr(B ∘ T) = Tr(T ∘ B)` for any bounded `B` and
     trace-class `T`.
   - `traceNorm_eq_sup_dual`: exact trace-norm duality
     `‖T‖₁ = ⨆ (B : {B // ‖B‖ ≤ 1}), ‖Tr(B ∘ T)‖` (attained by the polar adjoint `U†`).
   - `norm_opTrace_comp_hs_le`: Hilbert–Schmidt product is trace-class with
     `|Tr(S ∘ T)| ≤ ‖S‖₂ ‖T‖₂`.

Adapts the Schatten/trace-class theory of [brezis2011] and [evans2010].
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators InnerProductSpace ENNReal

namespace OptimizationDynamics.Foundations.Analysis.Normed.TraceClassAndSchatten

open OptimizationDynamics.Foundations.Analysis.Normed.CompactSelfAdjointSpectral
open OptimizationDynamics.Foundations.Analysis.Normed.CompactSVDAndEckartYoung

/-! ### Section 1: Ky Fan `k`-norms and Karamata majorization -/

section KyFanAndMajorization

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The **Ky Fan `k`-norm** `‖T‖_{(k)} := ∑_{j < k} σ_j(T)`. -/
def kyFanNorm (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, singValSeq T hT j

lemma kyFanNorm_nonneg (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    0 ≤ kyFanNorm T hT k :=
  Finset.sum_nonneg fun j _ ↦ singValSeq_nonneg T hT j

lemma kyFanNorm_mono (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {m k : ℕ} (hmk : m ≤ k) :
    kyFanNorm T hT m ≤ kyFanNorm T hT k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk)
    fun j _ _ ↦ singValSeq_nonneg T hT j

private lemma prefix_isSome_of_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (k : ℕ) :
    ∃ m ≤ k,
      (∀ j < m, (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) j).isSome) ∧
      (∀ j, m ≤ j → j < k →
        deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) j = none) := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨m, hmk, hs, hn⟩ := ih
    by_cases hsk : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) k).isSome
    · exact ⟨k + 1, le_rfl, fun j hj ↦
        deflationSeq_isSome_of_le _ _ _ (Nat.lt_succ_iff.mp hj) hsk, fun _ h1 h2 ↦ by omega⟩
    · refine ⟨m, by omega, hs, fun j hmj hjk ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
      · cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) j <;> simp_all
      · exact hn j hmj hlt

/-- Upper bound in Ky Fan's variational formula via Schmidt expansion and Bessel's inequality. -/
theorem sum_re_inner_le_kyFanNorm (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {k : ℕ}
    (e : Fin k → H₁) (f : Fin k → H₂) (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) :
    ∑ j : Fin k, RCLike.re (inner 𝕜 (f j) (T (e j))) ≤ kyFanNorm T hT k := by
  have hv := rightSingVec_orthonormal T hT
  have hu := leftSingVec_orthonormal T hT
  have hschmidt := (compact_svd T hT).2.2.2.2.2.2.2.1
  let c : singIdx T hT → ℝ := fun i ↦
    (1 / 2 : ℝ) * (∑ j : Fin k, ‖inner 𝕜 (rightSingVec T hT i) (e j)‖ ^ 2 +
      ∑ j : Fin k, ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ ^ 2)
  have hbessel_c_le_one : ∀ i : singIdx T hT, c i ≤ 1 := fun i ↦ by
    have h1 : ∑ j : Fin k, ‖inner 𝕜 (rightSingVec T hT i) (e j)‖ ^ 2 ≤ 1 := by
      have hb : ∑ j ∈ (Finset.univ : Finset (Fin k)),
          ‖inner 𝕜 (e j) (rightSingVec T hT i)‖ ^ 2 ≤ ‖rightSingVec T hT i‖ ^ 2 :=
        he.sum_inner_products_le (rightSingVec T hT i)
      rw [hv.1 i, one_pow] at hb
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).le.trans hb
      rw [← inner_conj_symm, RCLike.norm_conj]
    have h2 : ∑ j : Fin k, ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ ^ 2 ≤ 1 := by
      have hb : ∑ j ∈ (Finset.univ : Finset (Fin k)),
          ‖inner 𝕜 (f j) (leftSingVec T hT i)‖ ^ 2 ≤ ‖leftSingVec T hT i‖ ^ 2 :=
        hf.sum_inner_products_le (leftSingVec T hT i)
      rw [hu.1 i, one_pow] at hb
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).le.trans hb
      rw [← inner_conj_symm, RCLike.norm_conj]
    dsimp [c]; linarith
  have hc_nonneg : ∀ i : singIdx T hT, 0 ≤ c i := fun i ↦ by
    dsimp [c]; positivity
  have hterm_j : ∀ j : Fin k,
      HasSum (fun i : singIdx T hT ↦
        singVal T hT i * RCLike.re (inner 𝕜 (rightSingVec T hT i) (e j) *
          inner 𝕜 (f j) (leftSingVec T hT i)))
        (RCLike.re (inner 𝕜 (f j) (T (e j)))) := fun j ↦ by
    have h0 := (hschmidt (e j)).map (innerSL 𝕜 (f j)) (innerSL 𝕜 (f j)).continuous
    have h1 := h0.map RCLike.reCLM RCLike.reCLM.continuous
    refine h1.congr_fun fun i ↦ ?_
    change singVal T hT i * RCLike.re (inner 𝕜 (rightSingVec T hT i) (e j) *
        inner 𝕜 (f j) (leftSingVec T hT i)) =
      RCLike.re (inner 𝕜 (f j)
        (((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (e j)) • leftSingVec T hT i))
    rw [inner_smul_right, mul_assoc, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
  have hsum_abs_j : ∀ j : Fin k,
      Summable (fun i : singIdx T hT ↦
        (1 / 2 : ℝ) * (‖inner 𝕜 (rightSingVec T hT i) (e j)‖ ^ 2 +
          ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ ^ 2)) := fun j ↦
    ((hv.inner_products_summable (e j)).add (hu.inner_products_summable (f j))).mul_left _
  have hsum_c : Summable c := by
    refine (summable_sum (s := Finset.univ) fun j _ ↦ hsum_abs_j j).congr fun i ↦ ?_
    dsimp [c]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have htsum_c_le : ∑' i : singIdx T hT, c i ≤ (k : ℝ) := by
    have heq : ∑' i : singIdx T hT, c i =
        ∑ j : Fin k, ∑' i : singIdx T hT,
          (1 / 2 : ℝ) * (‖inner 𝕜 (rightSingVec T hT i) (e j)‖ ^ 2 +
            ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ ^ 2) := by
      rw [← Summable.tsum_finsetSum fun j _ ↦ hsum_abs_j j]
      refine tsum_congr fun i ↦ ?_
      dsimp [c]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [heq]
    calc ∑ j : Fin k, ∑' i : singIdx T hT,
            (1 / 2 : ℝ) * (‖inner 𝕜 (rightSingVec T hT i) (e j)‖ ^ 2 +
              ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ ^ 2)
        ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [tsum_mul_left,
              (hv.inner_products_summable (e j)).tsum_add (hu.inner_products_summable (f j))]
            have h1 := hv.tsum_inner_products_le (e j)
            have h2 := hu.tsum_inner_products_le (f j)
            rw [he.1 j, one_pow] at h1
            rw [hf.1 j, one_pow] at h2
            linarith
      _ = (k : ℝ) := by simp
  have hsum_σc : Summable (fun i : singIdx T hT ↦ singVal T hT i * c i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (singVal_pos T hT i).le (hc_nonneg i))
      (fun i ↦ mul_le_mul_of_nonneg_right (by
        rw [← singValSeq_eq_singVal, ← singValSeq_zero_eq_norm T hT]
        exact singValSeq_antitone T hT (Nat.zero_le _)) (hc_nonneg i))
      (hsum_c.mul_left ‖T‖)
  have hstep1 : ∑ j : Fin k, RCLike.re (inner 𝕜 (f j) (T (e j))) ≤
      ∑' i : singIdx T hT, singVal T hT i * c i := by
    have hsum_lhs := hasSum_sum (s := Finset.univ) fun j _ ↦ hterm_j j
    rw [← hsum_lhs.tsum_eq]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum_lhs.summable hsum_σc
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (singVal_pos T hT i).le
    dsimp [c]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hab : RCLike.re (inner 𝕜 (rightSingVec T hT i) (e j) *
        inner 𝕜 (f j) (leftSingVec T hT i)) ≤
        ‖inner 𝕜 (rightSingVec T hT i) (e j)‖ * ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ := by
      calc RCLike.re (inner 𝕜 (rightSingVec T hT i) (e j) *
              inner 𝕜 (f j) (leftSingVec T hT i))
          ≤ ‖inner 𝕜 (rightSingVec T hT i) (e j) *
              inner 𝕜 (f j) (leftSingVec T hT i)‖ := RCLike.re_le_norm _
        _ = ‖inner 𝕜 (rightSingVec T hT i) (e j)‖ * ‖inner 𝕜 (f j) (leftSingVec T hT i)‖ :=
            norm_mul _ _
        _ = ‖inner 𝕜 (rightSingVec T hT i) (e j)‖ * ‖inner 𝕜 (leftSingVec T hT i) (f j)‖ := by
            rw [← inner_conj_symm (f j), RCLike.norm_conj]
    nlinarith [sq_nonneg (‖inner 𝕜 (rightSingVec T hT i) (e j)‖ -
      ‖inner 𝕜 (leftSingVec T hT i) (f j)‖)]
  let F : Finset (singIdx T hT) :=
    (Finset.range k).filterMap (fun j ↦
      if hs : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
          (isSelfAdjoint_gramOp T) j).isSome then some ⟨j, hs⟩ else none)
      (by
        rintro a b c ha hb
        by_cases h1 : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
            (isSelfAdjoint_gramOp T) a).isSome
        · by_cases h2 : (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
              (isSelfAdjoint_gramOp T) b).isSome
          · simp only [h1, h2, ↓reduceDIte, Option.mem_def, Option.some.injEq] at ha hb
            exact congrArg Subtype.val (ha.trans hb.symm)
          · simp [h2] at hb
        · simp [h1] at ha)
  have hmemF : ∀ i : singIdx T hT, i ∈ F ↔ i.1 < k := fun i ↦ by
    simp only [F, Finset.mem_filterMap, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, h⟩
      split_ifs at h with hs
      · rw [Option.some.injEq] at h; rw [← h]; exact hj
    · intro hi; exact ⟨i.1, hi, by simp [i.2]⟩
  have hstep2 : ∑' i : singIdx T hT, singVal T hT i * c i ≤ kyFanNorm T hT k := by
    have hsplit_σc : ∑' i : singIdx T hT, singVal T hT i * c i =
        ∑ i ∈ F, singVal T hT i * c i +
          ∑' i : {i : singIdx T hT // i ∉ F}, singVal T hT i.1 * c i.1 :=
      (hsum_σc.sum_add_tsum_compl (s := F)).symm
    have hsplit_c : ∑' i : singIdx T hT, c i =
        ∑ i ∈ F, c i + ∑' i : {i : singIdx T hT // i ∉ F}, c i.1 :=
      (hsum_c.sum_add_tsum_compl (s := F)).symm
    have htail : ∑' i : {i : singIdx T hT // i ∉ F}, singVal T hT i.1 * c i.1 ≤
        singValSeq T hT k * ∑' i : {i : singIdx T hT // i ∉ F}, c i.1 := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_right (by
        have hge : k ≤ i.1.1 := Nat.le_of_not_lt fun hlt ↦ i.2 ((hmemF i.1).mpr hlt)
        rw [← singValSeq_eq_singVal]; exact singValSeq_antitone T hT hge) (hc_nonneg i.1))
        (hsum_σc.comp_injective Subtype.val_injective)
        ((hsum_c.comp_injective Subtype.val_injective).mul_left _)
    have hsub_F : F.image Subtype.val ⊆ Finset.range k := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr ((hmemF i).mp hi)
    have hσk_bound : singValSeq T hT k * ((k : ℝ) - F.card) ≤
        kyFanNorm T hT k - ∑ i ∈ F, singVal T hT i := by
      let G := Finset.range k \ F.image Subtype.val
      have hcard_G : (G.card : ℝ) = (k : ℝ) - F.card := by
        have hle_k : F.card ≤ k := by
          have := Finset.card_le_card hsub_F
          rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_range] at this
        rw [Finset.card_sdiff_of_subset hsub_F, Finset.card_range,
          Finset.card_image_of_injective _ Subtype.val_injective, Nat.cast_sub hle_k]
      have hsum_G : kyFanNorm T hT k - ∑ i ∈ F, singVal T hT i =
          ∑ j ∈ G, singValSeq T hT j := by
        unfold kyFanNorm
        have hFeq : ∑ i ∈ F, singVal T hT i = ∑ j ∈ F.image Subtype.val, singValSeq T hT j := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
          exact Finset.sum_congr rfl fun i _ ↦ (singValSeq_eq_singVal T hT i).symm
        rw [hFeq, ← Finset.sum_sdiff hsub_F]; ring
      rw [hsum_G, ← hcard_G]
      calc singValSeq T hT k * (G.card : ℝ)
          = ∑ _j ∈ G, singValSeq T hT k := by simp [mul_comm]
        _ ≤ ∑ j ∈ G, singValSeq T hT j := Finset.sum_le_sum fun j hj ↦
            singValSeq_antitone T hT (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1).le
    have hinner_diff : ∑ i ∈ F, (singVal T hT i - singValSeq T hT k) * (c i - 1) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by
          rw [← singValSeq_eq_singVal]
          exact singValSeq_antitone T hT ((hmemF i).mp hi).le))
        (sub_nonpos.mpr (hbessel_c_le_one i))
    have hExpand : ∑ i ∈ F, singVal T hT i * c i + singValSeq T hT k * ((k : ℝ) - ∑ i ∈ F, c i) =
        ∑ i ∈ F, singVal T hT i + singValSeq T hT k * ((k : ℝ) - F.card) +
          ∑ i ∈ F, (singVal T hT i - singValSeq T hT k) * (c i - 1) := by
      have : ∑ i ∈ F, (singVal T hT i - singValSeq T hT k) * (c i - 1) =
          ∑ i ∈ F, singVal T hT i * c i - ∑ i ∈ F, singVal T hT i -
            singValSeq T hT k * ∑ i ∈ F, c i + singValSeq T hT k * (F.card : ℝ) := by
        calc ∑ i ∈ F, (singVal T hT i - singValSeq T hT k) * (c i - 1)
            = ∑ i ∈ F, (singVal T hT i * c i - singVal T hT i -
                singValSeq T hT k * c i + singValSeq T hT k) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, nsmul_eq_mul, mul_comm (F.card : ℝ)]
      linarith
    have htail_le : ∑' i : {i : singIdx T hT // i ∉ F}, c i.1 ≤ (k : ℝ) - ∑ i ∈ F, c i := by
      linarith
    have h1 := mul_le_mul_of_nonneg_left htail_le (singValSeq_nonneg T hT k)
    linarith
  exact hstep1.trans hstep2

/-- **Ky Fan subadditivity**: `‖T + S‖_{(k)} ≤ ‖T‖_{(k)} + ‖S‖_{(k)}` for ALL compact
`T, S : H₁ →L[𝕜] H₂` and ALL `k : ℕ` (no dimension hypothesis required).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Ky Fan norms)" (relation := adapted)]
theorem kyFanNorm_add_le (T S : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    (hS : IsCompactOperator S) (k : ℕ) :
    kyFanNorm (T + S) (hT.add hS) k ≤ kyFanNorm T hT k + kyFanNorm S hS k := by
  have hTS := hT.add hS
  obtain ⟨m, hmk, hs, hn⟩ := prefix_isSome_of_le (T + S) hTS k
  let e : Fin m → H₁ := fun j ↦ rightSingVec (T + S) hTS ⟨j.1, hs j.1 j.2⟩
  let f : Fin m → H₂ := fun j ↦ leftSingVec (T + S) hTS ⟨j.1, hs j.1 j.2⟩
  have he : Orthonormal 𝕜 e := orthonormal_iff_ite.mpr fun i j ↦ by
    have h := orthonormal_iff_ite.mp (rightSingVec_orthonormal (T + S) hTS)
      ⟨i.1, hs i.1 i.2⟩ ⟨j.1, hs j.1 j.2⟩
    by_cases hij : i = j
    · subst hij; simpa [e] using h
    · simpa [e, hij, show (⟨i.1, hs i.1 i.2⟩ : singIdx (T + S) hTS) ≠ ⟨j.1, hs j.1 j.2⟩ from
        fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
  have hf : Orthonormal 𝕜 f := orthonormal_iff_ite.mpr fun i j ↦ by
    have h := orthonormal_iff_ite.mp (leftSingVec_orthonormal (T + S) hTS)
      ⟨i.1, hs i.1 i.2⟩ ⟨j.1, hs j.1 j.2⟩
    by_cases hij : i = j
    · subst hij; simpa [f] using h
    · simpa [f, hij, show (⟨i.1, hs i.1 i.2⟩ : singIdx (T + S) hTS) ≠ ⟨j.1, hs j.1 j.2⟩ from
        fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
  have hTS_eq : kyFanNorm (T + S) hTS k =
      ∑ j : Fin m, RCLike.re (inner 𝕜 (f j) ((T + S) (e j))) := by
    have h1 : kyFanNorm (T + S) hTS k = kyFanNorm (T + S) hTS m := by
      unfold kyFanNorm; symm
      exact Finset.sum_subset (Finset.range_mono hmk) fun j hj hjm ↦ by
        have hnone := hn j (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hjm))
          (Finset.mem_range.mp hj)
        simp [singValSeq, eigValSeq, hnone]
    rw [h1]; unfold kyFanNorm; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (T + S) (e j) = (singVal (T + S) hTS ⟨j.1, hs j.1 j.2⟩ : 𝕜) • f j from
        apply_rightSingVec (T + S) hTS ⟨j.1, hs j.1 j.2⟩,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 j]
    simp [singValSeq_eq_singVal (T + S) hTS ⟨j.1, hs j.1 j.2⟩]
  rw [hTS_eq]
  calc ∑ j : Fin m, RCLike.re (inner 𝕜 (f j) ((T + S) (e j)))
      = ∑ j : Fin m, RCLike.re (inner 𝕜 (f j) (T (e j))) +
          ∑ j : Fin m, RCLike.re (inner 𝕜 (f j) (S (e j))) := by
        simp_rw [add_apply, inner_add_right, map_add, Finset.sum_add_distrib]
    _ ≤ kyFanNorm T hT m + kyFanNorm S hS m :=
        add_le_add (sum_re_inner_le_kyFanNorm T hT e f he hf)
          (sum_re_inner_le_kyFanNorm S hS e f he hf)
    _ ≤ kyFanNorm T hT k + kyFanNorm S hS k :=
        add_le_add (kyFanNorm_mono T hT hmk) (kyFanNorm_mono S hS hmk)

/-- **Ky Fan Variational Formula**: when `H₁` and `H₂` admit an orthonormal `k`-frame and `T`
has at least `k` positive singular values, `kyFanNorm T k` is attained as the supremum of
`∑ j, re ⟪f j, T (e j)⟫` over orthonormal `k`-frames `(e, f)`. -/
theorem kyFanNorm_eq_sup_orthonormal (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) {k : ℕ}
    (hk : ∃ (e : Fin k → H₁) (f : Fin k → H₂), Orthonormal 𝕜 e ∧ Orthonormal 𝕜 f)
    (hsome : ∀ j < k, (deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
      (isSelfAdjoint_gramOp T) j).isSome) :
    kyFanNorm T hT k =
      ⨆ p : {p : (Fin k → H₁) × (Fin k → H₂) // Orthonormal 𝕜 p.1 ∧ Orthonormal 𝕜 p.2},
        ∑ j : Fin k, RCLike.re (inner 𝕜 (p.1.2 j) (T (p.1.1 j))) := by
  have : Nonempty {p : (Fin k → H₁) × (Fin k → H₂) // Orthonormal 𝕜 p.1 ∧ Orthonormal 𝕜 p.2} :=
    let ⟨e, f, he, hf⟩ := hk; ⟨⟨(e, f), he, hf⟩⟩
  have hbdd : BddAbove (range fun
      p : {p : (Fin k → H₁) × (Fin k → H₂) // Orthonormal 𝕜 p.1 ∧ Orthonormal 𝕜 p.2} ↦
      ∑ j : Fin k, RCLike.re (inner 𝕜 (p.1.2 j) (T (p.1.1 j)))) :=
    ⟨kyFanNorm T hT k, by
      rintro _ ⟨⟨⟨e, f⟩, he, hf⟩, rfl⟩
      exact sum_re_inner_le_kyFanNorm T hT e f he hf⟩
  refine le_antisymm ?_ (ciSup_le fun p ↦ sum_re_inner_le_kyFanNorm T hT p.1.1 p.1.2 p.2.1 p.2.2)
  let e : Fin k → H₁ := fun j ↦ rightSingVec T hT ⟨j.1, hsome j.1 j.2⟩
  let f : Fin k → H₂ := fun j ↦ leftSingVec T hT ⟨j.1, hsome j.1 j.2⟩
  have he : Orthonormal 𝕜 e := orthonormal_iff_ite.mpr fun i j ↦ by
    have h := orthonormal_iff_ite.mp (rightSingVec_orthonormal T hT)
      ⟨i.1, hsome i.1 i.2⟩ ⟨j.1, hsome j.1 j.2⟩
    by_cases hij : i = j
    · subst hij; simpa [e] using h
    · simpa [e, hij, show (⟨i.1, hsome i.1 i.2⟩ : singIdx T hT) ≠ ⟨j.1, hsome j.1 j.2⟩ from
        fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
  have hf : Orthonormal 𝕜 f := orthonormal_iff_ite.mpr fun i j ↦ by
    have h := orthonormal_iff_ite.mp (leftSingVec_orthonormal T hT)
      ⟨i.1, hsome i.1 i.2⟩ ⟨j.1, hsome j.1 j.2⟩
    by_cases hij : i = j
    · subst hij; simpa [f] using h
    · simpa [f, hij, show (⟨i.1, hsome i.1 i.2⟩ : singIdx T hT) ≠ ⟨j.1, hsome j.1 j.2⟩ from
        fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
  refine le_ciSup_of_le hbdd ⟨(e, f), he, hf⟩ ?_
  have hEq : kyFanNorm T hT k = ∑ j : Fin k, singValSeq T hT j.1 := by
    unfold kyFanNorm; exact (Fin.sum_univ_eq_sum_range (singValSeq T hT) k).symm
  rw [hEq]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).le
  rw [show T (e j) = (singVal T hT ⟨j.1, hsome j.1 j.2⟩ : 𝕜) • f j from
      apply_rightSingVec T hT ⟨j.1, hsome j.1 j.2⟩,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 j]
  simp [singValSeq_eq_singVal T hT ⟨j.1, hsome j.1 j.2⟩]

/-- Summation by parts for weak majorization: if `d` is nonneg antitone and all prefix sums
`∑_{j < k} a_j ≤ ∑_{j < k} b_j`, then `∑_{j < m} d_j * (a_j - b_j) ≤ 0`. -/
lemma sum_mul_sub_nonpos_of_majorized {m : ℕ} (a b d : Fin m → ℝ)
    (hd_nn : ∀ j, 0 ≤ d j) (hd_anti : Antitone d)
    (hmaj : ∀ k : ℕ, k ≤ m → ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), a j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), b j) :
    ∑ j : Fin m, d j * (a j - b j) ≤ 0 := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), (a j - b j)
  have hS_le : ∀ k ≤ m, S k ≤ 0 := fun k hk ↦ by
    dsimp [S]; rw [Finset.sum_sub_distrib]; linarith [hmaj k hk]
  have hS_zero : S 0 = 0 := by simp [S]
  have hS_step : ∀ j : Fin m, a j - b j = S (j.1 + 1) - S j.1 := fun j ↦ by
    have heq : Finset.univ.filter (fun l : Fin m ↦ l.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun l : Fin m ↦ l.1 < j.1)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun he ↦ Or.inl (Fin.ext he)),
        fun h ↦ h.elim (fun he ↦ by subst he; omega) (by omega)⟩
    have hnot : j ∉ Finset.univ.filter (fun l : Fin m ↦ l.1 < j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
    dsimp [S]; rw [heq, Finset.sum_insert hnot]; ring
  cases m with
  | zero => simp
  | succ m =>
    have hterm : ∀ (k : ℕ) (hk : k ≤ m + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k), d j * (a j - b j) =
          (if h : k = 0 then 0 else d ⟨k - 1, by omega⟩ * S k) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < k),
              (d j.castSucc - d j.succ) * S (j.1 + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have h1 := ihk (by omega)
        have hins : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr
            (fun he ↦ Or.inl (Fin.ext he)),
            fun h ↦ h.elim (fun he ↦ by subst he; dsimp; omega) (by omega)⟩
        have hnot1 : (⟨k, by omega⟩ : Fin (m + 1)) ∉
            Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
        rw [hins, Finset.sum_insert hnot1, h1, hS_step ⟨k, by omega⟩]
        by_cases hk0 : k = 0
        · subst hk0; simp [hS_zero]
        · have hkm : k - 1 < m := by omega
          have hk_pred : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          have hins2 : Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < k + 1) =
              insert ⟨k - 1, hkm⟩ (Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < k)) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
              · exact Or.inr hlt
              · exact Or.inl (Fin.ext (by dsimp; omega))
            · rintro (rfl | h)
              · exact hk_pred.symm ▸ Nat.lt_succ_self k
              · exact Nat.lt_succ_of_lt h
          have hnot : (⟨k - 1, hkm⟩ : Fin m) ∉
              Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < k) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            exact hk_pred.ge
          rw [hins2, Finset.sum_insert hnot]
          simp only [hk0, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          have hcast : (⟨k - 1, hkm⟩ : Fin m).castSucc = ⟨k - 1, by omega⟩ := rfl
          have hsucc : (⟨k - 1, hkm⟩ : Fin m).succ = ⟨k, by omega⟩ := Fin.ext hk_pred
          have hval : (⟨k - 1, hkm⟩ : Fin m).1 + 1 = k := hk_pred
          rw [hcast, hsucc, hval]; ring
    have hfull := hterm (m + 1) le_rfl
    have hF1 : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < m + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true j.2 trivial
    have hF2 : Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (Nat.add_lt_add_right j.2 1) trivial
    simp only [hF1, hF2, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hfull
    rw [hfull]
    have h1 : d ⟨m, Nat.lt_succ_self m⟩ * S (m + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hd_nn _) (hS_le (m + 1) le_rfl)
    have h2 : ∑ j : Fin m, (d j.castSucc - d j.succ) * S (j.1 + 1) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hd_anti j.castSucc_le_succ)) (hS_le (j.1 + 1) (by omega))
    linarith

/-- **Hardy–Littlewood–Pólya / Karamata Majorization for `t ↦ t^p` (`1 ≤ p`)**:
for any nonneg antitone `a : Fin m → ℝ` and nonneg `b : Fin m → ℝ` with all prefix sums
`∑_{j < k} a_j ≤ ∑_{j < k} b_j`, we have `∑ j, a j ^ p ≤ ∑ j, b j ^ p`. -/
theorem majorization_rpow_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : Fin m → ℝ)
    (ha_nn : ∀ j, 0 ≤ a j) (hb_nn : ∀ j, 0 ≤ b j) (ha_anti : Antitone a)
    (hmaj : ∀ k : ℕ, k ≤ m → ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), a j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), b j) :
    ∑ j : Fin m, a j ^ p ≤ ∑ j : Fin m, b j ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hpg
  · have hfull := hmaj m le_rfl
    have hF : Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true j.2 trivial
    simpa [hF] using hfull
  let d : Fin m → ℝ := fun j ↦ p * a j ^ (p - 1)
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦
    mul_nonneg (by linarith) (Real.rpow_nonneg (ha_nn j) _)
  have hd_anti : Antitone d := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha_nn j) (ha_anti hij) (by linarith))
      (by linarith)
  have htan : ∀ j : Fin m, a j ^ p - b j ^ p ≤ d j * (a j - b j) := fun j ↦ by
    rcases eq_or_lt_of_le (ha_nn j) with ha0 | hapos
    · have haeq : a j = 0 := ha0.symm
      rw [haeq, Real.zero_rpow (by linarith)]
      have hd0 : d j = 0 := by dsimp [d]; rw [haeq, Real.zero_rpow (by linarith), mul_zero]
      rw [hd0, zero_mul, zero_sub]
      exact neg_nonpos.mpr (Real.rpow_nonneg (hb_nn j) _)
    · have hp_pos : 0 < p := by linarith
      have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (by linarith)
      have hconj : Real.HolderConjugate p (p / (p - 1)) :=
        Real.holderConjugate_iff.mpr ⟨hpg, by field_simp; ring⟩
      have hy := Real.geom_mean_le_arith_mean2_weighted
        (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)
        (Real.rpow_nonneg (hb_nn j) p) (Real.rpow_nonneg hapos.le p)
        (by rw [hconj.inv_add_inv_eq_one])
      have hlhs : (b j ^ p) ^ p⁻¹ * (a j ^ p) ^ (p / (p - 1))⁻¹ = b j * a j ^ (p - 1) := by
        rw [← Real.rpow_mul (hb_nn j), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hapos.le, inv_div, mul_div_cancel₀ _ hp_pos.ne']
      have hmul : p * (b j * a j ^ (p - 1)) ≤ b j ^ p + (p - 1) * a j ^ p := by
        rw [hlhs] at hy
        have h2 := mul_le_mul_of_nonneg_left hy hp_pos.le
        have hsimp : p * (p⁻¹ * b j ^ p + (p / (p - 1))⁻¹ * a j ^ p) =
            b j ^ p + (p - 1) * a j ^ p := by field_simp
        linarith
      dsimp [d]
      have heq : p * a j ^ (p - 1) * a j = p * a j ^ p := by
        rw [mul_assoc, ← Real.rpow_add_one hapos.ne', sub_add_cancel]
      linarith
  have hsum_le : ∑ j : Fin m, (a j ^ p - b j ^ p) ≤ ∑ j : Fin m, d j * (a j - b j) :=
    Finset.sum_le_sum fun j _ ↦ htan j
  have hnonpos := sum_mul_sub_nonpos_of_majorized a b d hd_nn hd_anti hmaj
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith

end KyFanAndMajorization

/-! ### Section 2: Schatten `p`-norms (`1 ≤ p < ∞`) and Mirsky's theorem -/

section SchattenNorms

variable {𝕜 H₁ H₂ H₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]

/-- Extended-nonnegative **Schatten `p`-norm** `‖T‖_p := (∑' k, σ_k(T)^p)^(1/p)` in `ℝ≥0∞`. -/
def schattenNormENN (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (p : ℝ) : ℝ≥0∞ :=
  (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹

lemma schattenNormENN_one (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    schattenNormENN T hT 1 = ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) := by
  simp [schattenNormENN]

lemma schattenNormENN_two_sq (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) :
    schattenNormENN T hT 2 ^ 2 = hsNormSqENN T hT := by
  unfold schattenNormENN hsNormSqENN
  rw [← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (singValSeq_nonneg T hT k), ENNReal.rpow_ofNat]

lemma schattenNormENN_zero (h0 : IsCompactOperator (0 : H₁ →L[𝕜] H₂)) {p : ℝ} (hp : 0 < p) :
    schattenNormENN (0 : H₁ →L[𝕜] H₂) h0 p = 0 := by
  unfold schattenNormENN
  have hzero : ∀ k : ℕ, singValSeq (0 : H₁ →L[𝕜] H₂) h0 k = 0 := fun k ↦ by
    have hle := singValSeq_antitone (0 : H₁ →L[𝕜] H₂) h0 (Nat.zero_le k)
    rw [singValSeq_zero_eq_norm, norm_zero] at hle
    exact le_antisymm hle (singValSeq_nonneg _ _ k)
  simp [hzero, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

lemma opNorm_le_schattenNormENN (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    {p : ℝ} (hp : 0 < p) : ENNReal.ofReal ‖T‖ ≤ schattenNormENN T hT p := by
  unfold schattenNormENN
  rw [← singValSeq_zero_eq_norm T hT]
  calc ENNReal.ofReal (singValSeq T hT 0)
      = (ENNReal.ofReal (singValSeq T hT 0) ^ p) ^ p⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow
          (ENNReal.le_tsum (f := fun k ↦ ENNReal.ofReal (singValSeq T hT k) ^ p) 0)
          (inv_nonneg.mpr hp.le)

lemma schattenNormENN_eq_zero_iff (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    {p : ℝ} (hp : 0 < p) : schattenNormENN T hT p = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hle := opNorm_le_schattenNormENN T hT hp
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg T))
  · rintro rfl; exact schattenNormENN_zero hT hp

lemma schattenNormENN_smul (c : 𝕜) (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    {p : ℝ} (hp : 0 < p) :
    schattenNormENN (c • T) (hT.smul c) p = ENNReal.ofReal ‖c‖ * schattenNormENN T hT p := by
  have hsing : ∀ k : ℕ, singValSeq (c • T) (hT.smul c) k = ‖c‖ * singValSeq T hT k := fun k ↦ by
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul, norm_zero, zero_mul]
      have h0_c : IsCompactOperator (0 : H₁ →L[𝕜] H₂) := by
        simpa [zero_smul] using hT.smul (0 : 𝕜)
      have hle := singValSeq_antitone (0 : H₁ →L[𝕜] H₂) h0_c (Nat.zero_le k)
      rw [singValSeq_zero_eq_norm, norm_zero] at hle
      exact le_antisymm hle (singValSeq_nonneg _ _ k)
    · have hle : ∀ (a : 𝕜) (A : H₁ →L[𝕜] H₂) (hA : IsCompactOperator A),
          singValSeq (a • A) (hA.smul a) k ≤ ‖a‖ * singValSeq A hA k := fun a A hA ↦ by
        have h := singValSeq_comp_left_le (a • ContinuousLinearMap.id 𝕜 H₂) A hA k
        have hnorm : ‖a • ContinuousLinearMap.id 𝕜 H₂‖ ≤ ‖a‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ by simp [norm_smul]
        have hcomp_a : IsCompactOperator ((a • ContinuousLinearMap.id 𝕜 H₂).comp A) :=
          hA.clm_comp (a • ContinuousLinearMap.id 𝕜 H₂)
        exact (show singValSeq (a • A) (hA.smul a) k =
          singValSeq ((a • ContinuousLinearMap.id 𝕜 H₂).comp A) hcomp_a k from rfl) ▸
          h.trans (mul_le_mul_of_nonneg_right hnorm (singValSeq_nonneg A hA k))
      refine le_antisymm (hle c T hT) ?_
      have h2 := hle c⁻¹ (c • T) (hT.smul c)
      have heq : c⁻¹ • (c • T) = T := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hseq : singValSeq (c⁻¹ • (c • T)) ((hT.smul c).smul c⁻¹) k = singValSeq T hT k := by
        congr 1
      rw [hseq, norm_inv] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul
  unfold schattenNormENN
  simp_rw [hsing, ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

/-- **Exact Schatten `p`-norm triangle inequality** (`1 ≤ p < ∞`):
`‖T + S‖_p ≤ ‖T‖_p + ‖S‖_p` via Ky Fan subadditivity + Karamata majorization + Minkowski.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Schatten norms)" (relation := adapted)]
theorem schattenNormENN_add_le (T S : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    (hS : IsCompactOperator S) {p : ℝ} (hp : 1 ≤ p) :
    schattenNormENN (T + S) (hT.add hS) p ≤ schattenNormENN T hT p + schattenNormENN S hS p := by
  have hp_pos : 0 < p := by linarith
  have hfin_le : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq (T + S) (hT.add hS) j) ^ p) ^ p⁻¹ ≤
        schattenNormENN T hT p + schattenNormENN S hS p := fun m ↦ by
    let a : Fin m → ℝ := fun j ↦ singValSeq (T + S) (hT.add hS) j.1
    let b : Fin m → ℝ := fun j ↦ singValSeq T hT j.1 + singValSeq S hS j.1
    have hmaj : ∀ k : ℕ, k ≤ m →
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), a j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), b j := fun k hk ↦ by
      have hF : ∀ f : ℕ → ℝ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), f j.1 =
            ∑ r ∈ Finset.range k, f r := fun f ↦
        Finset.sum_nbij (fun j : Fin m ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
            by simp [Finset.mem_range.mp hr], rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hF (singValSeq (T + S) (hT.add hS)),
        hF (fun r ↦ singValSeq T hT r + singValSeq S hS r), Finset.sum_add_distrib]
      exact kyFanNorm_add_le T S hT hS k
    have hkar := majorization_rpow_le hp a b
      (fun j ↦ singValSeq_nonneg _ _ j.1)
      (fun j ↦ add_nonneg (singValSeq_nonneg T hT j.1) (singValSeq_nonneg S hS j.1))
      (fun _ _ hij ↦ singValSeq_antitone _ _ hij) hmaj
    have hkar_enn : ∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq (T + S) (hT.add hS) j) ^ p ≤
        ∑ j ∈ Finset.range m,
          (ENNReal.ofReal (singValSeq T hT j) + ENNReal.ofReal (singValSeq S hS j)) ^ p := by
      have hL : ∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq (T + S) (hT.add hS) j) ^ p =
          ENNReal.ofReal (∑ j : Fin m, a j ^ p) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg (singValSeq_nonneg _ _ _) _),
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦
          ENNReal.ofReal_rpow_of_nonneg (singValSeq_nonneg _ _ _) hp_pos.le
      have hR : ∑ j ∈ Finset.range m,
            (ENNReal.ofReal (singValSeq T hT j) + ENNReal.ofReal (singValSeq S hS j)) ^ p =
          ENNReal.ofReal (∑ j : Fin m, b j ^ p) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Real.rpow_nonneg
            (add_nonneg (singValSeq_nonneg T hT _) (singValSeq_nonneg S hS _)) _),
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.ofReal_add (singValSeq_nonneg T hT _) (singValSeq_nonneg S hS _),
          ENNReal.ofReal_rpow_of_nonneg
            (add_nonneg (singValSeq_nonneg T hT _) (singValSeq_nonneg S hS _)) hp_pos.le]
      rw [hL, hR]; exact ENNReal.ofReal_le_ofReal hkar
    have hmink := ENNReal.Lp_add_le (Finset.range m)
      (fun j ↦ ENNReal.ofReal (singValSeq T hT j))
      (fun j ↦ ENNReal.ofReal (singValSeq S hS j)) hp
    calc (∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq (T + S) (hT.add hS) j) ^ p) ^ p⁻¹
        ≤ (∑ j ∈ Finset.range m,
            (ENNReal.ofReal (singValSeq T hT j) +
              ENNReal.ofReal (singValSeq S hS j)) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow hkar_enn (inv_nonneg.mpr hp_pos.le)
      _ ≤ (∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq T hT j) ^ p) ^ p⁻¹ +
            (∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq S hS j) ^ p) ^ p⁻¹ := by
          simpa [one_div] using hmink
      _ ≤ schattenNormENN T hT p + schattenNormENN S hS p :=
          add_le_add
            (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (inv_nonneg.mpr hp_pos.le))
            (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (inv_nonneg.mpr hp_pos.le))
  unfold schattenNormENN
  rw [ENNReal.tsum_eq_iSup_nat]
  have hbound : ⨆ m : ℕ,
      ∑ j ∈ Finset.range m, ENNReal.ofReal (singValSeq (T + S) (hT.add hS) j) ^ p ≤
      (schattenNormENN T hT p + schattenNormENN S hS p) ^ p :=
    iSup_le fun m ↦ by
      have hm := ENNReal.rpow_le_rpow (hfin_le m) hp_pos.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hm
  have := ENNReal.rpow_le_rpow hbound (inv_nonneg.mpr hp_pos.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one] at this

lemma schattenNormENN_comp_left_le (B : H₂ →L[𝕜] H₃) (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    {p : ℝ} (hp : 0 < p) :
    schattenNormENN (B.comp T) (hT.clm_comp B) p ≤ ENNReal.ofReal ‖B‖ * schattenNormENN T hT p := by
  unfold schattenNormENN
  have hle : ∑' k : ℕ, ENNReal.ofReal (singValSeq (B.comp T) (hT.clm_comp B) k) ^ p ≤
      ENNReal.ofReal ‖B‖ ^ p * ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (singValSeq_comp_left_le B T hT k)) hp.le
  calc (∑' k : ℕ, ENNReal.ofReal (singValSeq (B.comp T) (hT.clm_comp B) k) ^ p) ^ p⁻¹
      ≤ (ENNReal.ofReal ‖B‖ ^ p * ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp.le)
    _ = ENNReal.ofReal ‖B‖ * (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

lemma schattenNormENN_comp_right_le (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (C : H₃ →L[𝕜] H₁)
    {p : ℝ} (hp : 0 < p) :
    schattenNormENN (T.comp C) (hT.comp_clm C) p ≤ schattenNormENN T hT p * ENNReal.ofReal ‖C‖ := by
  unfold schattenNormENN
  have hle : ∑' k : ℕ, ENNReal.ofReal (singValSeq (T.comp C) (hT.comp_clm C) k) ^ p ≤
      (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) * ENNReal.ofReal ‖C‖ ^ p := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (singValSeq_nonneg T hT k)]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (singValSeq_comp_right_le T hT C k)) hp.le
  calc (∑' k : ℕ, ENNReal.ofReal (singValSeq (T.comp C) (hT.comp_clm C) k) ^ p) ^ p⁻¹
      ≤ ((∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) * ENNReal.ofReal ‖C‖ ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp.le)
    _ = (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹ * ENNReal.ofReal ‖C‖ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

lemma schattenNormENN_adjoint (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) (p : ℝ) :
    schattenNormENN T.adjoint (isCompactOperator_adjoint hT) p = schattenNormENN T hT p := by
  unfold schattenNormENN
  congr 1; exact tsum_congr fun k ↦ by rw [singValSeq_adjoint T hT k]

/-- Monotonicity of Schatten norms: `‖T‖_q ≤ ‖T‖_p` for `0 < p ≤ q`. -/
theorem schattenNormENN_mono (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    schattenNormENN T hT q ≤ schattenNormENN T hT p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set N := schattenNormENN T hT p
  by_cases htop : N = ⊤
  · simp [htop]
  by_cases h0 : N = 0
  · have hT0 : T = 0 := (schattenNormENN_eq_zero_iff T hT hp).mp h0
    subst hT0; rw [schattenNormENN_zero hT hq, h0]
  have hle : ∀ k : ℕ, ENNReal.ofReal (singValSeq T hT k) ≤ N := fun k ↦ by
    unfold N schattenNormENN
    calc ENNReal.ofReal (singValSeq T hT k)
        = (ENNReal.ofReal (singValSeq T hT k) ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (singValSeq T hT j) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow
            (ENNReal.le_tsum (f := fun j ↦ ENNReal.ofReal (singValSeq T hT j) ^ p) k)
            (inv_nonneg.mpr hp.le)
  have hsum_le : ∑' k : ℕ, (ENNReal.ofReal (singValSeq T hT k) / N) ^ q ≤ 1 := by
    calc ∑' k : ℕ, (ENNReal.ofReal (singValSeq T hT k) / N) ^ q
        ≤ ∑' k : ℕ, (ENNReal.ofReal (singValSeq T hT k) / N) ^ p :=
          ENNReal.tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow_of_exponent_ge
            (ENNReal.div_le_of_le_mul (by simpa using hle k)) hpq
      _ = (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p) / N ^ p := by
          simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp.le, div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ = 1 := by
          have hNp : N ^ p = ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ p := by
            unfold N schattenNormENN
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
          rw [← hNp]
          exact ENNReal.div_self (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne'
            (ENNReal.rpow_ne_top_of_nonneg hp.le htop)
  have hq_le : ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ q ≤ N ^ q := by
    have hdiv : (∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ^ q) / N ^ q ≤ 1 := by
      simp only [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.inv_rpow, ENNReal.tsum_mul_right] at hsum_le ⊢
      exact hsum_le
    have hmul := (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hq.le htop))).mp hdiv
    simpa using hmul
  unfold schattenNormENN
  have := ENNReal.rpow_le_rpow hq_le (inv_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at this

/-- **Mirsky's Theorem (1960) in ALL Schatten-`p` Norms (`0 < p < ∞`)**:
for any compact `T : H₁ →L[𝕜] H₂` and any `k : ℕ`, the rank-`≤ k` truncated SVD attains the
exact minimum Schatten-`p` approximation error `(∑' j, σ_{k+j}(T)^p)^(1/p)`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Best finite-rank approximation in Schatten norms)"
  (relation := adapted)]
theorem mirsky_eckart_young_schatten (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T)
    (k : ℕ) {p : ℝ} (hp : 0 < p) :
    let hTk := isCompactOperator_of_finiteDimensional_range' (finrank_range_truncSVD_le T hT k).1
    FiniteDimensional 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (truncSVD T hT k).toLinearMap) ≤ k ∧
      schattenNormENN (T - truncSVD T hT k) (hT.sub hTk) p =
        (∑' j : ℕ, ENNReal.ofReal (singValSeq T hT (k + j)) ^ p) ^ p⁻¹ ∧
      ∀ A : H₁ →L[𝕜] H₂, (hA_fd : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap)) →
        Module.finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ k →
        (∑' j : ℕ, ENNReal.ofReal (singValSeq T hT (k + j)) ^ p) ^ p⁻¹ ≤
          schattenNormENN (T - A) (hT.sub (isCompactOperator_of_finiteDimensional_range' hA_fd))
            p := by
  refine ⟨(finrank_range_truncSVD_le T hT k).1, (finrank_range_truncSVD_le T hT k).2, ?_, ?_⟩
  · unfold schattenNormENN
    congr 1; exact tsum_congr fun j ↦ by rw [singValSeq_sub_truncSVD T hT k j]
  · intro A hA_fd hA_rk
    unfold schattenNormENN
    refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j ↦ ?_) (inv_nonneg.mpr hp.le)
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (singValSeq_add_rank_le T hT A hA_fd hA_rk j)) hp.le

end SchattenNorms

/-! ### Section 3: Trace-class operators, basis-independent trace, cyclicity, and duality -/

section TraceClass

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- A compact operator `T : H₁ →L[𝕜] H₂` is **trace-class** (`T ∈ 𝔖₁`) iff `‖T‖₁ < ⊤`. -/
def IsTraceClass (T : H₁ →L[𝕜] H₂) (hT : IsCompactOperator T) : Prop :=
  schattenNormENN T hT 1 < ⊤

/-- Spectral trace `Tr(T) := ∑' i, σ_i ⟪v_i, u_i⟫` of a compact endomorphism `T : H →L[𝕜] H`. -/
def spectralTrace (T : H →L[𝕜] H) (hT : IsCompactOperator T) : 𝕜 :=
  ∑' i : singIdx T hT, (singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (leftSingVec T hT i)

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (htop : ∑' n : ℕ, ENNReal.ofReal (f n) ≠ ⊤) : Summable f :=
  summable_of_sum_le hf (c := (∑' n : ℕ, ENNReal.ofReal (f n)).toReal) fun s ↦ by
    have h1 : ENNReal.ofReal (∑ n ∈ s, f n) ≤ ∑' n : ℕ, ENNReal.ofReal (f n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf n]; exact ENNReal.sum_le_tsum s
    have h2 := ENNReal.toReal_mono htop h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hf n)] at h2

lemma summable_singVal_of_isTraceClass {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) : Summable (singVal T hT) := by
  have h1 : ∑' k : ℕ, ENNReal.ofReal (singValSeq T hT k) ≠ ⊤ := by
    have := hTC.ne; rwa [schattenNormENN_one] at this
  exact ((summable_of_tsum_ofReal_ne_top (singValSeq_nonneg T hT) h1).comp_injective
    Subtype.val_injective).congr fun i ↦ singValSeq_eq_singVal T hT i

lemma tsum_singVal_eq_toReal {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) :
    ∑' i : singIdx T hT, singVal T hT i = (schattenNormENN T hT 1).toReal := by
  have hsum := summable_singVal_of_isTraceClass hTC
  have hsupp : Function.support (fun k : ℕ ↦ ENNReal.ofReal (singValSeq T hT k)) ⊆
      Set.range (Subtype.val : singIdx T hT → ℕ) := fun k hk ↦ by
    cases hd : deflationSeq (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) k with
    | none =>
      exfalso; apply hk
      change ENNReal.ofReal (singValSeq T hT k) = 0
      simp [singValSeq, eigValSeq, hd]
    | some _ => exact ⟨⟨k, by simp [hd]⟩, rfl⟩
  rw [schattenNormENN_one, ← tsum_subtype_eq_of_support_subset hsupp]
  let e : singIdx T hT ≃ Set.range (Subtype.val : singIdx T hT → ℕ) :=
    Equiv.ofInjective Subtype.val Subtype.val_injective
  rw [← e.tsum_eq]
  have heq : ∑' i : singIdx T hT, ENNReal.ofReal (singValSeq T hT i.1) =
      ENNReal.ofReal (∑' i : singIdx T hT, singVal T hT i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (singVal_pos T hT i).le) hsum]
    exact tsum_congr fun i ↦ by rw [singValSeq_eq_singVal T hT i]
  change ∑' i : singIdx T hT, singVal T hT i =
    (∑' i : singIdx T hT, ENNReal.ofReal (singValSeq T hT i.1)).toReal
  rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ (singVal_pos T hT i).le)]

lemma isTraceClass_add {T S : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T} {hS : IsCompactOperator S}
    (hTC_T : IsTraceClass T hT) (hTC_S : IsTraceClass S hS) :
    IsTraceClass (T + S) (hT.add hS) :=
  (schattenNormENN_add_le T S hT hS le_rfl).trans_lt (ENNReal.add_lt_top.mpr ⟨hTC_T, hTC_S⟩)

lemma isTraceClass_smul (c : 𝕜) {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) : IsTraceClass (c • T) (hT.smul c) := by
  unfold IsTraceClass
  rw [schattenNormENN_smul c T hT zero_lt_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTC

lemma isTraceClass_comp_left {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]
    [CompleteSpace H₃] (B : H₂ →L[𝕜] H₃) {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) : IsTraceClass (B.comp T) (hT.clm_comp B) :=
  (schattenNormENN_comp_left_le B T hT zero_lt_one).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTC)

lemma isTraceClass_comp_right {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]
    [CompleteSpace H₃] {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T} (C : H₃ →L[𝕜] H₁)
    (hTC : IsTraceClass T hT) : IsTraceClass (T.comp C) (hT.comp_clm C) :=
  (schattenNormENN_comp_right_le T hT C zero_lt_one).trans_lt
    (ENNReal.mul_lt_top hTC ENNReal.ofReal_lt_top)

lemma isTraceClass_adjoint {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) : IsTraceClass T.adjoint (isCompactOperator_adjoint hT) := by
  unfold IsTraceClass; rwa [schattenNormENN_adjoint]

/-- Generic Fubini swap for absolutely summable double sums into a Banach space `E`. -/
private lemma summable_tsum_swap_of_norm {E I ι : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : I → ι → E)
    (hrow : ∀ i : I, Summable fun α : ι ↦ ‖F i α‖)
    (hcol_bd : Summable fun i : I ↦ ∑' α : ι, ‖F i α‖) :
    Summable (fun p : I × ι ↦ F p.1 p.2) ∧
      Summable (fun α : ι ↦ ∑' i : I, F i α) ∧
      ∑' α : ι, ∑' i : I, F i α = ∑' i : I, ∑' α : ι, F i α := by
  have hnorm : Summable (fun p : I × ι ↦ ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hrow, hcol_bd⟩
  have hF : Summable (fun p : I × ι ↦ F p.1 p.2) := hnorm.of_norm
  have hnorm_swap : Summable (fun p : ι × I ↦ ‖F p.2 p.1‖) :=
    hnorm.comp_injective (Equiv.prodComm ι I).injective
  have hsplit := (summable_prod_of_nonneg (fun p : ι × I ↦ norm_nonneg (F p.2 p.1))).mp hnorm_swap
  have hcol : Summable (fun α : ι ↦ ∑' i : I, F i α) :=
    Summable.of_norm_bounded hsplit.2 fun α ↦ norm_tsum_le_tsum_norm (hsplit.1 α)
  have hcomm : ∑' α : ι, ∑' i : I, F i α = ∑' i : I, ∑' α : ι, F i α := hF.tsum_comm
  exact ⟨hF, hcol, hcomm⟩

omit [CompleteSpace H] in
/-- Shared Fubini helper for rank-1 operator expansions summed over an arbitrary `HilbertBasis`:
if `∑_i σ_i < ∞` and `‖f₁ i‖ ≤ M₁`, `‖f₂ i‖ ≤ M₂`, then the double sum swaps and collapses by
Parseval to `∑_i σ_i ⟪f₁ i, f₂ i⟫`. -/
private lemma trace_double_sum {I ι : Type*} (b : HilbertBasis ι 𝕜 H)
    {σ : I → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_sum : Summable σ)
    (f₁ f₂ : I → H) {M₁ M₂ : ℝ} (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hf₁ : ∀ i, ‖f₁ i‖ ≤ M₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ M₂) :
    Summable (fun p : I × ι ↦
      (σ p.1 : 𝕜) * (inner 𝕜 (f₁ p.1) (b p.2) * inner 𝕜 (b p.2) (f₂ p.1))) ∧
    Summable (fun α : ι ↦ ∑' i : I,
      (σ i : 𝕜) * (inner 𝕜 (f₁ i) (b α) * inner 𝕜 (b α) (f₂ i))) ∧
    ∑' α : ι, ∑' i : I, (σ i : 𝕜) * (inner 𝕜 (f₁ i) (b α) * inner 𝕜 (b α) (f₂ i)) =
      ∑' i : I, (σ i : 𝕜) * inner 𝕜 (f₁ i) (f₂ i) := by
  let F : I → ι → 𝕜 := fun i α ↦ (σ i : 𝕜) * (inner 𝕜 (f₁ i) (b α) * inner 𝕜 (b α) (f₂ i))
  have hpt : ∀ i α, ‖F i α‖ ≤
      (σ i / 2) * (‖inner 𝕜 (b α) (f₁ i)‖ ^ 2 + ‖inner 𝕜 (b α) (f₂ i)‖ ^ 2) := fun i α ↦ by
    dsimp [F]
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hσ_nn i),
      ← inner_conj_symm (f₁ i) (b α), RCLike.norm_conj]
    have hsq := sq_nonneg (‖inner 𝕜 (b α) (f₁ i)‖ - ‖inner 𝕜 (b α) (f₂ i)‖)
    have ham : ‖inner 𝕜 (b α) (f₁ i)‖ * ‖inner 𝕜 (b α) (f₂ i)‖ ≤
        (‖inner 𝕜 (b α) (f₁ i)‖ ^ 2 + ‖inner 𝕜 (b α) (f₂ i)‖ ^ 2) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left ham (hσ_nn i)
    linarith
  have hrow : ∀ i : I, Summable (fun α : ι ↦ ‖F i α‖) := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpt i)
      (((b.orthonormal.inner_products_summable (f₁ i)).add
        (b.orthonormal.inner_products_summable (f₂ i))).mul_left (σ i / 2))
  have hrow_le : ∀ i : I, ∑' α : ι, ‖F i α‖ ≤ ((M₁ ^ 2 + M₂ ^ 2) / 2) * σ i := fun i ↦ by
    have h1 := b.orthonormal.inner_products_summable (f₁ i)
    have h2 := b.orthonormal.inner_products_summable (f₂ i)
    have hbd := Summable.tsum_le_tsum (hpt i) (hrow i) ((h1.add h2).mul_left (σ i / 2))
    rw [tsum_mul_left, h1.tsum_add h2] at hbd
    have h1_le := (b.orthonormal.tsum_inner_products_le (f₁ i)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hf₁ i) 2)
    have h2_le := (b.orthonormal.tsum_inner_products_le (f₂ i)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hf₂ i) 2)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le)
      (div_nonneg (hσ_nn i) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hcol_bd : Summable fun i : I ↦ ∑' α : ι, ‖F i α‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      hrow_le (hσ_sum.mul_left _)
  obtain ⟨hF, hcol, hcomm⟩ := summable_tsum_swap_of_norm F hrow hcol_bd
  refine ⟨hF, hcol, hcomm.trans (tsum_congr fun i ↦ ?_)⟩
  dsimp [F]; rw [tsum_mul_left]
  congr 1; exact (b.hasSum_inner_mul_inner (f₁ i) (f₂ i)).tsum_eq

/-- **Basis Independence of the Trace**: for ANY `IsTraceClass T` and ANY `HilbertBasis ι 𝕜 H`
(even uncountable), `∑' α : ι, ⟪b α, T (b α)⟫ = spectralTrace T hT`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Trace of trace-class operators)" (relation := adapted)]
theorem opTrace_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    {T : H →L[𝕜] H} {hT : IsCompactOperator T} (hTC : IsTraceClass T hT) :
    Summable (fun α : ι ↦ inner 𝕜 (b α) (T (b α))) ∧
      ∑' α : ι, inner 𝕜 (b α) (T (b α)) = spectralTrace T hT := by
  have hv := rightSingVec_orthonormal T hT
  have hu := leftSingVec_orthonormal T hT
  have hschmidt := (compact_svd T hT).2.2.2.2.2.2.2.1
  have hdb := trace_double_sum b (fun i ↦ (singVal_pos T hT i).le)
    (summable_singVal_of_isTraceClass hTC) (rightSingVec T hT) (leftSingVec T hT)
    zero_le_one zero_le_one (fun i ↦ (hv.1 i).le) (fun i ↦ (hu.1 i).le)
  have hα : ∀ α : ι, (∑' i : singIdx T hT, (singVal T hT i : 𝕜) *
      (inner 𝕜 (rightSingVec T hT i) (b α) * inner 𝕜 (b α) (leftSingVec T hT i))) =
      inner 𝕜 (b α) (T (b α)) := fun α ↦
    (((hschmidt (b α)).map (innerSL 𝕜 (b α)) (innerSL 𝕜 (b α)).continuous).congr_fun fun i ↦ by
      change (singVal T hT i : 𝕜) * (inner 𝕜 (rightSingVec T hT i) (b α) *
          inner 𝕜 (b α) (leftSingVec T hT i)) =
        inner 𝕜 (b α) (((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (b α)) •
          leftSingVec T hT i)
      rw [inner_smul_right]; ring).tsum_eq
  exact ⟨hdb.2.1.congr hα, by
    rw [show ∑' α : ι, inner 𝕜 (b α) (T (b α)) = _ from tsum_congr fun α ↦ (hα α).symm]
    exact hdb.2.2⟩

lemma opTrace_add {T S : H →L[𝕜] H} {hT : IsCompactOperator T} {hS : IsCompactOperator S}
    (hTC_T : IsTraceClass T hT) (hTC_S : IsTraceClass S hS) :
    spectralTrace (T + S) (hT.add hS) = spectralTrace T hT + spectralTrace S hS := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 H
  have h1 := opTrace_eq_tsum_basis b (isTraceClass_add hTC_T hTC_S)
  have h2 := opTrace_eq_tsum_basis b hTC_T
  have h3 := opTrace_eq_tsum_basis b hTC_S
  rw [← h1.2, ← h2.2, ← h3.2, ← h2.1.tsum_add h3.1]
  exact tsum_congr fun α ↦ by rw [add_apply, inner_add_right]

lemma opTrace_smul (c : 𝕜) {T : H →L[𝕜] H} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) :
    spectralTrace (c • T) (hT.smul c) = c * spectralTrace T hT := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 H
  have h1 := opTrace_eq_tsum_basis b (isTraceClass_smul c hTC)
  have h2 := opTrace_eq_tsum_basis b hTC
  rw [← h1.2, ← h2.2, ← tsum_mul_left]
  exact tsum_congr fun α ↦ by rw [smul_apply, inner_smul_right]

lemma opTrace_adjoint {T : H →L[𝕜] H} {hT : IsCompactOperator T} (hTC : IsTraceClass T hT) :
    spectralTrace T.adjoint (isCompactOperator_adjoint hT) =
      starRingEnd 𝕜 (spectralTrace T hT) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 H
  have h1 := opTrace_eq_tsum_basis b (isTraceClass_adjoint hTC)
  have h2 := opTrace_eq_tsum_basis b hTC
  rw [← h1.2, ← h2.2]
  have hc := (h2.1.hasSum.map (starRingEnd 𝕜) RCLike.continuous_conj).tsum_eq
  rw [← hc]
  exact tsum_congr fun α ↦ by
    change inner 𝕜 (b α) (T.adjoint (b α)) = starRingEnd 𝕜 (inner 𝕜 (b α) (T (b α)))
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

lemma norm_opTrace_le {T : H →L[𝕜] H} {hT : IsCompactOperator T} (hTC : IsTraceClass T hT) :
    ENNReal.ofReal ‖spectralTrace T hT‖ ≤ schattenNormENN T hT 1 := by
  have hv := rightSingVec_orthonormal T hT
  have hu := leftSingVec_orthonormal T hT
  have hσ_sum := summable_singVal_of_isTraceClass hTC
  have hterm_le : ∀ i : singIdx T hT,
      ‖(singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (leftSingVec T hT i)‖ ≤
        singVal T hT i := fun i ↦ by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (singVal_pos T hT i)]
    exact mul_le_of_le_one_right (singVal_pos T hT i).le
      ((norm_inner_le_norm _ _).trans (by rw [hv.1 i, hu.1 i, mul_one]))
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hσ_sum
  have hnorm_le : ‖spectralTrace T hT‖ ≤ ∑' i : singIdx T hT, singVal T hT i :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hterm_le hnorm_sum hσ_sum)
  rw [← ENNReal.ofReal_toReal hTC.ne, ← tsum_singVal_eq_toReal hTC]
  exact ENNReal.ofReal_le_ofReal hnorm_le

lemma norm_opTrace_comp_le (B : H →L[𝕜] H) {T : H →L[𝕜] H} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) :
    ENNReal.ofReal ‖spectralTrace (B.comp T) (hT.clm_comp B)‖ ≤
      ENNReal.ofReal ‖B‖ * schattenNormENN T hT 1 :=
  (norm_opTrace_le (isTraceClass_comp_left B hTC)).trans
    (schattenNormENN_comp_left_le B T hT zero_lt_one)

/-- **Exact Trace Cyclicity**: `Tr(B ∘ T) = Tr(T ∘ B)` for ANY bounded `B : H →L[𝕜] H` and ANY
trace-class `T : H →L[𝕜] H`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Cyclicity of the trace)" (relation := adapted)]
theorem opTrace_comp_comm (B : H →L[𝕜] H) {T : H →L[𝕜] H} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) :
    spectralTrace (B.comp T) (hT.clm_comp B) = spectralTrace (T.comp B) (hT.comp_clm B) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 H
  have hL := opTrace_eq_tsum_basis b (isTraceClass_comp_left B hTC)
  have hR := opTrace_eq_tsum_basis b (isTraceClass_comp_right B hTC)
  have hv := rightSingVec_orthonormal T hT
  have hu := leftSingVec_orthonormal T hT
  have hσ_sum := summable_singVal_of_isTraceClass hTC
  have hschmidt := (compact_svd T hT).2.2.2.2.2.2.2.1
  have hdb_L := trace_double_sum b (fun i ↦ (singVal_pos T hT i).le) hσ_sum
    (rightSingVec T hT) (fun i ↦ B (leftSingVec T hT i)) zero_le_one (norm_nonneg B)
    (fun i ↦ (hv.1 i).le) (fun i ↦ (B.le_opNorm _).trans (by rw [hu.1 i, mul_one]))
  have hdb_R := trace_double_sum b (fun i ↦ (singVal_pos T hT i).le) hσ_sum
    (fun i ↦ B.adjoint (rightSingVec T hT i)) (leftSingVec T hT) (norm_nonneg B) zero_le_one
    (fun i ↦ (B.adjoint.le_opNorm _).trans
      (by rw [ContinuousLinearMap.adjoint.norm_map, hv.1 i, mul_one]))
    (fun i ↦ (hu.1 i).le)
  have hα_L : ∀ α : w, (∑' i : singIdx T hT, (singVal T hT i : 𝕜) *
      (inner 𝕜 (rightSingVec T hT i) (b α) * inner 𝕜 (b α) (B (leftSingVec T hT i)))) =
      inner 𝕜 (b α) ((B.comp T) (b α)) := fun α ↦
    ((((hschmidt (b α)).map B B.continuous).map
      (innerSL 𝕜 (b α)) (innerSL 𝕜 (b α)).continuous).congr_fun fun i ↦ by
      change (singVal T hT i : 𝕜) * (inner 𝕜 (rightSingVec T hT i) (b α) *
          inner 𝕜 (b α) (B (leftSingVec T hT i))) =
        inner 𝕜 (b α) (B (((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (b α)) •
          leftSingVec T hT i))
      rw [map_smul, inner_smul_right]; ring).tsum_eq
  have hα_R : ∀ α : w, (∑' i : singIdx T hT, (singVal T hT i : 𝕜) *
      (inner 𝕜 (B.adjoint (rightSingVec T hT i)) (b α) * inner 𝕜 (b α) (leftSingVec T hT i))) =
      inner 𝕜 (b α) ((T.comp B) (b α)) := fun α ↦
    (((hschmidt (B (b α))).map
      (innerSL 𝕜 (b α)) (innerSL 𝕜 (b α)).continuous).congr_fun fun i ↦ by
      change (singVal T hT i : 𝕜) * (inner 𝕜 (B.adjoint (rightSingVec T hT i)) (b α) *
          inner 𝕜 (b α) (leftSingVec T hT i)) =
        inner 𝕜 (b α) (((singVal T hT i : 𝕜) * inner 𝕜 (rightSingVec T hT i) (B (b α))) •
          leftSingVec T hT i)
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]; ring).tsum_eq
  rw [← hL.2, ← hR.2,
    show ∑' α, inner 𝕜 (b α) ((B.comp T) (b α)) = _ from tsum_congr fun α ↦ (hα_L α).symm,
    show ∑' α, inner 𝕜 (b α) ((T.comp B) (b α)) = _ from tsum_congr fun α ↦ (hα_R α).symm,
    hdb_L.2.2, hdb_R.2.2]
  exact tsum_congr fun i ↦ by rw [ContinuousLinearMap.adjoint_inner_left]

/-- **Exact Trace-Norm Duality**: for any trace-class `T : H₁ →L[𝕜] H₂`,
`‖T‖₁ = ⨆ (B : {B : H₂ →L[𝕜] H₁ // ‖B‖ ≤ 1}), ‖Tr(B ∘ T)‖` (attained by the polar adjoint
`U†`). Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Duality of trace norm)" (relation := adapted)]
theorem traceNorm_eq_sup_dual {T : H₁ →L[𝕜] H₂} {hT : IsCompactOperator T}
    (hTC : IsTraceClass T hT) :
    schattenNormENN T hT 1 =
      ⨆ B : {B : H₂ →L[𝕜] H₁ // ‖B‖ ≤ 1},
        ENNReal.ofReal ‖spectralTrace (B.1.comp T) (hT.clm_comp B.1)‖ := by
  have : Nonempty {B : H₂ →L[𝕜] H₁ // ‖B‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have hle_all : ∀ B : {B : H₂ →L[𝕜] H₁ // ‖B‖ ≤ 1},
      ENNReal.ofReal ‖spectralTrace (B.1.comp T) (hT.clm_comp B.1)‖ ≤
        schattenNormENN T hT 1 := fun ⟨B, hB1⟩ ↦
    calc ENNReal.ofReal ‖spectralTrace (B.comp T) (hT.clm_comp B)‖
        ≤ schattenNormENN (B.comp T) (hT.clm_comp B) 1 :=
          norm_opTrace_le (isTraceClass_comp_left B hTC)
      _ ≤ ENNReal.ofReal ‖B‖ * schattenNormENN T hT 1 :=
          schattenNormENN_comp_left_le B T hT zero_lt_one
      _ ≤ 1 * schattenNormENN T hT 1 :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hB1) zero_le
      _ = schattenNormENN T hT 1 := one_mul _
  refine le_antisymm ?_ (ciSup_le hle_all)
  obtain ⟨U, ⟨hU_abs, hU_ker, hU_isom, hU_left, _⟩, _⟩ := polar_decomposition hT
  have hU_norm : ‖U.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    set K := (LinearMap.ker T.toLinearMap)ᗮ
    have hker_mem : x - K.starProjection x ∈ LinearMap.ker T.toLinearMap := by
      have := K.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal] at this
    calc ‖U x‖ = ‖U (K.starProjection x + (x - K.starProjection x))‖ :=
            congrArg (fun z ↦ ‖U z‖) (add_sub_cancel _ _).symm
      _ = ‖U (K.starProjection x)‖ := by rw [map_add, hU_ker _ hker_mem, add_zero]
      _ = ‖K.starProjection x‖ := hU_isom _ (K.starProjection_apply_mem x)
      _ ≤ ‖x‖ := K.norm_orthogonalProjectionOnto_apply_le x
  have hU_T_eq : U.adjoint.comp T = opAbs T hT := by
    calc U.adjoint.comp T = U.adjoint.comp (U.comp (opAbs T hT)) := by
            conv_lhs => rw [hU_abs]
      _ = (U.adjoint.comp U).comp (opAbs T hT) := rfl
      _ = (LinearMap.ker T.toLinearMap)ᗮ.starProjection.comp (opAbs T hT) := by rw [hU_left]
      _ = opAbs T hT := by
          ext x
          have hmem : opAbs T hT x ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
            rw [← eigSpan_gramOp_eq_orthogonal_ker T hT]
            have hsum := hasSum_spectralFunc (gramOp T) (isCompactOperator_gramOp hT)
              (isSelfAdjoint_gramOp T) (fun t ↦ (Real.sqrt t : 𝕜))
              (Real.sqrt_nonneg ‖gramOp T‖) (sqrt_eigVal_le_norm _ _) x
            exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
              (Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
                  (Submodule.subset_span (Set.mem_range_self i))))
          exact (LinearMap.ker T.toLinearMap)ᗮ.starProjection_eq_self_iff.mpr hmem
  have htr_val : spectralTrace (U.adjoint.comp T) (hT.clm_comp U.adjoint) =
      ((∑' i : singIdx T hT, singVal T hT i : ℝ) : 𝕜) := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 H₁
    rw [← (opTrace_eq_tsum_basis b (isTraceClass_comp_left U.adjoint hTC)).2]
    have hσ_sum := summable_singVal_of_isTraceClass hTC
    have hv := rightSingVec_orthonormal T hT
    have hdb := trace_double_sum b (fun i ↦ (singVal_pos T hT i).le) hσ_sum
      (rightSingVec T hT) (rightSingVec T hT) zero_le_one zero_le_one
      (fun i ↦ (hv.1 i).le) (fun i ↦ (hv.1 i).le)
    have hα : ∀ α : w, (∑' i : singIdx T hT, (singVal T hT i : 𝕜) *
        (inner 𝕜 (rightSingVec T hT i) (b α) * inner 𝕜 (b α) (rightSingVec T hT i))) =
        inner 𝕜 (b α) ((U.adjoint.comp T) (b α)) := fun α ↦ by
      rw [hU_T_eq]
      exact (((hasSum_spectralFunc (gramOp T) (isCompactOperator_gramOp hT)
        (isSelfAdjoint_gramOp T) (fun t ↦ (Real.sqrt t : 𝕜))
        (Real.sqrt_nonneg ‖gramOp T‖) (sqrt_eigVal_le_norm _ _) (b α)).map
        (innerSL 𝕜 (b α)) (innerSL 𝕜 (b α)).continuous).congr_fun fun i ↦ by
        change (singVal T hT i : 𝕜) * (inner 𝕜 (rightSingVec T hT i) (b α) *
            inner 𝕜 (b α) (rightSingVec T hT i)) =
          inner 𝕜 (b α) (((Real.sqrt (eigVal (gramOp T) _ _ i) : 𝕜) *
            inner 𝕜 (rightSingVec T hT i) (b α)) • rightSingVec T hT i)
        rw [inner_smul_right]; dsimp [singVal]; ring).tsum_eq
    rw [show ∑' α, inner 𝕜 (b α) ((U.adjoint.comp T) (b α)) = _ from
      tsum_congr fun α ↦ (hα α).symm, hdb.2.2]
    have hsimp : ∀ i : singIdx T hT, (singVal T hT i : 𝕜) *
        inner 𝕜 (rightSingVec T hT i) (rightSingVec T hT i) = (singVal T hT i : 𝕜) := fun i ↦ by
      rw [inner_self_eq_norm_sq_to_K, hv.1 i]; simp
    simp_rw [hsimp]
    exact (RCLike.ofRealCLM.hasSum hσ_sum.hasSum).tsum_eq
  refine le_ciSup_of_le ⟨schattenNormENN T hT 1, by rintro _ ⟨B, rfl⟩; exact hle_all B⟩
    ⟨U.adjoint, hU_norm⟩ ?_
  rw [htr_val, RCLike.norm_ofReal, abs_of_nonneg (tsum_nonneg fun i ↦ (singVal_pos T hT i).le),
    tsum_singVal_eq_toReal hTC, ENNReal.ofReal_toReal hTC.ne]

/-- **Hilbert–Schmidt Cauchy–Schwarz**: for any two Hilbert–Schmidt operators
`S, T : H →L[𝕜] H`, `S ∘ T` is trace-class and `|Tr(S ∘ T)| ≤ ‖S‖₂ ‖T‖₂`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Ch. 6 (Hilbert–Schmidt inner product)" (relation := adapted)]
theorem norm_opTrace_comp_hs_le {S T : H →L[𝕜] H}
    {hS : IsCompactOperator S} {hT : IsCompactOperator T}
    (hHS_S : schattenNormENN S hS 2 < ⊤) (hHS_T : schattenNormENN T hT 2 < ⊤) :
    IsTraceClass (S.comp T) (hT.clm_comp S) ∧
      ENNReal.ofReal ‖spectralTrace (S.comp T) (hT.clm_comp S)‖ ≤
        schattenNormENN S hS 2 * schattenNormENN T hT 2 := by
  have hs_adj_eq : hsNormSqENN S hS = hsNormSqENN S.adjoint (isCompactOperator_adjoint hS) := by
    rw [← schattenNormENN_two_sq, ← schattenNormENN_two_sq, schattenNormENN_adjoint]
  have hST : IsCompactOperator (S.comp T) := hT.clm_comp S
  have hkf_ST : ∀ k : ℕ, ENNReal.ofReal (kyFanNorm (S.comp T) hST k) ≤
      schattenNormENN S hS 2 * schattenNormENN T hT 2 := fun k ↦ by
    obtain ⟨m, hmk, hs, hn⟩ := prefix_isSome_of_le (S.comp T) hST k
    let e : Fin m → H := fun j ↦ rightSingVec (S.comp T) hST ⟨j.1, hs j.1 j.2⟩
    let f : Fin m → H := fun j ↦ leftSingVec (S.comp T) hST ⟨j.1, hs j.1 j.2⟩
    have he : Orthonormal 𝕜 e := orthonormal_iff_ite.mpr fun i j ↦ by
      have h := orthonormal_iff_ite.mp (rightSingVec_orthonormal (S.comp T) hST)
        ⟨i.1, hs i.1 i.2⟩ ⟨j.1, hs j.1 j.2⟩
      by_cases hij : i = j
      · subst hij; simpa [e] using h
      · simpa [e, hij, show (⟨i.1, hs i.1 i.2⟩ : singIdx (S.comp T) hST) ≠ ⟨j.1, hs j.1 j.2⟩ from
          fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
    have hf : Orthonormal 𝕜 f := orthonormal_iff_ite.mpr fun i j ↦ by
      have h := orthonormal_iff_ite.mp (leftSingVec_orthonormal (S.comp T) hST)
        ⟨i.1, hs i.1 i.2⟩ ⟨j.1, hs j.1 j.2⟩
      by_cases hij : i = j
      · subst hij; simpa [f] using h
      · simpa [f, hij, show (⟨i.1, hs i.1 i.2⟩ : singIdx (S.comp T) hST) ≠ ⟨j.1, hs j.1 j.2⟩ from
          fun heq ↦ hij (Fin.ext (congrArg Subtype.val heq))] using h
    have hST_eq : kyFanNorm (S.comp T) hST k =
        ∑ j : Fin m, RCLike.re (inner 𝕜 (S.adjoint (f j)) (T (e j))) := by
      have h1 : kyFanNorm (S.comp T) hST k = kyFanNorm (S.comp T) hST m := by
        unfold kyFanNorm; symm
        exact Finset.sum_subset (Finset.range_mono hmk) fun j hj hjm ↦ by
          have hnone := hn j (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hjm))
            (Finset.mem_range.mp hj)
          simp [singValSeq, eigValSeq, hnone]
      rw [h1]; unfold kyFanNorm; rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      change singValSeq (S.comp T) hST j.1 = RCLike.re (inner 𝕜 (f j) ((S.comp T) (e j)))
      rw [show (S.comp T) (e j) = (singVal (S.comp T) hST ⟨j.1, hs j.1 j.2⟩ : 𝕜) • f j from
          apply_rightSingVec (S.comp T) hST ⟨j.1, hs j.1 j.2⟩,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 j]
      simp [singValSeq_eq_singVal (S.comp T) hST ⟨j.1, hs j.1 j.2⟩]
    have hreal_bd : kyFanNorm (S.comp T) hST k ≤
        Real.sqrt (∑ j : Fin m, ‖S.adjoint (f j)‖ ^ 2) *
          Real.sqrt (∑ j : Fin m, ‖T (e j)‖ ^ 2) := by
      rw [hST_eq]
      exact (Finset.sum_le_sum fun j _ ↦
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
    have hS_bd : ENNReal.ofReal (∑ j : Fin m, ‖S.adjoint (f j)‖ ^ 2) ≤ hsNormSqENN S hS := by
      classical
      have hso : Orthonormal 𝕜 ((↑) : Set.range f → H) :=
        (orthonormal_subtype_range hf.linearIndependent.injective).mpr hf
      obtain ⟨w, b, hsub, hbw⟩ := hso.exists_hilbertBasis_extension
      rw [hs_adj_eq, ← hsNormSqENN_eq_tsum_basis b S.adjoint (isCompactOperator_adjoint hS),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      let g : Fin m → w := fun j ↦ ⟨f j, hsub (Set.mem_range_self j)⟩
      have hg_inj : Function.Injective g := fun _ _ h ↦
        hf.linearIndependent.injective (congrArg Subtype.val h)
      have himg : ∑ j ∈ Finset.univ.image g, ENNReal.ofReal (‖S.adjoint (b j)‖ ^ 2) =
          ∑ j : Fin m, ENNReal.ofReal (‖S.adjoint (b (g j))‖ ^ 2) :=
        Finset.sum_image fun _ _ _ _ h ↦ hg_inj h
      calc ∑ j : Fin m, ENNReal.ofReal (‖S.adjoint (f j)‖ ^ 2)
          = ∑ j : Fin m, ENNReal.ofReal (‖S.adjoint (b (g j))‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hbw]
        _ = ∑ j ∈ Finset.univ.image g, ENNReal.ofReal (‖S.adjoint (b j)‖ ^ 2) := himg.symm
        _ ≤ ∑' α : w, ENNReal.ofReal (‖S.adjoint (b α)‖ ^ 2) := ENNReal.sum_le_tsum _
    have hT_bd : ENNReal.ofReal (∑ j : Fin m, ‖T (e j)‖ ^ 2) ≤ hsNormSqENN T hT := by
      classical
      have hso : Orthonormal 𝕜 ((↑) : Set.range e → H) :=
        (orthonormal_subtype_range he.linearIndependent.injective).mpr he
      obtain ⟨w, b, hsub, hbw⟩ := hso.exists_hilbertBasis_extension
      rw [← hsNormSqENN_eq_tsum_basis b T hT,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      let g : Fin m → w := fun j ↦ ⟨e j, hsub (Set.mem_range_self j)⟩
      have hg_inj : Function.Injective g := fun _ _ h ↦
        he.linearIndependent.injective (congrArg Subtype.val h)
      have himg : ∑ j ∈ Finset.univ.image g, ENNReal.ofReal (‖T (b j)‖ ^ 2) =
          ∑ j : Fin m, ENNReal.ofReal (‖T (b (g j))‖ ^ 2) :=
        Finset.sum_image fun _ _ _ _ h ↦ hg_inj h
      calc ∑ j : Fin m, ENNReal.ofReal (‖T (e j)‖ ^ 2)
          = ∑ j : Fin m, ENNReal.ofReal (‖T (b (g j))‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hbw]
        _ = ∑ j ∈ Finset.univ.image g, ENNReal.ofReal (‖T (b j)‖ ^ 2) := himg.symm
        _ ≤ ∑' α : w, ENNReal.ofReal (‖T (b α)‖ ^ 2) := ENNReal.sum_le_tsum _
    calc ENNReal.ofReal (kyFanNorm (S.comp T) hST k)
        ≤ ENNReal.ofReal (Real.sqrt (∑ j : Fin m, ‖S.adjoint (f j)‖ ^ 2) *
            Real.sqrt (∑ j : Fin m, ‖T (e j)‖ ^ 2)) := ENNReal.ofReal_le_ofReal hreal_bd
      _ = ENNReal.ofReal (∑ j : Fin m, ‖S.adjoint (f j)‖ ^ 2) ^ ((2 : ℝ)⁻¹) *
            ENNReal.ofReal (∑ j : Fin m, ‖T (e j)‖ ^ 2) ^ ((2 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
          norm_num
      _ ≤ hsNormSqENN S hS ^ ((2 : ℝ)⁻¹) * hsNormSqENN T hT ^ ((2 : ℝ)⁻¹) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hS_bd (by norm_num))
            (ENNReal.rpow_le_rpow hT_bd (by norm_num))
      _ = schattenNormENN S hS 2 * schattenNormENN T hT 2 := by
          rw [← schattenNormENN_two_sq S hS, ← schattenNormENN_two_sq T hT,
            ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, ← ENNReal.rpow_mul,
            mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one]
  have hST_norm : schattenNormENN (S.comp T) hST 1 ≤
      schattenNormENN S hS 2 * schattenNormENN T hT 2 := by
    rw [schattenNormENN_one, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun k ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ singValSeq_nonneg _ _ j)]
      exact hkf_ST k
  have hTC_ST : IsTraceClass (S.comp T) hST :=
    hST_norm.trans_lt (ENNReal.mul_lt_top hHS_S hHS_T)
  exact ⟨hTC_ST, (norm_opTrace_le hTC_ST).trans hST_norm⟩

end TraceClass

end OptimizationDynamics.Foundations.Analysis.Normed.TraceClassAndSchatten
