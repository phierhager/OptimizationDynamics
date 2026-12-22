/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.SetValued
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.Kirszbraun
import OptimizationDynamics.Meta.Provenance

/-!
# Monotone Operator Interpolation (`9.10`)

Establishes the Ryu–Taylor–Bergeling–Giselsson (`[ryu2020]`) necessary and sufficient
interpolation theorems for operator classes on arbitrary real Hilbert spaces `H`:

* `monotone_operator_interpolation_iff`: finite or arbitrary indexed pairs `(x i, u i)` extend to
  a maximally monotone set-valued operator `A : SetValuedOperator H` iff
  `∀ i j, 0 ≤ ⟪u i - u j, x i - x j⟫_ℝ`, plus the exact Gram-matrix formulation.
* `strongly_monotone_interpolation_iff`: exact `μ`-strongly monotone interpolation (`μ ∈ ℝ`) via
  the shift `u i ↦ u i - μ • x i`, plus the exact Gram-matrix formulation.
* `lipschitz_operator_interpolation_iff`: exact global single-valued `L`-Lipschitz extension on
  arbitrary real Hilbert spaces via `kirszbraun_onePointExtension` and Zorn's lemma.
* `cocoercive_operator_interpolation_iff`: exact global single-valued `β`-cocoercive extension
  (`β > 0`) via the reflection bijection `T ↔ 2 β T - Id`, plus the exact Gram-matrix form.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.OperatorInterpolation

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The minimal graph containing all pairs `(x i, u i)`. -/
def dataGraph (x u : I → H) : SetValuedOperator H :=
  fun z ↦ {w | ∃ i, x i = z ∧ u i = w}

/-- Every monotone graph extends to a maximally monotone graph by Zorn's lemma. -/
private theorem exists_maximallyMonotone_superset {A₀ : SetValuedOperator H}
    (hA₀ : A₀.IsMonotone) :
    ∃ A : SetValuedOperator H, A₀ ≤ A ∧ A.IsMaximallyMonotone := by
  let S : Set (SetValuedOperator H) := {A | A₀ ≤ A ∧ A.IsMonotone}
  have hmem : A₀ ∈ S := ⟨le_rfl, hA₀⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ ub ∈ S, ∀ B ∈ c, B ≤ ub := by
    intro c hcS hch A₁ hA₁
    let ub : SetValuedOperator H := fun z ↦ ⋃ B ∈ c, B z
    refine ⟨ub, ⟨?_, ?_⟩, fun B hB z w hw ↦ mem_iUnion₂.mpr ⟨B, hB, hw⟩⟩
    · intro z w hw
      exact mem_iUnion₂.mpr ⟨A₁, hA₁, (hcS hA₁).1 z hw⟩
    · intro x y u v hu hv
      obtain ⟨B₁, hB₁, hu₁⟩ := mem_iUnion₂.mp hu
      obtain ⟨B₂, hB₂, hv₂⟩ := mem_iUnion₂.mp hv
      rcases hch.total hB₁ hB₂ with h12 | h21
      · exact (hcS hB₂).2 (h12 x hu₁) hv₂
      · exact (hcS hB₁).2 hu₁ (h21 y hv₂)
  obtain ⟨A, hA₀A, hmax⟩ := zorn_le_nonempty₀ S (fun c hcS hch A₁ hA₁ ↦
    hchain c hcS hch A₁ hA₁) A₀ hmem
  exact ⟨A, hA₀A, hmax.1.2, fun B hAB hBm ↦ hmax.2 ⟨hA₀A.trans hAB, hBm⟩ hAB⟩

/-- **Monotone operator interpolation theorem (`9.10`, `[ryu2020]`).** On any real inner product
space `H` and any index type `I` (finite or infinite), data `(x i, u i)` are interpolated by a
maximally monotone set-valued operator `A : SetValuedOperator H` if and only if the data are
pairwise monotone, equivalently if and only if the Gram matrix `G = Matrix.gram ℝ (Sum.elim x u)`
satisfies the monotone Gram inequalities.

This formalization differs from `[ryu2020]` by holding on arbitrary real inner product spaces and
arbitrary index types via Zorn's lemma without finite-dimensionality or finiteness of `I`. -/
@[main_result, cite ryu2020 "Proposition 1, monotone operator interpolation"
  (relation := adapted)]
theorem monotone_operator_interpolation_iff (x u : I → H) :
    ((∃ A : SetValuedOperator H, A.IsMaximallyMonotone ∧ ∀ i, u i ∈ A (x i)) ↔
      ∀ i j, 0 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ∧
    ((∀ i j, 0 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ↔
      let G := Matrix.gram ℝ (Sum.elim x u)
      ∀ i j, 0 ≤ G (.inr i) (.inl i) - G (.inr i) (.inl j) -
        G (.inr j) (.inl i) + G (.inr j) (.inl j)) := by
  constructor
  · constructor
    · rintro ⟨A, hA, hmem⟩ i j
      exact hA.1 (hmem i) (hmem j)
    · intro hmono
      have hG : (dataGraph x u).IsMonotone := by
        rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
        exact hmono i j
      obtain ⟨A, hle, hmax⟩ := exists_maximallyMonotone_superset hG
      exact ⟨A, hmax, fun i ↦ hle (x i) ⟨i, rfl, rfl⟩⟩
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    simp only [Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl, inner_sub_left, inner_sub_right]
    constructor <;> intro h <;> linarith

/-- **Strongly monotone operator interpolation theorem (`9.10`, `[ryu2020]`).** On any real inner
product space `H`, any `μ : ℝ`, and any index type `I`, data `(x i, u i)` are interpolated by a
`μ`-strongly monotone set-valued operator `A` whose shift `A - μ Id` is maximally monotone if and
only if `∀ i j, μ * ‖x i - x j‖² ≤ ⟪u i - u j, x i - x j⟫_ℝ`, equivalently in Gram form.

This formalization differs from `[ryu2020]` by covering arbitrary real inner product spaces,
arbitrary index types, and arbitrary real modulus `μ` (including `μ < 0`, hypomonotonicity). -/
@[main_result, cite ryu2020 "Proposition 2, strongly monotone interpolation"
  (relation := adapted)]
theorem strongly_monotone_interpolation_iff (μ : ℝ) (x u : I → H) :
    ((∃ A : SetValuedOperator H,
        A.IsStronglyMonotone μ ∧
        (A.add (SetValuedOperator.ofFunction fun z ↦ (-μ) • z)).IsMaximallyMonotone ∧
        ∀ i, u i ∈ A (x i)) ↔
      ∀ i j, μ * ‖x i - x j‖ ^ 2 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ∧
    ((∀ i j, μ * ‖x i - x j‖ ^ 2 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ↔
      let G := Matrix.gram ℝ (Sum.elim x u)
      ∀ i j, μ * (G (.inl i) (.inl i) - 2 * G (.inl i) (.inl j) + G (.inl j) (.inl j)) ≤
        G (.inr i) (.inl i) - G (.inr i) (.inl j) -
          G (.inr j) (.inl i) + G (.inr j) (.inl j)) := by
  constructor
  · constructor
    · rintro ⟨A, hA, -, hmem⟩ i j
      exact hA (hmem i) (hmem j)
    · intro hsm
      let u' : I → H := fun i ↦ u i - μ • x i
      have hmono : ∀ i j, 0 ≤ ⟪u' i - u' j, x i - x j⟫_ℝ := fun i j ↦ by
        have hvec : u' i - u' j = (u i - u j) - μ • (x i - x j) := by
          dsimp only [u']; simp only [smul_sub]; abel
        rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith [hsm i j]
      obtain ⟨B, hBmax, hBmem⟩ := (monotone_operator_interpolation_iff x u').1.mpr hmono
      let A : SetValuedOperator H := B.add (SetValuedOperator.ofFunction fun z ↦ μ • z)
      have hshift : A.add (SetValuedOperator.ofFunction fun z ↦ (-μ) • z) = B := by
        funext z; ext w; constructor
        · rintro ⟨_, ⟨b, hb, _, rfl, rfl⟩, _, rfl, rfl⟩
          simpa [add_assoc] using hb
        · intro hw
          refine ⟨w + μ • z, ⟨w, hw, μ • z, rfl, rfl⟩, (-μ) • z, rfl, ?_⟩
          module
      have hAsm : A.IsStronglyMonotone μ := by
        rintro p q _ _ ⟨a, ha, _, rfl, rfl⟩ ⟨b, hb, _, rfl, rfl⟩
        have hvec : (a + μ • p) - (b + μ • q) = (a - b) + μ • (p - q) := by
          simp only [smul_sub]; abel
        rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith [hBmax.1 ha hb]
      refine ⟨A, hAsm, by rwa [hshift], fun i ↦ ⟨u' i, hBmem i, μ • x i, rfl, ?_⟩⟩
      dsimp only [u']; abel
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    rw [norm_sub_sq_real]
    simp only [Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl, inner_sub_left, inner_sub_right,
      ← real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith

/-- **Global `L`-Lipschitz operator interpolation theorem (`9.10`, `[ryu2020]`).** On any real
Hilbert space `H` (`[CompleteSpace H]`), any index type `I`, and any `L ≥ 0`, data `(x i, u i)`
extend to a globally defined `L`-Lipschitz map `T : H → H` if and only if
`∀ i j, ‖u i - u j‖ ≤ L * ‖x i - x j‖`.

This formalization differs from `[ryu2020]` by constructing the full-domain single-valued
extension on arbitrary (possibly infinite-dimensional) real Hilbert spaces using
`kirszbraun_onePointExtension` and Zorn's lemma. -/
@[main_result, cite ryu2020 "Proposition 3, Lipschitz operator interpolation"
  (relation := adapted)]
theorem lipschitz_operator_interpolation_iff [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L)
    (x u : I → H) :
    (∃ T : H → H, (∀ p q : H, ‖T p - T q‖ ≤ L * ‖p - q‖) ∧ ∀ i, T (x i) = u i) ↔
      ∀ i j, ‖u i - u j‖ ≤ L * ‖x i - x j‖ := by
  constructor
  · rintro ⟨T, hT, hmem⟩ i j
    rw [← hmem i, ← hmem j]
    exact hT (x i) (x j)
  · intro hlip
    by_cases hL0 : L = 0
    · subst hL0
      by_cases hne : Nonempty I
      · let i₀ := Classical.choice hne
        refine ⟨fun _ ↦ u i₀, fun _ _ ↦ by simp, fun i ↦ ?_⟩
        have h := hlip i₀ i
        simp only [zero_mul] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      · exact ⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun i ↦ (hne ⟨i⟩).elim⟩
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      -- Rescale targets by L⁻¹ to apply kirszbraun_onePointExtension (L = 1) + Zorn.
      let S : Set (Set (H × H)) :=
        {G | (∀ i, (x i, L⁻¹ • u i) ∈ G) ∧
          (∀ p ∈ G, ∀ q ∈ G, ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖)}
      let G₀ : Set (H × H) := range fun i ↦ (x i, L⁻¹ • u i)
      have hG₀_mem : G₀ ∈ S := by
        refine ⟨fun i ↦ ⟨i, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        change ‖L⁻¹ • u i - L⁻¹ • u j‖ ≤ ‖x i - x j‖
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL)]
        exact (inv_mul_le_iff₀ hLpos).mpr (hlip i j)
      obtain ⟨G, hG₀G, hmax⟩ := zorn_subset_nonempty S (fun c hcS hch hne ↦ by
        obtain ⟨G₁, hG₁⟩ := hne
        let U : Set (H × H) := ⋃ G ∈ c, G
        refine ⟨U, ⟨fun i ↦ mem_iUnion₂.mpr ⟨G₁, hG₁, (hcS hG₁).1 i⟩, ?_⟩,
          fun G' hG' p hp ↦ mem_iUnion₂.mpr ⟨G', hG', hp⟩⟩
        intro p hp q hq
        obtain ⟨Gₐ, hGₐ, hpₐ⟩ := mem_iUnion₂.mp hp
        obtain ⟨Gᵦ, hGᵦ, hqᵦ⟩ := mem_iUnion₂.mp hq
        rcases hch.total hGₐ hGᵦ with hab | hba
        · exact (hcS hGᵦ).2 p (hab hpₐ) q hqᵦ
        · exact (hcS hGₐ).2 p hpₐ q (hba hqᵦ)) G₀ hG₀_mem
      have htot : ∀ z : H, ∃ w : H, (z, w) ∈ G := fun z ↦ by
        obtain ⟨w, hw⟩ := kirszbraun_onePointExtension
          (ι := ↥G) (a := fun p ↦ p.1.1) (b := fun p ↦ p.1.2)
          (fun p q ↦ hmax.1.2 p.1 p.2 q.1 q.2) z
        have hG' : insert (z, w) G ∈ S := by
          refine ⟨fun i ↦ mem_insert_of_mem _ (hmax.1.1 i), ?_⟩
          intro p hp q hq
          rcases mem_insert_iff.mp hp with rfl | hpG <;>
            rcases mem_insert_iff.mp hq with rfl | hqG
          · simp
          · exact hw ⟨q, hqG⟩
          · change ‖p.2 - w‖ ≤ ‖p.1 - z‖
            rw [norm_sub_rev p.2 w, norm_sub_rev p.1 z]
            exact hw ⟨p, hpG⟩
          · exact hmax.1.2 p hpG q hqG
        have heq := hmax.2 hG' (subset_insert (z, w) G)
        exact ⟨w, heq (mem_insert (z, w) G)⟩
      classical
      choose f hf using htot
      refine ⟨fun z ↦ L • f z, ?_, ?_⟩
      · intro p q
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL]
        exact mul_le_mul_of_nonneg_left (hmax.1.2 (p, f p) (hf p) (q, f q) (hf q)) hL
      · intro i
        dsimp only
        have h := hmax.1.2 (x i, f (x i)) (hf (x i)) (x i, L⁻¹ • u i) (hmax.1.1 i)
        simp only [sub_self, norm_zero] at h
        have hfi : f (x i) = L⁻¹ • u i := sub_eq_zero.mp (norm_le_zero_iff.mp h)
        rw [hfi, smul_smul, mul_inv_cancel₀ hL0, one_smul]

/-- **Global `β`-cocoercive operator interpolation theorem (`9.10`, `[ryu2020]`).** On any real
Hilbert space `H` (`[CompleteSpace H]`), any index type `I`, and any `β > 0`, data `(x i, u i)`
extend to a globally defined `β`-cocoercive operator `T : H → H`
(`∀ p q, β * ‖T p - T q‖² ≤ ⟪T p - T q, p - q⟫_ℝ`) if and only if
`∀ i j, β * ‖u i - u j‖² ≤ ⟪u i - u j, x i - x j⟫_ℝ`, equivalently in Gram form.

This formalization differs from `[ryu2020]` by using the exact nonexpansive reflection bijection
`T ↔ 2 β T - Id` on arbitrary (possibly infinite-dimensional) real Hilbert spaces. -/
@[main_result, cite ryu2020 "Theorem 1, cocoercive operator interpolation"
  (relation := adapted)]
theorem cocoercive_operator_interpolation_iff [CompleteSpace H] {β : ℝ} (hβ : 0 < β)
    (x u : I → H) :
    ((∃ T : H → H, (∀ p q : H, β * ‖T p - T q‖ ^ 2 ≤ ⟪T p - T q, p - q⟫_ℝ) ∧
        ∀ i, T (x i) = u i) ↔
      ∀ i j, β * ‖u i - u j‖ ^ 2 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ∧
    ((∀ i j, β * ‖u i - u j‖ ^ 2 ≤ ⟪u i - u j, x i - x j⟫_ℝ) ↔
      let G := Matrix.gram ℝ (Sum.elim x u)
      ∀ i j, β * (G (.inr i) (.inr i) - 2 * G (.inr i) (.inr j) + G (.inr j) (.inr j)) ≤
        G (.inr i) (.inl i) - G (.inr i) (.inl j) -
          G (.inr j) (.inl i) + G (.inr j) (.inl j)) := by
  have hiff_norm : ∀ p q a b : H,
      ‖((2 * β) • a - p) - ((2 * β) • b - q)‖ ≤ ‖p - q‖ ↔
      β * ‖a - b‖ ^ 2 ≤ ⟪a - b, p - q⟫_ℝ := fun p q a b ↦ by
    have hvec : ((2 * β) • a - p) - ((2 * β) • b - q) = (2 * β) • (a - b) - (p - q) := by
      simp only [smul_sub]; abel
    rw [hvec, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * β), real_inner_smul_left]
    constructor <;> intro h <;> nlinarith [hβ]
  constructor
  · constructor
    · rintro ⟨T, hT, hmem⟩ i j
      rw [← hmem i, ← hmem j]
      exact hT (x i) (x j)
    · intro hco
      let r : I → H := fun i ↦ (2 * β) • u i - x i
      have hlip : ∀ i j, ‖r i - r j‖ ≤ 1 * ‖x i - x j‖ := fun i j ↦ by
        rw [one_mul]
        exact (hiff_norm (x i) (x j) (u i) (u j)).mpr (hco i j)
      obtain ⟨R, hR, hRmem⟩ := (lipschitz_operator_interpolation_iff zero_le_one x r).mpr hlip
      let T : H → H := fun p ↦ (2 * β)⁻¹ • (R p + p)
      have hRT : ∀ p, (2 * β) • T p - p = R p := fun p ↦ by
        dsimp only [T]
        rw [smul_smul, mul_inv_cancel₀ (by positivity : 2 * β ≠ 0), one_smul]
        abel
      refine ⟨T, fun p q ↦ ?_, fun i ↦ ?_⟩
      · refine (hiff_norm p q (T p) (T q)).mp ?_
        rw [hRT p, hRT q]
        simpa only [one_mul] using hR p q
      · dsimp only [T]
        rw [hRmem i]
        dsimp only [r]
        rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ (by positivity : 2 * β ≠ 0), one_smul]
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    rw [norm_sub_sq_real]
    simp only [Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl, inner_sub_left, inner_sub_right,
      ← real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith

end OptimizationDynamics.OperatorInterpolation
