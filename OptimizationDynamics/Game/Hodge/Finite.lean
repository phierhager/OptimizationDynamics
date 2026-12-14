/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Hodge.HarmonicFlow
public import OptimizationDynamics.Game.Hodge.Projection
public import OptimizationDynamics.Game.Potential
import OptimizationDynamics.Meta.Provenance

/-!
# Finite-game Hodge decomposition

Unilateral loss differences form a flow on the response graph. Its projection
onto profile gradients gives the potential part, and the orthogonal residual
has zero divergence. Centering each player's losses over their own actions
fixes the nonstrategic ambiguity and gives a unique game-level decomposition.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

variable (A) in
/-- The edges of the response graph: a profile `a` together with a player `i` and an action `b`,
standing for the edge from `a` to `deviate a i b`. -/
abbrev DeviationEdge : Type _ := (∀ j, A j) × Σ i, A i

variable (A) in
/-- The Euclidean space of flows on the response graph. -/
abbrev Flow : Type _ := EuclideanSpace ℝ (DeviationEdge A)

/-- The *deviation flow* of the game with losses `ℓ`: the loss change
`ℓ i (deviate a i b) - ℓ i a` of the deviating player along every edge. -/
noncomputable def deviationFlow : (ι → (∀ j, A j) → ℝ) →ₗ[ℝ] Flow A where
  toFun ℓ := WithLp.toLp 2 fun e ↦ ℓ e.2.1 (deviate e.1 e.2.1 e.2.2) - ℓ e.2.1 e.1
  map_add' ℓ ℓ' := by
    ext e
    simp only [Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c ℓ := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

/-- The *gradient flow* of a function `Φ` on profiles: `Φ (deviate a i b) - Φ a` along every
edge. -/
noncomputable def gradientFlow : ((∀ j, A j) → ℝ) →ₗ[ℝ] Flow A where
  toFun Φ := WithLp.toLp 2 fun e ↦ Φ (deviate e.1 e.2.1 e.2.2) - Φ e.1
  map_add' Φ Φ' := by
    ext e
    simp only [Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c Φ := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

variable (A) in
/-- The subspace of gradient flows. -/
noncomputable def gradientFlows : Submodule ℝ (Flow A) :=
  LinearMap.range (gradientFlow (A := A))

/-- The game with losses `ℓ` is a *potential game*: its deviation flow is a gradient flow. -/
def IsPotentialGame (ℓ : ι → (∀ j, A j) → ℝ) : Prop :=
  deviationFlow ℓ ∈ gradientFlows A

/-- The game with losses `ℓ` is *nonstrategic*: no unilateral deviation changes the deviating
player's loss. -/
def IsNonstrategic (ℓ : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ a i (b : A i), ℓ i (deviate a i b) = ℓ i a

@[simp]
theorem deviationFlow_apply (ℓ : ι → (∀ j, A j) → ℝ) (e : DeviationEdge A) :
    (deviationFlow ℓ).ofLp e = ℓ e.2.1 (deviate e.1 e.2.1 e.2.2) - ℓ e.2.1 e.1 := rfl

@[simp]
theorem gradientFlow_apply (Φ : (∀ j, A j) → ℝ) (e : DeviationEdge A) :
    (gradientFlow Φ).ofLp e = Φ (deviate e.1 e.2.1 e.2.2) - Φ e.1 := rfl

/-- The gradient flow of `Φ` is the deviation flow of the identical-interest game with common
loss `Φ`. -/
theorem gradientFlow_eq_deviationFlow (Φ : (∀ j, A j) → ℝ) :
    gradientFlow Φ = deviationFlow (fun _ : ι ↦ Φ) := rfl

/-- Gradient flows are deviation flows of games. -/
theorem gradientFlows_le_range_deviationFlow :
    gradientFlows A ≤ LinearMap.range (deviationFlow (ι := ι) (A := A)) := by
  rintro _ ⟨Φ, rfl⟩
  exact ⟨_, (gradientFlow_eq_deviationFlow Φ).symm⟩

theorem deviationFlow_eq_zero_iff {ℓ : ι → (∀ j, A j) → ℝ} :
    deviationFlow ℓ = 0 ↔ IsNonstrategic ℓ := by
  constructor
  · intro h a i b
    have := congrArg (fun f : Flow A ↦ f.ofLp (a, ⟨i, b⟩)) h
    simp only [deviationFlow_apply, PiLp.zero_apply] at this
    linarith
  · intro h
    ext e
    simp [h e.1 e.2.1 e.2.2]

/-- The gradient-flow condition characterizes exact potential games of [monderer1996].
This differs from [candogan2011] in using oriented loss changes on the response graph. -/
@[cite candogan2011 "Definition 2.1 (arXiv v2)" (relation := adapted)]
theorem isPotentialGame_iff_deviationFlow_isGradient {ℓ : ι → (∀ j, A j) → ℝ} :
    IsPotentialGame ℓ ↔ ∃ Φ, (normalForm ℓ).IsPotential Φ := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ, fun a _ i b _ ↦ ?_⟩
    have := congrArg (fun f : Flow A ↦ f.ofLp (a, ⟨i, b⟩)) hΦ
    simpa [normalForm] using this.symm
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ, ?_⟩
    ext e
    simp only [gradientFlow_apply, deviationFlow_apply]
    exact (hΦ (Set.mem_univ_pi.mpr fun _ ↦ Set.mem_univ _) e.2.1 (Set.mem_univ _)).symm

variable [Fintype ι] [∀ i, Fintype (A i)]

/-- The game with losses `ℓ` is a *harmonic game*: at every profile the deviation flow is
conserved, `∑ i, ∑ b, (ℓ i (deviate a i b) - ℓ i a) = 0`. -/
def IsHarmonicGame (ℓ : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ a, ∑ i, ∑ b, (ℓ i (deviate a i b) - ℓ i a) = 0

/-- Reversing an edge: the edge from `a` to `deviate a i b` becomes the edge from
`deviate a i b` back to `a`. -/
def reverseEdge (e : DeviationEdge A) : DeviationEdge A :=
  (deviate e.1 e.2.1 e.2.2, ⟨e.2.1, e.1 e.2.1⟩)

omit [Fintype ι] [∀ i, Fintype (A i)] in
theorem reverseEdge_involutive : Function.Involutive (reverseEdge (A := A)) := by
  rintro ⟨a, i, b⟩
  simp [reverseEdge, deviate, Function.update_idem]

omit [Fintype ι] [∀ i, Fintype (A i)] in
theorem deviate_reverseEdge (e : DeviationEdge A) :
    deviate (reverseEdge e).1 (reverseEdge e).2.1 (reverseEdge e).2.2 = e.1 := by
  obtain ⟨a, i, b⟩ := e
  simp [reverseEdge, deviate, Function.update_idem]

omit [Fintype ι] [∀ i, Fintype (A i)] in
/-- Deviation flows are antisymmetric under edge reversal. -/
theorem deviationFlow_reverseEdge (ℓ : ι → (∀ j, A j) → ℝ) (e : DeviationEdge A) :
    (deviationFlow ℓ).ofLp (reverseEdge e) = -(deviationFlow ℓ).ofLp e := by
  simp only [deviationFlow_apply, deviate_reverseEdge]
  simp [reverseEdge]

/-- **The pairing of a deviation flow with a gradient flow.**
`⟪Dℓ, δΦ⟫ = -2 ∑ a, Φ a * ∑ i, ∑ b, (ℓ i (deviate a i b) - ℓ i a)`. -/
theorem inner_deviationFlow_gradientFlow (ℓ : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) :
    ⟪deviationFlow ℓ, gradientFlow Φ⟫_ℝ =
      -2 * ∑ a, Φ a * ∑ i, ∑ b, (ℓ i (deviate a i b) - ℓ i a) := by
  set g : DeviationEdge A → ℝ := fun e ↦ (deviationFlow ℓ).ofLp e
  have hinner : ⟪deviationFlow ℓ, gradientFlow Φ⟫_ℝ =
      ∑ e, g e * Φ (deviate e.1 e.2.1 e.2.2) - ∑ e, g e * Φ e.1 := by
    rw [PiLp.inner_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [gradientFlow_apply, RCLike.inner_apply, conj_trivial, g]
    ring
  have hswap : ∑ e, g e * Φ (deviate e.1 e.2.1 e.2.2) = -∑ e, g e * Φ e.1 := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ reverseEdge_involutive),
      ← sum_neg_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, deviate_reverseEdge, g,
      deviationFlow_reverseEdge]
    ring
  have hsplit : ∑ e, g e * Φ e.1 = ∑ a, Φ a * ∑ i, ∑ b, (ℓ i (deviate a i b) - ℓ i a) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [g, deviationFlow_apply]
    ring
  rw [hinner, hswap, hsplit]
  ring

/-- Harmonic games have deviation flow orthogonal to the gradient flows.
This differs from [candogan2011] by counting both directions of each edge in the pairing. -/
@[main_result, cite candogan2011 "Section 5.2, (33) (arXiv v2)" (relation := adapted)]
theorem isHarmonicGame_iff_mem_orthogonal {ℓ : ι → (∀ j, A j) → ℝ} :
    IsHarmonicGame ℓ ↔ deviationFlow ℓ ∈ (gradientFlows A)ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨Φ, rfl⟩
    rw [real_inner_comm, inner_deviationFlow_gradientFlow,
      sum_eq_zero fun a _ ↦ by rw [h a, mul_zero], mul_zero]
  · intro h a
    classical
    have := h _ ⟨Pi.single a 1, rfl⟩
    rw [real_inner_comm, inner_deviationFlow_gradientFlow] at this
    simpa [Pi.single_apply] using this

/-- Uniform-action harmonicity is weighted harmonicity with weights equal to the
numbers of actions and reference distributions equal to the simplex barycenters. -/
theorem isHarmonicGame_iff_isHarmonicFor_barycenter [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) :
    IsHarmonicGame ℓ ↔
      IsHarmonicFor ℓ (fun i ↦ Fintype.card (A i)) (fun i ↦ simplexBarycenter (A i)) := by
  have he (a : ∀ j, A j) (i : ι) :
      ∑ b, (ℓ i (deviate a i b) - ℓ i a) =
        -(Fintype.card (A i) : ℝ) *
          (ℓ i a - ∑ b, simplexBarycenter (A i) b * ℓ i (deviate a i b)) := by
    have hc : (Fintype.card (A i) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [simplexBarycenter, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, neg_mul]
    field_simp [hc]
    ring
  simp only [IsHarmonicGame, IsHarmonicFor, he, neg_mul, sum_neg_distrib, neg_eq_zero]

/-- A normalized game has zero mean loss on each unilateral action fiber. -/
def IsNormalizedGame (ℓ : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i a, ∑ b, ℓ i (deviate a i b) = 0

/-- The nonstrategic part is the conditional mean of each player's losses over their own actions. -/
noncomputable def nonstrategicPart (ℓ : ι → (∀ j, A j) → ℝ) : ι → (∀ j, A j) → ℝ :=
  fun i a ↦ (Fintype.card (A i) : ℝ)⁻¹ * ∑ b, ℓ i (deviate a i b)

/-- Center the loss of each player on each unilateral action fiber. -/
noncomputable def normalizedPart (ℓ : ι → (∀ j, A j) → ℝ) : ι → (∀ j, A j) → ℝ :=
  ℓ - nonstrategicPart ℓ

omit [Fintype ι] in
theorem isNonstrategic_nonstrategicPart (ℓ : ι → (∀ j, A j) → ℝ) :
    IsNonstrategic (nonstrategicPart ℓ) := by
  intro a i b
  simp only [nonstrategicPart, deviate, Function.update_idem]

variable [∀ i, Nonempty (A i)]

omit [Fintype ι] in
theorem isNormalizedGame_normalizedPart (ℓ : ι → (∀ j, A j) → ℝ) :
    IsNormalizedGame (normalizedPart ℓ) := by
  intro i a
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hN := isNonstrategic_nonstrategicPart ℓ
  change ∑ b, (ℓ i (deviate a i b) - nonstrategicPart ℓ i (deviate a i b)) = 0
  simp only [hN a i, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [nonstrategicPart, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

omit [Fintype ι] [∀ i, Nonempty (A i)] in
theorem deviationFlow_normalizedPart (ℓ : ι → (∀ j, A j) → ℝ) :
    deviationFlow (normalizedPart ℓ) = deviationFlow ℓ := by
  rw [normalizedPart, map_sub, deviationFlow_eq_zero_iff.mpr (isNonstrategic_nonstrategicPart ℓ),
    sub_zero]

omit [Fintype ι] in
private theorem eq_of_deviationFlow_eq {ℓ ℓ' : ι → (∀ j, A j) → ℝ}
    (h : deviationFlow ℓ = deviationFlow ℓ')
    (hℓ : IsNormalizedGame ℓ) (hℓ' : IsNormalizedGame ℓ') : ℓ = ℓ' := by
  have hzero : deviationFlow (ℓ - ℓ') = 0 := by rw [map_sub, h, sub_self]
  have hN := deviationFlow_eq_zero_iff.mp hzero
  ext i a
  have hsum : ∑ b, (ℓ - ℓ') i (deviate a i b) = (Fintype.card (A i) : ℝ) * (ℓ - ℓ') i a := by
    simp only [hN a i, sum_const, card_univ, nsmul_eq_mul]
  have hz : ∑ b, (ℓ - ℓ') i (deviate a i b) = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hℓ i a, hℓ' i a, sub_self]
  rw [hz, eq_comm, mul_eq_zero] at hsum
  exact sub_eq_zero.mp (hsum.resolve_left (by exact_mod_cast Fintype.card_ne_zero))

/-- The potential, harmonic, and nonstrategic components of a finite game,
with both strategic components normalized over each player's own actions. -/
structure IsStrategicDecomposition (ℓ P H N : ι → (∀ j, A j) → ℝ) : Prop where
  reconstruction : ℓ = P + H + N
  potential : IsPotentialGame P
  harmonic : IsHarmonicGame H
  nonstrategic : IsNonstrategic N
  normalized_potential : IsNormalizedGame P
  normalized_harmonic : IsNormalizedGame H

omit [∀ i, Nonempty (A i)] in
/-- The projection of a deviation flow onto gradients is the deviation flow
of the normalized potential component. -/
theorem IsStrategicDecomposition.deviationFlow_potential_eq_exactPart
    {ℓ P H N : ι → (∀ j, A j) → ℝ} (h : IsStrategicDecomposition ℓ P H N) :
    deviationFlow P = Hodge.exactPart (gradientFlows A) (deviationFlow ℓ) := by
  apply (Submodule.eq_starProjection_of_mem_orthogonal h.potential ?_).symm
  have hN := deviationFlow_eq_zero_iff.mpr h.nonstrategic
  rw [h.reconstruction, map_add, map_add, hN, add_zero, add_sub_cancel_left]
  exact isHarmonicGame_iff_mem_orthogonal.mp h.harmonic

/-- The normalized potential–harmonic–nonstrategic decomposition of
[candogan2011], Theorem 4.1. The proof uses the deviation graph on pure
profiles and normalization over unilateral action fibers. -/
@[main_result, cite candogan2011 "Theorem 4.1, direct sum of normalized components"
  (relation := exact)]
theorem candoganStrategicDecomposition (ℓ : ι → (∀ j, A j) → ℝ) :
    ∃! C : (ι → (∀ j, A j) → ℝ) × (ι → (∀ j, A j) → ℝ) × (ι → (∀ j, A j) → ℝ),
      IsStrategicDecomposition ℓ C.1 C.2.1 C.2.2 := by
  obtain ⟨Φ, hΦ⟩ := (gradientFlows A).starProjection_apply_mem (deviationFlow ℓ)
  let F : ι → (∀ j, A j) → ℝ := fun _ ↦ Φ
  let P := normalizedPart F
  let H := normalizedPart (ℓ - F)
  let N := nonstrategicPart ℓ
  have hF : deviationFlow F = (gradientFlows A).starProjection (deviationFlow ℓ) := hΦ
  have hnorm : nonstrategicPart (ℓ - F) = N - nonstrategicPart F := by
    ext i a
    simp only [nonstrategicPart, N, Pi.sub_apply, sum_sub_distrib, mul_sub]
  have hC : IsStrategicDecomposition ℓ P H N := by
    refine ⟨?_, ?_, ?_, isNonstrategic_nonstrategicPart ℓ,
      isNormalizedGame_normalizedPart F, isNormalizedGame_normalizedPart (ℓ - F)⟩
    · dsimp only [P, H, normalizedPart]
      rw [hnorm]
      abel
    · change deviationFlow P ∈ gradientFlows A
      dsimp only [P]
      rw [deviationFlow_normalizedPart, hF]
      exact (gradientFlows A).starProjection_apply_mem _
    · dsimp only [H]
      rw [isHarmonicGame_iff_mem_orthogonal, deviationFlow_normalizedPart, map_sub, hF]
      exact (gradientFlows A).sub_starProjection_mem_orthogonal _
  refine ⟨⟨P,H,N⟩, hC, ?_⟩
  rintro ⟨P', H', N'⟩ hC'
  have hCd : IsStrategicDecomposition ℓ P' H' N' := hC'
  have hP : P' = P := eq_of_deviationFlow_eq
    (hCd.deviationFlow_potential_eq_exactPart.trans hC.deviationFlow_potential_eq_exactPart.symm)
    hCd.normalized_potential hC.normalized_potential
  have hFh : deviationFlow P' + deviationFlow H' = deviationFlow P + deviationFlow H := by
    calc
      _ = deviationFlow ℓ := by
        conv_rhs => rw [hCd.reconstruction, map_add, map_add,
          deviationFlow_eq_zero_iff.mpr hCd.nonstrategic, add_zero]
      _ = _ := by
        conv_lhs => rw [hC.reconstruction, map_add, map_add,
          deviationFlow_eq_zero_iff.mpr hC.nonstrategic, add_zero]
  have hH : H' = H := by
    rw [hP] at hFh
    exact eq_of_deviationFlow_eq (add_left_cancel hFh)
      hCd.normalized_harmonic hC.normalized_harmonic
  have hN : N' = N := by
    have hh := hCd.reconstruction.symm.trans hC.reconstruction
    rw [hP, hH] at hh
    exact add_left_cancel hh
  simp only [hP, hH, hN]

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.existsUnique_isStrategicDecomposition :=
  Game.candoganStrategicDecomposition

@[deprecated (since := "2026-12-13")]
alias Game.isPotentialGame_iff :=
  Game.isPotentialGame_iff_deviationFlow_isGradient

end OptimizationDynamics
