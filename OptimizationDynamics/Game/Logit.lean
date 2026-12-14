/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Entropy
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.MixedExtension
import OptimizationDynamics.Game.BestResponse

/-!
# Logit quantal-response equilibrium

With the loss convention, the score of action `b` is `-lossVector b / τ`.
Entropy regularization with temperature `τ` has exactly this response, even
when comparison strategies lie on the boundary of the simplex.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

section Variational

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The expected loss of a linear decision problem plus the negative-entropy penalty. -/
noncomputable def entropyRegularizedLoss (τ : ℝ) (g p : A → ℝ) : ℝ :=
  (∑ b, p b * g b) + τ * negEntropy p

/-- The excess entropy-regularized loss is exactly temperature times the relative entropy from
    the Gibbs response. -/
theorem entropyRegularizedLoss_sub_softmax {τ : ℝ} (hτ : 0 < τ) (g : A → ℝ)
    {p : A → ℝ} (hp : p ∈ simplex A) :
    let q := softmax (fun b ↦ -g b / τ)
    entropyRegularizedLoss τ g p - entropyRegularizedLoss τ g q = τ * relativeEntropy p q := by
  let y := fun b ↦ -g b / τ
  change entropyRegularizedLoss τ g p - entropyRegularizedLoss τ g (softmax y) = _
  have hsum (v : A → ℝ) : ∑ b, v b * g b = -τ * ∑ b, v b * y b := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    dsimp [y]
    field_simp
  simp only [entropyRegularizedLoss, hsum, relativeEntropy_softmax hp.2,
    logSumExp_eq_sum_softmax_mul_sub_negEntropy]
  ring

/-- The softmax is the unique entropy-regularized best response at positive temperature. -/
theorem isMinOn_entropyRegularizedLoss_iff {τ : ℝ} (hτ : 0 < τ) (g : A → ℝ)
    {p : A → ℝ} (hp : p ∈ simplex A) :
    IsMinOn (entropyRegularizedLoss τ g) (simplex A) p ↔ p = softmax (fun b ↦ -g b / τ) := by
  have hq := softmax_mem_positiveSimplex (fun b ↦ -g b / τ)
  constructor
  · intro hm
    have hle := hm (positiveSimplex_subset_simplex hq)
    have hdiff := entropyRegularizedLoss_sub_softmax hτ g hp
    have hkl := relativeEntropy_nonneg_of_mem hp hq
    refine (relativeEntropy_eq_zero_iff hp.1 hq.1 (by rw [hp.2, hq.2])).mp ?_
    have hprod : τ * relativeEntropy p (softmax fun b ↦ -g b / τ) ≤ 0 := by
      rw [← hdiff]
      exact sub_nonpos.mpr hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod hτ) hkl
  · rintro rfl y hy
    apply sub_nonneg.mp
    rw [entropyRegularizedLoss_sub_softmax hτ g hy]
    exact mul_nonneg hτ.le (relativeEntropy_nonneg_of_mem hy hq)

end Variational

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- Simultaneous logit responses to the opponents' current mixed strategies. -/
noncomputable def logitResponse (τ : ℝ) (x : ∀ j, A j → ℝ) : ∀ i, A i → ℝ :=
  fun i ↦ softmax (fun b ↦ -lossVector ℓ i x b / τ)

/-- A logit quantal-response equilibrium is a fixed point of simultaneous logit response at
    positive temperature. -/
def IsLogitQRE (τ : ℝ) (x : ∀ j, A j → ℝ) : Prop :=
  0 < τ ∧ Function.IsFixedPt (logitResponse ℓ τ) x

omit [∀ i, Nonempty (A i)] in
theorem IsLogitQRE.eq {τ : ℝ} {x : ∀ j, A j → ℝ} (hx : IsLogitQRE ℓ τ x) :
    logitResponse ℓ τ x = x := hx.2

/-- The entropy-regularized game uses the same feasible strategies as the mixed extension. -/
noncomputable def entropyRegularizedGame (τ : ℝ) : Game ι (fun i ↦ A i → ℝ) where
  strategies i := simplex (A i)
  loss i x := expectedLoss ℓ i x + τ * negEntropy (x i)

/-- A logit QRE puts positive probability on every action. -/
theorem IsLogitQRE.mem_positiveSimplex {τ : ℝ} {x : ∀ j, A j → ℝ}
    (hx : IsLogitQRE ℓ τ x) (i : ι) : x i ∈ positiveSimplex (A i) := by
  rw [← hx.eq]
  exact softmax_mem_positiveSimplex _

omit [∀ i, Nonempty (A i)] in
private theorem regularized_unilateral_loss (τ : ℝ) (i : ι) (x : ∀ j, A j → ℝ) :
    (fun p ↦ (entropyRegularizedGame ℓ τ).loss i (deviate x i p)) =
      entropyRegularizedLoss τ (lossVector ℓ i x) := by
  funext p
  simp [entropyRegularizedGame, entropyRegularizedLoss, expectedLoss_deviate_eq_sum_mul_lossVector]

/-- Logit equilibrium [mckelvey1995] is precisely Nash equilibrium of the mixed game with
an own-strategy negative-entropy penalty and positive temperature. This differs from
the source by expressing the logit fixed point as a Nash equilibrium of a regularized game. -/
@[main_result, cite mckelvey1995 "Logit specification of quantal response" (relation := adapted)]
theorem logitQRE_iff_entropyRegularizedNash {τ : ℝ} (hτ : 0 < τ) (x : ∀ j, A j → ℝ) :
    IsLogitQRE ℓ τ x ↔ (entropyRegularizedGame ℓ τ).IsNashEquilibrium x := by
  rw [isNashEquilibrium_iff_mem_bestResponse]
  constructor
  · intro h i
    have hi : x i ∈ simplex (A i) :=
      positiveSimplex_subset_simplex (IsLogitQRE.mem_positiveSimplex ℓ h i)
    have hpoint : logitResponse ℓ τ x i = x i := congrFun h.eq i
    refine ⟨hi, ?_⟩
    rw [regularized_unilateral_loss]
    exact (isMinOn_entropyRegularizedLoss_iff hτ _ hi).mpr hpoint.symm
  · intro h
    refine ⟨hτ, ?_⟩
    change logitResponse ℓ τ x = x
    apply funext
    intro i
    obtain ⟨hi, hm⟩ := h i
    change IsMinOn (fun p ↦ (entropyRegularizedGame ℓ τ).loss i (deviate x i p)) _ _ at hm
    rw [regularized_unilateral_loss] at hm
    exact ((isMinOn_entropyRegularizedLoss_iff hτ _ hi).mp hm).symm

/-- On positive profiles, the regularized game has the canonical game VI. Its feasible
    deviations can include the boundary of the simplex. -/
theorem isLogitQRE_iff_isVISolution {τ : ℝ} (hτ : 0 < τ) {x : ∀ j, A j → ℝ}
    (hx : ∀ i, x i ∈ positiveSimplex (A i)) :
    IsLogitQRE ℓ τ x ↔ IsVISolution (entropyRegularizedGame ℓ τ).operator
      (entropyRegularizedGame ℓ τ).profiles x := by
  rw [logitQRE_iff_entropyRegularizedNash ℓ hτ]
  have heq (i : ι) : entropyRegularizedLoss τ (lossVector ℓ i x) =
      (lossFunctional ℓ i x : (A i → ℝ) → ℝ) + (fun p ↦ τ * negEntropy p) := by
    funext p
    simp [entropyRegularizedLoss, lossFunctional_apply]
  refine isNashEquilibrium_iff_isVISolution (fun _ ↦ convex_simplex) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [regularized_unilateral_loss, heq]
    have hl := (lossFunctional ℓ i x).toLinearMap.convexOn (convex_simplex (ι := A i))
    exact hl.add (convexOn_negEntropy.smul hτ.le)
  · rw [regularized_unilateral_loss, heq]
    have h := (lossFunctional ℓ i x).hasFDerivAt.add
      ((hasFDerivAt_negEntropy (hx i)).const_mul τ)
    exact h.differentiableAt

/-- The entropy-regularized equilibrium of a monotone mixed game is unique. The proof uses the
    strictly positive symmetric relative entropy that separates distinct strategies. -/
theorem eq_of_isLogitQRE_of_monotone {τ : ℝ} (hτ : 0 < τ)
    (hm : IsMonotoneOn (mixedExtension ℓ).operator (mixedExtension ℓ).profiles)
    {x y : ∀ j, A j → ℝ} (hx : IsLogitQRE ℓ τ x) (hy : IsLogitQRE ℓ τ y) : x = y := by
  have hxpos := IsLogitQRE.mem_positiveSimplex ℓ hx
  have hypos := IsLogitQRE.mem_positiveSimplex ℓ hy
  have hxS (i : ι) := positiveSimplex_subset_simplex (hxpos i)
  have hyS (i : ι) := positiveSimplex_subset_simplex (hypos i)
  let D := fun i ↦ ∑ b, (x i b - y i b) * (lossVector ℓ i y b - lossVector ℓ i x b)
  have heq (i : ι) : D i = τ * (relativeEntropy (y i) (x i) + relativeEntropy (x i) (y i)) := by
    have h₁ := entropyRegularizedLoss_sub_softmax hτ (lossVector ℓ i x) (hyS i)
    have h₂ := entropyRegularizedLoss_sub_softmax hτ (lossVector ℓ i y) (hxS i)
    have hxlog : (softmax fun b ↦ -lossVector ℓ i x b / τ) = x i := congrFun hx.eq i
    have hylog : (softmax fun b ↦ -lossVector ℓ i y b / τ) = y i := congrFun hy.eq i
    dsimp only at h₁ h₂
    rw [hxlog] at h₁
    rw [hylog] at h₂
    simp only [entropyRegularizedLoss] at h₁ h₂
    have hexpand : D i = (∑ b, y i b * lossVector ℓ i x b) - (∑ b, x i b * lossVector ℓ i x b) +
        ((∑ b, x i b * lossVector ℓ i y b) - (∑ b, y i b * lossVector ℓ i y b)) := by
      simp only [D, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun b _ ↦ by ring
    rw [hexpand]
    linarith only [h₁, h₂]
  have hnn (i : ι) : 0 ≤ D i := by
    rw [heq]
    exact mul_nonneg hτ.le (add_nonneg (relativeEntropy_nonneg_of_mem (hyS i) (hxpos i))
      (relativeEntropy_nonneg_of_mem (hxS i) (hypos i)))
  have hmo := hm ((mem_profiles_mixedExtension ℓ).2 hxS) ((mem_profiles_mixedExtension ℓ).2 hyS)
  rw [sub_apply] at hmo
  have hsum : ∑ i, D i = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ ↦ hnn i)
    have hneg : (∑ i, D i) = -((mixedExtension ℓ).operator x (x - y) -
        (mixedExtension ℓ).operator y (x - y)) := by
      rw [neg_sub, operator_mixedExtension_apply, operator_mixedExtension_apply, ← sum_sub_distrib]
      simp only [D, ← sum_sub_distrib, Pi.sub_apply, mul_sub]
    exact hneg.trans_le (neg_nonpos.mpr hmo)
  funext i
  have h := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum i (mem_univ i)
  rw [heq, mul_eq_zero] at h
  have h₁ := relativeEntropy_nonneg_of_mem (hyS i) (hxpos i)
  have h₂ := relativeEntropy_nonneg_of_mem (hxS i) (hypos i)
  have hz : relativeEntropy (x i) (y i) = 0 := by linarith [h.resolve_left hτ.ne']
  exact (relativeEntropy_eq_zero_iff (hxS i).1 (hypos i).1 (by rw [(hxS i).2, (hypos i).2])).mp hz

end Game

@[deprecated (since := "2026-12-13")]
alias Game.isLogitQRE_iff_isNashEquilibrium :=
  Game.logitQRE_iff_entropyRegularizedNash

end OptimizationDynamics
