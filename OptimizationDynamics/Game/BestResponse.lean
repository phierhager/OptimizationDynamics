/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MixedExtension

/-!
# Best-response correspondences

A response minimizes loss among the player's feasible strategies. In a finite
mixed game it puts positive mass only on actions of minimum expected loss.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section General

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} (G : Game ι E)

/-- The best-response correspondence of player `i` against the other components of `x`. -/
def bestResponse (i : ι) (x : ∀ j, E j) : Set (E i) :=
  {y ∈ G.strategies i | IsMinOn (fun z ↦ G.loss i (deviate x i z)) (G.strategies i) y}

/-- A profile is a Nash equilibrium precisely when each player chooses a best response. -/
theorem isNashEquilibrium_iff_mem_bestResponse {x : ∀ j, E j} :
    G.IsNashEquilibrium x ↔ ∀ i, x i ∈ G.bestResponse i x := by
  rw [isNashEquilibrium_iff_forall_isMinOn, mem_profiles]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- A continuous unilateral loss on a nonempty compact strategy set attains a best response. -/
theorem bestResponse_nonempty {i : ι} [TopologicalSpace (E i)] {x : ∀ j, E j}
    (hc : IsCompact (G.strategies i)) (hne : (G.strategies i).Nonempty)
    (hcont : ContinuousOn (fun z ↦ G.loss i (deviate x i z)) (G.strategies i)) :
    (G.bestResponse i x).Nonempty := by
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne hcont
  exact ⟨y, hy, hmin⟩

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- The pure actions minimizing expected loss against the opponents' mixed profile. -/
def pureBestResponse (i : ι) (x : ∀ j, A j → ℝ) : Set (A i) :=
  {a | ∀ b, lossVector ℓ i x a ≤ lossVector ℓ i x b}

/-- The loss of each pure deviation is continuous in the mixed strategies of the opponents. -/
theorem continuous_lossVector (i : ι) (b : A i) : Continuous (fun x ↦ lossVector ℓ i x b) := by
  simp only [lossVector_eq_sum]
  exact continuous_finsetSum _ fun r _ ↦
    (continuous_finsetProd _ fun j _ ↦ (continuous_apply (r j)).comp (continuous_apply j.val)).mul
      continuous_const

/-- A mixed best response is exactly a distribution supported on pure best responses. -/
theorem mem_bestResponse_mixedExtension_iff (i : ι) (x : ∀ j, A j → ℝ) (p : A i → ℝ) :
    p ∈ (mixedExtension ℓ).bestResponse i x ↔
      p ∈ simplex (A i) ∧ ∀ a, p a ≠ 0 → a ∈ pureBestResponse ℓ i x := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun a ha b ↦ ?_⟩
    by_contra! hab
    let q := Function.update (Function.update p a 0) b (p b + p a)
    have hne : a ≠ b := by rintro rfl; exact (lt_irrefl _ hab)
    have hsum (g : A i → ℝ) :
        ∑ c, q c * g c = (∑ c, p c * g c) + p a * (g b - g a) := by
      classical
      have heq : ∀ c, q c * g c = p c * g c +
          ((Pi.single b (p a * g b) : A i → ℝ) c) - (Pi.single a (p a * g a) : A i → ℝ) c := by
        intro c
        by_cases hcb : c = b
        · subst c
          simp [q, hne.symm]
          ring
        by_cases hca : c = a
        · subst c
          simp [q, hne]
        simp [q, hca, hcb]
      simp [heq, sum_sub_distrib, sum_add_distrib]
      ring
    have hq : q ∈ simplex (A i) := by
      refine ⟨fun c ↦ ?_, ?_⟩
      · by_cases hcb : c = b
        · subst c; simpa [q] using add_nonneg (hp.1 b) (hp.1 a)
        by_cases hca : c = a
        · subst c; simp [q, hne]
        simpa [q, hca, hcb] using hp.1 c
      · simpa [hp.2] using hsum (fun _ ↦ 1)
    have h := hmin hq
    change expectedLoss ℓ i (deviate x i p) ≤ expectedLoss ℓ i (deviate x i q) at h
    rw [expectedLoss_deviate_eq_sum_mul_lossVector, expectedLoss_deviate_eq_sum_mul_lossVector,
      hsum] at h
    have hneg := mul_neg_of_pos_of_neg (lt_of_le_of_ne (hp.1 a) (Ne.symm ha)) (sub_neg.mpr hab)
    linarith
  · rintro ⟨hp, hsupport⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    change expectedLoss ℓ i (deviate x i p) ≤ expectedLoss ℓ i (deviate x i q)
    rw [expectedLoss_deviate_eq_sum_mul_lossVector, expectedLoss_deviate_eq_sum_mul_lossVector]
    have hle (b : A i) : (∑ a, p a * lossVector ℓ i x a) ≤ lossVector ℓ i x b := by
      conv_rhs => rw [← one_mul (lossVector ℓ i x b), ← hp.2, sum_mul]
      exact sum_le_sum fun a _ ↦ by
        by_cases h : p a = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (hsupport a h b) (hp.1 a)
    conv_lhs => rw [← one_mul (∑ a, p a * lossVector ℓ i x a), ← hq.2, sum_mul]
    exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hle b) (hq.1 b)

end OptimizationDynamics.Game
