/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarFeedback
import Mathlib.Tactic.IntervalCases

/-!
# Causal two-round obstruction to reusing a scalar perturbation

A unit-loss adversary can force expected learner loss at least `5/4` in two
rounds sharing one scalar. The second loss is a function only of the first
action. The proof uses the actual weighted path loss and checks its branch
masses, including atoms. It is not a regret bound against separate block
comparators. The global refresh consequence has a written proof in
`docs/research/perturbation_refresh.md`; external priority remains open.
-/

public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

private theorem feedbackPairLoss_left_left_right (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    feedbackPairLoss w z η s (-1) (-1) 1 = 1 + cdf w z (η * (s - 1)) := by
  have hstep : η * (s - 1) ≤ η * s := by nlinarith
  have hpath (i : ι) :
      pathLossFrom (z i) η s [-1, if z i ≤ η * s then -1 else 1] =
        1 + if z i ≤ η * (s - 1) then 1 else 0 := by
    by_cases hlow : z i ≤ η * (s - 1)
    · have hfirst := hlow.trans hstep
      norm_num [pathLossFrom, hfirst, hlow, sub_eq_add_neg]
    · have hlow' : ¬z i ≤ η * (s + -1) := by simpa only [sub_eq_add_neg] using hlow
      by_cases hfirst : z i ≤ η * s
      · norm_num [pathLossFrom, hfirst, hlow, hlow', sub_eq_add_neg]
      · norm_num [pathLossFrom, hfirst, hlow, hlow', sub_eq_add_neg]
  simp only [feedbackPairLoss, hpath, mul_add, mul_one, sum_add_distrib, hw.2]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem feedbackPairLoss_left_right_right (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (η s : ℝ) :
    feedbackPairLoss w z η s (-1) 1 1 =
      1 + cdf w z (η * s) - cdf w z (η * (s - 1)) := by
  simp only [feedbackPairLoss, ite_self]
  rw [← expectedLossFrom_eq_sum_pathLossFrom w z hw]
  norm_num [expectedLossFrom, sub_eq_add_neg]
  ring

private theorem feedbackPairLoss_right_left_left (w z : ι → ℝ) (hw : w ∈ simplex ι)
    (η s : ℝ) :
    feedbackPairLoss w z η s 1 (-1) (-1) =
      1 + cdf w z (η * (s + 1)) - cdf w z (η * s) := by
  simp only [feedbackPairLoss, ite_self]
  rw [← expectedLossFrom_eq_sum_pathLossFrom w z hw]
  norm_num [expectedLossFrom]
  ring

private theorem feedbackPairLoss_right_left_right (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    feedbackPairLoss w z η s 1 (-1) 1 = 2 - cdf w z (η * (s + 1)) := by
  have hstep : η * s ≤ η * (s + 1) := by nlinarith
  have hpath (i : ι) :
      pathLossFrom (z i) η s [1, if z i ≤ η * s then -1 else 1] =
        2 - if z i ≤ η * (s + 1) then 1 else 0 := by
    by_cases hfirst : z i ≤ η * s
    · have hhigh := hfirst.trans hstep
      norm_num [pathLossFrom, hfirst, hhigh]
    · by_cases hhigh : z i ≤ η * (s + 1)
      · norm_num [pathLossFrom, hfirst, hhigh]
      · norm_num [pathLossFrom, hfirst, hhigh]
  simp only [feedbackPairLoss, hpath, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- For every finite scalar law and nonnegative constant rate, an explicit
causal unit-loss strategy forces at least `5/4` expected loss in two rounds.
The signs specify losses chosen before each action; only the second choice
branches on the observed first action. -/
theorem feedback_pair_loss_lower_bound (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    ∃ first afterLeft afterRight : ℝ,
      (first = -1 ∨ first = 1) ∧ (afterLeft = -1 ∨ afterLeft = 1) ∧
      (afterRight = -1 ∨ afterRight = 1) ∧
      5 / 4 ≤ feedbackPairLoss w z η s first afterLeft afterRight := by
  by_cases hp : 1 / 2 ≤ cdf w z (η * s)
  · by_cases hc : cdf w z (η * s) / 2 ≤ cdf w z (η * (s - 1))
    · refine ⟨-1, -1, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [feedbackPairLoss_left_left_right w z hw hη]
      linarith
    · refine ⟨-1, 1, 1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      rw [feedbackPairLoss_left_right_right w z hw]
      linarith
  · by_cases hq : (1 + cdf w z (η * s)) / 2 ≤ cdf w z (η * (s + 1))
    · refine ⟨1, -1, -1, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      rw [feedbackPairLoss_right_left_left w z hw]
      linarith
    · refine ⟨1, -1, 1, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [feedbackPairLoss_right_left_right w z hw hη]
      linarith

/-- Four atoms realize the sharp universal two-round learner-loss constant.
All eight causal unit-loss strategies are bounded above by `5/4`, and one
attains it. Atoms lie on all three queried thresholds, checking the tie rule. -/
theorem feedback_pair_loss_lower_bound_sharp :
    ∃ w z : Fin 4 → ℝ, w ∈ simplex (Fin 4) ∧
      feedbackPairLoss w z (1 / 2) 0 (-1) (-1) 1 = 5 / 4 ∧
      ∀ first afterLeft afterRight : ℝ,
        (first = -1 ∨ first = 1) → (afterLeft = -1 ∨ afterLeft = 1) →
        (afterRight = -1 ∨ afterRight = 1) →
        feedbackPairLoss w z (1 / 2) 0 first afterLeft afterRight ≤ 5 / 4 := by
  refine ⟨fun _ ↦ 1 / 4,
    fun i ↦ if i = 0 then -1 / 2 else if i = 1 then 0 else if i = 2 then 1 / 2 else 1,
    ?_, ?_, ?_⟩
  · norm_num [simplex, Fin.sum_univ_succ]
  · norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]
  · intro first afterLeft afterRight hf hl hr
    rcases hf with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
      norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]

/-- A causal pair can expose the entire mass of any chosen atom. Together
with the universal four-band bound, this sharpens the finite-support PEP. -/
theorem feedback_pair_loss_lower_bound_weight (w z : ι → ℝ) (hw : w ∈ simplex ι)
    {η : ℝ} (hη : 0 ≤ η) (s : ℝ) (i : ι) :
    ∃ first afterLeft afterRight : ℝ,
      (first = -1 ∨ first = 1) ∧ (afterLeft = -1 ∨ afterLeft = 1) ∧
      (afterRight = -1 ∨ afterRight = 1) ∧
      1 + w i ≤ feedbackPairLoss w z η s first afterLeft afterRight := by
  by_cases hlow : z i ≤ η * (s - 1)
  · refine ⟨-1, -1, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
    rw [feedbackPairLoss_left_left_right w z hw hη]
    have hm := weight_le_cdf_sub w z hw.1 (by linarith : z i - 1 < z i) hlow
    linarith [cdf_nonneg w z hw.1 (z i - 1)]
  · by_cases hmid : z i ≤ η * s
    · refine ⟨-1, 1, 1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      rw [feedbackPairLoss_left_right_right w z hw]
      have hm := weight_le_cdf_sub w z hw.1 (lt_of_not_ge hlow) hmid
      linarith
    · by_cases hhigh : z i ≤ η * (s + 1)
      · refine ⟨1, -1, -1, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_⟩
        rw [feedbackPairLoss_right_left_left w z hw]
        have hm := weight_le_cdf_sub w z hw.1 (lt_of_not_ge hmid) hhigh
        linarith
      · refine ⟨1, -1, 1, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
        rw [feedbackPairLoss_right_left_right w z hw hη]
        have hm := weight_le_cdf_sub w z hw.1 (lt_of_not_ge hhigh) (le_refl (z i))
        linarith [cdf_le_one w z hw (z i)]

/-- Every finite nonempty law admits pair learner loss at least one plus
the reciprocal of its number of labels. Labels need not be distinct. -/
theorem feedback_pair_loss_lower_bound_card [Nonempty ι]
    (w z : ι → ℝ) (hw : w ∈ simplex ι) {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    ∃ first afterLeft afterRight : ℝ,
      (first = -1 ∨ first = 1) ∧ (afterLeft = -1 ∨ afterLeft = 1) ∧
      (afterRight = -1 ∨ afterRight = 1) ∧
      1 + 1 / (Fintype.card ι : ℝ) ≤
        feedbackPairLoss w z η s first afterLeft afterRight := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (s := univ)
    (f := fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) (g := w) univ_nonempty
    (by simp [hc, hw.2, one_div])
  obtain ⟨first, left, right, hf, hl, hr, hcost⟩ :=
    feedback_pair_loss_lower_bound_weight w z hw hη s i
  exact ⟨first, left, right, hf, hl, hr, by linarith⟩

/-- For one, two or three sites, the reciprocal-support bound is sharp
over all eight causal endpoint strategies, including all score ties. -/
theorem feedback_pair_loss_small_support_sharp (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    ∃ w z : Fin m → ℝ, w ∈ simplex (Fin m) ∧
      feedbackPairLoss w z (1 / 2) 0 (-1) (-1) 1 = 1 + 1 / (m : ℝ) ∧
      ∀ first afterLeft afterRight : ℝ,
        (first = -1 ∨ first = 1) → (afterLeft = -1 ∨ afterLeft = 1) →
        (afterRight = -1 ∨ afterRight = 1) →
        feedbackPairLoss w z (1 / 2) 0 first afterLeft afterRight ≤ 1 + 1 / (m : ℝ) := by
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  let z : Fin m → ℝ := fun i ↦
    if i.val = 0 then -1 / 2 else if i.val = 1 then 0 else if i.val = 2 then 1 / 2 else 1
  refine ⟨w, z, ?_, ?_, ?_⟩
  · interval_cases m <;> norm_num [w, simplex, Fin.sum_univ_succ]
  · interval_cases m <;> norm_num [w, z, feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]
  · intro first afterLeft afterRight hf hl hr
    rcases hf with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
      interval_cases m <;>
      norm_num [w, z, feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ]

end OptimizationDynamics.ScalarPerturbation
