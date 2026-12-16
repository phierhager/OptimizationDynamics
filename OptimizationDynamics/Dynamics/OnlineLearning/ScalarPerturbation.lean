/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic

/-!
# Two-action scalar follow-the-perturbed-leader

A finite perturbation law is given by arbitrary sites and simplex weights.
Signed loss `d` represents endpoint losses `max (-d) 0` and `max d 0`.
Thus a bounded signed loss gives a bounded, one-Lipschitz affine loss on the
unit interval. The score threshold is the learning rate times the cumulative
signed loss. Ties choose the left endpoint.

The expected regret is an explicit finite weighted expectation on an oblivious
loss sequence. No density, continuity, or atom-free hypothesis is imposed.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

variable {ι : Type*} [Fintype ι]

/-- CDF of the supplied finite law; equality selects the left endpoint. -/
noncomputable def cdf (w z : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, if z i ≤ r then w i else 0

theorem cdf_nonneg (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    0 ≤ cdf w z r := by
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith [hw i]

theorem cdf_le_one (w z : ι → ℝ) (hw : w ∈ simplex ι) (r : ℝ) :
    cdf w z r ≤ 1 := by
  rw [← hw.2]
  apply sum_le_sum
  intro i _
  split_ifs <;> linarith [hw.1 i]

theorem cdf_mono (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : Monotone (cdf w z) := by
  intro a b hab
  apply sum_le_sum
  intro i _
  by_cases ha : z i ≤ a
  · simp [ha, ha.trans hab]
  · simp only [ha, ↓reduceIte]
    split_ifs <;> linarith [hw i]

/-- CDF increments are exactly the mass of the half-open interval. -/
theorem cdf_sub (w z : ι → ℝ) {a b : ℝ} (hab : a ≤ b) :
    cdf w z b - cdf w z a = ∑ i, if a < z i ∧ z i ≤ b then w i else 0 := by
  rw [cdf, cdf, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ha : z i ≤ a
  · simp [ha, ha.trans hab, not_lt.mpr ha]
  · simp [ha, lt_of_not_ge ha]

/-- An interval containing an atom gains at least that atom's weight. -/
theorem weight_le_cdf_sub (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a b : ℝ} {j : ι} (ha : a < z j) (hb : z j ≤ b) :
    w j ≤ cdf w z b - cdf w z a := by
  rw [cdf_sub w z (le_of_lt (ha.trans_le hb))]
  have h := single_le_sum (f := fun i ↦ if a < z i ∧ z i ≤ b then w i else 0)
    (fun i (_ : i ∈ univ) ↦ by split_ifs <;> linarith [hw i]) (mem_univ j)
  simpa [ha, hb] using h

/-- One-round finite expected loss at cumulative signed state `s`. -/
noncomputable def roundLoss (w z : ι → ℝ) (η s d : ℝ) : ℝ :=
  cdf w z (η * s) * max (-d) 0 + (1 - cdf w z (η * s)) * max d 0

/-- The CDF formula agrees with the original weighted endpoint score comparison. -/
theorem roundLoss_eq_sum (w z : ι → ℝ) (hw : w ∈ simplex ι) (η s d : ℝ) :
    roundLoss w z η s d =
      ∑ i, w i * (if z i ≤ η * s then max (-d) 0 else max d 0) := by
  have h (i : ι) :
      w i * (if z i ≤ η * s then max (-d) 0 else max d 0) =
        (if z i ≤ η * s then w i else 0) * max (-d) 0 +
        (w i - if z i ≤ η * s then w i else 0) * max d 0 := by
    split_ifs <;> ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, hw.2]
  rfl

theorem roundLoss_nonneg (w z : ι → ℝ) (hw : w ∈ simplex ι) (η s d : ℝ) :
    0 ≤ roundLoss w z η s d := by
  unfold roundLoss
  exact add_nonneg (mul_nonneg (cdf_nonneg w z hw.1 _) (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr (cdf_le_one w z hw _)) (le_max_right _ _))

@[simp] theorem roundLoss_zero (w z : ι → ℝ) (η s : ℝ) : roundLoss w z η s 0 = 0 := by
  simp [roundLoss]

@[simp] theorem roundLoss_one (w z : ι → ℝ) (η s : ℝ) :
    roundLoss w z η s 1 = 1 - cdf w z (η * s) := by norm_num [roundLoss]

@[simp] theorem roundLoss_neg_one (w z : ι → ℝ) (η s : ℝ) :
    roundLoss w z η s (-1) = cdf w z (η * s) := by norm_num [roundLoss]

/-- Expected cumulative loss starting from a supplied signed state. -/
noncomputable def expectedLossFrom (w z : ι → ℝ) (η : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | s, d :: ds => roundLoss w z η s d + expectedLossFrom w z η (s + d) ds

theorem expectedLossFrom_nonneg (w z : ι → ℝ) (hw : w ∈ simplex ι) (η s : ℝ)
    (ds : List ℝ) : 0 ≤ expectedLossFrom w z η s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact add_nonneg (roundLoss_nonneg w z hw η s d) (ih _)

theorem expectedLossFrom_append (w z : ι → ℝ) (η s : ℝ) (a b : List ℝ) :
    expectedLossFrom w z η s (a ++ b) =
      expectedLossFrom w z η s a + expectedLossFrom w z η (s + a.sum) b := by
  induction a generalizing s with
  | nil => simp [expectedLossFrom]
  | cons d a ih => simp [expectedLossFrom, ih, add_assoc]

@[simp] theorem expectedLossFrom_zeros (w z : ι → ℝ) (η s : ℝ) (n : ℕ) :
    expectedLossFrom w z η s (List.replicate n 0) = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, expectedLossFrom, ih]

/-- Cumulative loss of the left endpoint. -/
noncomputable def leftTotal (ds : List ℝ) : ℝ := (ds.map fun d ↦ max (-d) 0).sum

/-- Cumulative loss of the right endpoint. -/
noncomputable def rightTotal (ds : List ℝ) : ℝ := (ds.map fun d ↦ max d 0).sum

/-- Bounded signed differences give two genuine unit-interval losses. -/
theorem endpoint_losses_mem_unit {d : ℝ} (hd : |d| ≤ 1) :
    max (-d) 0 ∈ Set.Icc (0 : ℝ) 1 ∧ max d 0 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  constructor
  · exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  · exact ⟨le_max_right _ _, max_le hhi (by norm_num)⟩

/-- The signed state is the cumulative right loss minus cumulative left loss. -/
theorem rightTotal_sub_leftTotal (ds : List ℝ) : rightTotal ds - leftTotal ds = ds.sum := by
  induction ds with
  | nil => simp [rightTotal, leftTotal]
  | cons d ds ih =>
    simp only [rightTotal, leftTotal, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hd : 0 ≤ d
    · rw [max_eq_left hd, max_eq_right (by linarith : -d ≤ 0)]
      linarith
    · rw [max_eq_right (le_of_not_ge hd), max_eq_left (by linarith : 0 ≤ -d)]
      linarith

/-- External expected regret against the best fixed endpoint, from zero state. -/
noncomputable def expectedRegret (w z : ι → ℝ) (η : ℝ) (ds : List ℝ) : ℝ :=
  expectedLossFrom w z η 0 ds - min (leftTotal ds) (rightTotal ds)

end OptimizationDynamics.ScalarPerturbation
