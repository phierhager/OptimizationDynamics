/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.PeriodicScalar
public import OptimizationDynamics.LowerBound.OnlineLearning.ScalarTracking

/-!
# Parity-sensitive lower bounds from actual periodic scalar trajectories

The arithmetic profile is attached to the executed public controller and its
actual terminal global comparator. There is no assumed regret premise.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Periodic

open scoped BigOperators

/-- Twice the regret gap from half the horizon, expressed by an exact summary. -/
def deficit (p : ℤ × ℕ) : ℤ := 2 * (p.2 : ℤ) - |p.1|

@[simp] theorem deficit_mirror (p : ℤ × ℕ) : deficit (mirrorSummary p) = deficit p := by
  simp [deficit, mirrorSummary]

private def linearDeficit (p : ℤ × ℕ) : ℤ := 2 * (p.2 : ℤ) + p.1

private theorem probeSummary_nonpos (n r mode : ℕ) (hmode : mode ≤ 1) :
    (probeSummary n r mode 0).1 ≤ 0 := by
  unfold probeSummary
  split_ifs
  · unfold prefixErrors
    omega
  · omega
  · omega

private theorem deficit_eq_linear {p : ℤ × ℕ} (h : p.1 ≤ 0) :
    deficit p = linearDeficit p := by
  simp [deficit, linearDeficit, abs_of_nonpos h]

private theorem deficit_addMistakes {p : ℤ × ℕ} (h : p.1 ≤ 0) :
    deficit (addMistakes p 1) = linearDeficit p + 2 := by
  simp [deficit, linearDeficit, addMistakes, abs_of_nonpos h]
  omega

/-- Integer form of the complete residue/boundary calculation after setup. -/
private theorem profile_three (n r : ℕ) :
    let a := linearDeficit (probeSummary (n + 2) r 0 0) +
      linearDeficit (probeSummary n r 0 0) + 2
    let b := linearDeficit (probeSummary (n + 2) r 1 0) +
      linearDeficit (probeSummary n r 1 0) + 2
    if (n + 3) % 2 = 0 then 2 * a + b ≤ 10 else a + 2 * b ≤ 8 := by
  by_cases hr : r % 2 = 0
  · simp [linearDeficit, probeSummary, switchTime, learnedErrors, prefixErrors, hr]
    split_ifs <;> omega
  · have hr' : r % 2 = 1 := by omega
    simp [linearDeficit, probeSummary, switchTime, learnedErrors, prefixErrors, hr']
    split_ifs <;> omega

/-- Two public first predictions, with the indicated fixed mode. -/
def pairDeficit (k : ℤ) (n mode : ℕ) : ℤ :=
  deficit (summary (execute (observeCell k) n 0 (.initial true mode))) +
    deficit (summary (execute (observeCell k) n 0 (.initial false mode)))

/-- Mode weights are two and one; each of the four policy weights is divided by six. -/
def weightedDeficit (k : ℤ) (n : ℕ) : ℤ :=
  if n % 2 = 0 then 2 * pairDeficit k n 0 + pairDeficit k n 1
  else pairDeficit k n 0 + 2 * pairDeficit k n 1

private theorem switchTime_pos (r mode : ℕ) (hr : 0 < r) : 1 ≤ switchTime r mode := by
  unfold switchTime
  split_ifs <;> omega

/-- The complete integer bound on the actual four-policy paths in the left half-line. -/
theorem weightedDeficit_left (r n : ℕ) :
    weightedDeficit (-(r : ℤ)) n ≤ if n % 2 = 0 then 10 else 8 := by
  have h0 := initial_left_summary r n 0 true (by decide)
  have h1 := initial_left_summary r n 0 false (by decide)
  have h2 := initial_left_summary r n 1 true (by decide)
  have h3 := initial_left_summary r n 1 false (by decide)
  simp only [weightedDeficit, pairDeficit, h0, h1, h2, h3]
  rcases n with _ | n
  · norm_num [leftSummary, deficit]
  rcases n with _ | n
  · norm_num [leftSummary, probeSummary, prefixErrors, deficit]
  rcases n with _ | n
  · by_cases hr : r = 0
    · subst r
      norm_num [leftSummary, probeSummary, switchTime, learnedErrors, prefixErrors, deficit]
    · have hp0 := switchTime_pos r 0 (by omega)
      have hp1 := switchTime_pos r 1 (by omega)
      norm_num [leftSummary, probeSummary, hp0, hp1, prefixErrors, deficit]
  · have h := profile_three n r
    have ha := deficit_eq_linear (probeSummary_nonpos (n + 2) r 0 (by decide))
    have hb := deficit_eq_linear (probeSummary_nonpos (n + 2) r 1 (by decide))
    have hc := deficit_addMistakes (probeSummary_nonpos n r 0 (by decide))
    have hd := deficit_addMistakes (probeSummary_nonpos n r 1 (by decide))
    simp [leftSummary, ha, hb, hc, hd]
    split_ifs at h ⊢ <;> linarith

theorem pairDeficit_mirror (k : ℤ) (n mode : ℕ) :
    pairDeficit (1 - k) n mode = pairDeficit k n mode := by
  have ht := execute_mirror_summary k n 0 (.initial true mode) trivial
  have hf := execute_mirror_summary k n 0 (.initial false mode) trivial
  simp only [Int.neg_zero, State.mirror, Bool.not_true, Bool.not_false] at ht hf
  unfold pairDeficit
  rw [ht, hf, deficit_mirror, deficit_mirror]
  omega

/-- Uniform bound for every integer private comparison cell. -/
theorem weightedDeficit_bound (k : ℤ) (n : ℕ) :
    weightedDeficit k n ≤ if n % 2 = 0 then 10 else 8 := by
  by_cases hk : k ≤ 0
  · have heq : k = -(Int.toNat (-k) : ℤ) := by omega
    rw [heq]
    exact weightedDeficit_left _ _
  · have heq : 1 - k = -(Int.toNat (k - 1) : ℤ) := by omega
    have h := weightedDeficit_left (Int.toNat (k - 1)) n
    rw [← heq] at h
    simpa only [weightedDeficit, pairDeficit_mirror] using h

theorem execute_regret_deficit (observe : ℤ → Bool) (z η : ℝ)
    (hobserve : ∀ s, observe s = decide (z ≤ η * (s : ℝ)))
    (n : ℕ) (q : State) :
    pathRegret z η (realLosses (execute observe n 0 q)) =
      (n : ℝ) / 2 - (deficit (summary (execute observe n 0 q)) : ℝ) / 2 := by
  rw [execute_regret observe z η hobserve]
  simp only [deficit, summary, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_abs]
  ring

/-- Actual external regret of one fixed public periodic policy. -/
noncomputable def policyRegret (observe : ℤ → Bool) (z η : ℝ)
    (n : ℕ) (first : Bool) (mode : ℕ) : ℝ :=
  pathRegret z η (realLosses (execute observe n 0 (.initial first mode)))

/-- The four policy executions have separate causal histories and comparators. -/
noncomputable def fourRegret (observe : ℤ → Bool) (z η : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    (2 * (policyRegret observe z η n true 0 + policyRegret observe z η n false 0) +
      policyRegret observe z η n true 1 + policyRegret observe z η n false 1) / 6
  else
    (policyRegret observe z η n true 0 + policyRegret observe z η n false 0 +
      2 * (policyRegret observe z η n true 1 + policyRegret observe z η n false 1)) / 6

theorem fourRegret_deficit (k : ℤ) (z η : ℝ)
    (hobserve : ∀ s, observeCell k s = decide (z ≤ η * (s : ℝ))) (n : ℕ) :
    fourRegret (observeCell k) z η n =
      (n : ℝ) / 2 - (weightedDeficit k n : ℝ) / 12 := by
  simp only [fourRegret, policyRegret, execute_regret_deficit _ _ _ hobserve]
  unfold weightedDeficit pairDeficit
  split_ifs <;> push_cast <;> ring

/-- The established integer-cell reduction is exact at atoms and for any positive rate. -/
theorem exists_comparison_cell (z η : ℝ) (hη : 0 < η) :
    ∃ k : ℤ, ∀ s : ℤ, observeCell k s = Tracking.leftAt z η s := by
  let k := Int.ceil (z / η)
  have hlo : (k : ℝ) - 1 < z / η :=
    Int.le_ceil_iff.mp (show k ≤ Int.ceil (z / η) from le_rfl)
  have hhi : z / η ≤ (k : ℝ) := Int.le_ceil (z / η)
  have hlo' : η * ((k - 1 : ℤ) : ℝ) < z := by
    simpa only [Int.cast_sub, Int.cast_one, mul_comm] using (lt_div_iff₀ hη).mp hlo
  have hhi' : z ≤ η * (k : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hhi
  refine ⟨k, fun s ↦ ?_⟩
  simp only [observeCell, Tracking.leftAt, Tracking.comparison_of_cell hη hlo' hhi' s]

/-- The parity-sensitive constant in the universal periodic attack. -/
noncomputable def parityGap (n : ℕ) : ℝ := if n % 2 = 0 then 5 / 6 else 2 / 3

/-- Complete actual-path lower bound: average only the adversary's first choice
and mode, pointwise in every real scalar. The public controller never queries
the scalar or its law, and every branch subtracts its own global comparator. -/
theorem regret_lower_bound (z η : ℝ) (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - parityGap n ≤ fourRegret (Tracking.leftAt z η) z η n := by
  obtain ⟨k, hk⟩ := exists_comparison_cell z η hη
  have heq : Tracking.leftAt z η = observeCell k := funext (fun s ↦ (hk s).symm)
  have hobs : ∀ s, observeCell k s = decide (z ≤ η * (s : ℝ)) := hk
  rw [heq, fourRegret_deficit k z η hobs]
  have h := weightedDeficit_bound k n
  by_cases hp : n % 2 = 0
  · simp only [hp, ite_true] at h
    have hr : (weightedDeficit k n : ℝ) ≤ 10 := by exact_mod_cast h
    simp only [parityGap, hp, ite_true]
    linarith
  · simp only [hp, ite_false] at h
    have hr : (weightedDeficit k n : ℝ) ≤ 8 := by exact_mod_cast h
    simp only [parityGap, hp, ite_false]
    linarith

/-- The same law-independent adversary defeats every finite weighted private
law. Every site and every policy is executed on its own actual history. -/
theorem finite_law_regret_lower_bound {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hw : w ∈ simplex ι) (η : ℝ) (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - parityGap n ≤
      ∑ i, w i * fourRegret (Tracking.leftAt (z i) η) (z i) η n := by
  calc
    _ = ∑ i, w i * ((n : ℝ) / 2 - parityGap n) := by
      rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (regret_lower_bound (z i) η hη n) (hw.1 i)

end OptimizationDynamics.ScalarPerturbation.Periodic
