/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricScalar

/-!
# Geometric posterior Bellman calculus

The one-sided posterior has a known frontier and a geometric tail. Its
Bellman envelope reduces to a three-round recurrence. Local inequalities
retain both choices at known comparisons and the terminal switch overshoot.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Geometric

/-- Normalized value at a new outward comparison. -/
def boundary : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 2
  | n + 3 => (boundary n - if n % 2 = 0 then 1 else 0) / 2

theorem boundary_bounds (n : ℕ) : -1 ≤ boundary n ∧ boundary n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · norm_num [boundary]
    rcases n with _ | n
    · norm_num [boundary]
    rcases n with _ | n
    · norm_num [boundary]
    have h := ih n (by omega)
    simp only [boundary]
    split_ifs <;> constructor <;> linarith [h.1, h.2]

theorem boundary_two (n : ℕ) : boundary (n + 2) ≤ boundary n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · norm_num [boundary]
    rcases n with _ | n
    · norm_num [boundary]
    rcases n with _ | n
    · norm_num [boundary]
    have h := ih n (by omega)
    have hp : (n + 2) % 2 = n % 2 := by omega
    change (boundary (n + 2) - if (n + 2) % 2 = 0 then 1 else 0) / 2 ≤
      (boundary n - if n % 2 = 0 then 1 else 0) / 2
    rw [hp]
    split_ifs <;> linarith

/-- Exact maximal local recurrence; after two terminal cases the return query wins. -/
theorem boundary_bellman (n : ℕ) :
    boundary (n + 3) =
      (max (boundary (n + 2)) (boundary n) + (((n + 2) % 2 : ℕ) : ℚ) - 1) / 2 := by
  rw [max_eq_right (boundary_two n)]
  have hp : (n + 2) % 2 = n % 2 := by omega
  by_cases h : n % 2 = 0
  · simp [boundary, hp, h]
  · have h' : n % 2 = 1 := by omega
    simp [boundary, hp, h']

/-- Value envelope at frontier depth `r` and distance `d` from its next query. -/
def envelope (n r d : ℕ) : ℚ :=
  if n ≤ d then (|position r d - (n : ℤ)| : ℤ)
  else (r : ℚ) + boundary (n - d)

@[simp] theorem envelope_terminal (r d : ℕ) :
    envelope 0 r d = (|position r d| : ℤ) := by simp [envelope]

theorem envelope_frontier (n r : ℕ) : envelope n r 0 = (r : ℚ) + boundary n := by
  cases n with
  | zero =>
    simp [envelope, position, boundary, abs_of_nonpos (by omega : -(r : ℤ) - 1 ≤ 0)]
    ring
  | succ n => simp [envelope]

theorem envelope_known (n r d : ℕ) :
    envelope (n + 1) r (d + 1) = envelope n r d := by
  unfold envelope
  have hc : n + 1 ≤ d + 1 ↔ n ≤ d := by omega
  have hs : position r (d + 1) - (n + 1 : ℕ) = position r d - n := by
    unfold position; omega
  simp only [hc, hs, Nat.add_sub_add_right]

/-- Paying for a wrong determined comparison covers every possible terminal gain. -/
theorem envelope_known_wrong (n r d : ℕ) :
    envelope n r (d + 2) - 2 ≤ envelope n r d := by
  by_cases h : n ≤ d
  · have h2 : n ≤ d + 2 := by omega
    simp only [envelope, h, h2, ite_true]
    have ha := abs_le_of_near (x := position r (d + 2) - n)
      (y := position r d - n) (by unfold Near position; omega)
    have hq : ((|position r (d + 2) - (n : ℤ)| : ℤ) : ℚ) ≤
        ((|position r d - (n : ℤ)| : ℤ) : ℚ) + 2 := by exact_mod_cast ha
    linarith
  · by_cases h2 : n ≤ d + 2
    · rcases (show n = d + 1 ∨ n = d + 2 by omega) with hn | hn
      · subst n
        have he : ¬d + 1 ≤ d := by omega
        have he2 : d + 1 ≤ d + 2 := by omega
        have hs : position r (d + 2) - (d + 1 : ℕ) = -(r : ℤ) := by
          unfold position; omega
        simp only [envelope, he2, he, ite_true, ite_false, hs]
        norm_num [boundary]
        linarith
      · subst n
        have he : ¬d + 2 ≤ d := by omega
        have hs : position r (d + 2) - (d + 2 : ℕ) = -(r : ℤ) - 1 := by
          unfold position; omega
        have hn : -(r : ℤ) - 1 ≤ 0 := by omega
        simp only [envelope, le_refl, he, ite_true, ite_false, hs]
        norm_num [abs_of_nonpos hn, boundary]
        linarith
    · simp only [envelope, h, h2, ite_false]
      linarith [(boundary_bounds (n - (d + 2))).2, (boundary_bounds (n - d)).1]

theorem envelope_two (n r : ℕ) : envelope n (r + 1) 2 =
    if n = 0 then (r : ℚ) else if n = 1 then (r : ℚ) + 1
    else (r : ℚ) + 1 + boundary (n - 2) := by
  rcases n with _ | n
  · have hs : position (r + 1) 2 = -(r : ℤ) := by unfold position; omega
    simp only [envelope, zero_le, ite_true, Int.natCast_zero, sub_zero, hs,
      abs_neg, Int.abs_natCast, Int.cast_natCast]
  rcases n with _ | n
  · have hs : position (r + 1) 2 - (1 : ℕ) = -(r : ℤ) - 1 := by
      unfold position; omega
    simp only [envelope, show (1 : ℕ) ≤ 2 by decide, ite_true,
      hs, abs_of_nonpos (by omega : -(r : ℤ) - 1 ≤ 0)]
    push_cast
    ring
  rcases n with _ | n
  · have hs : position (r + 1) 2 - (2 : ℕ) = -(r : ℤ) - 2 := by
      unfold position; omega
    simp only [envelope, le_refl, ite_true, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ite_false, hs,
      abs_of_nonpos (by omega : -(r : ℤ) - 2 ≤ 0)]
    norm_num [boundary]
    ring
  · have h : ¬n + 3 ≤ 2 := by omega
    simp [envelope, h]

theorem frontier_charge (n r : ℕ) :
    (envelope n (r + 1) 0 +
      ((|greedy (-(r : ℤ)) n (-(r : ℤ) - 2)| : ℤ) : ℚ) - 2) / 2 ≤
      envelope (n + 1) r 0 := by
  rcases n with _ | n
  · rw [envelope_frontier, envelope_frontier, greedy_below]
    norm_num [boundary]
    linarith
  rcases n with _ | n
  · rw [envelope_frontier, envelope_frontier, greedy_below]
    norm_num [boundary]
    linarith
  · have h := boundary_two n
    have hp : (n + 2) % 2 = n % 2 := by omega
    rw [envelope_frontier, envelope_frontier, greedy_below]
    simp only [show n + 2 ≠ 0 by omega, ite_false, add_zero,
      Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    by_cases hn : n % 2 = 0
    · simp only [boundary, hp, hn, ite_true, Nat.cast_zero]
      linarith
    · have hn' : n % 2 = 1 := by omega
      simp only [boundary, hp, hn', Nat.one_ne_zero, ite_false, Nat.cast_one]
      linarith

theorem frontier_return (n r : ℕ) :
    (envelope n (r + 1) 2 + ((|greedy (-(r : ℤ)) n (-(r : ℤ))| : ℤ) : ℚ) - 2) / 2 ≤
      envelope (n + 1) r 0 := by
  rcases n with _ | n
  · rw [envelope_two, envelope_frontier, greedy_upper]
    norm_num [boundary]
    linarith
  rcases n with _ | n
  · rw [envelope_two, envelope_frontier, greedy_upper]
    norm_num [boundary]
    linarith
  · have hp : (n + 2) % 2 = n % 2 := by omega
    rw [envelope_two, envelope_frontier, greedy_upper]
    simp only [show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ite_false,
      show n + 1 + 1 - 2 = n by omega, Int.cast_add, Int.cast_natCast]
    by_cases hn : n % 2 = 0
    · simp only [boundary, hp, hn, ite_true, Nat.cast_zero]
      linarith
    · have hn' : n % 2 = 1 := by omega
      simp only [boundary, hp, hn', Nat.one_ne_zero, ite_false, Nat.cast_one]
      linarith

/-- Every finite public tree obeys the envelope under the actual capped law.
The cap premise prevents querying past the geometric tail's last merged atom. -/
theorem average_score_le {n : ℕ} (p : Plan n) (cap r d : ℕ) (hcap : n ≤ cap) :
    average cap (fun g ↦ (p.score (-(r : ℤ) - g) (position r d) : ℚ)) ≤
      envelope n r d := by
  induction p generalizing cap r d with
  | done => simp [Plan.score]
  | @step n prediction left right ihl _ =>
    cases d with
    | zero =>
      cases cap with
      | zero => omega
      | succ cap =>
        rw [average_frontier]
        cases prediction with
        | false =>
          have hs : position r 0 + change false = position (r + 1) 2 := by
            dsimp [position, change]; omega
          have hk : position (r + 1) 2 = -(r : ℤ) := by unfold position; omega
          rw [hs]
          have ha := ihl cap (r + 1) 2 (by omega)
          have hb : (right.score (-(r : ℤ)) (position (r + 1) 2) : ℚ) ≤
              ((|greedy (-(r : ℤ)) n (-(r : ℤ))| : ℤ) : ℚ) := by
            rw [hk]
            exact_mod_cast right.score_le_greedy (-(r : ℤ)) (-(r : ℤ))
          calc
            _ ≤ (envelope n (r + 1) 2 +
                ((|greedy (-(r : ℤ)) n (-(r : ℤ))| : ℤ) : ℚ) - 2) / 2 := by linarith
            _ ≤ _ := frontier_return n r
        | true =>
          have hs : position r 0 + change true = position (r + 1) 0 := by
            dsimp [position, change]; omega
          have hk : position (r + 1) 0 = -(r : ℤ) - 2 := by unfold position; omega
          rw [hs]
          have ha := ihl cap (r + 1) 0 (by omega)
          have hb : (right.score (-(r : ℤ)) (position (r + 1) 0) : ℚ) ≤
              ((|greedy (-(r : ℤ)) n (-(r : ℤ) - 2)| : ℤ) : ℚ) := by
            rw [hk]
            exact_mod_cast right.score_le_greedy (-(r : ℤ)) (-(r : ℤ) - 2)
          calc
            _ ≤ (envelope n (r + 1) 0 +
                ((|greedy (-(r : ℤ)) n (-(r : ℤ) - 2)| : ℤ) : ℚ) - 2) / 2 := by linarith
            _ ≤ _ := frontier_charge n r
    | succ d =>
      cases prediction with
      | false =>
        simp_rw [Plan.score_known_false]
        simp only [Int.cast_sub, Int.cast_ofNat, average_sub_const]
        rw [envelope_known]
        have h := ihl cap r (d + 2) (by omega)
        linarith [envelope_known_wrong n r d]
      | true =>
        simp_rw [Plan.score_known_true]
        rw [envelope_known]
        exact ihl cap r d (by omega)

/-- The first prediction is fixed before the fair initial action is observed. -/
theorem meanScore_le {n : ℕ} (p : Plan (n + 1)) :
    meanScore p ≤ (envelope n 0 0 + envelope n 0 2 - 2) / 2 := by
  have hm (g : ℕ) : p.score (1 + (g : ℤ)) 0 = p.mirror.score (-(g : ℤ)) 0 := by
    have h := p.score_mirror (1 + (g : ℤ)) 0
    simpa using h.symm
  unfold meanScore
  simp_rw [hm]
  cases p with
  | step prediction left right =>
    have hl0 : average n (fun g ↦ (left.score (-(g : ℤ)) (-1) : ℚ)) ≤ envelope n 0 0 := by
      simpa [position] using average_score_le left n 0 0 (le_refl n)
    have hl2 : average n (fun g ↦ (left.score (-(g : ℤ)) 1 : ℚ)) ≤ envelope n 0 2 := by
      simpa [position] using average_score_le left n 0 2 (le_refl n)
    have hr0 : average n (fun g ↦ (right.mirror.score (-(g : ℤ)) (-1) : ℚ)) ≤
        envelope n 0 0 := by
      simpa [position] using average_score_le right.mirror n 0 0 (le_refl n)
    have hr2 : average n (fun g ↦ (right.mirror.score (-(g : ℤ)) 1 : ℚ)) ≤
        envelope n 0 2 := by
      simpa [position] using average_score_le right.mirror n 0 2 (le_refl n)
    have hn (g : ℕ) : -(g : ℤ) ≤ 0 := by omega
    cases prediction <;>
      norm_num [Plan.mirror, Plan.score, Periodic.observeCell, change, hn,
        average_sub_const] <;> linarith

theorem envelope_root_two (n : ℕ) : envelope (n + 2) 0 2 = boundary n := by
  cases n with
  | zero => norm_num [envelope, position, boundary]
  | succ n =>
    have h : ¬n + 1 + 2 ≤ 2 := by omega
    simp only [envelope, h, ite_false, Nat.cast_zero, zero_add]
    congr 1

/-- Geometric upper value at horizon `n+3`, before evaluating its recurrence. -/
def upperAfter (n : ℕ) : ℚ :=
  ((n + 3 : ℕ) : ℚ) / 2 - 1 / 2 + (boundary (n + 2) + boundary n) / 4

/-- Remainder above the parity-sensitive limit center, at horizon `n+3`. -/
def gap (n : ℕ) : ℚ := (boundary (n + 2) + boundary n) / 4 +
  if n % 2 = 0 then 1 / 6 else 1 / 3

theorem gap_three (n : ℕ) : gap (n + 3) = gap n / 2 := by
  have hp : (n + 2) % 2 = n % 2 := by omega
  have he : n + 3 + 2 = (n + 2) + 3 := by omega
  have ho : (n + 3) % 2 = if n % 2 = 0 then 1 else 0 := by split_ifs <;> omega
  unfold gap
  rw [he]
  by_cases hn : n % 2 = 0
  · simp only [boundary, hp, hn, ho, ite_true, Nat.one_ne_zero, ite_false]
    ring
  · simp only [boundary, hp, hn, ho, ite_false, ite_true]
    ring

theorem gap_blocks (q r : ℕ) : gap (3 * q + r) = gap r / (2 : ℚ) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : 3 * (q + 1) + r = (3 * q + r) + 3 := by omega
    rw [he, gap_three, ih, pow_succ]
    ring

/-- The three rational base coefficients of the exact geometric remainder. -/
def coefficient (r : ℕ) : ℚ := if r = 0 then 13 / 24 else if r = 1 then 7 / 12 else 5 / 12

theorem gap_coefficient (r : ℕ) (hr : r < 3) : gap r = coefficient r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num [gap, boundary, coefficient]

theorem upperAfter_eq_gap (n : ℕ) :
    upperAfter n = ((n + 3 : ℕ) : ℚ) / 2 -
      (if (n + 3) % 2 = 0 then 5 / 6 else 2 / 3) + gap n := by
  have ho : (n + 3) % 2 = if n % 2 = 0 then 1 else 0 := by split_ifs <;> omega
  unfold upperAfter gap
  by_cases hn : n % 2 = 0
  · simp only [hn, ho, ite_true, Nat.one_ne_zero, ite_false]
    ring
  · simp only [hn, ho, ite_false, ite_true]
    ring

/-- Closed symbolic formula; evaluation need not expand the dyadic denominator. -/
theorem upperAfter_closed (n : ℕ) :
    upperAfter n = ((n + 3 : ℕ) : ℚ) / 2 -
      (if (n + 3) % 2 = 0 then 5 / 6 else 2 / 3) +
        coefficient (n % 3) / (2 : ℚ) ^ (n / 3) := by
  rw [upperAfter_eq_gap]
  congr 1
  have h := gap_blocks (n / 3) (n % 3)
  have hn : 3 * (n / 3) + n % 3 = n := by omega
  rw [hn, gap_coefficient (n % 3) (by omega)] at h
  exact h

end OptimizationDynamics.ScalarPerturbation.Geometric
