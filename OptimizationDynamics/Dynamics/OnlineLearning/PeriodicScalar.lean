/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.SharedPerturbation
import Mathlib.Tactic.IntervalCases

/-!
# Public periodic probing of one fixed scalar

The public predictor and update use no private scalar. The execution driver
supplies the observed action only after the current prediction and loss are
fixed. It records an integer loss trace for the existing path-regret model;
this materialized proof trace is separate from the streaming controller's state.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Periodic

/-- Initial prediction, two known setup rounds, periodic probing, or a known cell. -/
inductive State where
  | initial (first : Bool) (mode : ℕ)
  | setup (side : Bool) (mode remaining : ℕ)
  | probing (side : Bool) (mode phase : ℕ) (previous : ℤ)
  | identified (cell : ℤ)
  deriving DecidableEq

/-- The current prediction is a function only of public state and score. -/
def predict (s : ℤ) : State → Bool
  | .initial first _ => first
  | .setup side _ _ => side
  | .probing side mode phase _ => if phase = mode then !side else side
  | .identified k => decide (k ≤ s)

/-- Charge the predicted endpoint. -/
def delta (s : ℤ) (q : State) : ℤ := if predict s q then -1 else 1

/-- Process the action observation after choosing the loss. -/
def update (s : ℤ) (q : State) (observed : Bool) : State :=
  match q with
  | .initial first mode =>
      if observed = first then .probing observed mode 0 s else .setup observed mode 2
  | .setup side mode remaining =>
      if remaining ≤ 1 then .probing side mode 0 s else .setup side mode (remaining - 1)
  | .probing side mode phase previous =>
      if observed = side then .probing side mode ((phase + 1) % 4) s
      else .identified (max previous s)
  | .identified k => .identified k

/-- An exact semantic trace, final integer score, and mistake count. -/
structure Execution where
  /-- Signed endpoint losses chosen before the corresponding observations. -/
  deltas : List ℤ
  /-- Public cumulative right-minus-left loss after execution. -/
  finalScore : ℤ
  /-- Number of predictions differing from the subsequently observed actions. -/
  mistakes : ℕ
  deriving DecidableEq

/-- Execute against supplied binary observations. The oracle is queried only
after `predict` has fixed the current signed loss. -/
def execute (observe : ℤ → Bool) : ℕ → ℤ → State → Execution
  | 0, s, _ => ⟨[], s, 0⟩
  | n + 1, s, q =>
      let a := predict s q
      let d := delta s q
      let observed := observe s
      let rest := execute observe n (s + d) (update s q observed)
      ⟨d :: rest.deltas, rest.finalScore,
        (if a = observed then 0 else 1) + rest.mistakes⟩

/-- The original model receives exactly the executed signed endpoint losses. -/
def realLosses (e : Execution) : List ℝ := e.deltas.map (fun d : ℤ ↦ (d : ℝ))

/-- Integer-cell observation, including the original left tie. -/
def observeCell (k s : ℤ) : Bool := decide (k ≤ s)

/-- Score/mistake projection used by the exact trajectory normal forms. -/
def summary (e : Execution) : ℤ × ℕ := (e.finalScore, e.mistakes)

/-- Add prefix mistakes to an execution summary. -/
def addMistakes (p : ℤ × ℕ) (n : ℕ) : ℤ × ℕ := (p.1, n + p.2)

@[simp] theorem addMistakes_zero (p : ℤ × ℕ) : addMistakes p 0 = p := by
  cases p
  simp [addMistakes]

@[simp] theorem addMistakes_add (p : ℤ × ℕ) (a b : ℕ) :
    addMistakes (addMistakes p a) b = addMistakes p (a + b) := by
  cases p
  simp [addMistakes, Nat.add_comm, Nat.add_left_comm]

theorem summary_succ (observe : ℤ → Bool) (n : ℕ) (s : ℤ) (q : State) :
    summary (execute observe (n + 1) s q) =
      addMistakes (summary (execute observe n (s + delta s q) (update s q (observe s))))
        (if predict s q = observe s then 0 else 1) := rfl

theorem execute_length (observe : ℤ → Bool) (n : ℕ) (s : ℤ) (q : State) :
    (execute observe n s q).deltas.length = n := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih => simp only [execute, List.length_cons, ih]

theorem execute_sum (observe : ℤ → Bool) (n : ℕ) (s : ℤ) (q : State) :
    (execute observe n s q).finalScore = s + (execute observe n s q).deltas.sum := by
  induction n generalizing s q with
  | zero => simp [execute]
  | succ n ih =>
    simp only [execute, List.sum_cons]
    rw [ih]
    omega

theorem execute_endpoints (observe : ℤ → Bool) (n : ℕ) (s : ℤ) (q : State)
    {d : ℤ} (hd : d ∈ (execute observe n s q).deltas) : d = -1 ∨ d = 1 := by
  induction n generalizing s q with
  | zero => simp [execute] at hd
  | succ n ih =>
    simp only [execute, List.mem_cons] at hd
    rcases hd with rfl | hd
    · unfold delta
      split <;> simp
    · exact ih _ _ hd

/-- This is actual loss in the existing scalar oracle, not an assumed regret bound. -/
theorem execute_loss (observe : ℤ → Bool) (z η : ℝ)
    (hobserve : ∀ s, observe s = decide (z ≤ η * (s : ℝ)))
    (n : ℕ) (s : ℤ) (q : State) :
    pathLossFrom z η (s : ℝ) (realLosses (execute observe n s q)) =
      (n : ℝ) - ((execute observe n s q).mistakes : ℝ) := by
  induction n generalizing s q with
  | zero => simp [execute, realLosses, pathLossFrom]
  | succ n ih =>
    simp only [realLosses] at ih
    simp only [execute, realLosses, List.map_cons, pathLossFrom]
    rw [← Int.cast_add, ih]
    cases hp : predict s q <;> by_cases ha : z ≤ η * (s : ℝ) <;>
      norm_num [delta, hp, hobserve, ha] <;> ring

theorem execute_expert_total (observe : ℤ → Bool) (n : ℕ) (s : ℤ) (q : State) :
    leftTotal (realLosses (execute observe n s q)) +
      rightTotal (realLosses (execute observe n s q)) = (n : ℝ) := by
  induction n generalizing s q with
  | zero => simp [execute, realLosses, leftTotal, rightTotal]
  | succ n ih =>
    simp only [execute, realLosses, List.map_cons, leftTotal, rightTotal,
      List.sum_cons] at ih ⊢
    have h := ih (s + delta s q) (update s q (observe s))
    cases hp : predict s q <;> norm_num [delta, hp] at h ⊢ <;> linarith

/-- The original global comparator is expressed by the executed terminal score. -/
theorem execute_regret (observe : ℤ → Bool) (z η : ℝ)
    (hobserve : ∀ s, observe s = decide (z ≤ η * (s : ℝ)))
    (n : ℕ) (q : State) :
    pathRegret z η (realLosses (execute observe n 0 q)) =
      (n : ℝ) / 2 - ((execute observe n 0 q).mistakes : ℝ) +
        |((execute observe n 0 q).finalScore : ℝ)| / 2 := by
  let e := execute observe n 0 q
  have hl := execute_loss observe z η hobserve n 0 q
  simp only [Int.cast_zero] at hl
  have ht := execute_expert_total observe n 0 q
  have hs := execute_sum observe n 0 q
  have hd := rightTotal_sub_leftTotal (realLosses e)
  have hsum : (realLosses e).sum = (e.finalScore : ℝ) := by
    simp only [zero_add] at hs
    have hc : (realLosses e).sum = ((e.deltas.sum : ℤ) : ℝ) := by
      simp only [realLosses]
      push_cast
      rfl
    rw [hc]
    exact_mod_cast hs.symm
  rw [hsum] at hd
  unfold pathRegret
  rw [hl]
  change _ - min (leftTotal (realLosses e)) (rightTotal (realLosses e)) = _
  by_cases hle : leftTotal (realLosses e) ≤ rightTotal (realLosses e)
  · rw [min_eq_left hle, abs_of_nonneg (by linarith [hle] : (e.finalScore : ℝ) ≥ 0)]
    dsimp [e] at ht hd ⊢
    linarith
  · rw [min_eq_right (le_of_not_ge hle), abs_of_nonpos (by linarith : (e.finalScore : ℝ) ≤ 0)]
    dsimp [e] at ht hd ⊢
    linarith

/-- Exact two-cycle after a cell has been identified. -/
theorem identified_endpoints (k : ℤ) (n : ℕ) :
    summary (execute (observeCell k) n k (.identified k)) =
      (k - (n % 2 : ℕ), 0) ∧
    summary (execute (observeCell k) n (k - 1) (.identified k)) =
      (k - 1 + (n % 2 : ℕ), 0) := by
  induction n with
  | zero => simp [execute, summary]
  | succ n ih =>
    have hk : ¬k ≤ k - 1 := by omega
    have hsub : k + (-1 : ℤ) = k - 1 := by omega
    constructor
    · simp [summary_succ, predict, delta, update, observeCell, hsub, ih.2]
      omega
    · simp [summary_succ, predict, delta, update, observeCell, hk, ih.1]
      omega

/-- A wrong switching prediction starts one step outside the learned cell. -/
theorem identified_below (k : ℤ) (n : ℕ) :
    summary (execute (observeCell k) n (k - 2) (.identified k)) =
      (if n = 0 then k - 2 else k - 1 + ((n - 1) % 2 : ℕ), 0) := by
  cases n with
  | zero => simp [execute, summary]
  | succ n =>
    have hk : ¬k ≤ k - 2 := by omega
    have hstep : k - 2 + 1 = k - 1 := by omega
    simpa [summary_succ, predict, delta, update, observeCell, hk, hstep] using
      (identified_endpoints k n).2

/-- Relative round of the first changed action, from the first new outward query. -/
def switchTime (r mode : ℕ) : ℕ :=
  4 * (r / 2) + if r % 2 = 0 then 0 else if mode = 0 then 3 else 1

/-- Mistakes while every observed action is still the initial left action. -/
def prefixErrors (n mode : ℕ) : ℕ := (n + 3 - mode) / 4

/-- Total probe mistakes once the first change has been observed. -/
def learnedErrors (r mode : ℕ) : ℕ :=
  (r + 1 - mode) / 2 + if r % 2 = mode then 0 else 1

/-- Exact integer normal form, from score `b-1` and last observation at `b`. -/
def probeSummary (n r mode : ℕ) (b : ℤ) : ℤ × ℕ :=
  if n ≤ switchTime r mode then
    (b - 1 + 2 * (prefixErrors n mode : ℤ) - n, prefixErrors n mode)
  else
    (b - r - ((n + r + 1) % 2 : ℕ) -
      (if n = switchTime r mode + 1 ∧ r % 2 ≠ mode then 2 else 0),
      learnedErrors r mode)

theorem switchTime_add_two (r mode : ℕ) :
    switchTime (r + 2) mode = switchTime r mode + 4 := by
  have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
  have hmod : (r + 2) % 2 = r % 2 := by omega
  simp only [switchTime, hdiv, hmod]
  omega

/-- The four-step normal form has exactly the same score and one more mistake. -/
theorem probeSummary_add_four (n r mode : ℕ) (b : ℤ) (hmode : mode ≤ 1) :
    probeSummary (n + 4) (r + 2) mode b =
      addMistakes (probeSummary n r mode (b - 2)) 1 := by
  have hpre : prefixErrors (n + 4) mode = prefixErrors n mode + 1 := by
    unfold prefixErrors
    omega
  have hpost : learnedErrors (r + 2) mode = learnedErrors r mode + 1 := by
    have hmod : (r + 2) % 2 = r % 2 := by omega
    unfold learnedErrors
    rw [hmod]
    split_ifs <;> omega
  have hparity : (n + 4 + (r + 2) + 1) % 2 = (n + r + 1) % 2 := by omega
  have hmod : (r + 2) % 2 = r % 2 := by omega
  simp only [probeSummary, switchTime_add_two, hpre, hpost, hparity, hmod, addMistakes]
  split_ifs <;> simp_all <;> omega

/-- A complete pre-change cycle is an actual four-round execution: one
mistake, two units of outward progress, and the same public phase. -/
theorem probing_four (k b : ℤ) (hk : k ≤ b - 2) (n mode : ℕ) (hmode : mode ≤ 1) :
    summary (execute (observeCell k) (n + 4) (b - 1) (.probing true mode 0 b)) =
      addMistakes
        (summary (execute (observeCell k) n (b - 3) (.probing true mode 0 (b - 2)))) 1 := by
  have h0 : k ≤ b := by omega
  have h1 : k ≤ b - 1 := by omega
  have hb0 : b + (-1 : ℤ) = b - 1 := by omega
  have hb1 : b - 1 + (-1 : ℤ) = b - 2 := by omega
  have hb2 : b - 2 + (-1 : ℤ) = b - 3 := by omega
  have hb3 : b - 2 + 1 = b - 1 := by omega
  interval_cases mode <;>
    simp_all [summary_succ, predict, delta, update, observeCell]

private theorem probing_zero (n mode : ℕ) (b : ℤ) (hmode : mode ≤ 1) :
    summary (execute (observeCell b) n (b - 1) (.probing true mode 0 b)) =
      probeSummary n 0 mode b := by
  have hk : ¬b ≤ b - 1 := by omega
  have hb : b - 1 + (-1 : ℤ) = b - 2 := by omega
  interval_cases mode
  · cases n with
    | zero => simp [execute, summary, probeSummary, prefixErrors, switchTime]
    | succ n =>
      simp [summary_succ, predict, delta, update, observeCell, hk,
        (identified_endpoints b n).1, probeSummary, switchTime, learnedErrors]
      omega
  · cases n with
    | zero => simp [execute, summary, probeSummary, prefixErrors, switchTime]
    | succ n =>
      simp [summary_succ, predict, delta, update, observeCell, hk, hb,
        identified_below, probeSummary, switchTime, learnedErrors, addMistakes]
      split_ifs <;> omega

private theorem probing_one (n mode : ℕ) (b : ℤ) (hmode : mode ≤ 1) :
    summary (execute (observeCell (b - 1)) n (b - 1) (.probing true mode 0 b)) =
      probeSummary n 1 mode b := by
  have h0 : b - 1 ≤ b := by omega
  have h1 : ¬b - 1 ≤ b - 2 := by omega
  have hb0 : b + (-1 : ℤ) = b - 1 := by omega
  have hb1 : b - 1 + (-1 : ℤ) = b - 2 := by omega
  have hb2 : b - 2 + (-1 : ℤ) = b - 3 := by omega
  have hb3 : b - 2 + 1 = b - 1 := by omega
  have hmax : max (b - 1) (b - 2) = b - 1 := max_eq_left (by omega)
  interval_cases mode
  · rcases n with _ | n
    · simp [execute, summary, probeSummary, switchTime, prefixErrors]
    rcases n with _ | n
    · norm_num [summary_succ, execute, summary, predict, delta, update,
        observeCell, probeSummary, switchTime, prefixErrors]
      omega
    rcases n with _ | n
    · norm_num [summary_succ, execute, summary, predict, delta, update,
        observeCell, probeSummary, switchTime, prefixErrors, hb0]
    rcases n with _ | n
    · norm_num [summary_succ, execute, summary, predict, delta, update,
        observeCell, probeSummary, switchTime, prefixErrors, hb0, hb1]
      omega
    have hknown := identified_below (b - 1) n
    rw [show b - 1 - 2 = b - 3 by omega] at hknown
    simp_all [summary_succ, predict, delta, update, observeCell,
      probeSummary, switchTime, learnedErrors, addMistakes]
    split_ifs <;> simp_all <;> omega
  · rcases n with _ | n
    · simp [execute, summary, probeSummary, switchTime, prefixErrors]
    rcases n with _ | n
    · norm_num [summary_succ, execute, summary, predict, delta, update,
        observeCell, probeSummary, switchTime, prefixErrors]
      omega
    simp_all [summary_succ, predict, delta, update, observeCell,
      (identified_endpoints (b - 1) n).1, probeSummary, switchTime, learnedErrors]
    omega

/-- Complete actual trajectory normal form for every private depth and horizon. -/
theorem probing_summary (r n mode : ℕ) (b : ℤ) (hmode : mode ≤ 1) :
    summary (execute (observeCell (b - r)) n (b - 1) (.probing true mode 0 b)) =
      probeSummary n r mode b := by
  induction r using Nat.twoStepInduction generalizing n b with
  | zero => simpa using probing_zero n mode b hmode
  | one => exact probing_one n mode b hmode
  | more r ih _ =>
    have hk : b - (r + 2 : ℕ) ≤ b - 2 := by omega
    by_cases hn : n < 4
    · have hswitch : 4 ≤ switchTime (r + 2) mode := by
        rw [switchTime_add_two]
        omega
      have h0 : b - (r + 2 : ℕ) ≤ b := by omega
      have h1 : b - (r + 2 : ℕ) ≤ b - 1 := by omega
      have hle : n ≤ switchTime (r + 2) mode := by omega
      have hb0 : b + (-1 : ℤ) = b - 1 := by omega
      have hb1 : b - 1 + (-1 : ℤ) = b - 2 := by omega
      interval_cases n <;> interval_cases mode <;>
        simp_all [execute, summary, predict, delta, update, observeCell,
          probeSummary, prefixErrors]
        <;> omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
      have heq : n = j + 4 := by omega
      clear hj
      subst n
      rw [probing_four _ b hk j mode hmode, probeSummary_add_four j r mode b hmode]
      congr 1
      have hcell : b - (r + 2 : ℕ) = b - 2 - r := by omega
      have hscore : b - 3 = b - 2 - 1 := by omega
      rw [hcell, hscore, ih]

/-- Full initial trajectory for a private cell in the left half-line. -/
def leftSummary (n r mode : ℕ) (first : Bool) : ℤ × ℕ :=
  if first then
    match n with
    | 0 => (0, 0)
    | n + 1 => probeSummary n r mode 0
  else
    match n with
    | 0 => (0, 0)
    | 1 => (1, 1)
    | 2 => (0, 1)
    | n + 3 => addMistakes (probeSummary n r mode 0) 1

theorem initial_left_summary (r n mode : ℕ) (first : Bool) (hmode : mode ≤ 1) :
    summary (execute (observeCell (-(r : ℤ))) n 0 (.initial first mode)) =
      leftSummary n r mode first := by
  have h0 : -(r : ℤ) ≤ 0 := by omega
  have h1 : -(r : ℤ) ≤ 1 := by omega
  cases first
  · rcases n with _ | n
    · rfl
    rcases n with _ | n
    · simp [execute, summary, predict, delta, observeCell, h0, leftSummary]
    rcases n with _ | n
    · simp [execute, summary, predict, delta, update, observeCell, h0, h1, leftSummary]
    have h := probing_summary r n mode 0 hmode
    simpa [summary_succ, predict, delta, update, observeCell, h0, h1, leftSummary]
      using congrArg (fun p ↦ addMistakes p 1) h
  · cases n with
    | zero => rfl
    | succ n =>
      simpa [summary_succ, predict, delta, update, observeCell, h0, leftSummary]
        using probing_summary r n mode 0 hmode

/-- The relative phase is the absolute public-clock rule used by the numerical
policy once its zero or two known setup rounds are complete. -/
theorem phase_alignment (t mode firstError : ℕ) (hm : mode ≤ 1)
    (ht : 1 + 2 * firstError ≤ t) :
    (t - 1 - 2 * firstError) % 4 = mode ↔
      t % 4 = (mode + 1 + 2 * firstError) % 4 := by
  omega

/-- Mirroring a cell is affine because equality belongs to the left action. -/
def State.mirror : State → State
  | .initial first mode => .initial (!first) mode
  | .setup side mode remaining => .setup (!side) mode remaining
  | .probing side mode phase previous => .probing (!side) mode phase (-previous)
  | .identified k => .identified (1 - k)

/-- Reflect the public score while preserving the number of mistakes. -/
def mirrorSummary (p : ℤ × ℕ) : ℤ × ℕ := (-p.1, p.2)

/-- Every live probing observation is one integer step from the previous query. -/
def Adjacent (s : ℤ) : State → Prop
  | .probing _ _ _ previous => s = previous - 1 ∨ s = previous + 1
  | _ => True

theorem observeCell_mirror (k s : ℤ) : observeCell (1 - k) (-s) = !(observeCell k s) := by
  by_cases h : k ≤ s
  · have hn : ¬1 - k ≤ -s := by omega
    simp [observeCell, h, hn]
  · have hn : 1 - k ≤ -s := by omega
    simp [observeCell, h, hn]

theorem predict_mirror (s : ℤ) (q : State) : predict (-s) q.mirror = !(predict s q) := by
  cases q with
  | initial first mode => rfl
  | setup side mode remaining => rfl
  | probing side mode phase previous =>
    by_cases h : phase = mode <;> simp [predict, State.mirror, h]
  | identified k => exact observeCell_mirror k s

theorem delta_mirror (s : ℤ) (q : State) : delta (-s) q.mirror = -delta s q := by
  unfold delta
  rw [predict_mirror]
  cases predict s q <;> rfl

theorem delta_step (s : ℤ) (q : State) :
    s + delta s q = s - 1 ∨ s + delta s q = s + 1 := by
  unfold delta
  split <;> simp_all [sub_eq_add_neg]

theorem adjacent_update (s : ℤ) (q : State) (observed : Bool) :
    Adjacent (s + delta s q) (update s q observed) := by
  cases q <;> simp only [update]
  · split_ifs <;> simp only [Adjacent]
    exact delta_step _ _
  · split_ifs <;> simp only [Adjacent]
    exact delta_step _ _
  · split_ifs <;> simp only [Adjacent]
    exact delta_step _ _
  · trivial

theorem update_mirror (s : ℤ) (q : State) (observed : Bool) (hadj : Adjacent s q) :
    (update s q observed).mirror = update (-s) q.mirror (!observed) := by
  cases q with
  | initial first mode =>
    cases first <;> cases observed <;> simp [update, State.mirror]
  | setup side mode remaining =>
    by_cases h : remaining ≤ 1 <;> simp [update, State.mirror, h]
  | probing side mode phase previous =>
    have hm : max (-previous) (-s) = 1 - max previous s := by
      dsimp [Adjacent] at hadj
      rcases hadj with h | h <;> subst s <;> simp
    cases side <;> cases observed <;> simp [update, State.mirror, hm]
  | identified k => rfl

/-- Reflection preserves the actual mistake count and reverses the final score. -/
theorem execute_mirror_summary (k : ℤ) (n : ℕ) (s : ℤ) (q : State)
    (hadj : Adjacent s q) :
    summary (execute (observeCell (1 - k)) n (-s) q.mirror) =
      mirrorSummary (summary (execute (observeCell k) n s q)) := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    rw [summary_succ, summary_succ, delta_mirror, observeCell_mirror,
      ← update_mirror s q (observeCell k s) hadj]
    have hs : -s + -delta s q = -(s + delta s q) := by omega
    rw [hs, ih _ _ (adjacent_update _ _ _), predict_mirror]
    cases hpred : predict s q <;> cases hobs : observeCell k s <;>
      simp [mirrorSummary, addMistakes]

end OptimizationDynamics.ScalarPerturbation.Periodic
