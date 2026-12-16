/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.PeriodicScalar
import Mathlib.Algebra.BigOperators.Field

/-!
# Public endpoint plans and finite geometric expectations

A plan fixes its prediction before branching on the current action. The
execution reuses the scalar model's existing trace container and global
comparator. `average` is the finite weighted sum for a capped classical
geometric variable, not another probability or sampling model.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Geometric

/-- A deterministic public prediction tree of the indicated finite horizon. -/
inductive Plan : ℕ → Type where
  | done : Plan 0
  | step {n : ℕ} (prediction : Bool) (left right : Plan n) : Plan (n + 1)

/-- Charge the predicted endpoint. -/
def change (prediction : Bool) : ℤ := if prediction then -1 else 1

/-- Execute the public tree, observing the private comparison only afterward. -/
def Plan.run {n : ℕ} : Plan n → ℤ → ℤ → Periodic.Execution
  | .done, _, s => ⟨[], s, 0⟩
  | .step prediction left right, k, s =>
      let action := Periodic.observeCell k s
      let rest := (if action then left else right).run k (s + change prediction)
      ⟨change prediction :: rest.deltas, rest.finalScore,
        (if prediction = action then 0 else 1) + rest.mistakes⟩

/-- Twice the terminal regret gap from half the horizon. -/
def Plan.score {n : ℕ} : Plan n → ℤ → ℤ → ℤ
  | .done, _, s => |s|
  | .step prediction left right, k, s =>
      let action := Periodic.observeCell k s
      (if action then left else right).score k (s + change prediction) -
        if prediction = action then 0 else 2

theorem Plan.score_eq_execution {n : ℕ} (p : Plan n) (k s : ℤ) :
    p.score k s = |(p.run k s).finalScore| - 2 * ((p.run k s).mistakes : ℤ) := by
  induction p generalizing k s with
  | done => simp [Plan.score, Plan.run]
  | step prediction left right ihl ihr =>
    cases prediction <;> cases h : Periodic.observeCell k s <;>
      simp [Plan.score, Plan.run, h, ihl, ihr] <;> omega

theorem Plan.run_length {n : ℕ} (p : Plan n) (k s : ℤ) :
    (p.run k s).deltas.length = n := by
  induction p generalizing s with
  | done => rfl
  | step prediction left right ihl ihr =>
    cases h : Periodic.observeCell k s <;> simp [Plan.run, h, ihl, ihr]

theorem Plan.run_sum {n : ℕ} (p : Plan n) (k s : ℤ) :
    (p.run k s).finalScore = s + (p.run k s).deltas.sum := by
  induction p generalizing s with
  | done => simp [Plan.run]
  | step prediction left right ihl ihr =>
    cases h : Periodic.observeCell k s <;> simp [Plan.run, h, ihl, ihr] <;> omega

theorem Plan.run_loss {n : ℕ} (p : Plan n) (k s : ℤ) :
    pathLossFrom (k : ℝ) 1 (s : ℝ) (Periodic.realLosses (p.run k s)) =
      (n : ℝ) - ((p.run k s).mistakes : ℝ) := by
  induction p generalizing s with
  | done => simp [Plan.run, Periodic.realLosses, pathLossFrom]
  | step prediction left right ihl ihr =>
    have hl := ihl (s + change prediction)
    have hr := ihr (s + change prediction)
    simp only [Periodic.realLosses] at hl hr
    simp only [Plan.run, Periodic.realLosses, List.map_cons, pathLossFrom]
    rw [← Int.cast_add]
    cases prediction <;> by_cases h : k ≤ s <;>
      norm_num [change, Periodic.observeCell, h] at hl hr ⊢ <;> linarith

theorem Plan.run_expert_total {n : ℕ} (p : Plan n) (k s : ℤ) :
    leftTotal (Periodic.realLosses (p.run k s)) +
      rightTotal (Periodic.realLosses (p.run k s)) = (n : ℝ) := by
  induction p generalizing s with
  | done => simp [Plan.run, Periodic.realLosses, leftTotal, rightTotal]
  | step prediction left right ihl ihr =>
    have hl := ihl (s + change prediction)
    have hr := ihr (s + change prediction)
    cases prediction <;> cases h : Periodic.observeCell k s <;>
      norm_num [Plan.run, Periodic.realLosses, change, h, leftTotal, rightTotal] at hl hr ⊢ <;>
      linarith

/-- Reflect actions as well as predictions, preserving the left-tie convention. -/
def Plan.mirror {n : ℕ} : Plan n → Plan n
  | .done => .done
  | .step prediction left right => .step (!prediction) right.mirror left.mirror

theorem change_not (prediction : Bool) : change (!prediction) = -change prediction := by
  cases prediction <;> rfl

theorem Plan.score_mirror {n : ℕ} (p : Plan n) (k s : ℤ) :
    p.mirror.score (1 - k) (-s) = p.score k s := by
  induction p generalizing s with
  | done => simp [Plan.mirror, Plan.score]
  | step prediction left right ihl ihr =>
    simp only [Plan.mirror, Plan.score, Periodic.observeCell_mirror, change_not]
    have hs : -s + -change prediction = -(s + change prediction) := by omega
    rw [hs]
    cases prediction <;> cases h : Periodic.observeCell k s <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ite_false, ite_true, ihl, ihr]

/-- Compile the existing public periodic controller into its finite action tree.
This is a semantic embedding, not a streaming implementation's storage bound. -/
def Plan.periodic : (n : ℕ) → ℤ → Periodic.State → Plan n
  | 0, _, _ => .done
  | n + 1, s, q =>
      .step (Periodic.predict s q)
        (Plan.periodic n (s + Periodic.delta s q) (Periodic.update s q true))
        (Plan.periodic n (s + Periodic.delta s q) (Periodic.update s q false))

theorem Plan.run_periodic (n : ℕ) (k s : ℤ) (q : Periodic.State) :
    (Plan.periodic n s q).run k s = Periodic.execute (Periodic.observeCell k) n s q := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    cases h : Periodic.observeCell k s <;>
      simp [Plan.periodic, Plan.run, Periodic.execute, Periodic.delta, change, h, ih]

/-- Finite expectation under `min (Geom(1/2)) cap`; the terminal tail is merged. -/
def average {α : Type*} [Field α] : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | cap + 1, f => (f 0 + average cap (fun r ↦ f (r + 1))) / 2

@[simp] theorem average_const {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (c : α) : average cap (fun _ ↦ c) = c := by
  induction cap with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_sub_const {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f : ℕ → α) (c : α) :
    average cap (fun r ↦ f r - c) = average cap f - c := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_add_const {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f : ℕ → α) (c : α) :
    average cap (fun r ↦ f r + c) = average cap f + c := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_affine {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f : ℕ → α) (a b : α) :
    average cap (fun r ↦ a + b * f r) = a + b * average cap f := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_add {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f g : ℕ → α) :
    average cap (fun r ↦ f r + g r) = average cap f + average cap g := by
  induction cap generalizing f g with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_div {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f : ℕ → α) (c : α) :
    average cap (fun r ↦ f r / c) = average cap f / c := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp only [average, ih]; ring

theorem average_mono (cap : ℕ) (f g : ℕ → ℚ) (h : ∀ r, f r ≤ g r) :
    average cap f ≤ average cap g := by
  induction cap generalizing f g with
  | zero => exact h 0
  | succ cap ih =>
    have htail := ih (fun r ↦ f (r + 1)) (fun r ↦ g (r + 1)) (fun r ↦ h (r + 1))
    simp only [average]
    linarith [h 0]

theorem average_cast (cap : ℕ) (f : ℕ → ℚ) :
    ((average cap f : ℚ) : ℝ) = average cap (fun r ↦ (f r : ℝ)) := by
  induction cap generalizing f with
  | zero => rfl
  | succ cap ih => simp only [average, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, ih]

/-- Explicit finite weights: geometric atoms followed by one merged tail atom. -/
theorem average_eq_sum {α : Type*} [Field α] [CharZero α]
    (cap : ℕ) (f : ℕ → α) :
    average cap f = (∑ g ∈ Finset.range cap, f g / (2 : α) ^ (g + 1)) +
      f cap / (2 : α) ^ cap := by
  induction cap generalizing f with
  | zero => simp [average]
  | succ cap ih =>
    simp only [average, ih, Finset.sum_range_succ', zero_add, pow_one]
    simp only [add_div, Finset.sum_div, div_div, ← pow_succ]
    ring

theorem capped_weights_sum (cap : ℕ) :
    (∑ g ∈ Finset.range cap, 1 / (2 : ℚ) ^ (g + 1)) + 1 / (2 : ℚ) ^ cap = 1 := by
  rw [← average_eq_sum cap (fun _ ↦ (1 : ℚ)), average_const]

/-- Greedy score evolution once the private comparison cell is known. -/
def greedy (k : ℤ) : ℕ → ℤ → ℤ
  | 0, s => s
  | n + 1, s => greedy k n (if k ≤ s then s - 1 else s + 1)

/-- Adjacent points of the same integer parity, including equality. -/
def Near (x y : ℤ) : Prop := x = y ∨ x = y - 2 ∨ x = y + 2

theorem greedy_near (k : ℤ) (n : ℕ) {x y : ℤ} (h : Near x y) :
    Near (greedy k n x) (greedy k n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    apply ih
    dsimp [Near] at h ⊢
    split_ifs <;> omega

theorem abs_le_of_near {x y : ℤ} (h : Near x y) : |x| ≤ |y| + 2 := by
  have h1 := le_abs_self y
  have h2 := neg_le_abs y
  dsimp [Near] at h
  rcases h with h | h | h <;> rw [h] <;> apply abs_le.mpr <;> constructor <;> omega

/-- Even a deliberately wrong known comparison cannot improve on greedy play. -/
theorem Plan.score_le_greedy {n : ℕ} (p : Plan n) (k s : ℤ) :
    p.score k s ≤ |greedy k n s| := by
  induction p generalizing s with
  | done => rfl
  | @step n prediction left right ihl ihr =>
    have hm : |greedy k n (s + 1)| ≤ |greedy k n (s - 1)| + 2 :=
      abs_le_of_near (greedy_near k n (by dsimp [Near]; omega))
    have hp : |greedy k n (s - 1)| ≤ |greedy k n (s + 1)| + 2 :=
      abs_le_of_near (greedy_near k n (by dsimp [Near]; omega))
    have hl0 := ihl (s - 1)
    have hl1 := ihl (s + 1)
    have hr0 := ihr (s - 1)
    have hr1 := ihr (s + 1)
    cases prediction <;> by_cases h : k ≤ s <;>
      norm_num [Plan.score, Periodic.observeCell, h, change, greedy, sub_eq_add_neg]
        at hm hp hl0 hl1 hr0 hr1 ⊢ <;> linarith

/-- Actual original regret of every public endpoint plan, with its own comparator. -/
theorem Plan.regret_eq_score {n : ℕ} (p : Plan n) (k : ℤ) :
    pathRegret (k : ℝ) 1 (Periodic.realLosses (p.run k 0)) =
      (n : ℝ) / 2 + (p.score k 0 : ℝ) / 2 := by
  have hl := p.run_loss k 0
  simp only [Int.cast_zero] at hl
  rw [pathRegret_eq_loss_abs _ _ _ _ (p.run_expert_total k 0), hl]
  have hs : (Periodic.realLosses (p.run k 0)).sum = ((p.run k 0).finalScore : ℝ) := by
    have h := p.run_sum k 0
    simp only [zero_add] at h
    have hc : (Periodic.realLosses (p.run k 0)).sum =
        (((p.run k 0).deltas.sum : ℤ) : ℝ) := by
      simp only [Periodic.realLosses]
      push_cast
      rfl
    rw [hc]
    exact_mod_cast h.symm
  rw [hs, p.score_eq_execution]
  push_cast
  ring

/-- Expected actual regret for the symmetric capped geometric cell law. -/
noncomputable def expectedRegret {n : ℕ} (p : Plan (n + 1)) : ℝ :=
  (average n (fun r ↦ pathRegret (-(r : ℝ)) 1
      (Periodic.realLosses (p.run (-(r : ℤ)) 0))) +
    average n (fun r ↦ pathRegret (1 + (r : ℝ)) 1
      (Periodic.realLosses (p.run (1 + (r : ℤ)) 0)))) / 2

/-- The two finite weighted expectations of the executed integer scores. -/
def meanScore {n : ℕ} (p : Plan (n + 1)) : ℚ :=
  (average n (fun r ↦ (p.score (-(r : ℤ)) 0 : ℚ)) +
    average n (fun r ↦ (p.score (1 + (r : ℤ)) 0 : ℚ))) / 2

theorem expectedRegret_eq_meanScore {n : ℕ} (p : Plan (n + 1)) :
    expectedRegret p = ((n + 1 : ℕ) : ℝ) / 2 + (meanScore p : ℝ) / 2 := by
  unfold expectedRegret meanScore
  have hl (r : ℕ) := p.regret_eq_score (-(r : ℤ))
  have hr (r : ℕ) := p.regret_eq_score (1 + (r : ℤ))
  push_cast at hl hr
  simp_rw [hl, hr]
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, average_cast]
  push_cast
  rw [average_add, average_add]
  simp only [average_const, average_div]
  ring

theorem greedy_eq_identified (k : ℤ) (n : ℕ) (s : ℤ) :
    greedy k n s = (Periodic.execute (Periodic.observeCell k) n s (.identified k)).finalScore := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [greedy, Periodic.execute, Periodic.predict, Periodic.delta, Periodic.update]
    by_cases h : k ≤ s <;> simp [h, sub_eq_add_neg, ih]

theorem greedy_upper (r n : ℕ) :
    |greedy (-(r : ℤ)) n (-(r : ℤ))| = (r : ℤ) + (n % 2 : ℕ) := by
  have h := congrArg Prod.fst ((Periodic.identified_endpoints (-(r : ℤ)) n).1)
  simp only [Periodic.summary] at h
  rw [greedy_eq_identified, h]
  rw [abs_of_nonpos (by omega)]
  omega

theorem greedy_below (r n : ℕ) :
    |greedy (-(r : ℤ)) n (-(r : ℤ) - 2)| =
      (r : ℤ) + (n % 2 : ℕ) + if n = 0 then 2 else 0 := by
  cases n with
  | zero => simp [greedy, abs_of_nonpos (by omega : -(r : ℤ) - 2 ≤ 0)]; omega
  | succ n =>
    have h := congrArg Prod.fst (Periodic.identified_below (-(r : ℤ)) (n + 1))
    simp only [Periodic.summary] at h
    rw [greedy_eq_identified, h]
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    rw [abs_of_nonpos (by omega)]
    omega

/-- Current score from the known left frontier and its nonnegative distance. -/
def position (r d : ℕ) : ℤ := (d : ℤ) - r - 1

theorem Plan.score_known_true {n : ℕ} (left right : Plan n) (r d g : ℕ) :
    (Plan.step true left right).score (-(r : ℤ) - g) (position r (d + 1)) =
      left.score (-(r : ℤ) - g) (position r d) := by
  have hk : -(r : ℤ) - g ≤ position r (d + 1) := by unfold position; omega
  have hs : position r (d + 1) + change true = position r d := by
    dsimp [position, change]; omega
  simp [Plan.score, Periodic.observeCell, hk, hs]

theorem Plan.score_known_false {n : ℕ} (left right : Plan n) (r d g : ℕ) :
    (Plan.step false left right).score (-(r : ℤ) - g) (position r (d + 1)) =
      left.score (-(r : ℤ) - g) (position r (d + 2)) - 2 := by
  have hk : -(r : ℤ) - g ≤ position r (d + 1) := by unfold position; omega
  have hs : position r (d + 1) + change false = position r (d + 2) := by
    dsimp [position, change]; omega
  simp [Plan.score, Periodic.observeCell, hk, hs]

theorem average_frontier {n : ℕ} (prediction : Bool) (left right : Plan n)
    (cap r : ℕ) :
    average (cap + 1) (fun g ↦
      ((Plan.step prediction left right).score (-(r : ℤ) - g) (position r 0) : ℚ)) =
      ((right.score (-(r : ℤ)) (position r 0 + change prediction) : ℚ) +
        average cap (fun g ↦ (left.score (-((r + 1 : ℕ) : ℤ) - g)
          (position r 0 + change prediction) : ℚ)) - 2) / 2 := by
  have h0 : ¬ -(r : ℤ) ≤ position r 0 := by unfold position; omega
  have h1 (g : ℕ) : -(r : ℤ) - (g + 1 : ℕ) ≤ position r 0 := by
    unfold position; omega
  have hk (g : ℕ) : -(r : ℤ) - (g + 1 : ℕ) = -(r + 1 : ℕ) - g := by omega
  have hhead : (Plan.step prediction left right).score (-(r : ℤ)) (position r 0) =
      right.score (-(r : ℤ)) (position r 0 + change prediction) -
        if prediction = false then 0 else 2 := by
    simp only [Plan.score, Periodic.observeCell, h0, decide_false,
      Bool.false_eq_true, ite_false]
  have htail (g : ℕ) :
      (Plan.step prediction left right).score (-(r : ℤ) - (g + 1 : ℕ)) (position r 0) =
        left.score (-((r + 1 : ℕ) : ℤ) - g) (position r 0 + change prediction) -
          if prediction = true then 0 else 2 := by
    simp only [Plan.score, Periodic.observeCell, h1 g, decide_true, ite_true]
    rw [hk]
  simp only [average, Nat.cast_zero, sub_zero, hhead]
  simp_rw [htail]
  push_cast
  cases prediction <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false,
    ite_true, sub_zero, average_sub_const] <;> ring

end OptimizationDynamics.ScalarPerturbation.Geometric
