/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ScalarFeedback

/-!
# A finite-state causal attack on one reused scalar

Integer unit losses move the score threshold by one lattice step. The first
observed action change identifies a cell which determines every subsequent
integer-threshold comparison. The adversary below predicts the previous
action until that change, then predicts from the identified cell. Its next
loss and state update depend only on public state and observed actions.

The resulting constant mistake budget is specific to an unchanged scalar
and rate. External priority remains open; no unrestricted oracle bound is
asserted.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation

namespace Tracking

/-- The first prediction, one past observation, or an identified lattice cell. -/
inductive State where
  | initial (prediction : Bool)
  | previous (action : Bool) (threshold : ℤ)
  | identified (upper : ℤ)
  deriving DecidableEq

/-- Left is true; this is exactly the original scalar score tie convention. -/
noncomputable def leftAt (z η : ℝ) (s : ℤ) : Bool := decide (z ≤ η * (s : ℝ))

/-- Prediction is chosen before observing the current action. -/
def predict (q : State) (s : ℤ) : Bool :=
  match q with
  | .initial a => a
  | .previous a _ => a
  | .identified k => decide (k ≤ s)

/-- Charge unit loss to the predicted action. -/
def delta (q : State) (s : ℤ) : ℤ := if predict q s then -1 else 1

/-- Update only after receiving the current binary action. -/
def update (q : State) (s : ℤ) (action : Bool) : State :=
  match q with
  | .initial _ => .previous action s
  | .previous old r =>
      if action = old then .previous action s else .identified (max r s)
  | .identified k => .identified k

/-- Remaining mistake allowance; the first observation costs at most one. -/
def allowance : State → ℕ
  | .initial _ => 2
  | .previous _ _ => 1
  | .identified _ => 0

/-- Truth of the stored observation or identified lattice cell. -/
def Valid (z η : ℝ) (s : ℤ) (q : State) : Prop :=
  match q with
  | .initial _ => True
  | .previous a r => (s = r - 1 ∨ s = r + 1) ∧ a = leftAt z η r
  | .identified k => η * ((k - 1 : ℤ) : ℝ) < z ∧ z ≤ η * (k : ℝ)

/-- An identified cell fixes all integer-threshold comparisons, including ties. -/
theorem comparison_of_cell {z η : ℝ} (hη : 0 < η) {k : ℤ}
    (hlo : η * ((k - 1 : ℤ) : ℝ) < z) (hhi : z ≤ η * (k : ℝ)) (s : ℤ) :
    z ≤ η * (s : ℝ) ↔ k ≤ s := by
  constructor
  · intro hs
    by_contra hks
    have hsk : s ≤ k - 1 := by omega
    have hcast : (s : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast hsk
    nlinarith
  · intro hks
    have hcast : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks
    nlinarith

private theorem cell_of_switch {z η : ℝ} (hη : 0 < η) {r s : ℤ}
    (hadj : s = r - 1 ∨ s = r + 1) (hswitch : leftAt z η r ≠ leftAt z η s) :
    η * ((max r s - 1 : ℤ) : ℝ) < z ∧ z ≤ η * ((max r s : ℤ) : ℝ) := by
  rcases hadj with rfl | rfl
  · have horder : r - 1 ≤ r := by omega
    rw [max_eq_left horder]
    have hcast : ((r - 1 : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast horder
    have hbefore : z ≤ η * (r : ℝ) := by
      by_contra hn
      have hn' : ¬z ≤ η * ((r - 1 : ℤ) : ℝ) := by nlinarith
      exact hswitch (by simp only [leftAt, hn, hn', decide_false])
    have hafter : ¬z ≤ η * ((r - 1 : ℤ) : ℝ) := by
      intro h
      exact hswitch (by simp only [leftAt, hbefore, h, decide_true])
    exact ⟨lt_of_not_ge hafter, hbefore⟩
  · have horder : r ≤ r + 1 := by omega
    rw [max_eq_right horder]
    have hcast : (r : ℝ) ≤ ((r + 1 : ℤ) : ℝ) := by exact_mod_cast horder
    have hbefore : ¬z ≤ η * (r : ℝ) := by
      intro h
      have h' : z ≤ η * ((r + 1 : ℤ) : ℝ) := by nlinarith
      exact hswitch (by simp only [leftAt, h, h', decide_true])
    have hafter : z ≤ η * ((r + 1 : ℤ) : ℝ) := by
      by_contra hn
      exact hswitch (by simp only [leftAt, hbefore, hn, decide_false])
    have heq : r + 1 - 1 = r := by omega
    simpa only [heq] using And.intro (lt_of_not_ge hbefore) hafter

private theorem delta_step (q : State) (s : ℤ) :
    s + delta q s = s - 1 ∨ s + delta q s = s + 1 := by
  unfold delta
  split <;> simp_all [sub_eq_add_neg]

/-- The public update preserves the certificate of what the adversary knows. -/
theorem valid_update {z η : ℝ} (hη : 0 < η) {s : ℤ} {q : State}
    (hq : Valid z η s q) :
    Valid z η (s + delta q s) (update q s (leftAt z η s)) := by
  cases q with
  | initial a => exact ⟨delta_step _ _, rfl⟩
  | previous old r =>
    dsimp [update]
    split_ifs with h
    · exact ⟨delta_step _ _, rfl⟩
    · apply cell_of_switch hη hq.1
      intro heq
      exact h ((hq.2.trans heq).symm)
  | identified k => exact hq

/-- The actual one-round learner loss for the predicted endpoint loss. -/
noncomputable def cost (z η : ℝ) (s : ℤ) (q : State) : ℝ :=
  if predict q s = leftAt z η s then 1 else 0

/-- Each prediction error spends one allowance; an identified cell never errs. -/
theorem step_budget {z η : ℝ} (hη : 0 < η) {s : ℤ} {q : State}
    (hq : Valid z η s q) :
    1 ≤ cost z η s q + (allowance q : ℝ) -
      (allowance (update q s (leftAt z η s)) : ℝ) := by
  cases q with
  | initial a =>
    cases a <;> cases h : leftAt z η s <;>
      norm_num [cost, predict, allowance, update, h]
  | previous old r =>
    by_cases h : leftAt z η s = old
    · subst old
      simp [cost, predict, allowance, update]
    · have h' : old ≠ leftAt z η s := Ne.symm h
      simp [cost, predict, allowance, update, h, h']
  | identified k =>
    have heq : predict (.identified k) s = leftAt z η s := by
      simp only [predict, leftAt, comparison_of_cell hη hq.1 hq.2 s]
    simp [cost, heq, allowance, update]

/-- The actual signed loss path generated through causal observations. -/
noncomputable def losses (z η : ℝ) : ℕ → ℤ → State → List ℝ
  | 0, _, _ => []
  | n + 1, s, q =>
      (delta q s : ℝ) ::
        losses z η n (s + delta q s) (update q s (leftAt z η s))

private theorem loss_step (z η : ℝ) (n : ℕ) (s : ℤ) (q : State) :
    pathLossFrom z η (s : ℝ) (losses z η (n + 1) s q) =
      cost z η s q +
        pathLossFrom z η ((s + delta q s : ℤ) : ℝ)
          (losses z η n (s + delta q s) (update q s (leftAt z η s))) := by
  rw [losses, pathLossFrom, Int.cast_add]
  congr 1
  cases hp : predict q s <;> by_cases ha : z ≤ η * (s : ℝ) <;>
    norm_num [delta, cost, leftAt, hp, ha]

/-- Every generated loss is a genuine binary endpoint loss vector. -/
theorem losses_endpoint (z η : ℝ) (n : ℕ) (s : ℤ) (q : State)
    {d : ℝ} (hd : d ∈ losses z η n s q) : d = -1 ∨ d = 1 := by
  induction n generalizing s q with
  | zero => simp [losses] at hd
  | succ n ih =>
    rw [losses, List.mem_cons] at hd
    rcases hd with rfl | hd
    · unfold delta
      split <;> norm_num
    · exact ih _ _ hd

/-- At most the stored allowance is lost from full learner loss, pathwise. -/
theorem loss_lower_bound {z η : ℝ} (hη : 0 < η) (n : ℕ) (s : ℤ) (q : State)
    (hq : Valid z η s q) :
    (n : ℝ) - (allowance q : ℝ) ≤
      pathLossFrom z η (s : ℝ) (losses z η n s q) := by
  induction n generalizing s q with
  | zero => simp [losses, pathLossFrom]
  | succ n ih =>
    rw [loss_step]
    have hnext := ih _ _ (valid_update hη hq)
    have hstep := step_budget hη hq
    push_cast at hnext ⊢
    linarith

private theorem expert_total (z η : ℝ) (n : ℕ) (s : ℤ) (q : State) :
    leftTotal (losses z η n s q) + rightTotal (losses z η n s q) = (n : ℝ) := by
  induction n generalizing s q with
  | zero => simp [losses, leftTotal, rightTotal]
  | succ n ih =>
    rw [losses]
    simp only [leftTotal, rightTotal, List.map_cons, List.sum_cons]
    have ht := ih (s + delta q s) (update q s (leftAt z η s))
    simp only [leftTotal, rightTotal] at ht
    have hd : max (-(delta q s : ℝ)) 0 + max (delta q s : ℝ) 0 = 1 := by
      unfold delta
      split <;> norm_num
    push_cast
    linarith

private theorem comparator_upper (z η : ℝ) (n : ℕ) (s : ℤ) (q : State) :
    min (leftTotal (losses z η n s q)) (rightTotal (losses z η n s q)) ≤ (n : ℝ) / 2 := by
  have hl := min_le_left (leftTotal (losses z η n s q)) (rightTotal (losses z η n s q))
  have hr := min_le_right (leftTotal (losses z η n s q)) (rightTotal (losses z η n s q))
  linarith [expert_total z η n s q]

/-- One unchanged scalar admits an efficient deterministic causal attack with
external regret at least half the horizon minus two, for every real draw. -/
theorem regret_lower_bound {z η : ℝ} (hη : 0 < η) (n : ℕ) (first : Bool) :
    (n : ℝ) / 2 - 2 ≤ pathRegret z η (losses z η n 0 (.initial first)) := by
  have hl := loss_lower_bound (z := z) hη n 0 (.initial first) trivial
  have hc := comparator_upper z η n 0 (.initial first)
  norm_num only [allowance, Int.cast_zero, Nat.cast_ofNat] at hl
  unfold pathRegret
  linarith

private theorem first_loss_lower {z η : ℝ} (hη : 0 < η)
    (n : ℕ) (s : ℤ) (first : Bool) :
    cost z η s (.initial first) + (n : ℝ) - 1 ≤
      pathLossFrom z η (s : ℝ) (losses z η (n + 1) s (.initial first)) := by
  rw [loss_step]
  have hn := loss_lower_bound (z := z) hη n (s + delta (.initial first) s)
    (update (.initial first) s (leftAt z η s)) (valid_update hη trivial)
  simp only [show allowance (update (.initial first) s (leftAt z η s)) = 1 from rfl,
    Nat.cast_one] at hn
  linarith

/-- A fair initial prediction costs half a mistake, followed by at most
one learning error. The two paths use their own causal loss histories. -/
theorem paired_loss_lower_bound {z η : ℝ} (hη : 0 < η) (n : ℕ) (s : ℤ) :
    (n : ℝ) - 3 / 2 ≤
      (pathLossFrom z η (s : ℝ) (losses z η n s (.initial true)) +
       pathLossFrom z η (s : ℝ) (losses z η n s (.initial false))) / 2 := by
  cases n with
  | zero => norm_num [losses, pathLossFrom]
  | succ n =>
    have ht := first_loss_lower (z := z) hη n s true
    have hf := first_loss_lower (z := z) hη n s false
    have he : cost z η s (.initial true) + cost z η s (.initial false) = 1 := by
      cases h : leftAt z η s <;> norm_num [cost, predict, h]
    push_cast
    linarith

/-- The fair-bit causal attack has expected external regret at least half
the horizon minus three halves, pointwise in the private scalar. Each
execution subtracts its own actual better fixed-action comparator. -/
theorem paired_regret_lower_bound {z η : ℝ} (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - 3 / 2 ≤
      (pathRegret z η (losses z η n 0 (.initial true)) +
       pathRegret z η (losses z η n 0 (.initial false))) / 2 := by
  have hl := paired_loss_lower_bound (z := z) hη n 0
  have ht := comparator_upper z η n 0 (.initial true)
  have hf := comparator_upper z η n 0 (.initial false)
  simp only [Int.cast_zero] at hl
  unfold pathRegret
  linarith

/-- A uniform mixture of four causal endpoint strategies has learner loss
exactly five quarters for every scalar. This removes all CDF queries from
the two-round lower bound; the four paths represent two adversary bits. -/
theorem uniform_pair_loss (z η s : ℝ) (hη : 0 ≤ η) :
    (feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) η s (-1) (-1) 1 +
     feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) η s (-1) 1 1 +
     feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) η s 1 (-1) (-1) +
     feedbackPairLoss (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) η s 1 (-1) 1) / 4 = 5 / 4 := by
  have hlo : η * (s + -1) ≤ η * s := by nlinarith
  have hhi : η * s ≤ η * (s + 1) := by nlinarith
  by_cases ha : z ≤ η * (s + -1)
  · have hb := ha.trans hlo
    have hc := hb.trans hhi
    norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ, ha, hb, hc]
  · by_cases hb : z ≤ η * s
    · have hc := hb.trans hhi
      norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ, ha, hb, hc]
    · by_cases hc : z ≤ η * (s + 1)
      · norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ, ha, hb, hc]
      · norm_num [feedbackPairLoss, pathLossFrom, Fin.sum_univ_succ, ha, hb, hc]

end Tracking

end OptimizationDynamics.ScalarPerturbation
