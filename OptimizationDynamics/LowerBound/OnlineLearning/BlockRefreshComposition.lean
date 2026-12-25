/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.OnlineLearning.ScalarTracking
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Multi-block refresh composition and constant-remainder causal frontier

This module formalizes L-33 and L-36 from `docs/research/causal_pep.md` and
`docs/research/perturbation_refresh.md`, building directly on
`OptimizationDynamics.ScalarPerturbation.Tracking`:

1. **Constant-remainder causal endpoint game frontier (L-33).**
   - Lower bound: for ANY probability measure `μ` on `ℝ` (and any finite law),
     the fair-bit tracking attack forces `E R_T ≥ T / 2 - 3 / 2`.
   - Upper bound: the classical two-atom tie-randomization law `(-η/2, η/2)`
     with equal weights `(1/2, 1/2)` satisfies
     `E R_T ≤ (T - if Even T then 1 else 0) / 2` against every deterministic
     causal endpoint-loss adversary. Hence `V_T = T / 2 + O(1)`.
2. **Multi-block tracking (L-33).** On announced nonempty blocks of lengths
   `L_1, ..., L_m` summing to `T`, resetting the tracker at each boundary
   (with arbitrary private scalars `z : Fin m → ℝ`, possibly arbitrarily
   dependent):
   - Deterministic tracking gives `R_T ≥ T / 2 - 2m` **pathwise**.
   - Randomized tracking (one independent fair bit per block) gives
     `E R_T ≥ T / 2 - 3m / 2` pointwise in every tuple `z`, hence under every
     joint finite law or probability measure.
3. **Hybrid law-blind block profile (L-36).** Choosing uniform 4-strategy
   pair mixing (`uniform_pair_loss`) on blocks of length `L ≤ 3` and
   randomized tracking on blocks of length `L ≥ 4` gives expected learner loss
   at least `L / 2 + b(L)` pointwise in `z`, where
   `b(L) = max (⌊L/2⌋ / 4) (L/2 - 3/2)`.
   Summing over blocks and subtracting ONE global comparator `≤ T/2` yields:
   - `E R_T ≥ ∑_j b(L_j)`,
   - `b(L) ≥ max ((L - 1) / 8) (max ((L - 2) / 4) ((L - 3) / 2))` for all `L ≥ 1`,
   - `E R_T ≥ max ((T - m) / 8) (max ((T - 2m) / 4) ((T - 3m) / 2))`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation.BlockRefresh

/-! ### Part 1: General deterministic causal endpoint-loss adversary -/

/-- A deterministic causal endpoint-loss adversary observes past binary actions
(represented by their signed loss outcomes and the learner's actions) and outputs
the next binary loss `true ↦ -1` (charge left), `false ↦ 1` (charge right). -/
abbrev CausalAdversary := List Bool → Bool

/-- Run a causal adversary against a single fixed scalar `z` from signed state `s`
for `n` rounds, returning the realized signed loss list. -/
noncomputable def runCausal (adv : CausalAdversary) (z η : ℝ) :
    ℕ → ℤ → List Bool → List ℝ
  | 0, _, _ => []
  | n + 1, s, hist =>
      let chargeLeft := adv hist
      let d : ℝ := if chargeLeft then -1 else 1
      let actionLeft := decide (z ≤ η * (s : ℝ))
      d :: runCausal adv z η n (s + if chargeLeft then -1 else 1) (hist ++ [actionLeft])

/-- Every loss emitted by `runCausal` is a binary endpoint loss `±1`. -/
theorem runCausal_endpoint (adv : CausalAdversary) (z η : ℝ) (n : ℕ) (s : ℤ) (hist : List Bool)
    {d : ℝ} (hd : d ∈ runCausal adv z η n s hist) : d = -1 ∨ d = 1 := by
  induction n generalizing s hist with
  | zero => simp [runCausal] at hd
  | succ n ih =>
    simp only [runCausal, List.mem_cons] at hd
    rcases hd with rfl | hd
    · split_ifs <;> simp
    · exact ih _ _ hd

/-- For any list of binary endpoint losses `±1`, `leftTotal + rightTotal = length`. -/
theorem endpoint_expert_total (ds : List ℝ) (hds : ∀ d ∈ ds, d = -1 ∨ d = 1) :
    leftTotal ds + rightTotal ds = (ds.length : ℝ) := by
  induction ds with
  | nil => simp [leftTotal, rightTotal]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hrest := ih (fun e he ↦ hds e (by simp [he]))
    simp only [leftTotal, rightTotal, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at hrest ⊢
    rcases hd with rfl | rfl <;> norm_num <;> linarith

/-- Global comparator upper bound for any binary endpoint-loss sequence. -/
theorem endpoint_comparator_le (ds : List ℝ) (hds : ∀ d ∈ ds, d = -1 ∨ d = 1) :
    min (leftTotal ds) (rightTotal ds) ≤ (ds.length : ℝ) / 2 := by
  have hl := min_le_left (leftTotal ds) (rightTotal ds)
  have hr := min_le_right (leftTotal ds) (rightTotal ds)
  linarith [endpoint_expert_total ds hds]

theorem pathLossFrom_append (z η s : ℝ) (a b : List ℝ) :
    pathLossFrom z η s (a ++ b) =
      pathLossFrom z η s a + pathLossFrom z η (s + a.sum) b := by
  induction a generalizing s with
  | nil => simp [pathLossFrom]
  | cons d a ih =>
    simp only [List.cons_append, pathLossFrom, List.sum_cons, ih, add_assoc]

/-! ### Part 2: L-33 Upper bound — classical two-atom tie randomization -/

/-- Exact signed-state pathwise regret of a fixed tie preference `preferLeft : Bool`
(corresponding to atom `z = -η/2` for `true` and `z = +η/2` for `false`).
At `s ≠ 0` the learner plays FTL; at `s = 0` it plays `preferLeft`. -/
def ftlStepLoss (preferLeft : Bool) (s : ℤ) (chargeLeft : Bool) : ℝ :=
  let playLeft := decide (0 < s) || (decide (s = 0) && preferLeft)
  if playLeft = chargeLeft then 1 else 0

/-- Exact regret increment of one FTL step with tie preference `preferLeft`. -/
theorem ftl_regret_step (preferLeft : Bool) (s : ℤ) (chargeLeft : Bool) :
    let d : ℤ := if chargeLeft then -1 else 1
    let s' : ℤ := s + d
    let cost : ℝ := ftlStepLoss preferLeft s chargeLeft
    cost + ((s'.natAbs : ℝ) - (s.natAbs : ℝ)) / 2 - 1 / 2 =
      if s = 0 ∧ preferLeft = chargeLeft then 1 else 0 := by
  cases preferLeft <;> cases chargeLeft <;> dsimp [ftlStepLoss] <;>
    by_cases hs0 : s = 0
  · subst hs0; norm_num
  · by_cases hsp : 0 < s
    · have h1 : ((s + 1).natAbs : ℝ) = (s.natAbs : ℝ) + 1 := by
        exact_mod_cast (show (s + 1).natAbs = s.natAbs + 1 by omega)
      simp only [hs0, hsp, decide_true, Bool.true_or, h1]; norm_num
    · have h1 : (s + 1).natAbs = s.natAbs - 1 := by omega
      have h2 : 1 ≤ s.natAbs := by omega
      simp only [hs0, hsp, decide_false, Bool.false_and, Bool.false_or, h1, Nat.cast_sub h2]
      norm_num
  · subst hs0; norm_num
  · by_cases hsp : 0 < s
    · have h1 : (s + -1).natAbs = s.natAbs - 1 := by omega
      have h2 : 1 ≤ s.natAbs := by omega
      simp only [hs0, hsp, decide_true, Bool.true_or, h1, Nat.cast_sub h2]
      norm_num
    · have h1 : ((s + -1).natAbs : ℝ) = (s.natAbs : ℝ) + 1 := by
        exact_mod_cast (show (s + -1).natAbs = s.natAbs + 1 by omega)
      simp only [hs0, hsp, decide_false, Bool.false_and, Bool.false_or, h1]; norm_num
  · subst hs0; norm_num
  · by_cases hsp : 0 < s
    · have h1 : ((s + 1).natAbs : ℝ) = (s.natAbs : ℝ) + 1 := by
        exact_mod_cast (show (s + 1).natAbs = s.natAbs + 1 by omega)
      simp only [hs0, hsp, decide_true, Bool.true_or, h1]; norm_num
    · have h1 : (s + 1).natAbs = s.natAbs - 1 := by omega
      have h2 : 1 ≤ s.natAbs := by omega
      simp only [hs0, hsp, decide_false, Bool.false_and, Bool.false_or, h1, Nat.cast_sub h2]
      norm_num
  · subst hs0; norm_num
  · by_cases hsp : 0 < s
    · have h1 : (s + -1).natAbs = s.natAbs - 1 := by omega
      have h2 : 1 ≤ s.natAbs := by omega
      simp only [hs0, hsp, decide_true, Bool.true_or, h1, Nat.cast_sub h2]
      norm_num
    · have h1 : ((s + -1).natAbs : ℝ) = (s.natAbs : ℝ) + 1 := by
        exact_mod_cast (show (s + -1).natAbs = s.natAbs + 1 by omega)
      simp only [hs0, hsp, decide_false, Bool.false_and, Bool.false_or, h1]; norm_num

/-- The two atoms `z = ±η/2` match `ftlStepLoss` exactly for every `η > 0`. -/
theorem two_atom_matches_ftl {η : ℝ} (hη : 0 < η) (preferLeft : Bool) (s : ℤ) (chargeLeft : Bool) :
    let z : ℝ := if preferLeft then -η / 2 else η / 2
    let d : ℝ := if chargeLeft then -1 else 1
    (if z ≤ η * (s : ℝ) then max (-d) 0 else max d 0) = ftlStepLoss preferLeft s chargeLeft := by
  cases preferLeft <;> cases chargeLeft <;> dsimp [ftlStepLoss]
  · by_cases hsp : 0 < s
    · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsp
      have hle : η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hle, hsp, (show s ≠ 0 by omega)]
    · have hs0 : (s : ℝ) ≤ 0 := by exact_mod_cast (by omega : s ≤ 0)
      have hgt : ¬ η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hgt, hsp]
  · by_cases hsp : 0 < s
    · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsp
      have hle : η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hle, hsp, (show s ≠ 0 by omega)]
    · have hs0 : (s : ℝ) ≤ 0 := by exact_mod_cast (by omega : s ≤ 0)
      have hgt : ¬ η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hgt, hsp]
  · by_cases hsn : s < 0
    · have hs1 : (s : ℝ) ≤ -1 := by exact_mod_cast (by omega : s ≤ -1)
      have hgt : ¬ -η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hgt, (show ¬ 0 < s by omega), (show s ≠ 0 by omega)]
    · have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 0 ≤ s)
      have hle : -η / 2 ≤ η * (s : ℝ) := by nlinarith
      by_cases heq : s = 0
      · subst heq; norm_num [hη.le]
      · have hpos : 0 < s := by omega
        norm_num [hle, heq, hpos]
  · by_cases hsn : s < 0
    · have hs1 : (s : ℝ) ≤ -1 := by exact_mod_cast (by omega : s ≤ -1)
      have hgt : ¬ -η / 2 ≤ η * (s : ℝ) := by nlinarith
      norm_num [hgt, (show ¬ 0 < s by omega), (show s ≠ 0 by omega)]
    · have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 0 ≤ s)
      have hle : -η / 2 ≤ η * (s : ℝ) := by nlinarith
      by_cases heq : s = 0
      · subst heq; norm_num [hη.le]
      · have hpos : 0 < s := by omega
        norm_num [hle, heq, hpos]

/-- Number of regret-increasing tie events along a deterministic binary loss sequence `ds`
starting from integer state `s`. -/
def tieMistakes (preferLeft : Bool) : ℤ → List Bool → ℕ
  | _, [] => 0
  | s, c :: cs =>
      (if s = 0 ∧ preferLeft = c then 1 else 0) +
        tieMistakes preferLeft (s + if c then -1 else 1) cs

/-- **Exact tie-counting upper bound.** Any deterministic binary loss sequence of length `n`
starting from state `s` causes at most `(n + 1) / 2` mistakes if `s = 0`, and at most `n / 2`
mistakes if `s ≠ 0`! -/
theorem tieMistakes_le (preferLeft : Bool) (n : ℕ) (s : ℤ) (cs : List Bool) (hlen : cs.length = n) :
    tieMistakes preferLeft s cs ≤ (if s = 0 then (n + 1) / 2 else n / 2) := by
  induction n using Nat.strong_induction_on generalizing s cs with
  | _ n ih =>
    cases cs with
    | nil => simp [tieMistakes]
    | cons c cs =>
      have hcs : cs.length = n - 1 := by simp at hlen; omega
      have hn : 1 ≤ n := by simp at hlen; omega
      have hnext_ne : s = 0 → s + (if c then (-1 : ℤ) else 1) ≠ 0 := by
        intro hs; subst hs; cases c <;> norm_num
      simp only [tieMistakes]
      by_cases hs0 : s = 0
      · have hi := ih (n - 1) (by omega) (s + if c then -1 else 1) cs hcs
        rw [ite_eq_right (hnext_ne hs0)] at hi
        rw [ite_eq_left hs0]
        by_cases hp : preferLeft = c
        · rw [ite_eq_left ⟨hs0, hp⟩]
          calc 1 + tieMistakes preferLeft (s + if c then -1 else 1) cs ≤ 1 + (n - 1) / 2 :=
                Nat.add_le_add_left hi 1
            _ = (n + 1) / 2 := by omega
        · rw [ite_eq_right (fun h ↦ hp h.2), zero_add]
          exact hi.trans (Nat.div_le_div_right (by omega))
      · have hi := ih (n - 1) (by omega) (s + if c then -1 else 1) cs hcs
        rw [ite_eq_right hs0]
        by_cases h1 : s + (if c then (-1 : ℤ) else 1) = 0
        · rw [ite_eq_left h1] at hi
          simp only [hs0, false_and, ↓reduceIte, zero_add]
          exact hi.trans (by omega)
        · rw [ite_eq_right h1] at hi
          simp only [hs0, false_and, ↓reduceIte, zero_add]
          exact hi.trans (Nat.div_le_div_right (by omega))

/-- Helper: exact signed sum of a binary bool list as `ℤ`. -/
def boolSumZ (cs : List Bool) : ℤ := (cs.map fun c ↦ if c then (-1 : ℤ) else 1).sum

theorem boolSumZ_cast (cs : List Bool) :
    (boolSumZ cs : ℝ) = (cs.map fun c ↦ if c then (-1 : ℝ) else 1).sum := by
  induction cs with
  | nil => simp [boolSumZ]
  | cons c cs ih =>
    simp only [boolSumZ, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    rw [ih]
    cases c <;> simp

/-- Clean integer-state version of `two_atom_pathLoss_eq`. -/
theorem two_atom_pathLoss_eq_int {η : ℝ} (hη : 0 < η) (preferLeft : Bool) (s : ℤ) (cs : List Bool) :
    let z : ℝ := if preferLeft then -η / 2 else η / 2
    let ds : List ℝ := cs.map fun c ↦ if c then -1 else 1
    pathLossFrom z η (s : ℝ) ds - (cs.length : ℝ) / 2 +
      (((s + boolSumZ cs).natAbs : ℝ) - (s.natAbs : ℝ)) / 2 =
    (tieMistakes preferLeft s cs : ℝ) := by
  intro z ds
  induction cs generalizing s with
  | nil => simp [ds, pathLossFrom, tieMistakes, boolSumZ]
  | cons c cs ih =>
    have hstep := ftl_regret_step preferLeft s c
    have hmatch := two_atom_matches_ftl hη preferLeft s c
    have hcast : ((s + if c then (-1 : ℤ) else 1 : ℤ) : ℝ) =
        (s : ℝ) + if c then (-1 : ℝ) else 1 := by cases c <;> simp
    have hi := ih (s + if c then -1 else 1)
    have hbs : s + boolSumZ (c :: cs) = (s + if c then -1 else 1) + boolSumZ cs := by
      simp [boolSumZ, add_assoc]
    simp only [ds, List.map_cons, pathLossFrom, List.length_cons, tieMistakes,
      Nat.cast_add, Nat.cast_one] at hi ⊢
    rw [hbs, hmatch, ← hcast]
    change ftlStepLoss preferLeft s c +
      (((s + if c then (-1 : ℤ) else 1).natAbs : ℝ) - (s.natAbs : ℝ)) / 2 - 1 / 2 =
      (if s = 0 ∧ preferLeft = c then (1 : ℝ) else 0) at hstep
    by_cases hhit : s = 0 ∧ preferLeft = c
    · rw [ite_eq_left hhit] at hstep ⊢
      push_cast
      rw [hcast] at hi
      linarith
    · rw [ite_eq_right hhit] at hstep ⊢
      push_cast
      rw [hcast] at hi
      linarith

/-- Extract the binary charge sequence from `runCausal`. -/
noncomputable def runCharges (adv : CausalAdversary) (z η : ℝ) :
    ℕ → ℤ → List Bool → List Bool
  | 0, _, _ => []
  | n + 1, s, hist =>
      let chargeLeft := adv hist
      let actionLeft := decide (z ≤ η * (s : ℝ))
      chargeLeft :: runCharges adv z η n (s + if chargeLeft then -1 else 1) (hist ++ [actionLeft])

theorem runCharges_length (adv : CausalAdversary) (z η : ℝ) (n : ℕ) (s : ℤ) (hist : List Bool) :
    (runCharges adv z η n s hist).length = n := by
  induction n generalizing s hist with
  | zero => rfl
  | succ n ih => simp [runCharges, ih]

theorem runCausal_eq_map_charges (adv : CausalAdversary) (z η : ℝ) (n : ℕ) (s : ℤ)
    (hist : List Bool) :
    runCausal adv z η n s hist =
      (runCharges adv z η n s hist).map fun c ↦ if c then -1 else 1 := by
  induction n generalizing s hist with
  | zero => rfl
  | succ n ih => simp [runCausal, runCharges, ih]

/-- **Classical two-atom tie-randomization upper bound (L-33).** Against EVERY deterministic
causal endpoint-loss adversary and horizon `T ≥ 1`, the uniform two-atom law `{-η/2, +η/2}`
has expected external regret at most `(T - if Even T then 1 else 0) / 2` (i.e. `(T-1)/2` for
even `T`, `T/2` for odd `T`). In particular `E R_T ≤ T / 2`, and `V_T = T / 2 + O(1)`. -/
theorem two_atom_causal_regret_upper_bound {η : ℝ} (hη : 0 < η) (adv : CausalAdversary)
    {T : ℕ} (hT : 1 ≤ T) :
    (pathRegret (-η / 2) η (runCausal adv (-η / 2) η T 0 []) +
     pathRegret (η / 2) η (runCausal adv (η / 2) η T 0 [])) / 2 ≤
    ((T : ℝ) - if Even T then 1 else 0) / 2 := by
  cases T with
  | zero => omega
  | succ n =>
    let c0 := adv []
    have hreg (pref : Bool) :
        let z : ℝ := if pref then -η / 2 else η / 2
        pathRegret z η (runCausal adv z η (n + 1) 0 []) =
          (tieMistakes pref 0 (runCharges adv z η (n + 1) 0 []) : ℝ) := by
      intro z
      let cs := runCharges adv z η (n + 1) 0 []
      have hlen : cs.length = n + 1 := runCharges_length adv z η (n + 1) 0 []
      have hmap := runCausal_eq_map_charges adv z η (n + 1) 0 []
      rw [hmap]
      have hmass : leftTotal (cs.map fun c ↦ if c then (-1 : ℝ) else 1) +
          rightTotal (cs.map fun c ↦ if c then (-1 : ℝ) else 1) = (cs.length : ℝ) := by
        rw [endpoint_expert_total _ (by
          intro d hd
          simp only [List.mem_map] at hd
          obtain ⟨c, _, rfl⟩ := hd
          cases c <;> simp)]
        simp
      rw [pathRegret_eq_loss_abs z η _ (cs.length : ℝ) hmass]
      have habs :
          |(cs.map fun c ↦ if c then (-1 : ℝ) else 1).sum| = ((boolSumZ cs).natAbs : ℝ) := by
        rw [← boolSumZ_cast]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      have htwo := two_atom_pathLoss_eq_int hη pref 0 cs
      simp only [Int.cast_zero, zero_add, Int.natAbs_zero, Nat.cast_zero, sub_zero] at htwo
      linarith
    have ht := hreg true
    have hf := hreg false
    have hfirst_sum :
        (if (0 : ℤ) = 0 ∧ true = c0 then (1 : ℕ) else 0) +
        (if (0 : ℤ) = 0 ∧ false = c0 then (1 : ℕ) else 0) = 1 := by
      cases c0 <;> norm_num
    have hbound_rest (pref : Bool) :
        let z : ℝ := if pref then -η / 2 else η / 2
        let s1 : ℤ := if c0 then -1 else 1
        tieMistakes pref 0 (runCharges adv z η (n + 1) 0 []) ≤
          (if (0 : ℤ) = 0 ∧ pref = c0 then 1 else 0) + n / 2 := by
      intro z s1
      simp only [runCharges, tieMistakes, zero_add]
      have hlen : (runCharges adv z η n s1 [decide (z ≤ η * (0 : ℤ))]).length = n :=
        runCharges_length adv z η n s1 _
      have hm := tieMistakes_le pref n s1 _ hlen
      have hs1_ne : s1 ≠ 0 := by dsimp [s1]; cases c0 <;> norm_num
      rw [ite_eq_right hs1_ne] at hm
      exact Nat.add_le_add_left hm _
    have hbt := hbound_rest true
    have hbf := hbound_rest false
    have htot : (tieMistakes true 0 (runCharges adv (-η / 2) η (n + 1) 0 []) : ℝ) +
        (tieMistakes false 0 (runCharges adv (η / 2) η (n + 1) 0 []) : ℝ) ≤
        1 + 2 * ((n / 2 : ℕ) : ℝ) := by
      have hnat : tieMistakes true 0 (runCharges adv (-η / 2) η (n + 1) 0 []) +
          tieMistakes false 0 (runCharges adv (η / 2) η (n + 1) 0 []) ≤ 1 + 2 * (n / 2) := by
        dsimp at hbt hbf; omega
      exact_mod_cast hnat
    have hparity : (1 : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) - if Even (n + 1) then 1 else 0 := by
      by_cases he : Even (n + 1)
      · rw [ite_eq_left he]
        obtain ⟨k, hk⟩ := he
        have hk1 : 1 ≤ k := by omega
        have hdiv : n / 2 = k - 1 := by omega
        rw [hdiv, hk]
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
        push_cast
        linarith
      · rw [ite_eq_right he]
        have ho : Odd (n + 1) := Nat.not_even_iff_odd.mp he
        obtain ⟨k, hk⟩ := ho
        have hdiv : n / 2 = k := by omega
        rw [hdiv, hk]
        push_cast
        ring
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf
    linarith

/-! ### Part 3: L-33 — Measure-level tracking lower bound -/

/-- **Measure-level constant-remainder lower bound (L-33).** For ANY probability measure `μ`
on `ℝ` (no finite support, density, or boundedness needed), the fair-bit tracking attack forces
expected external regret at least `T / 2 - 3 / 2`. -/
theorem measure_tracking_regret_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) (T : ℕ)
    (hintT : Integrable (fun z : ℝ ↦ pathRegret z η (Tracking.losses z η T 0 (.initial true))) μ)
    (hintF : Integrable (fun z : ℝ ↦ pathRegret z η (Tracking.losses z η T 0 (.initial false))) μ) :
    (T : ℝ) / 2 - 3 / 2 ≤
      ((∫ z, pathRegret z η (Tracking.losses z η T 0 (.initial true)) ∂μ) +
       (∫ z, pathRegret z η (Tracking.losses z η T 0 (.initial false)) ∂μ)) / 2 := by
  have h1 : (∫ _z : ℝ, ((T : ℝ) / 2 - 3 / 2) ∂μ) = (T : ℝ) / 2 - 3 / 2 := by simp
  rw [← h1, ← integral_add hintT hintF, ← integral_div]
  apply integral_mono (integrable_const _) ((hintT.add hintF).div_const 2)
  intro z
  exact Tracking.paired_regret_lower_bound hη T

/-! ### Part 4: L-33 & L-36 — Multi-block conditional refresh composition -/

/-- The law-blind block benefit function `b(L) = max(⌊L/2⌋ / 4, L/2 - 3/2)`. -/
noncomputable def blockBenefit (L : ℕ) : ℝ :=
  max (((L / 2 : ℕ) : ℝ) / 4) ((L : ℝ) / 2 - 3 / 2)

theorem blockBenefit_values :
    blockBenefit 1 = 0 ∧ blockBenefit 2 = 1 / 4 ∧
    blockBenefit 3 = 1 / 4 ∧ blockBenefit 4 = 1 / 2 := by
  unfold blockBenefit
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem blockBenefit_eq_tracking {L : ℕ} (hL : 4 ≤ L) :
    blockBenefit L = (L : ℝ) / 2 - 3 / 2 := by
  unfold blockBenefit
  apply max_eq_right
  have h1 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
    have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
    have hR : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  linarith

/-- **Three-facet lower envelope of `blockBenefit` (L-36).**
For every integer `L ≥ 1`, `b(L)` dominates `(L-1)/8`, `(L-2)/4`, and `(L-3)/2`. -/
theorem blockBenefit_ge_facets {L : ℕ} (hL : 1 ≤ L) :
    ((L : ℝ) - 1) / 8 ≤ blockBenefit L ∧
    ((L : ℝ) - 2) / 4 ≤ blockBenefit L ∧
    ((L : ℝ) - 3) / 2 ≤ blockBenefit L := by
  by_cases h4 : 4 ≤ L
  · rw [blockBenefit_eq_tracking h4]
    have hR : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h4
    refine ⟨by linarith, by linarith, by linarith⟩
  · interval_cases L <;> norm_num [blockBenefit]

/-- Exact expected learner loss of one law-blind pair mixture on a block of 2 rounds, starting
from any real scalar `z`, rate `η ≥ 0`, and signed state `s`. -/
theorem uniform_pair_expected_loss_exact (z η s : ℝ) (hη : 0 ≤ η) :
    (pathLossFrom z η s [-1, if z ≤ η * s then -1 else 1] +
     pathLossFrom z η s [-1, if z ≤ η * s then 1 else 1] +
     pathLossFrom z η s [1, if z ≤ η * s then -1 else -1] +
     pathLossFrom z η s [1, if z ≤ η * s then -1 else 1]) / 4 = 5 / 4 := by
  have h := Tracking.uniform_pair_loss z η s hη
  simpa [feedbackPairLoss, Fin.sum_univ_one] using h

/-- Expected learner loss of one law-blind fair-coin round on a single round: exactly `1/2`
for every scalar `z`, rate `η`, and signed state `s`. -/
theorem fair_single_round_loss (z η s : ℝ) :
    (pathLossFrom z η s [-1] + pathLossFrom z η s [1]) / 2 = 1 / 2 := by
  by_cases h : z ≤ η * s <;> norm_num [pathLossFrom, h]

/-- Expected learner loss of the law-blind pairing controller over a block of length `L`
(using `⌊L/2⌋` uniform 4-strategy pairs and one fair coin if `L` is odd).
Modeled as the minimum-cost expected loss over its causal tree, we construct its exact
average loss and final signed state inductively. -/
noncomputable def pairingExpectedLoss (z η : ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, s => (pathLossFrom z η (s : ℝ) [-1] + pathLossFrom z η (s : ℝ) [1]) / 2
  | L + 2, s =>
      (pathLossFrom z η (s : ℝ) [-1, if z ≤ η * (s : ℝ) then -1 else 1] +
       pairingExpectedLoss z η L (s - 1 + if z ≤ η * (s : ℝ) then -1 else 1) +
       pathLossFrom z η (s : ℝ) [-1, if z ≤ η * (s : ℝ) then 1 else 1] +
       pairingExpectedLoss z η L (s - 1 + if z ≤ η * (s : ℝ) then 1 else 1) +
       pathLossFrom z η (s : ℝ) [1, if z ≤ η * (s : ℝ) then -1 else -1] +
       pairingExpectedLoss z η L (s + 1 + if z ≤ η * (s : ℝ) then -1 else -1) +
       pathLossFrom z η (s : ℝ) [1, if z ≤ η * (s : ℝ) then -1 else 1] +
       pairingExpectedLoss z η L (s + 1 + if z ≤ η * (s : ℝ) then -1 else 1)) / 4

/-- Exact pointwise value of the law-blind pairing controller on ANY block length `L`,
real scalar `z`, rate `η ≥ 0`, and starting integer state `s`. -/
theorem pairingExpectedLoss_eq (z η : ℝ) (hη : 0 ≤ η) (L : ℕ) (s : ℤ) :
    pairingExpectedLoss z η L s = (L : ℝ) / 2 + ((L / 2 : ℕ) : ℝ) / 4 := by
  induction L using Nat.strong_induction_on generalizing s with
  | _ L ih =>
    match L with
    | 0 => simp [pairingExpectedLoss]
    | 1 =>
      simp only [pairingExpectedLoss]
      rw [fair_single_round_loss]
      norm_num
    | L + 2 =>
      simp only [pairingExpectedLoss]
      have h1 := ih L (by omega) (s - 1 + if z ≤ η * (s : ℝ) then -1 else 1)
      have h2 := ih L (by omega) (s - 1 + if z ≤ η * (s : ℝ) then 1 else 1)
      have h3 := ih L (by omega) (s + 1 + if z ≤ η * (s : ℝ) then -1 else -1)
      have h4 := ih L (by omega) (s + 1 + if z ≤ η * (s : ℝ) then -1 else 1)
      have hp := uniform_pair_expected_loss_exact z η (s : ℝ) hη
      rw [h1, h2, h3, h4]
      have hdiv : (L + 2) / 2 = L / 2 + 1 := by omega
      rw [hdiv]
      push_cast
      linarith

/-- Expected learner loss of the hybrid law-blind block controller on a block of length `L`
from starting state `s`: pairing for `L ≤ 3`, fair-bit tracking for `L ≥ 4`. -/
noncomputable def hybridBlockLoss (z η : ℝ) (L : ℕ) (s : ℤ) : ℝ :=
  if L ≤ 3 then pairingExpectedLoss z η L s
  else (pathLossFrom z η (s : ℝ) (Tracking.losses z η L s (.initial true)) +
        pathLossFrom z η (s : ℝ) (Tracking.losses z η L s (.initial false))) / 2

/-- Pointwise single-block learner-loss lower bound: `L/2 + blockBenefit L ≤ hybridBlockLoss`. -/
theorem hybridBlockLoss_ge {z η : ℝ} (hη : 0 < η) (L : ℕ) (s : ℤ) :
    (L : ℝ) / 2 + blockBenefit L ≤ hybridBlockLoss z η L s := by
  unfold hybridBlockLoss blockBenefit
  split_ifs with hL
  · rw [pairingExpectedLoss_eq z η hη.le L s]
    have hmax : (L : ℝ) / 2 - 3 / 2 ≤ ((L / 2 : ℕ) : ℝ) / 4 := by
      interval_cases L <;> norm_num
    rw [max_eq_left hmax]
  · have h4 : 4 ≤ L := by omega
    have htr := Tracking.paired_loss_lower_bound (z := z) hη L s
    have hmax : ((L / 2 : ℕ) : ℝ) / 4 ≤ (L : ℝ) / 2 - 3 / 2 := by
      have h1 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
        have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
        have hR : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h4
      linarith
    rw [max_eq_right hmax]
    linarith

/-- Sum of `blockBenefit` over any block partition satisfies the three-facet maximum! -/
theorem sum_blockBenefit_ge_max_facets (blocks : List ℕ) (hpos : ∀ L ∈ blocks, 1 ≤ L) :
    let T : ℝ := (blocks.sum : ℝ)
    let m : ℝ := (blocks.length : ℝ)
    max ((T - m) / 8) (max ((T - 2 * m) / 4) ((T - 3 * m) / 2)) ≤
      (blocks.map blockBenefit).sum := by
  intro T m
  have haux (a b : ℝ) (hpt : ∀ L : ℕ, 1 ≤ L → ((L : ℝ) - a) / b ≤ blockBenefit L) :
      ((blocks.sum : ℝ) - a * (blocks.length : ℝ)) / b ≤ (blocks.map blockBenefit).sum := by
    induction blocks with
    | nil => simp
    | cons L bs ih =>
      have hL := hpt L (hpos L (by simp))
      have hrest := ih (fun x hx ↦ hpos x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
      have hlin : ((L : ℝ) + (bs.sum : ℝ) - a * ((bs.length : ℝ) + 1)) / b =
          ((L : ℝ) - a) / b + ((bs.sum : ℝ) - a * (bs.length : ℝ)) / b := by
        ring
      linarith
  refine max_le ?_ (max_le ?_ ?_)
  · simpa [T, m] using haux 1 8 (fun L hL ↦ (blockBenefit_ge_facets hL).1)
  · simpa [T, m] using haux 2 4 (fun L hL ↦ (blockBenefit_ge_facets hL).2.1)
  · simpa [T, m] using haux 3 2 (fun L hL ↦ (blockBenefit_ge_facets hL).2.2)

/-- Clean integer final signed state of `Tracking.losses`. -/
noncomputable def trackingFinalState (z η : ℝ) : ℕ → ℤ → Tracking.State → ℤ
  | 0, s, _ => s
  | n + 1, s, q =>
      trackingFinalState z η n (s + Tracking.delta q s)
        (Tracking.update q s (Tracking.leftAt z η s))

theorem tracking_losses_sum (z η : ℝ) (n : ℕ) (s : ℤ) (q : Tracking.State) :
    (s : ℝ) + (Tracking.losses z η n s q).sum = (trackingFinalState z η n s q : ℝ) := by
  induction n generalizing s q with
  | zero => simp [Tracking.losses, trackingFinalState]
  | succ n ih =>
    simp only [Tracking.losses, List.sum_cons, trackingFinalState]
    have hi := ih (s + Tracking.delta q s) (Tracking.update q s (Tracking.leftAt z η s))
    rw [Int.cast_add] at hi
    linarith

theorem tracking_losses_length (z η : ℝ) (n : ℕ) (s : ℤ) (q : Tracking.State) :
    (Tracking.losses z η n s q).length = n := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih => simp [Tracking.losses, ih]

/-- Multi-block deterministic tracking pathwise loss sequence using integer state threading. -/
noncomputable def multiBlockTrackLosses (η : ℝ) (first : Bool) :
    List (ℕ × ℝ) → ℤ → List ℝ
  | [], _ => []
  | (L, z) :: rest, s =>
      Tracking.losses z η L s (.initial first) ++
        multiBlockTrackLosses η first rest (trackingFinalState z η L s (.initial first))

/-- Actual pathwise learner loss of a sequence of `(length, scalar)` blocks. -/
noncomputable def multiBlockTrackPathLoss (η : ℝ) (first : Bool) :
    List (ℕ × ℝ) → ℤ → ℝ
  | [], _ => 0
  | (L, z) :: rest, s =>
      pathLossFrom z η (s : ℝ) (Tracking.losses z η L s (.initial first)) +
        multiBlockTrackPathLoss η first rest (trackingFinalState z η L s (.initial first))

theorem multiBlockTrackLosses_length (η : ℝ) (first : Bool) (blocks : List (ℕ × ℝ)) (s : ℤ) :
    (multiBlockTrackLosses η first blocks s).length = (blocks.map Prod.fst).sum := by
  induction blocks generalizing s with
  | nil => simp [multiBlockTrackLosses]
  | cons b rest ih =>
    simp [multiBlockTrackLosses, tracking_losses_length, ih]

theorem multiBlockTrackLosses_endpoint (η : ℝ) (first : Bool) (blocks : List (ℕ × ℝ)) (s : ℤ)
    {d : ℝ} (hd : d ∈ multiBlockTrackLosses η first blocks s) : d = -1 ∨ d = 1 := by
  induction blocks generalizing s with
  | nil => simp [multiBlockTrackLosses] at hd
  | cons b rest ih =>
    simp only [multiBlockTrackLosses, List.mem_append] at hd
    rcases hd with h | h
    · exact Tracking.losses_endpoint b.2 η b.1 s (.initial first) h
    · exact ih _ h

/-- **Deterministic multi-block tracking lower bound (L-33).**
For ANY announced sequence of blocks with arbitrary private real scalars (and arbitrary
dependence), resetting the tracker at each block boundary achieves pathwise learner loss
at least `T - 2m`, and subtracting ONE global comparator `≤ T/2` yields pathwise external
regret at least `T / 2 - 2m`. -/
theorem multiBlock_deterministic_regret_lower_bound {η : ℝ} (hη : 0 < η) (first : Bool)
    (blocks : List (ℕ × ℝ)) :
    let T : ℝ := ((blocks.map Prod.fst).sum : ℝ)
    let m : ℝ := (blocks.length : ℝ)
    let ds := multiBlockTrackLosses η first blocks 0
    T / 2 - 2 * m ≤
      multiBlockTrackPathLoss η first blocks 0 - min (leftTotal ds) (rightTotal ds) := by
  intro T m ds
  have hloss (bs : List (ℕ × ℝ)) (s : ℤ) :
      ((bs.map Prod.fst).sum : ℝ) - 2 * (bs.length : ℝ) ≤
        multiBlockTrackPathLoss η first bs s := by
    induction bs generalizing s with
    | nil => simp [multiBlockTrackPathLoss]
    | cons b rest ih =>
      simp only [multiBlockTrackPathLoss, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      have hb := Tracking.loss_lower_bound (z := b.2) hη b.1 s (.initial first) trivial
      norm_num only [Tracking.allowance, Nat.cast_ofNat] at hb
      have hrest := ih (trackingFinalState b.2 η b.1 s (.initial first))
      linarith
  have hcomp : min (leftTotal ds) (rightTotal ds) ≤ T / 2 := by
    have h := endpoint_comparator_le ds
      (fun _ hd ↦ multiBlockTrackLosses_endpoint η first blocks 0 hd)
    rwa [multiBlockTrackLosses_length] at h
  linarith [hloss blocks 0]

/-- Expected regret of a multi-block law-blind causal controller with global comparator
averaged over the adversary's random bits (pointwise in every scalar tuple `blocks`). -/
noncomputable def multiBlockHybridExpRegret (η : ℝ) (controller : Bool) :
    List (ℕ × ℝ) → ℤ → List ℝ → ℝ
  | [], _, prevLosses => -min (leftTotal prevLosses) (rightTotal prevLosses)
  | (L, z) :: rest, s, prevLosses =>
      if controller ∧ L ≤ 3 then
        (let d1 := [-1, if z ≤ η * (s : ℝ) then -1 else 1]
         let d2 := [-1, if z ≤ η * (s : ℝ) then 1 else 1]
         let d3 := [1, if z ≤ η * (s : ℝ) then -1 else -1]
         let d4 := [1, if z ≤ η * (s : ℝ) then -1 else 1]
         if L = 0 then multiBlockHybridExpRegret η controller rest s prevLosses
         else if L = 1 then
           ((pathLossFrom z η (s : ℝ) [-1] +
             multiBlockHybridExpRegret η controller rest (s - 1) (prevLosses ++ [-1])) +
            (pathLossFrom z η (s : ℝ) [1] +
             multiBlockHybridExpRegret η controller rest (s + 1) (prevLosses ++ [1]))) / 2
         else
           ((pathLossFrom z η (s : ℝ) d1 +
             multiBlockHybridExpRegret η controller ((L - 2, z) :: rest)
               (s - 1 + if z ≤ η * (s : ℝ) then -1 else 1) (prevLosses ++ d1)) +
            (pathLossFrom z η (s : ℝ) d2 +
             multiBlockHybridExpRegret η controller ((L - 2, z) :: rest)
               (s - 1 + if z ≤ η * (s : ℝ) then 1 else 1) (prevLosses ++ d2)) +
            (pathLossFrom z η (s : ℝ) d3 +
             multiBlockHybridExpRegret η controller ((L - 2, z) :: rest)
               (s + 1 + if z ≤ η * (s : ℝ) then -1 else -1) (prevLosses ++ d3)) +
            (pathLossFrom z η (s : ℝ) d4 +
             multiBlockHybridExpRegret η controller ((L - 2, z) :: rest)
               (s + 1 + if z ≤ η * (s : ℝ) then -1 else 1) (prevLosses ++ d4))) / 4)
      else
        let dT := Tracking.losses z η L s (.initial true)
        let dF := Tracking.losses z η L s (.initial false)
        ((pathLossFrom z η (s : ℝ) dT +
          multiBlockHybridExpRegret η controller rest
            (trackingFinalState z η L s (.initial true)) (prevLosses ++ dT)) +
         (pathLossFrom z η (s : ℝ) dF +
          multiBlockHybridExpRegret η controller rest
            (trackingFinalState z η L s (.initial false)) (prevLosses ++ dF))) / 2
termination_by blocks _ _ => blocks.length + (blocks.map Prod.fst).sum
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- **Unified multi-block conditional refresh composition (L-33 & L-36).**
For ANY sequence of announced block lengths and ANY private real scalars `z_1, ..., z_m`:
- With `controller = false` (randomized tracking on every block), expected external regret
  against the SINGLE global comparator is at least `T / 2 - 3m / 2`.
- With `controller = true` (law-blind pairing for `L ≤ 3`, randomized tracking for `L ≥ 4`),
  expected external regret against the SINGLE global comparator is at least
  `∑_j blockBenefit L_j` (hence `≥ max((T-m)/8, (T-2m)/4, (T-3m)/2)` when all `L_j ≥ 1`).
Because the inequality holds **pointwise** for every tuple of scalars `z_1, ..., z_m`, it
automatically holds in expectation under ANY joint law (finite or arbitrary probability measure),
with arbitrary dependence between block scalars! -/
theorem multiBlock_hybrid_regret_lower_bound {η : ℝ} (hη : 0 < η) (controller : Bool)
    (blocks : List (ℕ × ℝ)) (s : ℤ) (prev : List ℝ)
    (hprev : ∀ d ∈ prev, d = -1 ∨ d = 1) :
    let T : ℝ := ((blocks.map Prod.fst).sum : ℝ)
    let m : ℝ := (blocks.length : ℝ)
    (if controller then (blocks.map (fun b ↦ blockBenefit b.1)).sum
     else T / 2 - 3 * m / 2) - (prev.length : ℝ) / 2 ≤
    multiBlockHybridExpRegret η controller blocks s prev := by
  have hmain : ∀ (k : ℕ) (blocks : List (ℕ × ℝ)) (s : ℤ) (prev : List ℝ),
      blocks.length + (blocks.map Prod.fst).sum = k →
      (∀ d ∈ prev, d = -1 ∨ d = 1) →
      (if controller then (blocks.map (fun b ↦ blockBenefit b.1)).sum
       else ((blocks.map Prod.fst).sum : ℝ) / 2 - 3 * (blocks.length : ℝ) / 2) -
        (prev.length : ℝ) / 2 ≤
      multiBlockHybridExpRegret η controller blocks s prev := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro blocks s prev hk hpr
      cases blocks with
      | nil =>
        simp only [multiBlockHybridExpRegret, List.map_nil, List.sum_nil, List.length_nil,
          Nat.cast_zero, mul_zero, sub_self, zero_div, zero_sub, ite_self]
        linarith [endpoint_comparator_le prev hpr]
      | cons b rest =>
        obtain ⟨L, z⟩ := b
        rw [multiBlockHybridExpRegret]
        by_cases hc : controller = true ∧ L ≤ 3
        · rw [ite_eq_left hc]
          rcases hc with ⟨rfl, hL3⟩
          match L with
          | 0 =>
            simp only [↓reduceIte, List.map_cons, List.sum_cons]
            have hi := ih (rest.length + (rest.map Prod.fst).sum)
              (by simp at hk; omega) rest s prev rfl hpr
            simp only [↓reduceIte] at hi
            have hb0 : blockBenefit 0 = 0 := by norm_num [blockBenefit]
            rw [hb0]
            linarith
          | 1 =>
            simp only [show ¬(1 = 0) by omega, ↓reduceIte]
            have hp1 : ∀ d ∈ prev ++ [(-1 : ℝ)], d = -1 ∨ d = 1 := by
              intro d hd; rcases List.mem_append.mp hd with h | h
              · exact hpr d h
              · left; simpa using h
            have hp2 : ∀ d ∈ prev ++ [(1 : ℝ)], d = -1 ∨ d = 1 := by
              intro d hd; rcases List.mem_append.mp hd with h | h
              · exact hpr d h
              · right; simpa using h
            have h1 := ih (rest.length + (rest.map Prod.fst).sum)
              (by simp at hk; omega) rest (s - 1) (prev ++ [-1]) rfl hp1
            have h2 := ih (rest.length + (rest.map Prod.fst).sum)
              (by simp at hk; omega) rest (s + 1) (prev ++ [1]) rfl hp2
            simp only [↓reduceIte, List.length_append, List.length_singleton,
              Nat.cast_add, Nat.cast_one] at h1 h2
            simp only [List.map_cons, List.sum_cons]
            have hb1 : blockBenefit 1 = 0 := blockBenefit_values.1
            rw [hb1]
            linarith [fair_single_round_loss z η (s : ℝ)]
          | 2 =>
            simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
            have hd_ep (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
                ∀ d ∈ prev ++ [a, b], d = -1 ∨ d = 1 := by
              intro d hd; rcases List.mem_append.mp hd with h | h
              · exact hpr d h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl
                · exact ha
                · exact hb
            have hsub_len : ((0, z) :: rest).length + (((0, z) :: rest).map Prod.fst).sum < k := by
              simp at hk ⊢; omega
            have hcall (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (s' : ℤ) :=
              ih (((0, z) :: rest).length + (((0, z) :: rest).map Prod.fst).sum)
                hsub_len ((0, z) :: rest) s' (prev ++ [a, b]) rfl (hd_ep a b ha hb)
            have h1 := hcall (-1) (if z ≤ η * (s : ℝ) then -1 else 1) (Or.inl rfl)
              (by split_ifs <;> simp) (s - 1 + if z ≤ η * (s : ℝ) then -1 else 1)
            have h2 := hcall (-1) (if z ≤ η * (s : ℝ) then 1 else 1) (Or.inl rfl)
              (by split_ifs <;> simp) (s - 1 + if z ≤ η * (s : ℝ) then 1 else 1)
            have h3 := hcall 1 (if z ≤ η * (s : ℝ) then -1 else -1) (Or.inr rfl)
              (by split_ifs <;> simp) (s + 1 + if z ≤ η * (s : ℝ) then -1 else -1)
            have h4 := hcall 1 (if z ≤ η * (s : ℝ) then -1 else 1) (Or.inr rfl)
              (by split_ifs <;> simp) (s + 1 + if z ≤ η * (s : ℝ) then -1 else 1)
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil,
              List.map_cons, List.sum_cons, Nat.cast_add] at h1 h2 h3 h4 ⊢
            have hb0 : blockBenefit 0 = 0 := by norm_num [blockBenefit]
            have hb2 : blockBenefit 2 = 1 / 4 := blockBenefit_values.2.1
            rw [hb0] at h1 h2 h3 h4
            rw [hb2]
            linarith [uniform_pair_expected_loss_exact z η (s : ℝ) hη.le]
          | 3 =>
            simp only [show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, ↓reduceIte]
            have hd_ep (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
                ∀ d ∈ prev ++ [a, b], d = -1 ∨ d = 1 := by
              intro d hd; rcases List.mem_append.mp hd with h | h
              · exact hpr d h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl
                · exact ha
                · exact hb
            have hsub_len : ((1, z) :: rest).length + (((1, z) :: rest).map Prod.fst).sum < k := by
              simp at hk ⊢; omega
            have hcall (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (s' : ℤ) :=
              ih (((1, z) :: rest).length + (((1, z) :: rest).map Prod.fst).sum)
                hsub_len ((1, z) :: rest) s' (prev ++ [a, b]) rfl (hd_ep a b ha hb)
            have h1 := hcall (-1) (if z ≤ η * (s : ℝ) then -1 else 1) (Or.inl rfl)
              (by split_ifs <;> simp) (s - 1 + if z ≤ η * (s : ℝ) then -1 else 1)
            have h2 := hcall (-1) (if z ≤ η * (s : ℝ) then 1 else 1) (Or.inl rfl)
              (by split_ifs <;> simp) (s - 1 + if z ≤ η * (s : ℝ) then 1 else 1)
            have h3 := hcall 1 (if z ≤ η * (s : ℝ) then -1 else -1) (Or.inr rfl)
              (by split_ifs <;> simp) (s + 1 + if z ≤ η * (s : ℝ) then -1 else -1)
            have h4 := hcall 1 (if z ≤ η * (s : ℝ) then -1 else 1) (Or.inr rfl)
              (by split_ifs <;> simp) (s + 1 + if z ≤ η * (s : ℝ) then -1 else 1)
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil,
              List.map_cons, List.sum_cons, Nat.cast_add] at h1 h2 h3 h4 ⊢
            have hb1 : blockBenefit 1 = 0 := blockBenefit_values.1
            have hb3 : blockBenefit 3 = 1 / 4 := blockBenefit_values.2.2.1
            rw [hb1] at h1 h2 h3 h4
            rw [hb3]
            linarith [uniform_pair_expected_loss_exact z η (s : ℝ) hη.le]
          | L + 4 => omega
        · rw [ite_eq_right hc]
          have hsub_len : rest.length + (rest.map Prod.fst).sum < k := by
            simp at hk; omega
          have hdep (first : Bool) :
              ∀ d ∈ prev ++ Tracking.losses z η L s (.initial first), d = -1 ∨ d = 1 := by
            intro d hd; rcases List.mem_append.mp hd with h | h
            · exact hpr d h
            · exact Tracking.losses_endpoint z η L s (.initial first) h
          have hT := ih (rest.length + (rest.map Prod.fst).sum) hsub_len rest
            (trackingFinalState z η L s (.initial true))
            (prev ++ Tracking.losses z η L s (.initial true)) rfl (hdep true)
          have hF := ih (rest.length + (rest.map Prod.fst).sum) hsub_len rest
            (trackingFinalState z η L s (.initial false))
            (prev ++ Tracking.losses z η L s (.initial false)) rfl (hdep false)
          have htr := Tracking.paired_loss_lower_bound (z := z) hη L s
          simp only [List.length_append, tracking_losses_length, Nat.cast_add] at hT hF
          cases controller
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
              List.length_cons, Nat.cast_add, Nat.cast_one] at hT hF ⊢
            linarith
          · have hL4 : 4 ≤ L := by
              by_contra hlt; exact hc ⟨rfl, by omega⟩
            simp only [↓reduceIte, List.map_cons, List.sum_cons] at hT hF ⊢
            rw [blockBenefit_eq_tracking hL4]
            linarith
  exact hmain (blocks.length + (blocks.map Prod.fst).sum) blocks s prev rfl hprev

/-- **Headline multi-block tracking corollary (L-33):** `E R_T ≥ T / 2 - 3m / 2` under ANY
joint finite law `w` over scalar tuples `z : ι → List (ℕ × ℝ)` with fixed block lengths `Ls`. -/
theorem multiBlock_tracking_finite_law {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    (w : ι → ℝ) (hw : w ∈ simplex ι) (Ls : List ℕ) (zs : ι → List ℝ)
    (hlen : ∀ i, (zs i).length = Ls.length) :
    (Ls.sum : ℝ) / 2 - 3 * (Ls.length : ℝ) / 2 ≤
      ∑ i, w i * multiBlockHybridExpRegret η false (Ls.zip (zs i)) 0 [] := by
  have h1 : (Ls.sum : ℝ) / 2 - 3 * (Ls.length : ℝ) / 2 =
      ∑ i, w i * ((Ls.sum : ℝ) / 2 - 3 * (Ls.length : ℝ) / 2) := by
    rw [← sum_mul, hw.2, one_mul]
  rw [h1]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  have hfst : (Ls.zip (zs i)).map Prod.fst = Ls := by
    rw [List.map_fst_zip (hlen i).symm.le]
  have hlenz : (Ls.zip (zs i)).length = Ls.length := by
    simp [hlen i]
  have hb := multiBlock_hybrid_regret_lower_bound (η := η) hη false (Ls.zip (zs i)) 0 []
    (by simp)
  simpa [hfst, hlenz] using hb

/-- **Headline hybrid block-profile corollary (L-36):**
`E R_T ≥ ∑_j b(L_j) ≥ max((T - m)/8, (T - 2m)/4, (T - 3m)/2)` under ANY joint finite law
with arbitrary dependence between block scalars. -/
theorem multiBlock_hybrid_profile_finite_law {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    (w : ι → ℝ) (hw : w ∈ simplex ι) (Ls : List ℕ) (hpos : ∀ L ∈ Ls, 1 ≤ L)
    (zs : ι → List ℝ) (hlen : ∀ i, (zs i).length = Ls.length) :
    max (((Ls.sum : ℝ) - (Ls.length : ℝ)) / 8)
      (max (((Ls.sum : ℝ) - 2 * (Ls.length : ℝ)) / 4)
           (((Ls.sum : ℝ) - 3 * (Ls.length : ℝ)) / 2)) ≤
      (Ls.map blockBenefit).sum ∧
    (Ls.map blockBenefit).sum ≤
      ∑ i, w i * multiBlockHybridExpRegret η true (Ls.zip (zs i)) 0 [] := by
  refine ⟨sum_blockBenefit_ge_max_facets Ls hpos, ?_⟩
  have h1 : (Ls.map blockBenefit).sum = ∑ i, w i * (Ls.map blockBenefit).sum := by
    rw [← sum_mul, hw.2, one_mul]
  rw [h1]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  have hfst : (Ls.zip (zs i)).map Prod.fst = Ls := by
    rw [List.map_fst_zip (hlen i).symm.le]
  have hb := multiBlock_hybrid_regret_lower_bound (η := η) hη true (Ls.zip (zs i)) 0 []
    (by simp)
  have hmap : ((Ls.zip (zs i)).map (fun b ↦ blockBenefit b.1)).sum = (Ls.map blockBenefit).sum := by
    have : (Ls.zip (zs i)).map (fun b ↦ blockBenefit b.1) =
        ((Ls.zip (zs i)).map Prod.fst).map blockBenefit := by simp [Function.comp_def]
    rw [this, hfst]
  simpa [hmap] using hb

end OptimizationDynamics.ScalarPerturbation.BlockRefresh
