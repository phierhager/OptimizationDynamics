/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ExpertComparisons
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith.Frontend

/-!
# Finite-expert comparison-learning graph-descent controller

For any finite linearly ordered type `ι` of experts with arbitrary fixed real
private offsets `θ : ι → ℝ`, the environment selects the lexicographically least
pair `(C i - θ i, i)` where `C : ι → ℤ` are the public cumulative one-hot losses.

The public controller below never receives `θ`. It maintains a list of learned
oriented integer cuts `(a, b, d)` encoding `C a - C b < d`, predicts by graph
descent along known winning comparisons starting from the preceding winner, and
adds one new unordered pair cut after every mistake beyond the first round.

Building directly on `ExpertComparisons.cut_of_unit_window`, we prove:
- Correctness and termination of graph descent in at most `|ι| - 1` steps,
  using at most `(|ι| - 1)^2` integer comparisons per round.
- The invariant `Valid` is preserved for arbitrary fixed real vectors `θ`,
  including all ties and fractional offsets.
- Pathwise mistake bound: `mistakes ≤ (|ι|).choose 2 + firstError`.
- Pathwise cost and comparator bounds: `0 ≤ C_T i ≤ T`, `∑ i, C_T i = T`,
  `min_i C_T i ≤ T / |ι|`, and `learnerLoss = T - mistakes`.
- Cut-threshold height bound: every learned cut satisfies `|c.d| ≤ T`.
- Pathwise external regret lower bound:
  `T - ⌊T / n⌋ - C(n, 2) - firstError ≤ learnerLoss - min_i C_T i`.
- Announced-restart multi-block composition across `m` blocks.

See `docs/research/expert_tracking.md` (roadmap items L-37, L-42).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ExpertComparisonController

open ExpertComparisons

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- `score θ C` is injective because the second component is the expert index. -/
theorem score_injective (θ : ι → ℝ) (C : ι → ℤ) : Function.Injective (score θ C) := by
  intro i j hij
  have := congrArg ofLex hij
  exact congrArg Prod.snd this

/-- The unique lexicographic minimizer of `score θ C`. -/
noncomputable def winner [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) : ι :=
  let s : Finset (ℝ ×ₗ ι) := Finset.univ.image (score θ C)
  have hs : s.Nonempty := Finset.univ_nonempty.image (score θ C)
  (Finset.mem_image.mp (Finset.min'_mem s hs)).choose

theorem score_winner_le [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) (i : ι) :
    score θ C (winner θ C) ≤ score θ C i := by
  unfold winner
  set s := Finset.univ.image (score θ C)
  have hs : s.Nonempty := Finset.univ_nonempty.image (score θ C)
  have hspec := (Finset.mem_image.mp (Finset.min'_mem s hs)).choose_spec
  rw [hspec.2]
  exact Finset.min'_le s (score θ C i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem winner_eq_iff [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) (k : ι) :
    winner θ C = k ↔ ∀ i : ι, score θ C k ≤ score θ C i := by
  constructor
  · rintro rfl i
    exact score_winner_le θ C i
  · intro h
    apply score_injective θ C
    exact le_antisymm (score_winner_le θ C k) (h (winner θ C))

theorem score_winner_lt_of_ne [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) {i : ι}
    (hi : i ≠ winner θ C) : score θ C (winner θ C) < score θ C i := by
  refine lt_of_le_of_ne (score_winner_le θ C i) ?_
  intro heq
  exact hi (score_injective θ C heq).symm

/-- Incrementing a coordinate other than the winner keeps the same winner. -/
theorem winner_update_of_ne [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) {j : ι}
    (hj : j ≠ winner θ C) :
    winner θ (Function.update C j (C j + 1)) = winner θ C := by
  rw [winner_eq_iff]
  intro i
  have hw : score θ (Function.update C j (C j + 1)) (winner θ C) = score θ C (winner θ C) := by
    simp [score, hj.symm]
  rw [hw]
  by_cases hi : i = j
  · subst i
    have hle : score θ C j ≤ score θ (Function.update C j (C j + 1)) j := by
      simp only [score, Function.update_self, Prod.Lex.toLex_le_toLex, Int.cast_add, Int.cast_one]
      left
      linarith
    exact (score_winner_le θ C j).trans hle
  · have : score θ (Function.update C j (C j + 1)) i = score θ C i := by
      simp [score, hi]
    rw [this]
    exact score_winner_le θ C i

/-- After charging the current winner `a`, every expert has score at least `(v, a)`
and `a` itself has score `(v + 1, a)`, where `v = (C a : ℝ) - θ a`. -/
theorem unit_window_after_hit [Nonempty ι] (θ : ι → ℝ) (C : ι → ℤ) :
    let a := winner θ C
    let v : ℝ := (C a : ℝ) - θ a
    let C' := Function.update C a (C a + 1)
    (∀ i : ι, toLex (v, a) ≤ score θ C' i) ∧ score θ C' a = toLex (v + 1, a) := by
  intro a v C'
  constructor
  · intro i
    by_cases hi : i = a
    · subst hi
      simp only [score, C', Function.update_self, v, Prod.Lex.toLex_le_toLex,
        Int.cast_add, Int.cast_one]
      left
      linarith
    · have : score θ C' i = score θ C i := by simp [score, C', hi]
      rw [this]
      exact score_winner_le θ C i
  · simp only [score, C', Function.update_self, v, Int.cast_add, Int.cast_one]
    congr 1
    ext <;> simp [sub_eq_add_neg, add_assoc, add_comm]

/-- A public oriented integer comparison cut `(a, b, d)` meaning `a` beats `b`
precisely when `C a - C b < d`. Contains no private offset information. -/
structure PairCut (ι : Type*) where
  /-- First expert index. -/
  a : ι
  /-- Second expert index. -/
  b : ι
  /-- Integer cut threshold for `C a - C b`. -/
  d : ℤ
  deriving DecidableEq

/-- The unordered expert pair recorded by a cut. -/
def PairCut.pair (c : PairCut ι) : Finset ι := {c.a, c.b}

/-- Validity of a stored cut for ALL future integer cost vectors. -/
def PairCut.Valid (θ : ι → ℝ) (c : PairCut ι) : Prop :=
  c.a ≠ c.b ∧ ∀ D : ι → ℤ, score θ D c.a < score θ D c.b ↔ D c.a - D c.b < c.d

/-- Decidable relation: according to cut `c` at public costs `C`, expert `i` beats `j`. -/
def PairCut.beats (c : PairCut ι) (C : ι → ℤ) (i j : ι) : Bool :=
  (decide (i = c.a) && decide (j = c.b) && decide (C c.a - C c.b < c.d)) ||
  (decide (i = c.b) && decide (j = c.a) && decide (c.d ≤ C c.a - C c.b))

omit [Fintype ι] in
theorem PairCut.beats_iff_lt {θ : ι → ℝ} {c : PairCut ι} (hc : c.Valid θ)
    (C : ι → ℤ) {i j : ι} :
    c.beats C i j = true → score θ C i < score θ C j := by
  intro h
  simp only [PairCut.beats, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, hlt⟩ | ⟨⟨rfl, rfl⟩, hle⟩
  · exact (hc.2 C).mpr hlt
  · have hnot : ¬score θ C c.a < score θ C c.b := by
      intro hlt
      exact (not_lt_of_ge hle) ((hc.2 C).mp hlt)
    have hne : score θ C c.b ≠ score θ C c.a := fun heq ↦ hc.1 (score_injective θ C heq).symm
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne

omit [Fintype ι] in
theorem PairCut.beats_of_pair_lt {θ : ι → ℝ} {c : PairCut ι} (hc : c.Valid θ)
    (C : ι → ℤ) {i j : ι} (hp : ({i, j} : Finset ι) = c.pair)
    (hlt : score θ C i < score θ C j) : c.beats C i j = true := by
  have hi : i ∈ ({c.a, c.b} : Finset ι) := by rw [← PairCut.pair, ← hp]; simp
  have hj : j ∈ ({c.a, c.b} : Finset ι) := by rw [← PairCut.pair, ← hp]; simp
  have hij : i ≠ j := fun heq ↦ (lt_irrefl _) (heq ▸ hlt)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hij rfl).elim
  · simp [PairCut.beats, (hc.2 C).mp hlt]
  · have hnot : ¬score θ C c.a < score θ C c.b := not_lt_of_gt hlt
    have hge : c.d ≤ C c.a - C c.b := le_of_not_gt fun hd ↦ hnot ((hc.2 C).mpr hd)
    simp [PairCut.beats, hge]
  · exact (hij rfl).elim

/-- Whether some stored cut certifies that `i` strictly beats `j` at public costs `C`. -/
def knownBeats (cuts : List (PairCut ι)) (C : ι → ℤ) (i j : ι) : Bool :=
  cuts.any fun c ↦ c.beats C i j

omit [Fintype ι] in
theorem knownBeats_sound {θ : ι → ℝ} {cuts : List (PairCut ι)}
    (hvalid : ∀ c ∈ cuts, c.Valid θ) (C : ι → ℤ) {i j : ι}
    (h : knownBeats cuts C i j = true) : score θ C i < score θ C j := by
  rw [knownBeats, List.any_eq_true] at h
  obtain ⟨c, hc, hbeat⟩ := h
  exact PairCut.beats_iff_lt (hvalid c hc) C hbeat

/-- Find any expert that beats `cur` according to a stored cut. -/
def findBeater (cuts : List (PairCut ι)) (C : ι → ℤ) (cur : ι) : Option ι :=
  cuts.findSome? fun c ↦
    if c.beats C c.a cur && decide (cur = c.b) then some c.a
    else if c.beats C c.b cur && decide (cur = c.a) then some c.b
    else none

omit [Fintype ι] in
theorem findBeater_some_beats {cuts : List (PairCut ι)} {C : ι → ℤ} {cur next : ι}
    (h : findBeater cuts C cur = some next) : knownBeats cuts C next cur = true := by
  rw [findBeater, List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, c, l₂, hsplit, hsome, _⟩ := h
  have hc : c ∈ cuts := by rw [hsplit]; simp
  rw [knownBeats, List.any_eq_true]
  refine ⟨c, hc, ?_⟩
  by_cases h1 : (c.beats C c.a cur && decide (cur = c.b)) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hsome
    rw [← hsome]
    exact (Bool.and_eq_true _ _).mp h1 |>.1
  · simp only [h1] at hsome
    by_cases h2 : (c.beats C c.b cur && decide (cur = c.a)) = true
    · rw [ite_eq_right (by decide), ite_eq_left h2] at hsome
      have heq : c.b = next := Option.some.inj hsome
      rw [← heq]
      exact (Bool.and_eq_true _ _).mp h2 |>.1
    · rw [ite_eq_right (by decide), ite_eq_right h2] at hsome
      cases hsome

omit [Fintype ι] in
theorem findBeater_none_no_beater {cuts : List (PairCut ι)} {C : ι → ℤ} {cur : ι}
    (h : findBeater cuts C cur = none) : ∀ c ∈ cuts, ∀ i : ι, c.beats C i cur = false := by
  rw [findBeater, List.findSome?_eq_none_iff] at h
  intro c hc i
  have hnone := h c hc
  by_contra htrue
  have hbt : c.beats C i cur = true := by
    cases hb : c.beats C i cur <;> simp_all
  have hbt' := hbt
  simp only [PairCut.beats, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbt'
  rcases hbt' with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩
  · have h1 : (c.beats C c.a c.b && decide (c.b = c.b)) = true := by simp [hbt]
    rw [ite_eq_left h1] at hnone
    cases hnone
  · have h2 : (c.beats C c.b c.a && decide (c.a = c.a)) = true := by simp [hbt]
    by_cases h1 : (c.beats C c.a c.a && decide (c.a = c.b)) = true
    · rw [ite_eq_left h1] at hnone; cases hnone
    · rw [ite_eq_right h1, ite_eq_left h2] at hnone; cases hnone

/-- Public graph descent along stored cuts, fueled by `fuel`. -/
def descendAux (cuts : List (PairCut ι)) (C : ι → ℤ) : ℕ → ι → ι
  | 0, cur => cur
  | fuel + 1, cur =>
      match findBeater cuts C cur with
      | none => cur
      | some next => descendAux cuts C fuel next

/-- Full public graph descent: takes at most `|ι| - 1` steps on any valid cut set. -/
def descend (cuts : List (PairCut ι)) (C : ι → ℤ) (start : ι) : ι :=
  descendAux cuts C (Fintype.card ι - 1) start

/-- Number of strictly better experts than `cur` under `score θ C`. -/
noncomputable def betterCount (θ : ι → ℝ) (C : ι → ℤ) (cur : ι) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ score θ C i < score θ C cur).card

theorem betterCount_lt_card (θ : ι → ℝ) (C : ι → ℤ) (cur : ι) :
    betterCount θ C cur < Fintype.card ι := by
  have hsub : (Finset.univ.filter fun i : ι ↦ score θ C i < score θ C cur) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro heq
    have hmem : cur ∈ Finset.univ.filter fun i : ι ↦ score θ C i < score θ C cur := by
      rw [heq]; exact Finset.mem_univ cur
    simp at hmem
  simpa [betterCount] using Finset.card_lt_card hsub

theorem betterCount_lt_of_score_lt (θ : ι → ℝ) (C : ι → ℤ) {i j : ι}
    (hlt : score θ C i < score θ C j) : betterCount θ C i < betterCount θ C j := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [hlt]
    · simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans hlt

theorem descendAux_spec {θ : ι → ℝ} {cuts : List (PairCut ι)}
    (hvalid : ∀ c ∈ cuts, c.Valid θ) (C : ι → ℤ) (fuel : ℕ) (cur : ι)
    (hfuel : betterCount θ C cur ≤ fuel) :
    score θ C (descendAux cuts C fuel cur) ≤ score θ C cur ∧
    ∀ c ∈ cuts, ∀ i : ι, c.beats C i (descendAux cuts C fuel cur) = false := by
  induction fuel generalizing cur with
  | zero =>
    have hzero : betterCount θ C cur = 0 := by omega
    refine ⟨le_rfl, ?_⟩
    intro c hc i
    by_contra hbt
    have htrue : c.beats C i cur = true := by
      dsimp [descendAux] at hbt
      cases hb : c.beats C i cur <;> simp_all
    have hlt := PairCut.beats_iff_lt (hvalid c hc) C htrue
    have hmem : i ∈ Finset.univ.filter fun x : ι ↦ score θ C x < score θ C cur := by simp [hlt]
    have hpos : 0 < betterCount θ C cur := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ fuel ih =>
    unfold descendAux
    cases hfb : findBeater cuts C cur with
    | none => exact ⟨le_rfl, findBeater_none_no_beater hfb⟩
    | some next =>
      have hbeat := findBeater_some_beats hfb
      have hlt := knownBeats_sound hvalid C hbeat
      have hbc := betterCount_lt_of_score_lt θ C hlt
      have ⟨hscore, hno⟩ := ih next (by omega)
      exact ⟨hscore.trans hlt.le, hno⟩

/-- Main descent correctness theorem: terminates with score `≤` starting score
and with no known better competitor. -/
theorem descend_spec {θ : ι → ℝ} {cuts : List (PairCut ι)}
    (hvalid : ∀ c ∈ cuts, c.Valid θ) (C : ι → ℤ) (start : ι) :
    score θ C (descend cuts C start) ≤ score θ C start ∧
    ∀ c ∈ cuts, ∀ i : ι, c.beats C i (descend cuts C start) = false :=
  descendAux_spec hvalid C (Fintype.card ι - 1) start
    (Nat.le_pred_of_lt (betterCount_lt_card θ C start))

/-- Number of graph-descent steps performed (at most `|ι| - 1`). -/
def descendStepsAux (cuts : List (PairCut ι)) (C : ι → ℤ) : ℕ → ι → ℕ
  | 0, _ => 0
  | fuel + 1, cur =>
      match findBeater cuts C cur with
      | none => 0
      | some next => 1 + descendStepsAux cuts C fuel next

omit [Fintype ι] in
theorem descendStepsAux_le (cuts : List (PairCut ι)) (C : ι → ℤ) (fuel : ℕ) (cur : ι) :
    descendStepsAux cuts C fuel cur ≤ fuel := by
  induction fuel generalizing cur with
  | zero => simp [descendStepsAux]
  | succ fuel ih =>
    unfold descendStepsAux
    cases findBeater cuts C cur with
    | none => simp
    | some next =>
      dsimp only
      have := ih next
      omega

theorem descendSteps_le (cuts : List (PairCut ι)) (C : ι → ℤ) (start : ι) :
    descendStepsAux cuts C (Fintype.card ι - 1) start ≤ Fintype.card ι - 1 :=
  descendStepsAux_le cuts C (Fintype.card ι - 1) start

/-- Every list of cuts for distinct unordered pairs has length at most `C(|ι|, 2)`. -/
theorem cuts_length_le_choose_two {θ : ι → ℝ} {cuts : List (PairCut ι)}
    (hvalid : ∀ c ∈ cuts, c.Valid θ)
    (hnodup : (cuts.map PairCut.pair).Nodup) :
    cuts.length ≤ (Fintype.card ι).choose 2 := by
  have hsub : (cuts.map PairCut.pair).toFinset ⊆ Finset.univ.powersetCard 2 := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [PairCut.pair, Finset.card_pair (hvalid c hc).1]
  have hcard1 : (cuts.map PairCut.pair).toFinset.card = cuts.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  calc
    cuts.length = (cuts.map PairCut.pair).toFinset.card := hcard1.symm
    _ ≤ (Finset.univ.powersetCard 2).card := Finset.card_le_card hsub
    _ = (Fintype.card ι).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- Public controller phase: either the first round (with public initial prediction)
or a subsequent round knowing the preceding observed winner and whether it was hit. -/
inductive Phase (ι : Type*) where
  | first (initPred : ι)
  | active (prevWinner : ι) (prevHit : Bool)

/-- Full public state of the comparison-learning controller. Contains NO `θ`. -/
structure State (ι : Type*) where
  /-- Current phase and previous winner information. -/
  phase : Phase ι
  /-- Learned permanent integer pair cuts. -/
  cuts : List (PairCut ι)
  /-- Cumulative mistakes made so far. -/
  mistakes : ℕ
  /-- Cumulative learner loss paid so far. -/
  learnerLoss : ℕ
  /-- Whether the first prediction erred (0 or 1). -/
  firstError : ℕ

/-- Initial public state for a given public initial prediction. -/
def initState (initPred : ι) : State ι :=
  { phase := .first initPred
    cuts := []
    mistakes := 0
    learnerLoss := 0
    firstError := 0 }

/-- Law-blind public prediction function: depends only on `s` and public costs `C`. -/
def predict (s : State ι) (C : ι → ℤ) : ι :=
  match s.phase with
  | .first initPred => initPred
  | .active prevWinner _ => descend s.cuts C prevWinner

/-- Public update after observing the actual winning expert `actualWinner`. -/
def update (s : State ι) (C : ι → ℤ) (actualWinner : ι) : State ι :=
  let pred := predict s C
  match s.phase with
  | .first _ =>
    if actualWinner = pred then
      { phase := .active actualWinner true
        cuts := []
        mistakes := 0
        learnerLoss := 1
        firstError := 0 }
    else
      { phase := .active actualWinner false
        cuts := []
        mistakes := 1
        learnerLoss := 0
        firstError := 1 }
  | .active _ _ =>
    if actualWinner = pred then
      { s with
        phase := .active actualWinner true
        learnerLoss := s.learnerLoss + 1 }
    else
      { phase := .active actualWinner false
        cuts := ⟨pred, actualWinner, C pred - C actualWinner⟩ :: s.cuts
        mistakes := s.mistakes + 1
        learnerLoss := s.learnerLoss
        firstError := s.firstError }

/-- State invariant connecting the public controller state to the true private `θ`. -/
def Valid [Nonempty ι] (θ : ι → ℝ) (t : ℕ) (C : ι → ℤ) (s : State ι) : Prop :=
  (∀ c ∈ s.cuts, c.Valid θ) ∧
  (s.cuts.map PairCut.pair).Nodup ∧
  (∀ c ∈ s.cuts, |c.d| ≤ (t : ℤ)) ∧
  (∀ i : ι, 0 ≤ C i) ∧
  (∑ i : ι, C i = (t : ℤ)) ∧
  s.mistakes ≤ s.cuts.length + s.firstError ∧
  s.learnerLoss + s.mistakes = t ∧
  s.firstError ≤ 1 ∧
  (match s.phase with
  | .first _ => t = 0 ∧ s.cuts = [] ∧ s.mistakes = 0 ∧ s.learnerLoss = 0 ∧ s.firstError = 0
  | .active a false => winner θ C = a
  | .active a true =>
      ∃ v : ℝ, (∀ i : ι, toLex (v, a) ≤ score θ C i) ∧ score θ C a = toLex (v + 1, a))

theorem valid_init [Nonempty ι] (θ : ι → ℝ) (initPred : ι) :
    Valid θ 0 (fun _ ↦ 0) (initState initPred) := by
  refine ⟨by simp [initState], by simp [initState], by simp [initState],
    fun _ ↦ le_rfl, by simp, by simp [initState], by simp [initState],
    by simp [initState], rfl, rfl, rfl, rfl, rfl⟩

omit [LinearOrder ι] in
/-- Individual cost is bounded above by total sum when all costs are nonnegative. -/
theorem cost_le_of_nonneg_sum {C : ι → ℤ} {t : ℕ}
    (hnn : ∀ i, 0 ≤ C i) (hsum : ∑ i, C i = (t : ℤ)) (i : ι) : C i ≤ (t : ℤ) := by
  have h := Finset.single_le_sum (fun x _ ↦ hnn x) (Finset.mem_univ i)
  linarith

/-- One round of interaction preserves the invariant `Valid` for arbitrary real `θ`. -/
theorem valid_step [Nonempty ι] (θ : ι → ℝ) {t : ℕ} {C : ι → ℤ} {s : State ι}
    (hv : Valid θ t C s) :
    let pred := predict s C
    let C' := Function.update C pred (C pred + 1)
    let k := winner θ C
    Valid θ (t + 1) C' (update s C k) := by
  obtain ⟨hcuts, hnodup, hbound, hnn, hsum, hmist, htot, hfe, hphase⟩ := hv
  intro pred C' k
  have hnn' (i : ι) : 0 ≤ C' i := by
    by_cases hi : i = pred
    · subst hi; simp [C']; linarith [hnn pred]
    · simp only [C', Function.update_of_ne hi]; exact hnn i
  have hsum' : ∑ i : ι, C' i = ((t + 1 : ℕ) : ℤ) := by
    have h1 : ∑ i : ι, C' i = (∑ i : ι, C i) + 1 := by
      have : ∀ i : ι, C' i = C i + if i = pred then 1 else 0 := by
        intro i; by_cases hi : i = pred <;> simp [C', hi]
      simp_rw [this, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single pred]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ pred)).elim
    rw [h1, hsum]; push_cast; rfl
  have hcut_abs : |C pred - C k| ≤ ((t + 1 : ℕ) : ℤ) := by
    have hp0 := hnn pred
    have hk0 := hnn k
    have hpt := cost_le_of_nonneg_sum hnn hsum pred
    have hkt := cost_le_of_nonneg_sum hnn hsum k
    rw [abs_le]
    constructor <;> omega
  cases hp : s.phase with
  | first initPred =>
    simp only [hp] at hphase
    obtain ⟨ht0, hcuts0, hmist0, hloss0, hfe0⟩ := hphase
    by_cases hhit : k = pred
    · have hwin := unit_window_after_hit θ C
      simp only [update, hp, show predict s C = pred from rfl, hhit, ↓reduceIte]
      refine ⟨by simp, by simp, by simp, hnn', hsum', by dsimp; omega, by dsimp; omega,
        by dsimp; omega, ?_⟩
      exact ⟨_, by simpa only [C', k, hhit] using hwin⟩
    · simp only [update, hp, show predict s C = pred from rfl, hhit, ↓reduceIte]
      refine ⟨by simp, by simp, by simp, hnn', hsum', by dsimp; omega, by dsimp; omega,
        by dsimp; omega, ?_⟩
      exact winner_update_of_ne θ C (Ne.symm hhit)
  | active a prevHit =>
    simp only [hp] at hphase
    have hpred_eq : pred = descend s.cuts C a := by simp [pred, predict, hp]
    have ⟨hdesc_le, hno_beater⟩ := descend_spec hcuts C a
    rw [← hpred_eq] at hdesc_le hno_beater
    by_cases hhit : k = pred
    · have hwin := unit_window_after_hit θ C
      simp only [update, hp, show predict s C = pred from rfl, hhit, ↓reduceIte]
      refine ⟨hcuts, hnodup,
        fun c hc ↦ (hbound c hc).trans (by omega), hnn', hsum',
        by dsimp; omega, by dsimp; omega, hfe, ?_⟩
      exact ⟨_, by simpa only [C', k, hhit] using hwin⟩
    · cases prevHit with
      | false =>
        exfalso
        have hka : k = a := hphase
        have hscore_eq : score θ C pred = score θ C k :=
          le_antisymm (hka ▸ hdesc_le) (score_winner_le θ C pred)
        exact hhit (score_injective θ C hscore_eq).symm
      | true =>
        obtain ⟨v, hvbase, hvtop⟩ := hphase
        have htop_pred : score θ C pred ≤ toLex (v + 1, a) := hvtop ▸ hdesc_le
        have hbase_k : toLex (v, a) ≤ score θ C k := hvbase k
        have hactual : score θ C k < score θ C pred := score_winner_lt_of_ne θ C (Ne.symm hhit)
        have hnew_valid : (⟨pred, k, C pred - C k⟩ : PairCut ι).Valid θ :=
          ⟨Ne.symm hhit, cut_of_unit_window θ C (Ne.symm hhit) htop_pred hbase_k hactual⟩
        have hnew_not_mem : ({pred, k} : Finset ι) ∉ s.cuts.map PairCut.pair := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨c, hc, hcp⟩ := hmem
          have hpair_eq : ({k, pred} : Finset ι) = c.pair := by
            rw [hcp, Finset.pair_comm]
          have hbeat := PairCut.beats_of_pair_lt (hcuts c hc) C hpair_eq hactual
          have hfalse := hno_beater c hc k
          simp [hbeat] at hfalse
        simp only [update, hp, show predict s C = pred from rfl, hhit, ↓reduceIte]
        refine ⟨?_, ?_, ?_, hnn', hsum', ?_, by dsimp; omega, hfe, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hnew_valid
          · exact hcuts c hc
        · simp only [List.map_cons, PairCut.pair, List.nodup_cons]
          exact ⟨hnew_not_mem, hnodup⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hcut_abs
          · exact (hbound c hc).trans (by omega)
        · simp only [List.length_cons]
          omega
        · exact winner_update_of_ne θ C (Ne.symm hhit)

/-- Recursive execution of `T` rounds starting from `(C, s)`. -/
noncomputable def runFrom [Nonempty ι] (θ : ι → ℝ) :
    ℕ → (ι → ℤ) → State ι → (ι → ℤ) × State ι
  | 0, C, s => (C, s)
  | T + 1, C, s =>
      let pred := predict s C
      let C' := Function.update C pred (C pred + 1)
      let k := winner θ C
      runFrom θ T C' (update s C k)

/-- Execution from zero costs and public initial prediction `initPred`. -/
noncomputable def execute [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    (ι → ℤ) × State ι :=
  runFrom θ T (fun _ ↦ 0) (initState initPred)

theorem valid_runFrom [Nonempty ι] (θ : ι → ℝ) (T : ℕ) {t : ℕ}
    {C : ι → ℤ} {s : State ι} (hv : Valid θ t C s) :
    Valid θ (t + T) (runFrom θ T C s).1 (runFrom θ T C s).2 := by
  induction T generalizing t C s with
  | zero => simpa [runFrom] using hv
  | succ T ih =>
    simp only [runFrom]
    have hstep := valid_step θ hv
    have := ih hstep
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem valid_execute [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    Valid θ T (execute θ T initPred).1 (execute θ T initPred).2 := by
  simpa [execute] using valid_runFrom θ T (valid_init θ initPred)

/-- The first-error indicator depends only on the initial prediction and round-0 winner. -/
theorem firstError_execute [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    (execute θ (T + 1) initPred).2.firstError =
      if winner θ (fun _ ↦ 0) = initPred then 0 else 1 := by
  have hkeep (n : ℕ) (C : ι → ℤ) (s : State ι) (a : ι) (hit : Bool)
      (hp : s.phase = .active a hit) :
      (runFrom θ n C s).2.firstError = s.firstError := by
    induction n generalizing C s a hit with
    | zero => rfl
    | succ n ih =>
      simp only [runFrom]
      by_cases h : winner θ C = predict s C
      · simp only [update, hp, h, ↓reduceIte]
        exact ih _ _ (predict s C) true rfl
      · simp only [update, hp, h, ↓reduceIte]
        exact ih _ _ (winner θ C) false rfl
  simp only [execute, runFrom]
  by_cases h : winner θ (fun _ ↦ 0) = initPred
  · have hphase : (update (initState initPred) (fun _ ↦ 0) (winner θ (fun _ ↦ 0))).phase =
        .active (winner θ (fun _ ↦ 0)) true := by
      simp [update, initState, predict, h]
    have hk := hkeep T (Function.update (fun _ ↦ 0) (predict (initState initPred) (fun _ ↦ 0))
      ((fun _ ↦ (0 : ℤ)) (predict (initState initPred) (fun _ ↦ 0)) + 1))
      (update (initState initPred) (fun _ ↦ 0) (winner θ (fun _ ↦ 0)))
      (winner θ (fun _ ↦ 0)) true hphase
    rw [hk]
    simp [update, initState, predict, h]
  · have hphase : (update (initState initPred) (fun _ ↦ 0) (winner θ (fun _ ↦ 0))).phase =
        .active (winner θ (fun _ ↦ 0)) false := by
      simp [update, initState, predict, h]
    have hk := hkeep T (Function.update (fun _ ↦ 0) (predict (initState initPred) (fun _ ↦ 0))
      ((fun _ ↦ (0 : ℤ)) (predict (initState initPred) (fun _ ↦ 0)) + 1))
      (update (initState initPred) (fun _ ↦ 0) (winner θ (fun _ ↦ 0)))
      (winner θ (fun _ ↦ 0)) false hphase
    rw [hk]
    simp [update, initState, predict, h]

/-- Minimum final cost among all experts. -/
noncomputable def minCost [Nonempty ι] (C : ι → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty C

omit [LinearOrder ι] in
theorem minCost_le [Nonempty ι] (C : ι → ℤ) (i : ι) : minCost C ≤ C i :=
  Finset.inf'_le C (Finset.mem_univ i)

omit [LinearOrder ι] in
/-- The minimum of `n` integers summing to `T` is at most `⌊T / n⌋`. -/
theorem minCost_le_div [Nonempty ι] {C : ι → ℤ} {T : ℕ} (hsum : ∑ i : ι, C i = (T : ℤ)) :
    minCost C ≤ (T / Fintype.card ι : ℕ) := by
  have hmul : (Fintype.card ι : ℤ) * minCost C ≤ (T : ℤ) := by
    calc
      (Fintype.card ι : ℤ) * minCost C = ∑ _i : ι, minCost C := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, C i := Finset.sum_le_sum fun i _ ↦ minCost_le C i
      _ = (T : ℤ) := hsum
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hdiv : minCost C ≤ (T : ℤ) / (Fintype.card ι : ℤ) :=
    Int.le_ediv_of_mul_le (by exact_mod_cast hn_pos) (by linarith)
  exact_mod_cast hdiv

/-- Main pathwise mistake bound (L-37, L-42): for ANY fixed real private offset vector `θ`
and ANY horizon `T`, the law-blind public controller makes at most
`Nat.choose (Fintype.card ι) 2 + firstError` mistakes. -/
theorem mistakes_le_choose_two_add_firstError [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    (execute θ T initPred).2.mistakes ≤
      (Fintype.card ι).choose 2 + (execute θ T initPred).2.firstError := by
  obtain ⟨hcuts, hnodup, _, _, _, hmist, _, _, _⟩ := valid_execute θ T initPred
  have hlen := cuts_length_le_choose_two hcuts hnodup
  omega

/-- Pathwise external regret of the executed controller against the best fixed expert. -/
noncomputable def pathRegret [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) : ℝ :=
  ((execute θ T initPred).2.learnerLoss : ℝ) - (minCost (execute θ T initPred).1 : ℝ)

/-- Pathwise external regret lower bound (equation (1) of `expert_tracking.md`). -/
theorem pathRegret_lower_bound [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    (T : ℝ) - ((T / Fintype.card ι : ℕ) : ℝ) - ((Fintype.card ι).choose 2 : ℝ) -
        ((execute θ T initPred).2.firstError : ℝ) ≤
      pathRegret θ T initPred := by
  obtain ⟨hcuts, hnodup, _, _, hsum, hmist, htot, _, _⟩ := valid_execute θ T initPred
  have hlen := cuts_length_le_choose_two hcuts hnodup
  have hmin_z : minCost (execute θ T initPred).1 ≤ ((T / Fintype.card ι : ℕ) : ℤ) :=
    minCost_le_div hsum
  have hmin : (minCost (execute θ T initPred).1 : ℝ) ≤ ((T / Fintype.card ι : ℕ) : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).mpr hmin_z
    rwa [Int.cast_natCast] at h1
  have hm : ((execute θ T initPred).2.mistakes : ℝ) ≤
      ((Fintype.card ι).choose 2 : ℝ) + ((execute θ T initPred).2.firstError : ℝ) := by
    exact_mod_cast (show (execute θ T initPred).2.mistakes ≤
        (Fintype.card ι).choose 2 + (execute θ T initPred).2.firstError by omega)
  have ht : ((execute θ T initPred).2.learnerLoss : ℝ) +
      ((execute θ T initPred).2.mistakes : ℝ) = (T : ℝ) := by exact_mod_cast htot
  unfold pathRegret
  linarith

/-- Every stored cut threshold stays within `[-T, T]`, and every expert cost lies in `[0, T]`. -/
theorem state_entries_bounded [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    (∀ c ∈ (execute θ T initPred).2.cuts, |c.d| ≤ (T : ℤ)) ∧
    (∀ i : ι, 0 ≤ (execute θ T initPred).1 i ∧ (execute θ T initPred).1 i ≤ (T : ℤ)) := by
  obtain ⟨_, _, hbound, hnn, hsum, _, _, _, _⟩ := valid_execute θ T initPred
  exact ⟨hbound, fun i ↦ ⟨hnn i, cost_le_of_nonneg_sum hnn hsum i⟩⟩

/-- Pathwise learner-loss lower bound for a sequence of announced restart blocks,
each with an arbitrary fixed real private vector `θ_j` and public initial prediction `p_j`. -/
theorem restarted_learnerLoss_lower_bound [Nonempty ι] {m : ℕ}
    (θs : Fin m → ι → ℝ) (Ls : Fin m → ℕ) (preds : Fin m → ι) :
    (∑ j : Fin m, (Ls j : ℝ)) -
        (∑ j : Fin m, (((Fintype.card ι).choose 2 : ℝ) +
          ((execute (θs j) (Ls j) (preds j)).2.firstError : ℝ))) ≤
      ∑ j : Fin m, ((execute (θs j) (Ls j) (preds j)).2.learnerLoss : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hcuts, hnodup, _, _, _, hmist, htot, _, _⟩ := valid_execute (θs j) (Ls j) (preds j)
  have hlen := cuts_length_le_choose_two hcuts hnodup
  have hm : ((execute (θs j) (Ls j) (preds j)).2.mistakes : ℝ) ≤
      ((Fintype.card ι).choose 2 : ℝ) + ((execute (θs j) (Ls j) (preds j)).2.firstError : ℝ) := by
    exact_mod_cast (show (execute (θs j) (Ls j) (preds j)).2.mistakes ≤
        (Fintype.card ι).choose 2 + (execute (θs j) (Ls j) (preds j)).2.firstError by omega)
  have ht : ((execute (θs j) (Ls j) (preds j)).2.learnerLoss : ℝ) +
      ((execute (θs j) (Ls j) (preds j)).2.mistakes : ℝ) = (Ls j : ℝ) := by exact_mod_cast htot
  linarith

/-- Announced-restart multi-block regret lower bound against a single global comparator:
if `∑ j, Ls j = T` and cumulative costs across blocks sum to `C_tot`, then averaging over
uniform independent initial predictions per block yields expected regret at least
`T - ⌊T / n⌋ - m * (C(n, 2) + 1 - 1/n)`. -/
theorem restarted_expected_regret_lower_bound [Nonempty ι] {m T : ℕ}
    (θs : Fin m → ι → ℝ) (Ls : Fin m → ℕ) (hT : ∑ j : Fin m, Ls j = T) :
    let n : ℕ := Fintype.card ι
    (T : ℝ) - ((T / n : ℕ) : ℝ) - (m : ℝ) * ((n.choose 2 : ℝ) + 1 - 1 / (n : ℝ)) ≤
      (∑ j : Fin m, (∑ p : ι, ((execute (θs j) (Ls j) p).2.learnerLoss : ℝ)) / (n : ℝ)) -
        ((T / n : ℕ) : ℝ) := by
  intro n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos (α := ι)
  have hblock (j : Fin m) :
      (Ls j : ℝ) - ((n.choose 2 : ℝ) + 1 - 1 / (n : ℝ)) ≤
        (∑ p : ι, ((execute (θs j) (Ls j) p).2.learnerLoss : ℝ)) / (n : ℝ) := by
    have hsum_fe : (∑ p : ι, ((execute (θs j) (Ls j) p).2.firstError : ℝ)) ≤ (n : ℝ) - 1 := by
      cases hL : Ls j with
      | zero =>
        simp only [execute, runFrom, initState, Nat.cast_zero, Finset.sum_const_zero]
        have : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := ι)
        linarith
      | succ L =>
        have hfe (p : ι) :
            ((execute (θs j) (L + 1) p).2.firstError : ℝ) =
              if winner (θs j) (fun _ ↦ 0) = p then 0 else 1 := by
          rw [firstError_execute]
          split <;> norm_num
        simp_rw [hfe]
        have hcount :
            (∑ p : ι, if winner (θs j) (fun _ ↦ 0) = p then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
          have hsub : ∀ p : ι, (if winner (θs j) (fun _ ↦ 0) = p then (0 : ℝ) else 1) =
              1 - (if winner (θs j) (fun _ ↦ 0) = p then (1 : ℝ) else 0) := by
            intro p; split <;> norm_num
          simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          rw [Finset.sum_eq_single (winner (θs j) (fun _ ↦ 0))]
          · simp [n]
          · intro p _ hp; simp [Ne.symm hp]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
    have hsum_loss :
        (n : ℝ) * (Ls j : ℝ) -
          ((n : ℝ) * (n.choose 2 : ℝ) + ∑ p : ι, ((execute (θs j) (Ls j) p).2.firstError : ℝ)) ≤
            ∑ p : ι, ((execute (θs j) (Ls j) p).2.learnerLoss : ℝ) := by
      have hpt (p : ι) :
          (Ls j : ℝ) - ((n.choose 2 : ℝ) + ((execute (θs j) (Ls j) p).2.firstError : ℝ)) ≤
            ((execute (θs j) (Ls j) p).2.learnerLoss : ℝ) := by
        obtain ⟨hcuts, hnodup, _, _, _, hmist, htot, _, _⟩ := valid_execute (θs j) (Ls j) p
        have hlen : (execute (θs j) (Ls j) p).2.cuts.length ≤ n.choose 2 :=
          cuts_length_le_choose_two hcuts hnodup
        have hm : ((execute (θs j) (Ls j) p).2.mistakes : ℝ) ≤
            (n.choose 2 : ℝ) + ((execute (θs j) (Ls j) p).2.firstError : ℝ) := by
          exact_mod_cast (show (execute (θs j) (Ls j) p).2.mistakes ≤
              n.choose 2 + (execute (θs j) (Ls j) p).2.firstError by omega)
        have ht : ((execute (θs j) (Ls j) p).2.learnerLoss : ℝ) +
            ((execute (θs j) (Ls j) p).2.mistakes : ℝ) = (Ls j : ℝ) := by exact_mod_cast htot
        linarith
      have h1 := Finset.sum_le_sum fun (p : ι) (_ : p ∈ Finset.univ) ↦ hpt p
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h1
      exact h1
    rw [le_div_iff₀ hn_pos]
    have hinv : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
    have heq :
        ((Ls j : ℝ) - ((n.choose 2 : ℝ) + 1 - 1 / (n : ℝ))) * (n : ℝ) =
          (n : ℝ) * (Ls j : ℝ) - ((n : ℝ) * (n.choose 2 : ℝ) + ((n : ℝ) - 1)) := by
      linarith [hinv, mul_sub ((Ls j : ℝ)) ((n.choose 2 : ℝ) + 1) (1 / (n : ℝ))]
    linarith
  have hsum := Finset.sum_le_sum fun (j : Fin m) (_ : j ∈ Finset.univ) ↦ hblock j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hTcast : (∑ j : Fin m, (Ls j : ℝ)) = (T : ℝ) := by
    have haux : ∀ s : Finset (Fin m), ∑ j ∈ s, (Ls j : ℝ) = ((∑ j ∈ s, Ls j : ℕ) : ℝ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [haux Finset.univ, hT]
  linarith

end OptimizationDynamics.ExpertComparisonController
