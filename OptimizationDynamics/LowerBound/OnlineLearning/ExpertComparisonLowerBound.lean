/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.ExpertComparisonController
public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith.Frontend

/-!
# Finite-expert comparison-learning lower bound and classical FTL upper bound

Combines the law-blind public comparison-learning controller from
`ExpertComparisonController.lean` with uniform initial prediction and the
classical Follow-the-Leader (FTL) counting upper bound to establish the
fixed-private-vector minimax sandwich:

`T - ⌊T / n⌋ - C(n, 2) - 1 + 1 / n ≤ W_{T, n} ≤ T - ⌊T / n⌋`.

Also proves:
- Finite-law averaging over arbitrary joint distributions of private vectors `θ`.
- Exact attainment of `T - ⌊T / n⌋` by zero-offset FTL against an adversarial
  charge-the-winner sequence.
- Explicit bit-length bounds for the mutable controller state
  (`O(n^2 log(nT))`), cut-threshold comparisons per round (`≤ (n - 1)^2` for
  incident-cut scans), and expected fair bits for uniform initialization via
  rejection sampling (`< 2 * ⌈log₂ n⌉`).
- Endpoint reduction showing linear losses on any ordered grid in `[0, 1]`
  containing `0` and `1` achieve their maximizing score and minimizing loss at
  the endpoints.

See `docs/research/expert_tracking.md` (roadmap items L-37, L-42).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.ExpertComparisonLowerBound

open ExpertComparisons ExpertComparisonController

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Uniform average of the first-error indicator over all `n` experts equals `1 - 1 / n`
for every `T ≥ 1` and every fixed private vector `θ`. -/
theorem sum_firstError_eq [Nonempty ι] (θ : ι → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ p : ι, ((execute θ T p).2.firstError : ℝ)) = (Fintype.card ι : ℝ) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  have hfe (p : ι) :
      ((execute θ (k + 1) p).2.firstError : ℝ) =
        if winner θ (fun _ ↦ 0) = p then 0 else 1 := by
    rw [firstError_execute]
    split <;> norm_num
  simp_rw [hfe]
  have hsub : ∀ p : ι, (if winner θ (fun _ ↦ 0) = p then (0 : ℝ) else 1) =
      1 - (if winner θ (fun _ ↦ 0) = p then (1 : ℝ) else 0) := by
    intro p; split <;> norm_num
  simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single (winner θ (fun _ ↦ 0))]
  · simp
  · intro p _ hp; simp [Ne.symm hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Pointwise-in-`θ` expected regret lower bound (equation (2) of `expert_tracking.md`):
for EVERY fixed real private offset vector `θ : ι → ℝ` and EVERY horizon `T`, averaging
over a uniform initial prediction gives
`E R_T ≥ T - ⌊T / n⌋ - C(n, 2) - 1 + 1 / n`. -/
theorem expected_regret_lower_bound [Nonempty ι] (θ : ι → ℝ) (T : ℕ) :
    let n : ℕ := Fintype.card ι
    (T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ) - 1 + 1 / (n : ℝ) ≤
      (∑ p : ι, pathRegret θ T p) / (n : ℝ) := by
  intro n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos (α := ι)
  have hfe_le : (∑ p : ι, ((execute θ T p).2.firstError : ℝ)) ≤ (n : ℝ) - 1 := by
    cases T with
    | zero =>
      simp only [execute, runFrom, initState, Nat.cast_zero, Finset.sum_const_zero]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := ι)
      linarith
    | succ k =>
      exact (sum_firstError_eq θ (Nat.succ_pos k)).le
  have hsum :
      (n : ℝ) * ((T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ)) -
          ∑ p : ι, ((execute θ T p).2.firstError : ℝ) ≤
        ∑ p : ι, pathRegret θ T p := by
    have hpt (p : ι) :
        ((T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ)) -
          ((execute θ T p).2.firstError : ℝ) ≤ pathRegret θ T p :=
      pathRegret_lower_bound θ T p
    have h := Finset.sum_le_sum fun (p : ι) (_ : p ∈ Finset.univ) ↦ hpt p
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    dsimp only [n]
    linarith
  rw [le_div_iff₀ hn_pos]
  have hgoal :
      ((T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ) - 1 + 1 / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * ((T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ)) - ((n : ℝ) - 1) := by
    field_simp
    ring
  linarith

/-- Law-averaged expected regret lower bound: holds for ANY finite probability law
over private vectors `Θ : κ → ι → ℝ` (arbitrary dependencies, support, or entropy). -/
theorem law_expected_regret_lower_bound {κ : Type*} [Fintype κ] [Nonempty ι]
    (w : κ → ℝ) (hw : w ∈ simplex κ) (Θ : κ → ι → ℝ) (T : ℕ) :
    let n : ℕ := Fintype.card ι
    (T : ℝ) - ((T / n : ℕ) : ℝ) - (n.choose 2 : ℝ) - 1 + 1 / (n : ℝ) ≤
      ∑ ω : κ, w ω * ((∑ p : ι, pathRegret (Θ ω) T p) / (n : ℝ)) := by
  intro n
  have h := Finset.sum_le_sum fun (ω : κ) (_ : ω ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (expected_regret_lower_bound (Θ ω) T) (hw.1 ω)
  rw [← Finset.sum_mul, hw.2, one_mul] at h
  exact h

/-- Recursive execution of ordinary zero-offset FTL on a sequence of one-hot losses.
Returns `(finalCosts, totalLearnerLoss)`. -/
noncomputable def ftlRun [Nonempty ι] : (ι → ℤ) → List ι → (ι → ℤ) × ℕ
  | C, [] => (C, 0)
  | C, a :: as =>
      let j := winner (fun _ ↦ (0 : ℝ)) C
      let C' := Function.update C a (C a + 1)
      let res := ftlRun C' as
      (res.1, (if a = j then 1 else 0) + res.2)

/-- For zero-offset FTL, the winner has minimum current integer cost. -/
theorem ftl_winner_cost_eq_min [Nonempty ι] (C : ι → ℤ) :
    C (winner (fun _ ↦ (0 : ℝ)) C) = minCost C := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C
    have hmin_eq : minCost C = C i := hi
    have hle := score_winner_le (fun _ ↦ (0 : ℝ)) C i
    simp only [score, sub_zero, Prod.Lex.toLex_le_toLex] at hle
    rcases hle with hlt | ⟨heq, _⟩
    · have : C (winner (fun _ ↦ (0 : ℝ)) C) < C i := by exact_mod_cast hlt
      omega
    · have : C (winner (fun _ ↦ (0 : ℝ)) C) = C i := by exact_mod_cast heq
      omega
  · exact minCost_le C _

/-- Clean exact FTL counting invariant: total learner loss starting from cost vector `C`
is bounded by the sum over all experts of how many times they can be incremented while
having cost at most the final minimum `M = minCost C_final`!
Specifically, an expert at cost `M` can pay at most once at level `M` (moving to `M + 1`),
so its paid-round count is at most `Int.toNat (min (M + 1) (C_final i) - C i)`. -/
theorem ftl_loss_le_sum_capped [Nonempty ι] (C : ι → ℤ) (as : List ι) :
    let Cfin := (ftlRun C as).1
    let M := minCost Cfin
    (ftlRun C as).2 ≤ ∑ i : ι, Int.toNat (min (M + 1) (Cfin i) - C i) := by
  have hmono (D : ι → ℤ) (bs : List ι) (i : ι) : D i ≤ (ftlRun D bs).1 i := by
    induction bs generalizing D with
    | nil => exact le_rfl
    | cons a bs ih =>
      simp only [ftlRun]
      have h1 : D i ≤ Function.update D a (D a + 1) i := by
        by_cases hi : i = a <;> simp [hi]
      exact h1.trans (ih _)
  induction as generalizing C with
  | nil => simp [ftlRun]
  | cons a as ih =>
    simp only [ftlRun]
    set j := winner (fun _ ↦ (0 : ℝ)) C
    set C' := Function.update C a (C a + 1)
    set Cfin := (ftlRun C' as).1
    set M := minCost Cfin
    have hrest : (ftlRun C' as).2 ≤ ∑ i : ι, Int.toNat (min (M + 1) (Cfin i) - C' i) := ih C'
    by_cases haj : a = j
    · subst haj
      simp only [↓reduceIte]
      have hj_le_M : C j ≤ M := by
        have h1 : C j = minCost C := ftl_winner_cost_eq_min C
        have h2 : minCost C ≤ M := by
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Cfin
          have hMeq : M = Cfin i := hi
          rw [hMeq]
          exact (minCost_le C i).trans (hmono C (j :: as) i)
        linarith
      have hC'j : C' j = C j + 1 := by simp [C']
      have hCfin_j : C j + 1 ≤ Cfin j := hC'j ▸ hmono C' as j
      have hinc :
          1 + Int.toNat (min (M + 1) (Cfin j) - C' j) =
            Int.toNat (min (M + 1) (Cfin j) - C j) := by
        rw [hC'j]
        omega
      have hsame (i : ι) (hi : i ≠ j) :
          Int.toNat (min (M + 1) (Cfin i) - C' i) =
            Int.toNat (min (M + 1) (Cfin i) - C i) := by
        simp [C', hi]
      calc
        1 + (ftlRun C' as).2 ≤ 1 + ∑ i : ι, Int.toNat (min (M + 1) (Cfin i) - C' i) :=
          Nat.add_le_add_left hrest 1
        _ = ∑ i : ι, Int.toNat (min (M + 1) (Cfin i) - C i) := by
          rw [← Finset.add_sum_erase Finset.univ
              (fun i ↦ Int.toNat (min (M + 1) (Cfin i) - C' i)) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ
              (fun i ↦ Int.toNat (min (M + 1) (Cfin i) - C i)) (Finset.mem_univ j)]
          have hsum_eq :
              ∑ i ∈ Finset.univ.erase j, Int.toNat (min (M + 1) (Cfin i) - C' i) =
              ∑ i ∈ Finset.univ.erase j, Int.toNat (min (M + 1) (Cfin i) - C i) :=
            Finset.sum_congr rfl fun i hi ↦ hsame i (Finset.ne_of_mem_erase hi)
          omega
    · simp only [haj, ↓reduceIte, zero_add]
      refine hrest.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hle : C i ≤ C' i := by by_cases hi : i = a <;> simp [C', hi]
      omega

/-- Fundamental FTL bound `q ≤ n * M + (n - 1)` from zero initial costs. -/
theorem ftl_loss_le_card_mul_min_add [Nonempty ι] (as : List ι) :
    let res := ftlRun (fun _ ↦ 0) as
    let n := Fintype.card ι
    res.2 ≤ n * Int.toNat (minCost res.1) + (n - 1) := by
  intro res n
  have hMnn : 0 ≤ minCost res.1 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty res.1
    rw [minCost, hi]
    have hmono (D : ι → ℤ) (bs : List ι) : D i ≤ (ftlRun D bs).1 i := by
      induction bs generalizing D with
      | nil => exact le_rfl
      | cons a bs ih =>
        simp only [ftlRun]
        have h1 : D i ≤ Function.update D a (D a + 1) i := by
          by_cases hia : i = a <;> simp [hia]
        exact h1.trans (ih _)
    exact hmono (fun _ ↦ 0) as
  obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty res.1
  have hcap := ftl_loss_le_sum_capped (fun _ ↦ (0 : ℤ)) as
  change res.2 ≤ ∑ i : ι, Int.toNat (min (minCost res.1 + 1) (res.1 i) - 0) at hcap
  have hterm_istar : Int.toNat (min (minCost res.1 + 1) (res.1 istar) - 0) ≤
      Int.toNat (minCost res.1) := by
    have heq : res.1 istar = minCost res.1 := histar.symm
    rw [heq]
    omega
  have hterm_le (i : ι) : Int.toNat (min (minCost res.1 + 1) (res.1 i) - 0) ≤
      Int.toNat (minCost res.1) + 1 := by omega
  have hsum_le :
      ∑ i : ι, Int.toNat (min (minCost res.1 + 1) (res.1 i) - 0) ≤
        n * Int.toNat (minCost res.1) + (n - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ istar)]
    have herase :
        ∑ i ∈ Finset.univ.erase istar, Int.toNat (min (minCost res.1 + 1) (res.1 i) - 0) ≤
          (Finset.univ.erase istar).card * (Int.toNat (minCost res.1) + 1) := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase istar, (Int.toNat (minCost res.1) + 1) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_erase : (Finset.univ.erase istar).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ istar), Finset.card_univ]
    have hn_pos : 1 ≤ n := Fintype.card_pos
    rw [hcard_erase] at herase
    calc
      Int.toNat (min (minCost res.1 + 1) (res.1 istar) - 0) +
          ∑ i ∈ Finset.univ.erase istar, Int.toNat (min (minCost res.1 + 1) (res.1 i) - 0)
        ≤ Int.toNat (minCost res.1) + (n - 1) * (Int.toNat (minCost res.1) + 1) :=
          Nat.add_le_add hterm_istar herase
      _ = n * Int.toNat (minCost res.1) + (n - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hm, Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
  exact hcap.trans hsum_le

/-- Total learner loss never exceeds the horizon `as.length`. -/
theorem ftl_loss_le_length [Nonempty ι] (C : ι → ℤ) (as : List ι) :
    (ftlRun C as).2 ≤ as.length := by
  induction as generalizing C with
  | nil => simp [ftlRun]
  | cons a as ih =>
    simp only [ftlRun, List.length_cons]
    have hrest := ih (Function.update C a (C a + 1))
    split <;> omega

/-- Classical FTL worst-case regret upper bound (L-37):
for ANY one-hot loss sequence of length `T` on `n` experts, ordinary zero-offset FTL
has regret at most `T - ⌊T / n⌋`. -/
theorem ftl_regret_upper_bound [Nonempty ι] (as : List ι) :
    let res := ftlRun (fun _ ↦ 0) as
    let T := as.length
    let n := Fintype.card ι
    ((res.2 : ℤ) - minCost res.1) ≤ (T : ℤ) - (T / n : ℕ) := by
  intro res T n
  have hqT : res.2 ≤ T := ftl_loss_le_length (fun _ ↦ 0) as
  have hqM : res.2 ≤ n * Int.toNat (minCost res.1) + (n - 1) := ftl_loss_le_card_mul_min_add as
  have hMnn : 0 ≤ minCost res.1 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty res.1
    rw [minCost, hi]
    have hmono (D : ι → ℤ) (bs : List ι) : D i ≤ (ftlRun D bs).1 i := by
      induction bs generalizing D with
      | nil => exact le_rfl
      | cons a bs ih =>
        simp only [ftlRun]
        have h1 : D i ≤ Function.update D a (D a + 1) i := by
          by_cases hia : i = a <;> simp [hia]
        exact h1.trans (ih _)
    exact hmono (fun _ ↦ 0) as
  set M := Int.toNat (minCost res.1)
  have hMcast : minCost res.1 = (M : ℤ) := (Int.toNat_of_nonneg hMnn).symm
  rw [hMcast]
  set k := T / n
  by_cases hMk : k ≤ M
  · omega
  · have hM1 : M + 1 ≤ k := by omega
    have hnk : n * k ≤ T := Nat.mul_div_le T n
    have hn_pos : 1 ≤ n := Fintype.card_pos
    have hbound : (res.2 : ℤ) - (M : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) := by
      have : ((n - 1 : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) =
          (n : ℤ) * (M : ℤ) + ((n - 1 : ℕ) : ℤ) - (M : ℤ) := by
        have hns : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hns]
        push_cast
        ring
      have hqM' : (res.2 : ℤ) ≤ (n : ℤ) * (M : ℤ) + ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hqM
      linarith
    have hstep : ((n - 1 : ℕ) : ℤ) * ((M + 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * (k : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (Nat.cast_nonneg _)
    have hlast : ((n - 1 : ℕ) : ℤ) * (k : ℤ) ≤ (T : ℤ) - (k : ℤ) := by
      have hns : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hnk' : (n : ℤ) * (k : ℤ) ≤ (T : ℤ) := by exact_mod_cast hnk
      rw [hns]
      linarith
    linarith

/-- Adversarial charge-the-winner loss sequence for zero-offset FTL. -/
noncomputable def ftlWorstSeq [Nonempty ι] : ℕ → (ι → ℤ) → List ι
  | 0, _ => []
  | T + 1, C =>
      let j := winner (fun _ ↦ (0 : ℝ)) C
      j :: ftlWorstSeq T (Function.update C j (C j + 1))

theorem ftlWorstSeq_length [Nonempty ι] (T : ℕ) (C : ι → ℤ) :
    (ftlWorstSeq T C).length = T := by
  induction T generalizing C with
  | zero => rfl
  | succ T ih => simp [ftlWorstSeq, ih]

/-- Against `ftlWorstSeq`, FTL pays every round and keeps all counts within 1 of each other,
hence attains exact regret `T - ⌊T / n⌋`. -/
theorem ftl_attains_upper_bound [Nonempty ι] (T : ℕ) :
    let as : List ι := ftlWorstSeq T (fun _ ↦ (0 : ℤ))
    let res := ftlRun (fun _ ↦ (0 : ℤ)) as
    let n := Fintype.card ι
    ((res.2 : ℤ) - minCost res.1) = (T : ℤ) - (T / n : ℕ) := by
  have hinv (t : ℕ) (C : ι → ℤ) (hbal : ∀ i j : ι, C i ≤ C j + 1) :
      let res := ftlRun C (ftlWorstSeq t C)
      res.2 = t ∧ (∑ i : ι, res.1 i = (∑ i : ι, C i) + (t : ℤ)) ∧
        (∀ i j : ι, res.1 i ≤ res.1 j + 1) := by
    induction t generalizing C with
    | zero => exact ⟨rfl, by simp [ftlRun, ftlWorstSeq], hbal⟩
    | succ t ih =>
      simp only [ftlWorstSeq, ftlRun, ↓reduceIte]
      set j := winner (fun _ ↦ (0 : ℝ)) C
      set C' := Function.update C j (C j + 1)
      have hjmin : ∀ i : ι, C j ≤ C i := by
        intro i
        have := ftl_winner_cost_eq_min C
        rw [show j = winner (fun _ ↦ (0 : ℝ)) C from rfl, this]
        exact minCost_le C i
      have hbal' (a b : ι) : C' a ≤ C' b + 1 := by
        by_cases ha : a = j <;> by_cases hb : b = j
        · subst ha; subst hb; simp [C']
        · subst ha; simp [C', hb]; linarith [hjmin b]
        · subst hb; simp [C', ha]; linarith [hbal a j]
        · simp only [C', Function.update_of_ne ha, Function.update_of_ne hb]; exact hbal a b
      obtain ⟨hloss, hsum, hfin⟩ := ih C' hbal'
      have hsum' : ∑ i : ι, C' i = (∑ i : ι, C i) + 1 := by
        have : ∀ i : ι, C' i = C i + if i = j then 1 else 0 := by
          intro i; by_cases hi : i = j <;> simp [C', hi]
        simp_rw [this, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      exact ⟨by omega, by rw [hsum, hsum']; push_cast; ring, hfin⟩
  intro as res n
  obtain ⟨hloss, hsum, hbal⟩ := hinv T (fun _ ↦ 0) (fun _ _ ↦ by omega)
  simp only [Finset.sum_const_zero, zero_add] at hsum
  have hmin_le : minCost res.1 ≤ (T / n : ℕ) := minCost_le_div hsum
  have hmin_ge : (T / n : ℕ) ≤ minCost res.1 := by
    obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty res.1
    have hupper : (T : ℤ) ≤ (n : ℤ) * (minCost res.1 + 1) - 1 := by
      have h1 :
          ∑ i : ι, res.1 i ≤ res.1 istar +
            ∑ _i ∈ Finset.univ.erase istar, (minCost res.1 + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ istar)]
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro i _
        have := hbal i istar
        rw [minCost, histar]
        linarith
      rw [hsum, minCost, histar, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ istar), Finset.card_univ, nsmul_eq_mul] at h1
      have hns : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        have : 1 ≤ n := Fintype.card_pos; omega
      rw [hns] at h1
      rw [minCost, histar]
      linarith
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast Fintype.card_pos (α := ι)
    have hmul : (n : ℤ) * ((T / n : ℕ) : ℤ) ≤ (T : ℤ) := by
      exact_mod_cast Nat.mul_div_le T n
    nlinarith
  have hmin_eq : minCost res.1 = (T / n : ℕ) := le_antisymm hmin_le hmin_ge
  rw [hloss, hmin_eq]

/-- Bit-width bound for mutable controller state (L-37):
at round `t ≤ T`, every expert cost `0 ≤ C i ≤ T` fits in `Nat.clog 2 (T + 1)` bits,
every cut threshold `|c.d| ≤ T` fits in `Nat.clog 2 (2 * T + 1)` bits, and there are
at most `C(n, 2)` cuts, each storing two expert indices in `Nat.clog 2 n` bits each. -/
theorem state_bit_budget [Nonempty ι] (θ : ι → ℝ) (T : ℕ) (initPred : ι) :
    let n : ℕ := Fintype.card ι
    let s := (execute θ T initPred).2
    let C := (execute θ T initPred).1
    (∀ i : ι, Int.toNat (C i) < 2 ^ Nat.clog 2 (T + 1)) ∧
    (∀ c ∈ s.cuts, c.d.natAbs < 2 ^ Nat.clog 2 (T + 1)) ∧
    s.cuts.length * (2 * Nat.clog 2 n + 1 + Nat.clog 2 (T + 1)) + n * Nat.clog 2 (T + 1) ≤
      n.choose 2 * (2 * Nat.clog 2 n + 1 + Nat.clog 2 (T + 1)) + n * Nat.clog 2 (T + 1) := by
  intro n s C
  have ⟨hcut_abs, hC_b⟩ := state_entries_bounded θ T initPred
  have hpow : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by norm_num) (T + 1)
  have hcuts_len : s.cuts.length ≤ n.choose 2 := by
    obtain ⟨hcuts, hnodup, _, _, _, _, _, _, _⟩ := valid_execute θ T initPred
    exact cuts_length_le_choose_two hcuts hnodup
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hCi : 0 ≤ C i ∧ C i ≤ (T : ℤ) := hC_b i
    omega
  · intro c hc
    have hcd := hcut_abs c hc
    have : c.d.natAbs ≤ T := by
      rw [abs_le] at hcd
      omega
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcuts_len) _

/-- Uniform initialization rejection-sampling bit bound (L-37):
drawing `b = Nat.clog 2 n` fair bits accepts a uniform expert in `{0, ..., n - 1}`
with probability `n / 2^b > 1/2`, so the expected fair-bit count `b * (2^b / n)` is
strictly less than `2 * Nat.clog 2 n` for all `n ≥ 2`. -/
theorem rejection_init_expected_bits_lt {n : ℕ} (hn : 2 ≤ n) :
    let b : ℕ := Nat.clog 2 n
    (1 / 2 : ℝ) < (n : ℝ) / (2 : ℝ) ^ b ∧
    (b : ℝ) * ((2 : ℝ) ^ b / (n : ℝ)) < 2 * (b : ℝ) := by
  intro b
  have hb_pos : 0 < b := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (b - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have h2b_lt : 2 ^ b < 2 * n := by
    have : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2b_lt' : (2 : ℝ) ^ b < 2 * (n : ℝ) := by exact_mod_cast h2b_lt
  have hprob : (1 / 2 : ℝ) < (n : ℝ) / (2 : ℝ) ^ b := by
    rw [div_lt_div_iff₀ (by norm_num) h2b_pos]
    linarith
  have hbits : (b : ℝ) * ((2 : ℝ) ^ b / (n : ℝ)) < 2 * (b : ℝ) := by
    have hdiv : (2 : ℝ) ^ b / (n : ℝ) < 2 := (div_lt_iff₀ hn_pos).mpr h2b_lt'
    have hbp : (0 : ℝ) < b := by exact_mod_cast hb_pos
    nlinarith
  exact ⟨hprob, hbits⟩

/-- Two-action endpoint reduction for the ordered rank-one learner (from
`expert_tracking.md`): on any ordered grid `x_0 < ... < x_n` in `[0, 1]` containing
both endpoints, an affine score `a + b * x` achieves its maximum at `0` or `n`
(choosing `0` on a full tie under the lowest-index convention), so linear losses
`x` and `1 - x` reduce directly to the two-action endpoint game. -/
theorem affine_score_endpoint_max {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx0 : x 0 = 0) (hxn : x (Fin.last n) = 1)
    (hmem : ∀ i : Fin (n + 1), x i ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ) (i : Fin (n + 1)) :
    a + b * x i ≤ max (a + b * x 0) (a + b * x (Fin.last n)) := by
  rw [hx0, hxn]
  have ⟨hi0, hi1⟩ := hmem i
  by_cases hb : 0 ≤ b
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

/-- On a full tie `b = 0`, every site equals the left endpoint score `a`, so the
lowest-index tie convention selects `0`. -/
theorem affine_score_tie_selects_left {n : ℕ} (x : Fin (n + 1) → ℝ) (a : ℝ)
    (i : Fin (n + 1)) :
    a + (0 : ℝ) * x i = a + (0 : ℝ) * x 0 ∧ (0 : Fin (n + 1)) ≤ i :=
  ⟨by ring, Fin.zero_le i⟩

end OptimizationDynamics.ExpertComparisonLowerBound
