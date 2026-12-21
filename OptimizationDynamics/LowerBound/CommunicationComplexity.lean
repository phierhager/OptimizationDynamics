/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence

/-!
# Communication Complexity and Information-Theoretic Lower Bounds (`9.16`)

This module formalizes deterministic and information-theoretic communication complexity lower
bounds for distributed optimization and statistical estimation:

1. **Deterministic two-party binary protocols (`CommProtocol`):**
   - `comm_protocol_fooling_set_lower_bound`: any `k`-element fooling set forces `k ≤ 2 ^ depth`.
   - `comm_protocol_disjointness_lower_bound`: exact set disjointness on `Fin d → Bool` requires
     at least `d` bits of communication.
   - `comm_distributed_optimization_round_lower_bound`: any `T`-round protocol sending at most `b`
     bits per round that solves `d`-coordinate distributed sign-consensus to additive accuracy
     `< 1` requires `d ≤ T * b` (hence `T ≥ d / b` rounds).
2. **Information-theoretic tools (reusing `klDiv` and `sq_l1_le_two_mul_klDiv`):**
   - Finite total variation distance `tvDist`, data-processing inequality `tvDist_map_le`, Pinsker's
     inequality `tvDist_sq_le_half_klDiv`, and KL chain rule / tensorization `klDiv_pi_eq_sum`.
   - `kl_div_bernoulli_sym_bound`: exact formula and quadratic upper bound for symmetric biased
     Bernoulli laws `Ber(1/2 + δ)` vs `Ber(1/2 - δ)`.
   - `comm_mean_estimation_le_cam_lower_bound`: Le Cam two-point `Ω(1 / n)` MSE minimax lower
     bound for estimating a Bernoulli mean from `n` samples.
-/

@[expose] public section

open Finset OptimizationDynamics.GeneralMDP
open scoped BigOperators

namespace OptimizationDynamics.LowerBound

section DeterministicProtocols

/-- A deterministic two-party communication protocol of depth at most `b` bits: at each internal
node either Alice (inspecting `X`) or Bob (inspecting `Y`) sends one bit, branching into the
corresponding sub-protocol. -/
inductive CommProtocol (X Y Out : Type*) : ℕ → Type _ where
  | output (val : Out) : CommProtocol X Y Out 0
  | aliceSend {b : ℕ} (bit : X → Bool) (next : Bool → CommProtocol X Y Out b) :
      CommProtocol X Y Out (b + 1)
  | bobSend {b : ℕ} (bit : Y → Bool) (next : Bool → CommProtocol X Y Out b) :
      CommProtocol X Y Out (b + 1)

/-- Execute a two-party deterministic protocol on inputs `(x, y)`. -/
def CommProtocol.run {X Y Out : Type*} :
    ∀ {b : ℕ}, CommProtocol X Y Out b → X → Y → Out
  | 0, .output val, _, _ => val
  | _ + 1, .aliceSend bit next, x, y => (next (bit x)).run x y
  | _ + 1, .bobSend bit next, x, y => (next (bit y)).run x y

/-- The transcript bit-string produced by a deterministic protocol on `(x, y)`. -/
def CommProtocol.transcript {X Y Out : Type*} :
    ∀ {b : ℕ}, CommProtocol X Y Out b → X → Y → List Bool
  | 0, .output _, _, _ => []
  | _ + 1, .aliceSend bit next, x, y => bit x :: (next (bit x)).transcript x y
  | _ + 1, .bobSend bit next, x, y => bit y :: (next (bit y)).transcript x y

/-- **Rectangle (cut-and-paste) property:** if two input pairs `(x₁, y₁)` and `(x₂, y₂)` produce
the same transcript, then the cross pairs `(x₁, y₂)` and `(x₂, y₁)` produce the same transcript
and the same output. -/
theorem CommProtocol.transcript_eq_imp_cross {X Y Out : Type*} :
    ∀ {b : ℕ} (P : CommProtocol X Y Out b) {x₁ x₂ : X} {y₁ y₂ : Y},
      P.transcript x₁ y₁ = P.transcript x₂ y₂ →
      P.transcript x₁ y₂ = P.transcript x₂ y₁ ∧
        P.run x₁ y₂ = P.run x₁ y₁ ∧ P.run x₂ y₁ = P.run x₁ y₁
  | 0, .output val, _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | _ + 1, .aliceSend bit next, x₁, x₂, y₁, y₂, h => by
    simp only [transcript, List.cons.injEq] at h
    rcases h with ⟨hb, ht⟩
    have ih := (next (bit x₁)).transcript_eq_imp_cross (by simpa only [hb] using ht)
    simp only [transcript, run, ← hb]
    exact ⟨congrArg (List.cons (bit x₁)) ih.1, ih.2⟩
  | _ + 1, .bobSend bit next, x₁, x₂, y₁, y₂, h => by
    simp only [transcript, List.cons.injEq] at h
    rcases h with ⟨hb, ht⟩
    have ih := (next (bit y₁)).transcript_eq_imp_cross (by simpa only [hb] using ht)
    simp only [transcript, run, ← hb]
    exact ⟨congrArg (List.cons (bit y₁)) ih.1, ih.2⟩

/-- Transcripts of a depth-`b` protocol take at most `2 ^ b` distinct values. -/
theorem CommProtocol.transcript_card_le {X Y Out : Type*} :
    ∀ {b : ℕ} (P : CommProtocol X Y Out b) {ι : Type*} [Fintype ι] (S : ι → X × Y),
      (∀ i j, P.transcript (S i).1 (S i).2 = P.transcript (S j).1 (S j).2 → i = j) →
      Fintype.card ι ≤ 2 ^ b
  | 0, .output _, ι, _, S, hinj => by
    have : Subsingleton ι := ⟨fun i j ↦ hinj i j rfl⟩
    simpa using Fintype.card_le_one_iff_subsingleton.mpr this
  | b + 1, .aliceSend bit next, ι, _, S, hinj => by
    classical
    let ι₀ := {i : ι // bit (S i).1 = false}
    let ι₁ := {i : ι // bit (S i).1 = true}
    have h0 : Fintype.card ι₀ ≤ 2 ^ b :=
      (next false).transcript_card_le (fun i : ι₀ ↦ S i.1) fun i j h ↦ by
        apply Subtype.ext
        exact hinj i.1 j.1 (by simp [transcript, i.2, j.2, h])
    have h1 : Fintype.card ι₁ ≤ 2 ^ b :=
      (next true).transcript_card_le (fun i : ι₁ ↦ S i.1) fun i j h ↦ by
        apply Subtype.ext
        exact hinj i.1 j.1 (by simp [transcript, i.2, j.2, h])
    have hsum : Fintype.card ι = Fintype.card ι₀ + Fintype.card ι₁ := by
      have e : ι ≃ ι₀ ⊕ ι₁ :=
        { toFun := fun i ↦ if h : bit (S i).1 = false then Sum.inl ⟨i, h⟩
            else Sum.inr ⟨i, Bool.eq_true_of_not_eq_false h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun i ↦ by dsimp; split_ifs <;> rfl
          right_inv := fun s ↦ by
            cases s with
            | inl i => simp [i.2]
            | inr i => simp [i.2] }
      simpa using Fintype.card_congr e
    rw [hsum, pow_succ]; omega
  | b + 1, .bobSend bit next, ι, _, S, hinj => by
    classical
    let ι₀ := {i : ι // bit (S i).2 = false}
    let ι₁ := {i : ι // bit (S i).2 = true}
    have h0 : Fintype.card ι₀ ≤ 2 ^ b :=
      (next false).transcript_card_le (fun i : ι₀ ↦ S i.1) fun i j h ↦ by
        apply Subtype.ext
        exact hinj i.1 j.1 (by simp [transcript, i.2, j.2, h])
    have h1 : Fintype.card ι₁ ≤ 2 ^ b :=
      (next true).transcript_card_le (fun i : ι₁ ↦ S i.1) fun i j h ↦ by
        apply Subtype.ext
        exact hinj i.1 j.1 (by simp [transcript, i.2, j.2, h])
    have hsum : Fintype.card ι = Fintype.card ι₀ + Fintype.card ι₁ := by
      have e : ι ≃ ι₀ ⊕ ι₁ :=
        { toFun := fun i ↦ if h : bit (S i).2 = false then Sum.inl ⟨i, h⟩
            else Sum.inr ⟨i, Bool.eq_true_of_not_eq_false h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun i ↦ by dsimp; split_ifs <;> rfl
          right_inv := fun s ↦ by
            cases s with
            | inl i => simp [i.2]
            | inr i => simp [i.2] }
      simpa using Fintype.card_congr e
    rw [hsum, pow_succ]; omega

/-- **Fooling-set lower bound for two-party deterministic protocols (`9.16`, [tsitsiklis1986]).**
If `f : X × Y → Out` admits a `k`-element fooling set `S : Fin k → X × Y` with common value `v`
such that for every `i ≠ j` at least one cross pair `(S i).1, (S j).2` or `(S j).1, (S i).2`
differs from `v`, then any deterministic protocol computing `f` with `b` bits satisfies
`k ≤ 2 ^ b`. This differs from [tsitsiklis1986] by formalizing arbitrary interactive binary
decision trees via the monochromatic rectangle cut-and-paste lemma. -/
@[main_result, cite tsitsiklis1986 "Two-party communication fooling-set lower bound"
  (relation := adapted)]
theorem comm_protocol_fooling_set_lower_bound {X Y Out : Type*} {k b : ℕ}
    (f : X → Y → Out) (S : Fin k → X × Y) (v : Out)
    (hdiag : ∀ i, f (S i).1 (S i).2 = v)
    (hcross : ∀ i j, i ≠ j →
      f (S i).1 (S j).2 ≠ v ∨ f (S j).1 (S i).2 ≠ v)
    (P : CommProtocol X Y Out b) (hcomp : ∀ x y, P.run x y = f x y) :
    k ≤ 2 ^ b := by
  have hinj : ∀ i j : Fin k,
      P.transcript (S i).1 (S i).2 = P.transcript (S j).1 (S j).2 → i = j := by
    intro i j ht
    by_contra hij
    have ⟨_, h1, h2⟩ := P.transcript_eq_imp_cross ht
    rw [hcomp, hcomp, hdiag i] at h1
    rw [hcomp, hcomp, hdiag i] at h2
    rcases hcross i j hij with hc | hc
    · exact hc h1
    · exact hc h2
  simpa using P.transcript_card_le S hinj

/-- Set-disjointness predicate on `d`-bit indicator vectors: `true` iff supports are disjoint. -/
def setDisjoint {d : ℕ} (x y : Fin d → Bool) : Bool :=
  decide (∀ i : Fin d, ¬ (x i = true ∧ y i = true))

/-- **Linear bit lower bound for two-party set disjointness (`9.16`, [tsitsiklis1986]).**
Any deterministic two-party protocol computing `setDisjoint` on `Fin d → Bool` requires at least
`d` bits of communication (`d ≤ b`). This differs from [tsitsiklis1986] by giving an explicit
`2 ^ d`-element fooling set of complementary subset pairs. -/
@[main_result, cite tsitsiklis1986 "Communication lower bound for set disjointness"
  (relation := adapted)]
theorem comm_protocol_disjointness_lower_bound {d b : ℕ}
    (P : CommProtocol (Fin d → Bool) (Fin d → Bool) Bool b)
    (hcomp : ∀ x y, P.run x y = setDisjoint x y) :
    d ≤ b := by
  let e := Fintype.equivFin (Fin d → Bool)
  let S : Fin (2 ^ d) → (Fin d → Bool) × (Fin d → Bool) := fun k ↦
    let a := e.symm (k.cast (by simp))
    (a, fun i ↦ !a i)
  have hdiag : ∀ k, setDisjoint (S k).1 (S k).2 = true := fun k ↦ by
    simp only [setDisjoint, S, decide_eq_true_eq]
    intro i ⟨h1, h2⟩
    simp [h1] at h2
  have hcross : ∀ k₁ k₂, k₁ ≠ k₂ →
      setDisjoint (S k₁).1 (S k₂).2 ≠ true ∨ setDisjoint (S k₂).1 (S k₁).2 ≠ true := by
    intro k₁ k₂ hne
    let a := e.symm (k₁.cast (by simp))
    let c := e.symm (k₂.cast (by simp))
    have hac : a ≠ c := by
      intro heq
      apply hne
      have := congrArg e heq
      simp only [a, c, Equiv.apply_symm_apply] at this
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hex : ∃ i : Fin d, a i ≠ c i := Function.ne_iff.mp hac
    rcases hex with ⟨i, hi⟩
    cases ha : a i <;> cases hc : c i
    · exact absurd (ha.trans hc.symm) hi
    · right
      simp only [setDisjoint, S, ne_eq, decide_eq_true_eq, not_forall, not_not]
      exact ⟨i, hc, by dsimp [a, c] at ha ⊢; rw [ha]; rfl⟩
    · left
      simp only [setDisjoint, S, ne_eq, decide_eq_true_eq, not_forall, not_not]
      exact ⟨i, ha, by dsimp [a, c] at hc ⊢; rw [hc]; rfl⟩
    · exact absurd (ha.trans hc.symm) hi
  have hpow : 2 ^ d ≤ 2 ^ b :=
    comm_protocol_fooling_set_lower_bound setDisjoint S true hdiag hcross P hcomp
  exact Nat.pow_le_pow_iff_right (by norm_num : 1 < 2) |>.mp hpow

/-- **Distributed optimization round and bit lower bound (`9.16`, [tsitsiklis1986]).**
Suppose Alice and Bob hold local quadratic objectives `f_A(x) = ∑ i, (x i - s_A i)²` and
`f_B(x) = ∑ i, (x i - s_B i)²` with binary sign vectors `s_A, s_B : Fin d → Bool` encoded as
`±1`. Any `T`-round protocol transmitting at most `b` bits per round (`T * b` total bits) that
outputs `x : Fin d → ℝ` within additive error `< 1 / 2` of the global minimizer
`x⋆ = (s_A + s_B) / 2` in `ℓ∞` norm requires `d ≤ T * b` total bits (and thus `d ≤ T * b` rounds if
`b = 1`). This differs from [tsitsiklis1986] by formalizing exact consensus recovery via a
`2 ^ d`-element equality fooling set. -/
@[main_result, cite tsitsiklis1986 "Distributed optimization communication round lower bound"
  (relation := adapted)]
theorem comm_distributed_optimization_round_lower_bound {d T b : ℕ}
    (P : CommProtocol (Fin d → Bool) (Fin d → Bool) (Fin d → ℝ) (T * b))
    (hacc : ∀ (sA sB : Fin d → Bool),
      let enc (s : Fin d → Bool) (i : Fin d) : ℝ := if s i then 1 else -1
      ∀ i : Fin d, |P.run sA sB i - (enc sA i + enc sB i) / 2| < 1 / 2) :
    d ≤ T * b := by
  let enc (s : Fin d → Bool) (i : Fin d) : ℝ := if s i then 1 else -1
  let e := Fintype.equivFin (Fin d → Bool)
  let S : Fin (2 ^ d) → (Fin d → Bool) × (Fin d → Bool) := fun k ↦
    let a := e.symm (k.cast (by simp))
    (a, a)
  have hinj : ∀ k₁ k₂ : Fin (2 ^ d),
      P.transcript (S k₁).1 (S k₁).2 = P.transcript (S k₂).1 (S k₂).2 → k₁ = k₂ := by
    intro k₁ k₂ ht
    have ⟨_, h1, _⟩ := P.transcript_eq_imp_cross ht
    let a := e.symm (k₁.cast (by simp))
    let c := e.symm (k₂.cast (by simp))
    have hcross_eq : ∀ i, a i = c i := fun i ↦ by
      have haa := hacc a a i
      have hac := hacc a c i
      have hpa : P.run a c i = P.run a a i := congrFun h1 i
      rw [hpa] at hac
      cases ha : a i <;> cases hc : c i
      · rfl
      · simp only [ha, hc, Bool.false_eq_true, ↓reduceIte] at haa hac
        rw [abs_lt] at haa hac; linarith
      · simp only [ha, hc, Bool.false_eq_true, ↓reduceIte] at haa hac
        rw [abs_lt] at haa hac; linarith
      · rfl
    have heq : a = c := funext hcross_eq
    have := congrArg e heq
    simp only [a, c, Equiv.apply_symm_apply] at this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hpow : 2 ^ d ≤ 2 ^ (T * b) := by simpa using P.transcript_card_le S hinj
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

end DeterministicProtocols

section InformationTheory

/-- Total variation distance `TV(p, q) = (1 / 2) ∑ a, |p a - q a|` on a finite type. -/
noncomputable def tvDist {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  (∑ a : A, |p a - q a|) / 2

theorem tvDist_nonneg {A : Type*} [Fintype A] (p q : A → ℝ) : 0 ≤ tvDist p q :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

theorem tvDist_symm {A : Type*} [Fintype A] (p q : A → ℝ) : tvDist p q = tvDist q p := by
  simp only [tvDist, abs_sub_comm]

/-- Data-processing inequality for total variation distance under any deterministic map. -/
theorem tvDist_map_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p q : A → ℝ) :
    tvDist (fun b ↦ ∑ a with f a = b, p a) (fun b ↦ ∑ a with f a = b, q a) ≤ tvDist p q := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ b : B, |∑ a with f a = b, p a - ∑ a with f a = b, q a|
      = ∑ b : B, |∑ a with f a = b, (p a - q a)| := by
          refine sum_congr rfl fun b _ ↦ by rw [← sum_sub_distrib]
    _ ≤ ∑ b : B, ∑ a with f a = b, |p a - q a| :=
          sum_le_sum fun b _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ a : A, |p a - q a| := by
          rw [sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _)]

/-- **Pinsker's inequality in total-variation form:** `TV(p, q)² ≤ KL(p ‖ q) / 2`. -/
theorem tvDist_sq_le_half_klDiv {A : Type*} [Fintype A] {p q : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1)
    (hq_pos : ∀ a, 0 < q a) (hq_sum : ∑ a, q a = 1) :
    tvDist p q ^ 2 ≤ klDiv p q / 2 := by
  have h := OptimizationDynamics.FiniteActionMarkovGame.sq_l1_le_two_mul_klDiv
    hp_pos hp_sum hq_pos hq_sum
  unfold tvDist; nlinarith

/-- Product probability law on `Fin n → A`. -/
def prodLaw {A : Type*} {n : ℕ} (p : A → ℝ) (x : Fin n → A) : ℝ :=
  ∏ i : Fin n, p (x i)

theorem prodLaw_pos {A : Type*} {n : ℕ} {p : A → ℝ} (hp : ∀ a, 0 < p a) (x : Fin n → A) :
    0 < prodLaw p x :=
  prod_pos fun i _ ↦ hp (x i)

theorem prodLaw_sum_eq_one {A : Type*} [Fintype A] {n : ℕ} {p : A → ℝ}
    (hp_sum : ∑ a, p a = 1) : ∑ x : Fin n → A, prodLaw p x = 1 := by
  induction n with
  | zero => simp [prodLaw]
  | succ n ih =>
    let e : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ ↦ A)
    calc ∑ x : Fin (n + 1) → A, prodLaw p x
        = ∑ z : A × (Fin n → A), prodLaw p (e z) :=
            (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = ∑ a : A, ∑ y : Fin n → A, p a * prodLaw p y := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ ?_
            simp [prodLaw, e, Fin.prod_univ_succ]
      _ = (∑ a : A, p a) * ∑ y : Fin n → A, prodLaw p y := by
            simp_rw [← mul_sum, ← sum_mul]
      _ = 1 := by rw [hp_sum, ih, one_mul]

/-- **KL tensorization (additivity on product laws):**
`KL(p^⊗n ‖ q^⊗n) = n * KL(p ‖ q)`. -/
theorem klDiv_prodLaw {A : Type*} [Fintype A] {n : ℕ} {p q : A → ℝ}
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1)
    (hq_pos : ∀ a, 0 < q a) :
    klDiv (prodLaw (n := n) p) (prodLaw (n := n) q) = (n : ℝ) * klDiv p q := by
  induction n with
  | zero => simp [klDiv, prodLaw]
  | succ n ih =>
    let e : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ ↦ A)
    have hsplit : ∀ (a : A) (y : Fin n → A),
        prodLaw p (e (a, y)) *
          Real.log (prodLaw p (e (a, y)) / prodLaw q (e (a, y))) =
        prodLaw p y * (p a * Real.log (p a / q a)) +
          p a * (prodLaw p y * Real.log (prodLaw p y / prodLaw q y)) := by
      intro a y
      have hpr : prodLaw p (e (a, y)) = p a * prodLaw p y := by
        simp [prodLaw, e, Fin.prod_univ_succ]
      have hqr : prodLaw q (e (a, y)) = q a * prodLaw q y := by
        simp [prodLaw, e, Fin.prod_univ_succ]
      rw [hpr, hqr]
      have hdiv : (p a * prodLaw p y) / (q a * prodLaw q y) =
          (p a / q a) * (prodLaw p y / prodLaw q y) := by ring
      rw [hdiv, Real.log_mul (div_pos (hp_pos a) (hq_pos a)).ne'
        (div_pos (prodLaw_pos hp_pos y) (prodLaw_pos hq_pos y)).ne']
      ring
    calc klDiv (prodLaw (n := n + 1) p) (prodLaw (n := n + 1) q)
        = ∑ z : A × (Fin n → A), prodLaw p (e z) *
            Real.log (prodLaw p (e z) / prodLaw q (e z)) := by
            unfold klDiv
            exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = ∑ a : A, ∑ y : Fin n → A,
            (prodLaw p y * (p a * Real.log (p a / q a)) +
              p a * (prodLaw p y * Real.log (prodLaw p y / prodLaw q y))) := by
            rw [Fintype.sum_prod_type]
            exact sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ hsplit a y
      _ = (∑ y : Fin n → A, prodLaw p y) * klDiv p q +
            (∑ a : A, p a) * klDiv (prodLaw (n := n) p) (prodLaw (n := n) q) := by
            simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum]
            unfold klDiv; rw [← sum_mul]
      _ = ((n + 1 : ℕ) : ℝ) * klDiv p q := by
            rw [prodLaw_sum_eq_one hp_sum, hp_sum, one_mul, one_mul, ih]
            push_cast; ring

/-- Symmetric biased Bernoulli law `Ber(1/2 + δ)` on `Bool`. -/
noncomputable def bernoulliSym (δ : ℝ) : Bool → ℝ
  | true => 1 / 2 + δ
  | false => 1 / 2 - δ

theorem bernoulliSym_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (b : Bool) : 0 < bernoulliSym δ b := by
  have := abs_lt.mp hδ
  cases b <;> simp only [bernoulliSym] <;> linarith

theorem bernoulliSym_sum_eq_one (δ : ℝ) : ∑ b : Bool, bernoulliSym δ b = 1 := by
  simp [bernoulliSym]; ring

/-- **Symmetric Bernoulli KL divergence bound (`9.16`, [bubeck2012]).**
For `|δ| ≤ 1 / 4`, `KL(Ber(1/2 + δ) ‖ Ber(1/2 - δ)) = 2 δ log((1 + 2 δ) / (1 - 2 δ)) ≤ 16 δ²`.
This differs from [bubeck2012] by proving the explicit elementary bound via `log t ≤ t - 1`. -/
@[main_result, cite bubeck2012 "Bernoulli KL divergence quadratic upper bound"
  (relation := adapted)]
theorem kl_div_bernoulli_sym_bound {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    klDiv (bernoulliSym δ) (bernoulliSym (-δ)) =
      2 * δ * Real.log ((1 / 2 + δ) / (1 / 2 - δ)) ∧
    klDiv (bernoulliSym δ) (bernoulliSym (-δ)) ≤ 16 * δ ^ 2 := by
  have hab := abs_le.mp hδ
  have hp : 0 < 1 / 2 + δ := by linarith
  have hm : 0 < 1 / 2 - δ := by linarith
  have heq : klDiv (bernoulliSym δ) (bernoulliSym (-δ)) =
      2 * δ * Real.log ((1 / 2 + δ) / (1 / 2 - δ)) := by
    simp only [klDiv, Fintype.sum_bool, bernoulliSym]
    have hinv : Real.log ((1 / 2 - δ) / (1 / 2 + δ)) =
        -Real.log ((1 / 2 + δ) / (1 / 2 - δ)) := by
      rw [← Real.log_inv, inv_div]
    have hsimp : (1 / 2 - δ) / (1 / 2 - -δ) = (1 / 2 - δ) / (1 / 2 + δ) := by ring
    have hsimp2 : (1 / 2 + δ) / (1 / 2 + -δ) = (1 / 2 + δ) / (1 / 2 - δ) := by ring
    rw [hsimp, hsimp2, hinv]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hm hp)
  have hinv : Real.log ((1 / 2 - δ) / (1 / 2 + δ)) = -Real.log ((1 / 2 + δ) / (1 / 2 - δ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at h2
  have hsub1 : (1 / 2 + δ) / (1 / 2 - δ) - 1 = 2 * δ / (1 / 2 - δ) := by
    rw [div_sub_one hm.ne']; ring
  have hsub2 : (1 / 2 - δ) / (1 / 2 + δ) - 1 = -(2 * δ) / (1 / 2 + δ) := by
    rw [div_sub_one hp.ne']; ring
  rw [hsub1] at h1; rw [hsub2] at h2
  rcases le_total 0 δ with hδ0 | hδ0
  · have hfrac : 2 * δ / (1 / 2 - δ) ≤ 8 * δ := by
      rw [div_le_iff₀ hm]; nlinarith
    calc 2 * δ * Real.log ((1 / 2 + δ) / (1 / 2 - δ))
        ≤ 2 * δ * (8 * δ) := mul_le_mul_of_nonneg_left (h1.trans hfrac) (by linarith)
      _ = 16 * δ ^ 2 := by ring
  · have hfrac : -(2 * δ) / (1 / 2 + δ) ≤ -8 * δ := by
      rw [div_le_iff₀ hp]; nlinarith
    have hlo : 8 * δ ≤ Real.log ((1 / 2 + δ) / (1 / 2 - δ)) := by linarith
    calc 2 * δ * Real.log ((1 / 2 + δ) / (1 / 2 - δ))
        ≤ 2 * δ * (8 * δ) := mul_le_mul_of_nonpos_left hlo (by linarith)
      _ = 16 * δ ^ 2 := by ring

/-- **Le Cam two-point hypothesis testing inequality on finite spaces:**
for any two probability vectors `p, q` and any test `T : A → Bool`,
`(∑ a with T a = false, p a) + (∑ a with T a = true, q a) ≥ 1 - TV(p, q)`. -/
theorem le_cam_two_point_tv {A : Type*} [Fintype A] {p q : A → ℝ}
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ a, q a = 1) (T : A → Bool) :
    1 - tvDist p q ≤ (∑ a with T a = false, p a) + (∑ a with T a = true, q a) := by
  have hp_split : (∑ a with T a = false, p a) + (∑ a with T a = true, p a) = 1 := by
    rw [← hp_sum]
    simpa only [sum_filter_add_sum_filter_not, Bool.not_eq_false] using
      (sum_filter_add_sum_filter_not (s := univ) (p := fun a ↦ T a = false) p)
  have hdiff : (∑ a with T a = true, (p a - q a)) ≤ tvDist p q := by
    have hmap := tvDist_map_le T p q
    simp only [tvDist, Fintype.sum_bool] at hmap
    have h1 : ∑ a with T a = true, (p a - q a) =
        (∑ a with T a = true, p a) - (∑ a with T a = true, q a) := sum_sub_distrib _ _
    have h2 : ∑ a with T a = false, (p a - q a) =
        -((∑ a with T a = true, p a) - (∑ a with T a = true, q a)) := by
      have htot : (∑ a with T a = false, (p a - q a)) +
          (∑ a with T a = true, (p a - q a)) = 0 := by
        rw [show (∑ a with T a = false, (p a - q a)) + (∑ a with T a = true, (p a - q a)) =
          ∑ a, (p a - q a) by
            simpa only [Bool.not_eq_false] using
              sum_filter_add_sum_filter_not (s := univ) (p := fun a ↦ T a = false)
                (fun a ↦ p a - q a)]
        rw [sum_sub_distrib, hp_sum, hq_sum, sub_self]
      linarith
    have habs : |(∑ a with T a = true, p a) - (∑ a with T a = true, q a)| ≤ tvDist p q := by
      have hsub1 : (∑ a with T a = true, p a) - (∑ a with T a = true, q a) =
          ∑ a with T a = true, p a - ∑ a with T a = true, q a := rfl
      have hsub2 : (∑ a with T a = false, p a) - (∑ a with T a = false, q a) =
          -((∑ a with T a = true, p a) - (∑ a with T a = true, q a)) := by
        rw [← sum_sub_distrib, h2]
      rw [hsub2, abs_neg] at hmap
      unfold tvDist
      linarith
    exact (le_abs_self _).trans (by rwa [h1])
  linarith [sum_sub_distrib (s := univ.filter fun a ↦ T a = true) p q]

/-- **Le Cam `Ω(1 / n)` mean-estimation minimax lower bound (`9.16`, [bubeck2012]).**
For any `n ≥ 1` and any estimator `est : (Fin n → Bool) → ℝ` of a Bernoulli mean from `n`
i.i.d. samples, the worst-case MSE over the two hypotheses `Ber(1/2 ± δ)` with
`δ = 1 / (8 * √n)` is at least `1 / (512 * n)`. This differs from [bubeck2012] by proving
the fully explicit finite-sample constant from `klDiv_prodLaw` and Pinsker's inequality. -/
@[main_result, cite bubeck2012 "Le Cam two-point mean estimation lower bound"
  (relation := adapted)]
theorem comm_mean_estimation_le_cam_lower_bound {n : ℕ} (hn : 0 < n)
    (est : (Fin n → Bool) → ℝ) :
    let δ : ℝ := 1 / (8 * Real.sqrt n)
    let p := prodLaw (n := n) (bernoulliSym δ)
    let q := prodLaw (n := n) (bernoulliSym (-δ))
    1 / (512 * (n : ℝ)) ≤
      max (∑ x : Fin n → Bool, p x * (est x - δ) ^ 2)
          (∑ x : Fin n → Bool, q x * (est x + δ) ^ 2) := by
  intro δ p q
  have hsn : 1 ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.one_le_sqrt.mpr this
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : |δ| ≤ 1 / 4 := by
    rw [abs_of_pos hδ_pos]
    have : (4 : ℝ) ≤ 8 * Real.sqrt n := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
  have hδ_lt : |δ| < 1 / 2 := lt_of_le_of_lt hδ_le (by norm_num)
  have hp_pos : ∀ x, 0 < p x := prodLaw_pos (bernoulliSym_pos hδ_lt)
  have hq_pos : ∀ x, 0 < q x := prodLaw_pos (bernoulliSym_pos (by rwa [abs_neg]))
  have hp_sum : ∑ x, p x = 1 := prodLaw_sum_eq_one (bernoulliSym_sum_eq_one δ)
  have hq_sum : ∑ x, q x = 1 := prodLaw_sum_eq_one (bernoulliSym_sum_eq_one (-δ))
  let T : (Fin n → Bool) → Bool := fun x ↦ decide (0 ≤ est x)
  have hlc := le_cam_two_point_tv hp_sum hq_sum T
  have hkl : klDiv p q ≤ 1 / 4 := by
    rw [klDiv_prodLaw (bernoulliSym_pos hδ_lt) (bernoulliSym_sum_eq_one δ)
      (bernoulliSym_pos (by rwa [abs_neg]))]
    have h1 := (kl_div_bernoulli_sym_bound hδ_le).2
    have hsq : δ ^ 2 = 1 / (64 * (n : ℝ)) := by
      simp only [δ, div_pow, one_pow, mul_pow]
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    calc (n : ℝ) * klDiv (bernoulliSym δ) (bernoulliSym (-δ))
        ≤ (n : ℝ) * (16 * δ ^ 2) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ = 1 / 4 := by rw [hsq]; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
  have htv : tvDist p q ≤ 1 / 2 := by
    have hpin := tvDist_sq_le_half_klDiv hp_pos hp_sum hq_pos hq_sum
    have : tvDist p q ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [tvDist_nonneg p q]
  have hmarkov_p : δ ^ 2 * (∑ x with T x = false, p x) ≤ ∑ x, p x * (est x - δ) ^ 2 := by
    calc δ ^ 2 * (∑ x with T x = false, p x)
        = ∑ x with T x = false, p x * δ ^ 2 := by rw [mul_sum]; congr 1; ext x; ring
      _ ≤ ∑ x with T x = false, p x * (est x - δ) ^ 2 := by
          refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hp_pos x).le
          have hlt : est x < 0 := by
            simp only [mem_filter, mem_univ, true_and, T, decide_eq_false_iff_not, not_le] at hx
            exact hx
          nlinarith
      _ ≤ ∑ x, p x * (est x - δ) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hp_pos x).le (sq_nonneg _)
  have hmarkov_q : δ ^ 2 * (∑ x with T x = true, q x) ≤ ∑ x, q x * (est x + δ) ^ 2 := by
    calc δ ^ 2 * (∑ x with T x = true, q x)
        = ∑ x with T x = true, q x * δ ^ 2 := by rw [mul_sum]; congr 1; ext x; ring
      _ ≤ ∑ x with T x = true, q x * (est x + δ) ^ 2 := by
          refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hq_pos x).le
          have hge : 0 ≤ est x := by
            simp only [mem_filter, mem_univ, true_and, T, decide_eq_true_eq] at hx
            exact hx
          nlinarith
      _ ≤ ∑ x, q x * (est x + δ) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hq_pos x).le (sq_nonneg _)
  have hsum_err : δ ^ 2 / 2 ≤
      (∑ x, p x * (est x - δ) ^ 2) + (∑ x, q x * (est x + δ) ^ 2) := by
    have : 1 / 2 ≤ (∑ x with T x = false, p x) + (∑ x with T x = true, q x) := by linarith
    nlinarith [sq_nonneg δ]
  have hsq : δ ^ 2 = 1 / (64 * (n : ℝ)) := by
    simp only [δ, div_pow, one_pow, mul_pow]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hlb : 1 / (512 * (n : ℝ)) ≤ δ ^ 2 / 4 := by
    rw [hsq]; field_simp [show (n : ℝ) ≠ 0 by positivity]; norm_num
  have hmax : (∑ x, p x * (est x - δ) ^ 2) + (∑ x, q x * (est x + δ) ^ 2) ≤
      2 * max (∑ x, p x * (est x - δ) ^ 2) (∑ x, q x * (est x + δ) ^ 2) := by
    linarith [le_max_left (∑ x, p x * (est x - δ) ^ 2) (∑ x, q x * (est x + δ) ^ 2),
      le_max_right (∑ x, p x * (est x - δ) ^ 2) (∑ x, q x * (est x + δ) ^ 2)]
  linarith

end InformationTheory

end OptimizationDynamics.LowerBound
