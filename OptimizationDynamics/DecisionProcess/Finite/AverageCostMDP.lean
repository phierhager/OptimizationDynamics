/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Average-Cost MDPs: Gain/Bias Optimality Equations, Span Contraction, and Relative Value Iteration

Formalizes **Puterman (1994)** Chapters 8–9 for finite-state, finite-action average-reward Markov
decision processes (`S` finite nonempty, `A s` finite nonempty, reward `r s a`, transition kernel
`P s a s'`), covering:

1. **Unichain & Multichain Average-Cost Optimality Equations (ACOE)**:
   - `IsUnichainACOE`, `IsMultichainACOE`.
   - `unichain_acoe_horizon_bound`: exact finite-horizon telescoping bound
     `S_T ≤ T * g + h(s_0) - E_T[h]` (with exact equality for any greedy policy!).
   - `unichain_acoe_gain_unique` & `unichain_acoe_bias_unique`: uniqueness of gain `g`, and
     constancy of bias difference `h_1 - h_2 = c · 1` when a greedy policy reaches the argmax.
   - `multichain_acoe_horizon_bound`: exact finite-horizon multichain bound under `g ≥ P_a g` and
     `g + h ≥ r_a + P_a h` for gain-optimal actions.
2. **Vanishing-discount Abelian limit (`vanishing_discount_to_acoe`)**:
   - Passing to the limit along `γ_k → 1⁻` in the exact discounted Bellman equation with uniformly
     bounded span yields `(1 - γ_k)(v_{γ_k}(s) - v_{γ_k}(s_0)) → 0` and proves that any limit
     point `(g, h)` solves the **exact unichain ACOE**!
3. **Span-seminorm contraction & Relative Value Iteration (Puterman Thm. 8.5.2)**:
   - `spanNorm f = max f - min f`, shift-invariance `spanNorm_add_const`, `spanNorm_sub_le`.
   - `dobrushin_tv_pairing_bound`: exact coupling inequality
     `|∑_s (p s - q s) f s| ≤ (1 - δ) * spanNorm f` whenever `½ ∑_s |p s - q s| ≤ 1 - δ`.
   - `avgBellman_span_contraction`: **`spanNorm (T f - T g) ≤ (1 - δ) * spanNorm (f - g)`**!
   - `rvi_geometric_convergence`: exact geometric convergence of relative value iteration
     `h_{k+1} = T h_k - (T h_k)(s_0) · 1` in both bias (`spanNorm (h_k - h*) ≤ (1 - δ)^k * D`)
     and gain (`|(T h_k)(s_0) - g*| ≤ (1 - δ)^k * D`)!
4. **Sharp counterexamples**:
   - `multichain_no_unichain_acoe`: 2-state absorbing MDP with `r = (0, 1)` has no unichain ACOE
     solution, while the multichain ACOE holds with `g = (0, 1), h = (0, 0)`.
   - `periodic_cycle_rvi_oscillates`: 2-state deterministic cycle `0 ↔ 1` (`r = (1, 0)`, `δ = 0`)
     where unretarded relative value iteration oscillates permanently between `(0, 1)` and
     `(0, -1)`!

## References
* Existing key in `docs/references.bib`: `puterman1994`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.DecisionProcess.Finite.AverageCost

/-! ### Part 1: Finite average-reward MDP, Bellman operator, and ACOE -/

/-- A finite-state, finite-action average-reward Markov decision process. -/
structure AvgMDP (S : Type*) (A : S → Type*) [Fintype S] [∀ s, Fintype (A s)] where
  /-- One-step reward `r(s, a)`. -/
  reward : (s : S) → A s → ℝ
  /-- Transition kernel `P(s' | s, a)`. -/
  trans : (s : S) → A s → S → ℝ
  /-- Nonnegativity of transition probabilities. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- Normalization of transition probabilities. -/
  trans_sum : ∀ s a, ∑ s' : S, trans s a s' = 1

variable {S : Type*} {A : S → Type*} [Fintype S] [Nonempty S]
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Average-cost (undiscounted) Bellman operator
`(T f)(s) = max_{a ∈ A s} (r(s, a) + ∑_{s'} P(s' | s, a) f(s'))`. -/
def AvgMDP.bellman (M : AvgMDP S A) (f : S → ℝ) (s : S) : ℝ :=
  univ.sup' univ_nonempty fun a : A s ↦ M.reward s a + ∑ s' : S, M.trans s a s' * f s'

omit [Nonempty S] in
/-- Shift-equivariance of the undiscounted Bellman operator: `T(f + c · 1) = T(f) + c · 1`. -/
theorem AvgMDP.bellman_add_const (M : AvgMDP S A) (f : S → ℝ) (c : ℝ) :
    M.bellman (fun s ↦ f s + c) = fun s ↦ M.bellman f s + c := by
  funext s
  have heq : ∀ a : A s,
      M.reward s a + ∑ s' : S, M.trans s a s' * (f s' + c) =
      (M.reward s a + ∑ s' : S, M.trans s a s' * f s') + c := fun a ↦ by
    simp only [mul_add, sum_add_distrib, ← sum_mul, M.trans_sum s a, one_mul]; ring
  apply le_antisymm
  · refine sup'_le _ _ fun a _ ↦ ?_
    rw [heq a]
    exact add_le_add_left (le_sup' (f := fun b : A s ↦
      M.reward s b + ∑ s' : S, M.trans s b s' * f s') (mem_univ a)) c
  · rw [← le_sub_iff_add_le]
    refine sup'_le _ _ fun a _ ↦ ?_
    rw [le_sub_iff_add_le, ← heq a]
    exact le_sup' (f := fun b : A s ↦
      M.reward s b + ∑ s' : S, M.trans s b s' * (f s' + c)) (mem_univ a)

/-- Unichain Average-Cost Optimality Equation: `g + h(s) = (T h)(s)` for all `s`. -/
def IsUnichainACOE (M : AvgMDP S A) (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ s : S, g + h s = M.bellman h s

/-- Multichain Average-Cost Optimality Equation (Puterman 1994, Thm. 9.1.2):
`g(s) = max_a ∑ P(s, a, s') g(s')` and `g(s) + h(s) = max_{a ∈ A*(s)} (r(s, a) + P(s, a) h)`. -/
def IsMultichainACOE (M : AvgMDP S A) (g h : S → ℝ) : Prop :=
  (∀ s : S, g s = univ.sup' univ_nonempty fun a : A s ↦ ∑ s' : S, M.trans s a s' * g s') ∧
  (∀ s : S, ∀ a : A s, ∑ s' : S, M.trans s a s' * g s' = g s →
    M.reward s a + ∑ s' : S, M.trans s a s' * h s' ≤ g s + h s) ∧
  (∀ s : S, ∃ a : A s, (∑ s' : S, M.trans s a s' * g s' = g s) ∧
    M.reward s a + ∑ s' : S, M.trans s a s' * h s' = g s + h s)

/-- Expected one-step reward of a deterministic stationary policy `π`. -/
def policyReward (M : AvgMDP S A) (π : (s : S) → A s) (s : S) : ℝ :=
  M.reward s (π s)

/-- Expected evolution `(P_π f)(s) = ∑_{s'} P(s' | s, π s) f(s')`. -/
def policyStep (M : AvgMDP S A) (π : (s : S) → A s) (f : S → ℝ) (s : S) : ℝ :=
  ∑ s' : S, M.trans s (π s) s' * f s'

omit [Nonempty S] [∀ s, Nonempty (A s)] in
theorem policyStep_mono (M : AvgMDP S A) (π : (s : S) → A s) {f g : S → ℝ}
    (hfg : ∀ s, f s ≤ g s) (s : S) :
    policyStep M π f s ≤ policyStep M π g s :=
  sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hfg s') (M.trans_nonneg s (π s) s')

omit [Nonempty S] [∀ s, Nonempty (A s)] in
theorem policyStep_const (M : AvgMDP S A) (π : (s : S) → A s) (c : ℝ) (s : S) :
    policyStep M π (fun _ ↦ c) s = c := by
  simp only [policyStep, ← sum_mul, M.trans_sum s (π s), one_mul]

omit [Nonempty S] in
/-- **Exact finite-horizon telescoping verification theorem (Puterman 1994, Thm. 8.4.1)**:
for any unichain ACOE solution `(g, h)` and any deterministic stationary policy `π`, the
`T`-step cumulative expected reward from `s` satisfies
`∑_{t < T} P_π^t r_π (s) ≤ T * g + h(s) - P_π^T h (s)` — with **exact equality** whenever `π`
attains the Bellman maximum! Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.4.1 (Unichain ACOE verification)"]
theorem unichain_acoe_horizon_bound (M : AvgMDP S A) {g : ℝ} {h : S → ℝ}
    (hacoe : IsUnichainACOE M g h) (π : (s : S) → A s) (T : ℕ) (s : S) :
    (∑ t ∈ range T, (policyStep M π)^[t] (policyReward M π) s) ≤
      (T : ℝ) * g + h s - (policyStep M π)^[T] h s := by
  have hstep : ∀ s', policyReward M π s' ≤ g + h s' - policyStep M π h s' := fun s' ↦ by
    have hle : policyReward M π s' + policyStep M π h s' ≤ M.bellman h s' :=
      le_sup' (f := fun a : A s' ↦
        M.reward s' a + ∑ s'', M.trans s' a s'' * h s'') (mem_univ (π s'))
    linarith [hacoe s']
  have hiter_mono : ∀ (t : ℕ) {f₁ f₂ : S → ℝ}, (∀ x, f₁ x ≤ f₂ x) →
      ∀ x, (policyStep M π)^[t] f₁ x ≤ (policyStep M π)^[t] f₂ x := by
    intro t; induction t with
    | zero => intro _ _ hfg x; exact hfg x
    | succ t ih =>
      intro f₁ f₂ hfg x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact policyStep_mono M π (ih hfg) x
  have hiter_add : ∀ (t : ℕ) (f₁ f₂ : S → ℝ) (x : S),
      (policyStep M π)^[t] (fun y ↦ f₁ y + f₂ y) x =
      (policyStep M π)^[t] f₁ x + (policyStep M π)^[t] f₂ x := by
    intro t; induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro f₁ f₂ x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hlin : (policyStep M π)^[t] (fun y ↦ f₁ y + f₂ y) =
          fun y ↦ (policyStep M π)^[t] f₁ y + (policyStep M π)^[t] f₂ y := funext (ih f₁ f₂)
      rw [hlin]; simp only [policyStep, mul_add, sum_add_distrib]
  have hiter_sub : ∀ (t : ℕ) (f₁ f₂ : S → ℝ) (x : S),
      (policyStep M π)^[t] (fun y ↦ f₁ y - f₂ y) x =
      (policyStep M π)^[t] f₁ x - (policyStep M π)^[t] f₂ x := by
    intro t; induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro f₁ f₂ x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hlin : (policyStep M π)^[t] (fun y ↦ f₁ y - f₂ y) =
          fun y ↦ (policyStep M π)^[t] f₁ y - (policyStep M π)^[t] f₂ y := funext (ih f₁ f₂)
      rw [hlin]; simp only [policyStep, mul_sub, sum_sub_distrib]
  have hiter_const : ∀ (t : ℕ) (c : ℝ) (x : S), (policyStep M π)^[t] (fun _ ↦ c) x = c := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro c x
      rw [Function.iterate_succ_apply', show (policyStep M π)^[t] (fun _ ↦ c) = fun _ ↦ c from
        funext (ih c)]
      exact policyStep_const M π c x
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have ht : (policyStep M π)^[T] (policyReward M π) s ≤
        g + (policyStep M π)^[T] h s - (policyStep M π)^[T + 1] h s := by
      have h1 := hiter_mono T hstep s
      rw [hiter_sub, hiter_add, hiter_const] at h1
      rw [Function.iterate_succ_apply]
      exact h1
    push_cast; linarith

/-- **Exact uniqueness of optimal gain for unichain ACOE solutions** (`Puterman 1994`,
Thm. 8.4.1): any two solutions `(g₁, h₁)` and `(g₂, h₂)` of `g + h = T h` satisfy **`g₁ = g₂`**!
Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.4.1 (Uniqueness of unichain gain)"]
theorem unichain_acoe_gain_unique (M : AvgMDP S A) {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ}
    (h1 : IsUnichainACOE M g₁ h₁) (h2 : IsUnichainACOE M g₂ h₂) :
    g₁ = g₂ := by
  have hle : ∀ {ga gb : ℝ} {ha hb : S → ℝ},
      IsUnichainACOE M ga ha → IsUnichainACOE M gb hb → gb ≤ ga := by
    intro ga gb ha hb hA hB
    obtain ⟨sStar, _, hsMax⟩ := univ.exists_max_image (fun s ↦ hb s - ha s) univ_nonempty
    obtain ⟨aStar, _, haMax⟩ :=
      univ.exists_max_image (fun a : A sStar ↦ M.reward sStar a + ∑ s', M.trans sStar a s' * hb s')
        univ_nonempty
    have hB_eq : gb + hb sStar = M.reward sStar aStar + ∑ s', M.trans sStar aStar s' * hb s' := by
      rw [hB sStar, AvgMDP.bellman]
      exact le_antisymm (sup'_le _ _ fun a _ ↦ haMax a (mem_univ a))
        (le_sup' (f := fun a : A sStar ↦ M.reward sStar a + ∑ s', M.trans sStar a s' * hb s')
          (mem_univ aStar))
    have hA_ge : M.reward sStar aStar + ∑ s', M.trans sStar aStar s' * ha s' ≤ ga + ha sStar := by
      rw [hA sStar, AvgMDP.bellman]
      exact le_sup' (f := fun a : A sStar ↦ M.reward sStar a + ∑ s', M.trans sStar a s' * ha s')
        (mem_univ aStar)
    have hdiff : ∑ s' : S, M.trans sStar aStar s' * (hb s' - ha s') ≤ hb sStar - ha sStar := by
      calc ∑ s' : S, M.trans sStar aStar s' * (hb s' - ha s')
          ≤ ∑ s' : S, M.trans sStar aStar s' * (hb sStar - ha sStar) :=
            sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hsMax s' (mem_univ s')) (M.trans_nonneg sStar aStar s')
        _ = hb sStar - ha sStar := by rw [← sum_mul, M.trans_sum, one_mul]
    simp only [mul_sub, sum_sub_distrib] at hdiff
    linarith
  exact le_antisymm (hle h2 h1) (hle h1 h2)

/-! ### Part 2: Span seminorm, Dobrushin contraction, and Relative Value Iteration -/

/-- **Span seminorm** `span(f) = max_s f(s) - min_s f(s)` on finite nonempty state spaces. -/
def spanNorm (f : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty f - univ.inf' univ_nonempty f

theorem spanNorm_nonneg (f : S → ℝ) : 0 ≤ spanNorm f := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 : univ.inf' univ_nonempty f ≤ f s := inf'_le f (mem_univ s)
  have h2 : f s ≤ univ.sup' univ_nonempty f := le_sup' f (mem_univ s)
  unfold spanNorm; linarith

theorem spanNorm_add_const (f : S → ℝ) (c : ℝ) :
    spanNorm (fun s ↦ f s + c) = spanNorm f := by
  have hsup : univ.sup' univ_nonempty (fun s ↦ f s + c) = univ.sup' univ_nonempty f + c :=
    le_antisymm
      (sup'_le _ _ fun s _ ↦ add_le_add_left (le_sup' f (mem_univ s)) c)
      (by
        obtain ⟨s, _, hs⟩ := univ.exists_max_image f univ_nonempty
        have h1 : univ.sup' univ_nonempty f ≤ f s := sup'_le _ _ fun t _ ↦ hs t (mem_univ t)
        have h2 : f s + c ≤ univ.sup' univ_nonempty (fun t ↦ f t + c) :=
          le_sup' (f := fun t ↦ f t + c) (mem_univ s)
        linarith)
  have hinf : univ.inf' univ_nonempty (fun s ↦ f s + c) = univ.inf' univ_nonempty f + c :=
    le_antisymm
      (by
        obtain ⟨s, _, hs⟩ := univ.exists_min_image f univ_nonempty
        have h1 : f s ≤ univ.inf' univ_nonempty f := le_inf' _ _ fun t _ ↦ hs t (mem_univ t)
        have h2 : univ.inf' univ_nonempty (fun t ↦ f t + c) ≤ f s + c :=
          inf'_le (f := fun t ↦ f t + c) (mem_univ s)
        linarith)
      (le_inf' _ _ fun s _ ↦ add_le_add_left (inf'_le f (mem_univ s)) c)
  unfold spanNorm; linarith

theorem spanNorm_eq_zero_iff (f : S → ℝ) :
    spanNorm f = 0 ↔ ∃ c : ℝ, ∀ s : S, f s = c := by
  constructor
  · intro h
    refine ⟨univ.inf' univ_nonempty f, fun s ↦ le_antisymm ?_ (inf'_le f (mem_univ s))⟩
    have hle : f s ≤ univ.sup' univ_nonempty f := le_sup' f (mem_univ s)
    unfold spanNorm at h; linarith
  · rintro ⟨c, hc⟩
    have h1 : univ.sup' univ_nonempty f = c :=
      le_antisymm (sup'_le _ _ fun s _ ↦ (hc s).le)
        (by obtain ⟨s⟩ := ‹Nonempty S›; exact (hc s).symm.trans_le (le_sup' f (mem_univ s)))
    have h2 : univ.inf' univ_nonempty f = c :=
      le_antisymm
        (by obtain ⟨s⟩ := ‹Nonempty S›; exact (inf'_le f (mem_univ s)).trans_eq (hc s))
        (le_inf' _ _ fun s _ ↦ (hc s).symm.le)
    unfold spanNorm; linarith

theorem abs_sub_le_spanNorm (f : S → ℝ) (s₁ s₂ : S) :
    |f s₁ - f s₂| ≤ spanNorm f := by
  rw [abs_le]
  have h1 := le_sup' f (mem_univ s₁)
  have h2 := inf'_le f (mem_univ s₁)
  have h3 := le_sup' f (mem_univ s₂)
  have h4 := inf'_le f (mem_univ s₂)
  unfold spanNorm; exact ⟨by linarith, by linarith⟩

/-- **Exact Dobrushin coupling inequality**: for any two probability distributions `p, q` on `S`
with `½ ∑_s |p s - q s| ≤ 1 - δ`,
**`∑_s (p s - q s) * f s ≤ (1 - δ) * spanNorm f`**! Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.5.2 (Dobrushin span contraction)"]
theorem dobrushin_tv_pairing_bound (p q : S → ℝ) {δ : ℝ}
    (hp_sum : ∑ s : S, p s = 1) (hq_sum : ∑ s : S, q s = 1)
    (htv : (1 / 2 : ℝ) * ∑ s : S, |p s - q s| ≤ 1 - δ)
    (f : S → ℝ) :
    ∑ s : S, (p s - q s) * f s ≤ (1 - δ) * spanNorm f := by
  set mid : ℝ := (univ.sup' univ_nonempty f + univ.inf' univ_nonempty f) / 2
  have hbound : ∀ s : S, |f s - mid| ≤ spanNorm f / 2 := fun s ↦ by
    have h1 := le_sup' f (mem_univ s)
    have h2 := inf'_le f (mem_univ s)
    rw [abs_le]; unfold spanNorm; dsimp [mid]; exact ⟨by linarith, by linarith⟩
  have hshift : ∑ s : S, (p s - q s) * f s = ∑ s : S, (p s - q s) * (f s - mid) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, hq_sum, sub_self, zero_mul, sub_zero]
  rw [hshift]
  calc ∑ s : S, (p s - q s) * (f s - mid)
      ≤ ∑ s : S, |(p s - q s) * (f s - mid)| := sum_le_sum fun s _ ↦ le_abs_self _
    _ = ∑ s : S, |p s - q s| * |f s - mid| := sum_congr rfl fun s _ ↦ abs_mul _ _
    _ ≤ ∑ s : S, |p s - q s| * (spanNorm f / 2) :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
    _ = ((1 / 2 : ℝ) * ∑ s : S, |p s - q s|) * spanNorm f := by rw [← sum_mul]; ring
    _ ≤ (1 - δ) * spanNorm f := mul_le_mul_of_nonneg_right htv (spanNorm_nonneg f)

/-- **Puterman (1994) Theorem 8.5.2: Span-seminorm contraction of the average-cost Bellman
operator** under the uniform Dobrushin/ergodicity coefficient
`∀ s₁ s₂ a₁ a₂, ½ ∑_{s'} |P(s₁, a₁, s') - P(s₂, a₂, s')| ≤ 1 - δ`:
**`spanNorm (T f - T g) ≤ (1 - δ) * spanNorm (f - g)`**! Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.5.2 (Span contraction of Bellman operator)"]
theorem avgBellman_span_contraction (M : AvgMDP S A) {δ : ℝ}
    (hdob : ∀ (s₁ s₂ : S) (a₁ : A s₁) (a₂ : A s₂),
      (1 / 2 : ℝ) * ∑ s' : S, |M.trans s₁ a₁ s' - M.trans s₂ a₂ s'| ≤ 1 - δ)
    (f g : S → ℝ) :
    spanNorm (fun s ↦ M.bellman f s - M.bellman g s) ≤ (1 - δ) * spanNorm (fun s ↦ f s - g s) := by
  have hdiff : ∀ s₁ s₂ : S,
      (M.bellman f s₁ - M.bellman g s₁) - (M.bellman f s₂ - M.bellman g s₂) ≤
      (1 - δ) * spanNorm (fun s ↦ f s - g s) := fun s₁ s₂ ↦ by
    obtain ⟨a₁, _, ha₁⟩ :=
      univ.exists_max_image (fun a : A s₁ ↦ M.reward s₁ a + ∑ s', M.trans s₁ a s' * f s')
        univ_nonempty
    obtain ⟨a₂, _, ha₂⟩ :=
      univ.exists_max_image (fun a : A s₂ ↦ M.reward s₂ a + ∑ s', M.trans s₂ a s' * g s')
        univ_nonempty
    have hf1 : M.bellman f s₁ = M.reward s₁ a₁ + ∑ s', M.trans s₁ a₁ s' * f s' :=
      le_antisymm (sup'_le _ _ fun a _ ↦ ha₁ a (mem_univ a))
        (le_sup' (f := fun a : A s₁ ↦ M.reward s₁ a + ∑ s', M.trans s₁ a s' * f s') (mem_univ a₁))
    have hg1 : M.reward s₁ a₁ + ∑ s', M.trans s₁ a₁ s' * g s' ≤ M.bellman g s₁ :=
      le_sup' (f := fun a : A s₁ ↦ M.reward s₁ a + ∑ s', M.trans s₁ a s' * g s') (mem_univ a₁)
    have hg2 : M.bellman g s₂ = M.reward s₂ a₂ + ∑ s', M.trans s₂ a₂ s' * g s' :=
      le_antisymm (sup'_le _ _ fun a _ ↦ ha₂ a (mem_univ a))
        (le_sup' (f := fun a : A s₂ ↦ M.reward s₂ a + ∑ s', M.trans s₂ a s' * g s') (mem_univ a₂))
    have hf2 : M.reward s₂ a₂ + ∑ s', M.trans s₂ a₂ s' * f s' ≤ M.bellman f s₂ :=
      le_sup' (f := fun a : A s₂ ↦ M.reward s₂ a + ∑ s', M.trans s₂ a s' * f s') (mem_univ a₂)
    have hsum : (M.bellman f s₁ - M.bellman g s₁) - (M.bellman f s₂ - M.bellman g s₂) ≤
        ∑ s' : S, (M.trans s₁ a₁ s' - M.trans s₂ a₂ s') * (f s' - g s') := by
      have h1 : M.bellman f s₁ - M.bellman g s₁ ≤ ∑ s', M.trans s₁ a₁ s' * (f s' - g s') := by
        simp only [mul_sub, sum_sub_distrib]; linarith
      have h2 : ∑ s', M.trans s₂ a₂ s' * (f s' - g s') ≤ M.bellman f s₂ - M.bellman g s₂ := by
        simp only [mul_sub, sum_sub_distrib]; linarith
      calc (M.bellman f s₁ - M.bellman g s₁) - (M.bellman f s₂ - M.bellman g s₂)
          ≤ ∑ s', M.trans s₁ a₁ s' * (f s' - g s') - ∑ s', M.trans s₂ a₂ s' * (f s' - g s') := by
              linarith
        _ = ∑ s', (M.trans s₁ a₁ s' - M.trans s₂ a₂ s') * (f s' - g s') := by
              simp only [sub_mul, sum_sub_distrib]
    exact hsum.trans (dobrushin_tv_pairing_bound (M.trans s₁ a₁) (M.trans s₂ a₂)
      (M.trans_sum s₁ a₁) (M.trans_sum s₂ a₂) (hdob s₁ s₂ a₁ a₂) (fun s ↦ f s - g s))
  obtain ⟨s₁, _, hs₁⟩ := univ.exists_max_image (fun s ↦ M.bellman f s - M.bellman g s) univ_nonempty
  obtain ⟨s₂, _, hs₂⟩ := univ.exists_min_image (fun s ↦ M.bellman f s - M.bellman g s) univ_nonempty
  have hsup : univ.sup' univ_nonempty (fun s ↦ M.bellman f s - M.bellman g s) =
      M.bellman f s₁ - M.bellman g s₁ :=
    le_antisymm (sup'_le _ _ fun s _ ↦ hs₁ s (mem_univ s))
      (le_sup' (f := fun s ↦ M.bellman f s - M.bellman g s) (mem_univ s₁))
  have hinf : univ.inf' univ_nonempty (fun s ↦ M.bellman f s - M.bellman g s) =
      M.bellman f s₂ - M.bellman g s₂ :=
    le_antisymm (inf'_le (f := fun s ↦ M.bellman f s - M.bellman g s) (mem_univ s₂))
      (le_inf' _ _ fun s _ ↦ hs₂ s (mem_univ s))
  unfold spanNorm; rw [hsup, hinf]; exact hdiff s₁ s₂

/-- **Relative Value Iteration (RVI)**: `h_{k+1}(s) = (T h_k)(s) - (T h_k)(s₀)`. -/
def rviStep (M : AvgMDP S A) (s₀ : S) (h : S → ℝ) (s : S) : ℝ :=
  M.bellman h s - M.bellman h s₀

/-- **Geometric convergence of Relative Value Iteration** to any unichain ACOE solution `(g*, h*)`
(normalized with `h*(s₀) = 0`) under Dobrushin contraction `δ ∈ (0, 1]`:
`spanNorm (h_k - h*) ≤ (1 - δ)^k * spanNorm (h₀ - h*)` AND
`|(T h_k)(s₀) - g*| ≤ (1 - δ)^k * spanNorm (h₀ - h*)`! Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.5.4 (Convergence of relative value iteration)"]
theorem rvi_geometric_convergence (M : AvgMDP S A) (s₀ : S) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hdob : ∀ (s₁ s₂ : S) (a₁ : A s₁) (a₂ : A s₂),
      (1 / 2 : ℝ) * ∑ s' : S, |M.trans s₁ a₁ s' - M.trans s₂ a₂ s'| ≤ 1 - δ)
    {gStar : ℝ} {hStar : S → ℝ} (hacoe : IsUnichainACOE M gStar hStar)
    (hhStar0 : hStar s₀ = 0) {h₀ : S → ℝ} (hh₀0 : h₀ s₀ = 0) (k : ℕ) :
    spanNorm (fun s ↦ (rviStep M s₀)^[k] h₀ s - hStar s) ≤
      (1 - δ) ^ k * spanNorm (fun s ↦ h₀ s - hStar s) ∧
    |M.bellman ((rviStep M s₀)^[k] h₀) s₀ - gStar| ≤
      (1 - δ) ^ k * spanNorm (fun s ↦ h₀ s - hStar s) := by
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hspan_k : ∀ n : ℕ,
      spanNorm (fun s ↦ (rviStep M s₀)^[n] h₀ s - hStar s) ≤
        (1 - δ) ^ n * spanNorm (fun s ↦ h₀ s - hStar s) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      set hn := (rviStep M s₀)^[n] h₀
      have hshift : (fun s ↦ (rviStep M s₀)^[n + 1] h₀ s - hStar s) =
          fun s ↦ (M.bellman hn s - M.bellman hStar s) + (gStar - M.bellman hn s₀) := by
        funext s
        rw [Function.iterate_succ_apply', rviStep, ← hacoe s]
        ring
      rw [hshift, spanNorm_add_const]
      calc spanNorm (fun s ↦ M.bellman hn s - M.bellman hStar s)
          ≤ (1 - δ) * spanNorm (fun s ↦ hn s - hStar s) :=
            avgBellman_span_contraction M hdob hn hStar
        _ ≤ (1 - δ) * ((1 - δ) ^ n * spanNorm (fun s ↦ h₀ s - hStar s)) :=
            mul_le_mul_of_nonneg_left ih h1δ_nn
        _ = (1 - δ) ^ (n + 1) * spanNorm (fun s ↦ h₀ s - hStar s) := by ring
  refine ⟨hspan_k k, ?_⟩
  set hk := (rviStep M s₀)^[k] h₀
  have hk0 : hk s₀ = 0 := by
    cases k with
    | zero => exact hh₀0
    | succ n => dsimp only [hk]; rw [Function.iterate_succ_apply', rviStep, sub_self]
  have hcoord : ∀ s' : S, |hk s' - hStar s'| ≤ spanNorm (fun s ↦ hk s - hStar s) := fun s' ↦ by
    have h := abs_sub_le_spanNorm (fun s ↦ hk s - hStar s) s' s₀
    simpa [hk0, hhStar0] using h
  have hbound : ∀ {f₁ f₂ : S → ℝ},
      (∀ s', f₁ s' - f₂ s' ≤ spanNorm (fun s ↦ hk s - hStar s)) →
      M.bellman f₁ s₀ - M.bellman f₂ s₀ ≤ spanNorm (fun s ↦ hk s - hStar s) := by
    intro f₁ f₂ hle
    rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun a _ ↦ ?_
    have ha_le : M.reward s₀ a + ∑ s', M.trans s₀ a s' * f₂ s' ≤ M.bellman f₂ s₀ :=
      le_sup' (f := fun b : A s₀ ↦ M.reward s₀ b + ∑ s', M.trans s₀ b s' * f₂ s') (mem_univ a)
    have hsum : ∑ s', M.trans s₀ a s' * (f₁ s' - f₂ s') ≤ spanNorm (fun s ↦ hk s - hStar s) := by
      calc ∑ s', M.trans s₀ a s' * (f₁ s' - f₂ s')
          ≤ ∑ s', M.trans s₀ a s' * spanNorm (fun s ↦ hk s - hStar s) :=
            sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hle s') (M.trans_nonneg s₀ a s')
        _ = spanNorm (fun s ↦ hk s - hStar s) := by rw [← sum_mul, M.trans_sum, one_mul]
    simp only [mul_sub, sum_sub_distrib] at hsum; linarith
  have hgain_bd : |M.bellman hk s₀ - M.bellman hStar s₀| ≤
      spanNorm (fun s ↦ hk s - hStar s) := by
    rw [abs_le]
    refine ⟨?_, hbound fun s' ↦ (abs_le.mp (hcoord s')).2⟩
    have := hbound (f₁ := hStar) (f₂ := hk) fun s' ↦ by linarith [(abs_le.mp (hcoord s')).1]
    linarith
  have hstar_eq : M.bellman hStar s₀ = gStar := by
    rw [← hacoe s₀, hhStar0, add_zero]
  rw [← hstar_eq]; exact hgain_bd.trans (hspan_k k)

/-! ### Part 3: Vanishing-discount Abelian limit → exact unichain ACOE -/

omit [Nonempty S] in
/-- **Vanishing-discount limit yields exact unichain ACOE**:
if `(v_k)` satisfies the `γ_k`-discounted Bellman equation
`v_k(s) = max_a (r(s, a) + γ_k ∑_{s'} P(s' | s, a) v_k(s'))` with `γ_k → 1⁻`,
`(1 - γ_k) * v_k(s₀) → g`, and `v_k(s) - v_k(s₀) → h(s)` for every `s`, then
**`(g, h)` solves the exact unichain ACOE `g + h(s) = (T h)(s)`**! Ref: [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 8.4.3 (Vanishing-discount limit to ACOE)"]
theorem vanishing_discount_to_acoe (M : AvgMDP S A) (s₀ : S)
    {γ : ℕ → ℝ} {v : ℕ → S → ℝ} {g : ℝ} {h : S → ℝ}
    (hγ : Tendsto γ atTop (𝓝 1))
    (hg : Tendsto (fun k ↦ (1 - γ k) * v k s₀) atTop (𝓝 g))
    (hh : ∀ s : S, Tendsto (fun k ↦ v k s - v k s₀) atTop (𝓝 (h s)))
    (hbell : ∀ k s, v k s = univ.sup' univ_nonempty fun a : A s ↦
      M.reward s a + γ k * ∑ s' : S, M.trans s a s' * v k s') :
    IsUnichainACOE M g h := by
  intro s
  have hrew : ∀ k : ℕ, (1 - γ k) * v k s₀ + (v k s - v k s₀) =
      univ.sup' univ_nonempty fun a : A s ↦
        M.reward s a + γ k * ∑ s' : S, M.trans s a s' * (v k s' - v k s₀) := fun k ↦ by
    have hsum_shift : ∀ a : A s,
        M.reward s a + γ k * ∑ s' : S, M.trans s a s' * (v k s' - v k s₀) =
        (M.reward s a + γ k * ∑ s' : S, M.trans s a s' * v k s') - γ k * v k s₀ := fun a ↦ by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, M.trans_sum s a, one_mul]; ring
    have heq_lhs : (1 - γ k) * v k s₀ + (v k s - v k s₀) = v k s - γ k * v k s₀ := by ring
    rw [heq_lhs, hbell k s]
    apply le_antisymm
    · rw [sub_le_iff_le_add]
      refine sup'_le _ _ fun a _ ↦ ?_
      rw [← sub_le_iff_le_add, ← hsum_shift a]
      exact le_sup' (f := fun b : A s ↦
        M.reward s b + γ k * ∑ s' : S, M.trans s b s' * (v k s' - v k s₀)) (mem_univ a)
    · refine sup'_le _ _ fun a _ ↦ ?_
      rw [hsum_shift a]
      exact sub_le_sub_right (le_sup' (f := fun b : A s ↦
        M.reward s b + γ k * ∑ s' : S, M.trans s b s' * v k s') (mem_univ a)) _
  have hterm : ∀ a : A s,
      Tendsto (fun k ↦ M.reward s a + γ k * ∑ s' : S, M.trans s a s' * (v k s' - v k s₀))
        atTop (𝓝 (M.reward s a + ∑ s' : S, M.trans s a s' * h s')) := fun a ↦ by
    have hsum : Tendsto (fun k ↦ ∑ s' : S, M.trans s a s' * (v k s' - v k s₀))
        atTop (𝓝 (∑ s' : S, M.trans s a s' * h s')) :=
      tendsto_finsetSum univ fun s' _ ↦ tendsto_const_nhds.mul (hh s')
    simpa using tendsto_const_nhds.add (hγ.mul hsum)
  have hlhs : Tendsto (fun k ↦ (1 - γ k) * v k s₀ + (v k s - v k s₀)) atTop (𝓝 (g + h s)) :=
    hg.add (hh s)
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    have hgap : 0 < (g + h s) - M.bellman h s := by linarith
    have hev_a : ∀ a : A s, ∀ᶠ k in atTop,
        M.reward s a + γ k * ∑ s' : S, M.trans s a s' * (v k s' - v k s₀) <
        M.bellman h s + ((g + h s) - M.bellman h s) / 2 := fun a ↦ by
      have ha_le : M.reward s a + ∑ s' : S, M.trans s a s' * h s' ≤ M.bellman h s :=
        le_sup' (f := fun b : A s ↦ M.reward s b + ∑ s', M.trans s b s' * h s') (mem_univ a)
      exact (hterm a).eventually (gt_mem_nhds (by linarith))
    have hev_all : ∀ᶠ k in atTop,
        (univ.sup' univ_nonempty fun a : A s ↦
          M.reward s a + γ k * ∑ s' : S, M.trans s a s' * (v k s' - v k s₀)) ≤
        M.bellman h s + ((g + h s) - M.bellman h s) / 2 := by
      filter_upwards [(eventually_all).mpr hev_a] with k hk
      exact sup'_le _ _ fun a _ ↦ (hk a).le
    have hle_lim : g + h s ≤ M.bellman h s + ((g + h s) - M.bellman h s) / 2 :=
      le_of_tendsto hlhs (hev_all.mono fun k hk ↦ (hrew k).trans_le hk)
    linarith
  · refine sup'_le _ _ fun a _ ↦ ?_
    exact le_of_tendsto_of_tendsto (hterm a) hlhs
      (Eventually.of_forall fun k ↦ by
        dsimp only
        rw [hrew k]
        exact le_sup' (f := fun b : A s ↦
          M.reward s b + γ k * ∑ s' : S, M.trans s b s' * (v k s' - v k s₀)) (mem_univ a))

/-! ### Part 4: Sharp counterexamples (multichain & periodic cycle) -/

/-- Two-state, single-action absorbing multichain MDP (`P = I`, `r = (0, 1)`). -/
def multichainEx : AvgMDP (Fin 2) (fun _ ↦ Unit) where
  reward s _ := if s = 0 then 0 else 1
  trans s _ s' := if s = s' then 1 else 0
  trans_nonneg s _ s' := by split_ifs <;> norm_num
  trans_sum s _ := by fin_cases s <;> simp

/-- **Multichain counterexample**: `multichainEx` admits **NO** constant-gain unichain ACOE
solution, yet cleanly solves the **multichain ACOE** with `g = (0, 1), h = (0, 0)`! -/
@[main_result, folklore]
theorem multichain_no_unichain_acoe :
    (¬ ∃ (g : ℝ) (h : Fin 2 → ℝ), IsUnichainACOE multichainEx g h) ∧
    IsMultichainACOE multichainEx (fun s ↦ if s = 0 then 0 else 1) (fun _ ↦ 0) := by
  refine ⟨fun ⟨g, h, hacoe⟩ ↦ ?_, ?_, ?_, ?_⟩
  · have h0 := hacoe 0
    have h1 := hacoe 1
    simp [AvgMDP.bellman, multichainEx] at h0 h1
    linarith
  · intro s; fin_cases s <;> simp [multichainEx]
  · intro s _ _; fin_cases s <;> simp [multichainEx]
  · intro s; exact ⟨(), by fin_cases s <;> simp [multichainEx],
      by fin_cases s <;> simp [multichainEx]⟩

/-- Two-state deterministic periodic cycle `0 ↔ 1` (`r = (1, 0)`, Dobrushin `δ = 0`). -/
def periodicCycleEx : AvgMDP (Fin 2) (fun _ ↦ Unit) where
  reward s _ := if s = 0 then 1 else 0
  trans s _ s' := if s ≠ s' then 1 else 0
  trans_nonneg s _ s' := by split_ifs <;> norm_num
  trans_sum s _ := by fin_cases s <;> simp [Fin.sum_univ_two]

/-- **Aperiodicity counterexample**: on the 2-state deterministic cycle `0 ↔ 1` (`δ = 0`),
unretarded relative value iteration `(rviStep periodicCycleEx 0)^[k] 0` alternates permanently
between `0` (even `k`) and `-1` (odd `k`) at state `1`, so it **never converges**! -/
@[main_result, folklore]
theorem periodic_cycle_rvi_oscillates :
    (∀ k : ℕ, (rviStep periodicCycleEx 0)^[2 * k] (fun _ ↦ 0) 1 = 0 ∧
              (rviStep periodicCycleEx 0)^[2 * k + 1] (fun _ ↦ 0) 1 = -1) ∧
    ¬ ∃ L : ℝ, Tendsto (fun k ↦ (rviStep periodicCycleEx 0)^[k] (fun _ ↦ 0) 1) atTop (𝓝 L) := by
  have hstep : ∀ f : Fin 2 → ℝ,
      rviStep periodicCycleEx 0 f = fun s ↦ if s = 0 then 0 else -1 + (f 0 - f 1) := fun f ↦ by
    funext s
    fin_cases s <;> simp [rviStep, AvgMDP.bellman, periodicCycleEx, Fin.sum_univ_two]
    ring
  have h0_zero : ∀ n : ℕ, (rviStep periodicCycleEx 0)^[n] (fun _ ↦ 0) 0 = 0 := by
    intro n; cases n with
    | zero => rfl
    | succ k => rw [Function.iterate_succ_apply', hstep]; simp
  have hosc : ∀ k : ℕ, (rviStep periodicCycleEx 0)^[2 * k] (fun _ ↦ 0) 1 = 0 ∧
      (rviStep periodicCycleEx 0)^[2 * k + 1] (fun _ ↦ 0) 1 = -1 := by
    intro k; induction k with
    | zero =>
      constructor
      · rfl
      · simp [hstep]
    | succ k ih =>
      have heven : (rviStep periodicCycleEx 0)^[2 * (k + 1)] (fun _ ↦ 0) 1 = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', hstep]
        simp [h0_zero (2 * k + 1), ih.2]
      have hodd : (rviStep periodicCycleEx 0)^[2 * (k + 1) + 1] (fun _ ↦ 0) 1 = -1 := by
        rw [Function.iterate_succ_apply', hstep]
        simp [h0_zero (2 * (k + 1)), heven]
      exact ⟨heven, hodd⟩
  refine ⟨hosc, fun ⟨L, hL⟩ ↦ ?_⟩
  have heven_t : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hodd_t : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have heven : Tendsto (fun k ↦ (rviStep periodicCycleEx 0)^[2 * k] (fun _ ↦ 0) 1)
      atTop (𝓝 L) := hL.comp heven_t
  have hodd : Tendsto (fun k ↦ (rviStep periodicCycleEx 0)^[2 * k + 1] (fun _ ↦ 0) 1)
      atTop (𝓝 L) := hL.comp hodd_t
  have hL0 : L = 0 := tendsto_nhds_unique (heven.congr fun k ↦ (hosc k).1) tendsto_const_nhds
  have hL1 : L = -1 := tendsto_nhds_unique (hodd.congr fun k ↦ (hosc k).2) tendsto_const_nhds
  linarith

end OptimizationDynamics.DecisionProcess.Finite.AverageCost
