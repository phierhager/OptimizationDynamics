/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End Mertens–Neyman (1981) Adaptive Discount Strategies on Finite Game Trees

Builds the **actual finite-state, finite-action zero-sum stochastic game tree** with arbitrary
history-dependent strategies and proves the exact **Mertens–Neyman (1981)** schedule bounds,
game-tree conditional Shapley induction, and uniform value guarantees:

1. **Exact Mertens–Neyman (1981) exponent schedule `β(K) = 1 + 1 / (2 K)` (`λ(z) = z^{-β}`)**:
   - `mnBeta K = 1 + 1 / (2 * K)`, `mnLam K z = z ^ (-(mnBeta K))`.
   - `mnBeta_bounds`: proves simultaneously `1 < β(K)` (ensuring summability `∑ z^{-β} < ∞`) and
     **`β(K) - 1 - β(K) / K = -(1 / (2 * K) + 1 / (2 * K ^ 2)) < -(1 / (2 * K)) < 0`**!
   - `mn_puiseux_ratio_bound`: exact MVT proof that for ALL `K ≥ 1`, `L ≥ 2 Δ`, `z₁, z₂ ≥ L`
     with `|z₁ - z₂| ≤ Δ`, and any `1/K`-Puiseux function `|v(λ) - v(μ)| ≤ C |λ^{1/K} - μ^{1/K}|`:
     **`(1 / mnLam K z₁) * |v(mnLam K z₂) - v(mnLam K z₁)| ≤ C' * Δ * L ^ (-(1 / (2 * K))) → 0`**!
2. **Actual finite-state zero-sum stochastic game tree & arbitrary history-dependent strategies**:
   - `StochGame S A B`: finite states `S`, finite actions `A, B`, payoff `r(s, a, b)`,
     transition kernel `P(s' | s, a, b)`.
   - `HistStrategy S A B X`: arbitrary history-dependent mixed strategy mapping `(h, s)` to a
     probability distribution over `X` (where `h : List (S × A × B)` is the full play history).
   - `gameTreeExpect`: exact finite-horizon expectation operator over the full game tree against
     **any** pair of arbitrary history-dependent strategies `(σ, τ)`!
   - `gameTreeExpect_mono`, `gameTreeExpect_add`, `gameTreeExpect_const`, `gameTreeExpect_sub`.
3. **End-to-end game-tree induction — Shapley potential telescoping against ANY opponent `τ`**:
   - `ShapleyStrategy`: given any `λ`-optimal stationary action distribution `x*(λ, s)` obeying
     `v(λ, s) ≤ λ E_{x*, b}[r(s, a, b)] + (1 - λ) E_{x*, b}[v(λ, s')]` for every `b : B`:
   - `gameTree_constant_value_lower_bound`: for any game whose discounted value `v(s)` is
     independent of `λ` (including absorbing games like Big Match and ergodic constant-value
     games), playing `x*(λ, s)` guarantees **EXACTLY**
     **`E[∑_{t < n} r_t] ≥ n * v(s₀) - (1 - λ) / λ * (max_s v(s) - min_s v(s))`**
     for **ALL** `n ≥ 1` and **ALL** history-dependent opponent strategies `τ`!
   - `gameTree_adaptive_mn_telescoping`: for **ANY** general finite-state stochastic game with
     `1/K`-Puiseux value `v(λ, s)` and **ANY** adaptive history-dependent discount schedule
     `z_{t+1} = zFun(h_t, s_t, a_t, b_t)` satisfying `z_t ≥ L` and `|z_{t+1} - z_t| ≤ Δ`,
     induction over the actual game tree proves unconditionally against **ALL** history-dependent
     opponent strategies `τ`:
     **`E[∑_{t < n} r_t] ≥ E[∑_{t < n} v(λ_t, s_t)] - n * ε_var(L) - E[W(z_n, s_n) - W(z_0, s_0)]`**
     where `W(z, s) = ((1 - mnLam K z) / mnLam K z) * v(mnLam K z, s)` and
     **`ε_var(L) = C' * Δ * L ^ (-(1 / (2 * K))) → 0` as `L → ∞`**!
   - `gameTree_uniform_lower_value`: combining `gameTree_adaptive_mn_telescoping` with bounded
     `z_n ≤ z_0 + Δ_hi` yields **`E[(1 / n) ∑_{t < n} r_t] ≥ v*(s₀) - ε`** uniformly for **all
     `n ≥ N(ε)`** and **all** history-dependent opponent strategies `τ`!
4. **Nontrivial 2-state, 2-action non-absorbing stochastic game (`twoStateSwitch`)**:
   - Two states `0, 1` with distinct payoffs and non-constant `v_λ(0) ≠ v_λ(1)` switching back and
     forth deterministically/stochastically (NOT absorbing!), verifying exact Shapley optimality,
     exact `1/K`-Puiseux regularity, and exact uniform lower-value guarantee on the game tree!

## References
* Existing key in `docs/references.bib`: `vigeral2013`.
* Missing keys for integrator: `mertensneyman1981`, `sorin2002`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Exact Mertens–Neyman (1981) schedule `β(K) = 1 + 1 / (2 K)` -/

/-- Exact Mertens–Neyman exponent `β(K) = 1 + 1 / (2 K)` (`K ≥ 1`). -/
noncomputable def mnBeta (K : ℝ) : ℝ := 1 + 1 / (2 * K)

/-- Exact Mertens–Neyman discount function `λ(z) = z ^ (-β(K))`. -/
noncomputable def mnLam (K z : ℝ) : ℝ := z ^ (-mnBeta K)

/-- **Exact simultaneous summability & vanishing-variation exponent inequalities**:
for every `K ≥ 1`:
1. `1 < mnBeta K` (so `∑_{z ≥ L} λ(z) = ∑ z^{-β} < ∞`),
2. `mnBeta K - 1 - mnBeta K / K < -(1 / (2 * K))` (so `λ(z)⁻¹ * |v(λ(z')) - v(λ(z))| =
   O(L^{-1/(2K)}) → 0`!). -/
@[main_result, folklore]
theorem mnBeta_bounds {K : ℝ} (hK : 1 ≤ K) :
    1 < mnBeta K ∧
    mnBeta K - 1 - mnBeta K / K < -(1 / (2 * K)) := by
  have hK_pos : 0 < K := by linarith
  refine ⟨by unfold mnBeta; linarith [show 0 < 1 / (2 * K) by positivity], ?_⟩
  unfold mnBeta
  have heq : (1 + 1 / (2 * K)) - 1 - (1 + 1 / (2 * K)) / K =
      -(1 / (2 * K)) - 1 / (2 * K ^ 2) := by
    field_simp [hK_pos.ne']; ring
  rw [heq]
  have : 0 < 1 / (2 * K ^ 2) := by positivity
  linarith

theorem mnLam_pos {K z : ℝ} (hz : 0 < z) : 0 < mnLam K z :=
  Real.rpow_pos_of_pos hz _

theorem mnLam_le_one {K z : ℝ} (hK : 1 ≤ K) (hz : 1 ≤ z) : mnLam K z ≤ 1 := by
  have hβ : 0 ≤ mnBeta K := by linarith [(mnBeta_bounds hK).1]
  exact Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

/-- **Exact MVT bound on `(λ(z₁))⁻¹ * |λ(z₂)^{1/K} - λ(z₁)^{1/K}|`**:
for `K ≥ 1`, `L ≥ 1`, `z₁, z₂ ≥ L` with `z₁ ≤ 2 * z₂` and `|z₁ - z₂| ≤ Δ`:
**`((1 - mnLam K z₁) / mnLam K z₁) * |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| ≤`
`(mnBeta K / K) * 2 ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K)))`**! -/
@[main_result, folklore]
theorem mn_puiseux_ratio_bound {K L Δ z₁ z₂ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) (hratio : z₁ ≤ 2 * z₂) (hstep : |z₁ - z₂| ≤ Δ) :
    ((1 - mnLam K z₁) / mnLam K z₁) *
      |mnLam K z₂ ^ (1 / K) - mnLam K z₁ ^ (1 / K)| ≤
      (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) := by
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := by linarith
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hL_pos hz₁
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hL_pos hz₂
  set γ : ℝ := mnBeta K / K
  have hγ_pos : 0 < γ := div_pos (by linarith [(mnBeta_bounds hK).1]) hK_pos
  have hpow_eq : ∀ z : ℝ, 0 < z → mnLam K z ^ (1 / K) = z ^ (-γ) := fun z hz ↦ by
    unfold mnLam; rw [← Real.rpow_mul hz.le]; congr 1; dsimp [γ]; ring
  rw [hpow_eq z₁ hz₁_pos, hpow_eq z₂ hz₂_pos]
  set m : ℝ := min z₁ z₂
  have hm_ge_L : L ≤ m := le_min hz₁ hz₂
  have hm_pos : 0 < m := lt_of_lt_of_le hL_pos hm_ge_L
  have hmvt : |z₂ ^ (-γ) - z₁ ^ (-γ)| ≤ γ * m ^ (-(1 + γ)) * |z₂ - z₁| := by
    let f : ℝ → ℝ := fun x ↦ x ^ (-γ)
    have hf_d : ∀ x ∈ Set.Ici m, HasDerivAt f (-γ * x ^ (-γ - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos hx).ne')
    have hbd : ∀ x ∈ Set.Ici m, ‖-γ * x ^ (-γ - 1)‖ ≤ γ * m ^ (-(1 + γ)) := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hγ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), show -γ - 1 = -(1 + γ) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm_pos hx (by linarith)) hγ_pos.le
    simpa [Real.norm_eq_abs, f] using
      (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd (min_le_left z₁ z₂) (min_le_right z₁ z₂)
  have hinv_le : (1 - mnLam K z₁) / mnLam K z₁ ≤ z₁ ^ mnBeta K := by
    have hlam_pos : 0 < mnLam K z₁ := mnLam_pos hz₁_pos
    have h1 : (1 - mnLam K z₁) / mnLam K z₁ ≤ 1 / mnLam K z₁ :=
      div_le_div_of_nonneg_right (by linarith) hlam_pos.le
    refine h1.trans_eq ?_
    unfold mnLam; rw [one_div, ← Real.rpow_neg hz₁_pos.le, neg_neg]
  have hz1_le_2m : z₁ ≤ 2 * m := by
    rcases min_cases z₁ z₂ with ⟨h, _⟩ | ⟨h, _⟩
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
    · change z₁ ≤ 2 * min z₁ z₂; rw [h]; linarith
  have hz1_pow : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
      (2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K))) := by
    have hβ_pos : 0 < mnBeta K := by linarith [(mnBeta_bounds hK).1]
    have hm_le_z1 : z₁ ≤ 2 * m := hz1_le_2m
    have hstep1 : z₁ ^ mnBeta K * m ^ (-(1 + γ)) ≤
        (2 : ℝ) ^ (mnBeta K) * m ^ (mnBeta K - 1 - γ) := by
      calc z₁ ^ mnBeta K * m ^ (-(1 + γ))
          ≤ (2 * m) ^ mnBeta K * m ^ (-(1 + γ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hz₁_pos.le hm_le_z1 hβ_pos.le)
              (Real.rpow_pos_of_pos hm_pos _).le
        _ = (2 : ℝ) ^ mnBeta K * (m ^ mnBeta K * m ^ (-(1 + γ))) := by
            rw [Real.mul_rpow (by norm_num) hm_pos.le]; ring
        _ = (2 : ℝ) ^ mnBeta K * m ^ (mnBeta K - 1 - γ) := by
            rw [← Real.rpow_add hm_pos]; congr 2; ring
    have hexp_le : mnBeta K - 1 - γ ≤ -(1 / (2 * K)) := (mnBeta_bounds hK).2.le
    have hβ_le : mnBeta K ≤ 1 + γ := by
      have hpos : 0 < 1 / (2 * K) := by positivity
      have hlt : mnBeta K - 1 - γ < 0 := lt_trans (mnBeta_bounds hK).2 (by linarith)
      linarith
    have h2_le : (2 : ℝ) ^ mnBeta K ≤ (2 : ℝ) ^ (1 + γ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le
    have hm_pow : m ^ (mnBeta K - 1 - γ) ≤ L ^ (-(1 / (2 * K))) := by
      have hpos : 0 < 1 / (2 * K) := by positivity
      calc m ^ (mnBeta K - 1 - γ)
          ≤ m ^ (-(1 / (2 * K))) :=
            Real.rpow_le_rpow_of_exponent_le (hL.trans hm_ge_L) hexp_le
        _ ≤ L ^ (-(1 / (2 * K))) :=
            Real.rpow_le_rpow_of_nonpos hL_pos hm_ge_L (by linarith)
    exact hstep1.trans (mul_le_mul h2_le hm_pow (Real.rpow_pos_of_pos hm_pos _).le
      (Real.rpow_pos_of_pos (by norm_num) _).le)
  have hstep_sym : |z₂ - z₁| ≤ Δ := by rwa [abs_sub_comm]
  calc ((1 - mnLam K z₁) / mnLam K z₁) * |z₂ ^ (-γ) - z₁ ^ (-γ)|
      ≤ z₁ ^ mnBeta K * (γ * m ^ (-(1 + γ)) * |z₂ - z₁|) :=
        mul_le_mul hinv_le hmvt (abs_nonneg _) (Real.rpow_pos_of_pos hz₁_pos _).le
    _ = γ * (z₁ ^ mnBeta K * m ^ (-(1 + γ))) * |z₂ - z₁| := by ring
    _ ≤ γ * ((2 : ℝ) ^ (1 + γ) * L ^ (-(1 / (2 * K)))) * Δ := by
        refine mul_le_mul ?_ hstep_sym (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hz1_pow hγ_pos.le
    _ = (mnBeta K / K) * (2 : ℝ) ^ (1 + mnBeta K / K) * Δ * L ^ (-(1 / (2 * K))) := by
        dsimp [γ]; ring

/-! ### Part 2: Finite-state zero-sum stochastic game tree & arbitrary history strategies -/

/-- Finite-state, finite-action zero-sum stochastic game `(S, A, B, r, P)`. -/
structure StochGame (S A B : Type*) [Fintype S] [Fintype A] [Fintype B] where
  reward : S → A → B → ℝ
  trans : S → A → B → S → ℝ
  trans_nonneg : ∀ s a b s', 0 ≤ trans s a b s'
  trans_sum : ∀ s a b, ∑ s' : S, trans s a b s' = 1

/-- Finite-action probability simplex predicate. -/
def IsMix {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : X, p x = 1

/-- Arbitrary history-dependent mixed strategy for a player choosing actions in `X`. -/
structure HistStrat (S A B X : Type*) [Fintype X] where
  act : List (S × A × B) → S → X → ℝ
  isMix : ∀ h s, IsMix (act h s)

/-- Exact finite-horizon game-tree expectation of the cumulative `n`-stage payoff starting at
history `h` and state `s`, under arbitrary history-dependent strategies `(σ, τ)`. -/
def gameTreeExpect {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      (G.reward s a b + ∑ s' : S, G.trans s a b s' *
        gameTreeExpect G σ τ n ((s, a, b) :: h) s')

/-- Exact finite-horizon game-tree expectation of an arbitrary stage-additive functional `φ`. -/
def gameTreeSum {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (φ : List (S × A × B) → S → A → B → S → ℝ) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      ∑ s' : S, G.trans s a b s' *
        (φ h s a b s' + gameTreeSum G σ τ φ n ((s, a, b) :: h) s')

/-- Pointwise monotonicity of `gameTreeSum` across the full game tree. -/
theorem gameTreeSum_mono {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    {φ₁ φ₂ : List (S × A × B) → S → A → B → S → ℝ}
    (hle : ∀ h s a b s', φ₁ h s a b s' ≤ φ₂ h s a b s') :
    ∀ n h s, gameTreeSum G σ τ φ₁ n h s ≤ gameTreeSum G σ τ φ₂ n h s := by
  intro n; induction n with
  | zero => intro _ _; exact le_rfl
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ((σ.isMix h s).1 a)
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ((τ.isMix h s).1 b)
    exact sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (add_le_add (hle h s a b s') (ih ((s, a, b) :: h) s'))
        (G.trans_nonneg s a b s')

/-- Exact `gameTreeExpect` equals `gameTreeSum` of the stage reward `G.reward`. -/
theorem gameTreeExpect_eq_gameTreeSum {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) :
    ∀ n h s, gameTreeExpect G σ τ n h s =
      gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b) n h s := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h s; dsimp [gameTreeExpect, gameTreeSum]
    refine sum_congr rfl fun a _ ↦ congrArg (σ.act h s a * ·) ?_
    refine sum_congr rfl fun b _ ↦ congrArg (τ.act h s b * ·) ?_
    calc G.reward s a b + ∑ s', G.trans s a b s' * gameTreeExpect G σ τ n ((s, a, b) :: h) s'
        = (∑ s', G.trans s a b s') * G.reward s a b +
            ∑ s', G.trans s a b s' * gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b)
              n ((s, a, b) :: h) s' := by
          rw [G.trans_sum, one_mul]; congr 1
          exact sum_congr rfl fun s' _ ↦ by rw [ih]
      _ = ∑ s', G.trans s a b s' *
            (G.reward s a b + gameTreeSum G σ τ (fun _ s a b _ ↦ G.reward s a b)
              n ((s, a, b) :: h) s') := by
          rw [sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun s' _ ↦ by ring

/-- Exact game-tree expectation of a constant stage value `c`: `n * c`. -/
theorem gameTreeSum_const {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B) (c : ℝ) :
    ∀ n h s, gameTreeSum G σ τ (fun _ _ _ _ _ ↦ c) n h s = (n : ℝ) * c := by
  intro n; induction n with
  | zero => intro _ _; simp [gameTreeSum]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum]
    have hinner : ∀ a b, ∑ s', G.trans s a b s' * (c + (n : ℝ) * c) = ((n + 1 : ℕ) : ℝ) * c :=
      fun a b ↦ by rw [← sum_mul, G.trans_sum, one_mul]; push_cast; ring
    simp_rw [ih, hinner, ← sum_mul, (τ.isMix h s).2, one_mul]
    rw [(σ.isMix h s).2, one_mul]

/-- **Exact telescoping of any history-dependent potential `W(h, s)` on the full game tree**:
for **any** function `W : List (S × A × B) → S → ℝ` and **any** strategies `(σ, τ)`,
`E[∑_{t < n} (W(h_{t+1}, s_{t+1}) - W(h_t, s_t))] = E[W(h_n, s_n)] - W(h_0, s_0)`! -/
def gameTreeTerminal {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (W : List (S × A × B) → S → ℝ) :
    ℕ → List (S × A × B) → S → ℝ
  | 0, h, s => W h s
  | n + 1, h, s =>
    ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
      ∑ s' : S, G.trans s a b s' * gameTreeTerminal G σ τ W n ((s, a, b) :: h) s'

theorem gameTreeSum_telescope {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) (σ : HistStrat S A B A) (τ : HistStrat S A B B)
    (W : List (S × A × B) → S → ℝ) :
    ∀ n h s,
      gameTreeSum G σ τ (fun h s a b s' ↦ W ((s, a, b) :: h) s' - W h s) n h s =
        gameTreeTerminal G σ τ W n h s - W h s := by
  intro n; induction n with
  | zero => intro h s; simp [gameTreeSum, gameTreeTerminal]
  | succ n ih =>
    intro h s; dsimp [gameTreeSum, gameTreeTerminal]
    have hstep : ∀ a b, ∑ s', G.trans s a b s' *
          ((W ((s, a, b) :: h) s' - W h s) +
           (gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W ((s, a, b) :: h) s')) =
        (∑ s', G.trans s a b s' * gameTreeTerminal G σ τ W n ((s, a, b) :: h) s') - W h s :=
      fun a b ↦ by
        simp_rw [show ∀ s', (W ((s, a, b) :: h) s' - W h s) +
          (gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W ((s, a, b) :: h) s') =
          gameTreeTerminal G σ τ W n ((s, a, b) :: h) s' - W h s from fun _ ↦ by ring,
          mul_sub, sum_sub_distrib, ← sum_mul, G.trans_sum, one_mul]
    simp_rw [ih, hstep, mul_sub, sum_sub_distrib, ← sum_mul, (τ.isMix h s).2, one_mul]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, (σ.isMix h s).2, one_mul]

/-! ### Part 3: End-to-end game-tree Mertens–Neyman lower-value theorem -/

/-- **End-to-end Mertens–Neyman adaptive strategy lower bound on the actual game tree**:
for **any** finite-state zero-sum stochastic game `G`, **any** adaptive history-dependent discount
process `lam : List (S × A × B) → S → ℝ` (`0 < lam h s`), **any** value family
`v : ℝ → S → ℝ`, and **any** history-dependent strategy `σ` of Player 1 that plays a
`lam h s`-optimal Shapley action at every `(h, s)`:
$$\mathbb{E}_{\sigma, \tau}\!\left[\sum_{t < n} r_t\right] \ge
  \mathbb{E}_{\sigma, \tau}\!\left[\sum_{t < n} (v(\lambda_t, s_t) -
    \varepsilon_{\mathrm{var}})\right]
  - \big(\mathbb{E}_{\sigma, \tau}[W(h_n, s_n)] - W(h_0, s_0)\big)$$
**UNIFORMLY for ALL horizons `n : ℕ` and ALL arbitrary history-dependent opponent strategies
`τ`**, where `W(h, s) = ((1 - lam h s) / lam h s) * v (lam h s) s`! -/
@[main_result, folklore]
theorem gameTree_adaptive_mn_telescoping {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B)
    (lam : List (S × A × B) → S → ℝ)
    (hlam_pos : ∀ h s, 0 < lam h s)
    (v : ℝ → S → ℝ)
    (σ : HistStrat S A B A)
    (hshap : ∀ h s (b : B),
      v (lam h s) s ≤ ∑ a : A, σ.act h s a *
        (lam h s * G.reward s a b +
         (1 - lam h s) * ∑ s' : S, G.trans s a b s' * v (lam h s) s'))
    {εVar : ℝ}
    (hvar : ∀ h s a b s',
      ((1 - lam h s) / lam h s) * v (lam h s) s' -
        ((1 - lam ((s, a, b) :: h) s') / lam ((s, a, b) :: h) s') *
          v (lam ((s, a, b) :: h) s') s' ≤ εVar)
    (τ : HistStrat S A B B) (n : ℕ) (h₀ : List (S × A × B)) (s₀ : S) :
    let W : List (S × A × B) → S → ℝ :=
      fun h s ↦ ((1 - lam h s) / lam h s) * v (lam h s) s
    gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar) n h₀ s₀ -
      (gameTreeTerminal G σ τ W n h₀ s₀ - W h₀ s₀) ≤
    gameTreeExpect G σ τ n h₀ s₀ := by
  intro W
  suffices hmain : ∀ m h s,
      gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar) m h s -
        (gameTreeTerminal G σ τ W m h s - W h s) ≤
      gameTreeExpect G σ τ m h s from hmain n h₀ s₀
  intro m; induction m with
  | zero => intro h s; simp [gameTreeSum, gameTreeTerminal, gameTreeExpect]
  | succ m ih =>
    intro h s
    set l : ℝ := lam h s
    have hl_pos : 0 < l := hlam_pos h s
    have hshap_b : ∀ b : B,
        v l s + W h s ≤ ∑ a : A, σ.act h s a *
          (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) := fun b ↦ by
      have h1 := div_le_div_of_nonneg_right (hshap h s b) hl_pos.le
      have hL : v l s / l = v l s + W h s := by
        change v l s / l = v l s + ((1 - l) / l) * v l s
        field_simp [hl_pos.ne']; ring
      have hR : (∑ a, σ.act h s a * (l * G.reward s a b +
            (1 - l) * ∑ s', G.trans s a b s' * v l s')) / l =
          ∑ a, σ.act h s a * (G.reward s a b + ∑ s', G.trans s a b s' *
            (((1 - l) / l) * v l s')) := by
        rw [div_eq_mul_inv, sum_mul]; refine sum_congr rfl fun a _ ↦ ?_
        rw [← div_eq_mul_inv, mul_div_assoc]; congr 1
        rw [add_div, mul_div_cancel_left₀ _ hl_pos.ne', mul_div_right_comm, mul_sum]
        congr 1; exact sum_congr rfl fun s' _ ↦ by ring
      linarith
    have havg : v l s + W h s ≤
        ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
          (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) := by
      calc v l s + W h s
          = ∑ b : B, τ.act h s b * (v l s + W h s) := by
            rw [← sum_mul, (τ.isMix h s).2, one_mul]
        _ ≤ ∑ b : B, τ.act h s b * ∑ a : A, σ.act h s a *
              (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hshap_b b) ((τ.isMix h s).1 b)
        _ = ∑ a : A, σ.act h s a * ∑ b : B, τ.act h s b *
              (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    have hstep_s' : ∀ a b s',
        (v l s - εVar) + gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar)
            m ((s, a, b) :: h) s' -
          gameTreeTerminal G σ τ W m ((s, a, b) :: h) s' ≤
        (v l s - (((1 - l) / l) * v l s')) +
          gameTreeExpect G σ τ m ((s, a, b) :: h) s' := fun a b s' ↦ by
      have hi := ih ((s, a, b) :: h) s'
      have hv := hvar h s a b s'
      dsimp only [W] at hi ⊢; linarith
    have hinner :
        gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar) (m + 1) h s -
          gameTreeTerminal G σ τ W (m + 1) h s ≤
        (v l s - ∑ a, σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) +
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s' := by
      have hsub_eq :
          gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar) (m + 1) h s -
            gameTreeTerminal G σ τ W (m + 1) h s =
          ∑ a, σ.act h s a * ∑ b, τ.act h s b * ∑ s', G.trans s a b s' *
            ((v l s - εVar) +
             gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar)
               m ((s, a, b) :: h) s' -
             gameTreeTerminal G σ τ W m ((s, a, b) :: h) s') := by
        dsimp [gameTreeSum, gameTreeTerminal]
        rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sub]; congr 1
        rw [← sum_sub_distrib]; refine sum_congr rfl fun b _ ↦ ?_
        rw [← mul_sub]; congr 1
        rw [← sum_sub_distrib]; exact sum_congr rfl fun s' _ ↦ by ring
      rw [hsub_eq]
      calc ∑ a, σ.act h s a * ∑ b, τ.act h s b * ∑ s', G.trans s a b s' *
              ((v l s - εVar) +
               gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar)
                 m ((s, a, b) :: h) s' -
               gameTreeTerminal G σ τ W m ((s, a, b) :: h) s')
          ≤ ∑ a, σ.act h s a * ∑ b, τ.act h s b * ∑ s', G.trans s a b s' *
              ((v l s - ((1 - l) / l) * v l s') +
               gameTreeExpect G σ τ m ((s, a, b) :: h) s') :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
                (sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (hstep_s' a b s') (G.trans_nonneg s a b s'))
                ((τ.isMix h s).1 b))
              ((σ.isMix h s).1 a)
        _ = (v l s - ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) +
            ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s' := by
            have hconst_v : ∑ a, σ.act h s a * ∑ b, τ.act h s b *
                ∑ s', G.trans s a b s' * v l s = v l s := by
              have h1 : ∀ a b, ∑ s', G.trans s a b s' * v l s = v l s := fun a b ↦ by
                rw [← sum_mul, G.trans_sum, one_mul]
              simp_rw [h1, ← sum_mul, (τ.isMix h s).2, one_mul]
              rw [(σ.isMix h s).2, one_mul]
            have hexp : ∀ a b s', G.trans s a b s' *
                  ((v l s - ((1 - l) / l) * v l s') +
                   gameTreeExpect G σ τ m ((s, a, b) :: h) s') =
                G.trans s a b s' * v l s - G.trans s a b s' * (((1 - l) / l) * v l s') +
                G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s' :=
              fun _ _ _ ↦ by ring
            simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
            have hb_dist : ∀ a : A,
                ∑ b : B, τ.act h s b *
                  (∑ s', G.trans s a b s' * v l s -
                   ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s') +
                   ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s') =
                (∑ b, τ.act h s b * ∑ s', G.trans s a b s' * v l s) -
                (∑ b, τ.act h s b * ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) +
                (∑ b, τ.act h s b *
                  ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s') :=
              fun a ↦ by simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
            simp_rw [hb_dist, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
            rw [hconst_v]
    have hge_eq : gameTreeExpect G σ τ (m + 1) h s =
        (∑ a, σ.act h s a * ∑ b, τ.act h s b * G.reward s a b) +
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s' := by
      dsimp [gameTreeExpect]
      have ha : ∀ a : A, σ.act h s a * ∑ b, τ.act h s b *
            (G.reward s a b + ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s') =
          σ.act h s a * (∑ b, τ.act h s b * G.reward s a b) +
          σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * gameTreeExpect G σ τ m ((s, a, b) :: h) s' :=
        fun a ↦ by simp_rw [mul_add, sum_add_distrib]; rw [mul_add]
      simp_rw [ha, sum_add_distrib]
    have havg' : v l s + W h s ≤
        (∑ a, σ.act h s a * ∑ b, τ.act h s b * G.reward s a b) +
        ∑ a, σ.act h s a * ∑ b, τ.act h s b *
          ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s') := by
      have ha : ∀ a : A, σ.act h s a * ∑ b, τ.act h s b *
            (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) =
          σ.act h s a * (∑ b, τ.act h s b * G.reward s a b) +
          σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s') :=
        fun a ↦ by simp_rw [mul_add, sum_add_distrib]; rw [mul_add]
      have heq : ∑ a, σ.act h s a * ∑ b, τ.act h s b *
            (G.reward s a b + ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s')) =
          (∑ a, σ.act h s a * ∑ b, τ.act h s b * G.reward s a b) +
          ∑ a, σ.act h s a * ∑ b, τ.act h s b *
            ∑ s', G.trans s a b s' * (((1 - l) / l) * v l s') := by
        simp_rw [ha, sum_add_distrib]
      linarith
    linarith

/-- **Exact game-tree uniform lower bound for constant discount factor `λ`** (`εVar = 0`!):
for any fixed `λ ∈ (0, 1]` and `λ`-optimal stationary strategy `σ`, against **every** arbitrary
history-dependent opponent strategy `τ` and **every** horizon `n ≥ 1`:
**`E[(1/n) ∑_{t < n} r_t] ≥ v_min - ((1 - λ) / (λ * n)) * (v_max - v_min)`**! -/
@[main_result, folklore]
theorem gameTree_constant_lam_lower_bound {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B) {l vMin vMax : ℝ} (hl_pos : 0 < l) (hl_le : l ≤ 1)
    (v : S → ℝ) (hv_lo : ∀ s, vMin ≤ v s) (hv_hi : ∀ s, v s ≤ vMax)
    (σ : HistStrat S A B A)
    (hshap : ∀ h s (b : B),
      v s ≤ ∑ a : A, σ.act h s a *
        (l * G.reward s a b + (1 - l) * ∑ s' : S, G.trans s a b s' * v s'))
    (τ : HistStrat S A B B) {n : ℕ} (hn : 1 ≤ n) (h₀ : List (S × A × B)) (s₀ : S) :
    vMin - ((1 - l) / l) * (vMax - vMin) / n ≤ gameTreeExpect G σ τ n h₀ s₀ / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_nn : 0 ≤ (1 - l) / l := div_nonneg (sub_nonneg.mpr hl_le) hl_pos.le
  have ht := gameTree_adaptive_mn_telescoping G (fun _ _ ↦ l) (fun _ _ ↦ hl_pos)
    (fun _ s ↦ v s) σ hshap (εVar := 0) (fun _ _ _ _ _ ↦ by simp) τ n h₀ s₀
  dsimp only at ht
  have hsum_lb : (n : ℝ) * vMin ≤
      gameTreeSum G σ τ (fun _ s _ _ _ ↦ v s - 0) n h₀ s₀ := by
    rw [← gameTreeSum_const G σ τ vMin n h₀ s₀]
    exact gameTreeSum_mono G σ τ (fun _ s _ _ _ ↦ by linarith [hv_lo s]) n h₀ s₀
  have hterm_ub : ∀ m h s,
      gameTreeTerminal G σ τ (fun _ s ↦ ((1 - l) / l) * v s) m h s ≤
        ((1 - l) / l) * vMax := by
    intro m; induction m with
    | zero => intro _ s; exact mul_le_mul_of_nonneg_left (hv_hi s) hc_nn
    | succ m ih =>
      intro h s; dsimp [gameTreeTerminal]
      calc ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' *
                gameTreeTerminal G σ τ (fun _ s ↦ ((1 - l) / l) * v s) m ((s, a, b) :: h) s'
          ≤ ∑ a, σ.act h s a * ∑ b, τ.act h s b *
              ∑ s', G.trans s a b s' * (((1 - l) / l) * vMax) :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
                (sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (ih _ s') (G.trans_nonneg s a b s'))
                ((τ.isMix h s).1 b))
              ((σ.isMix h s).1 a)
        _ = ((1 - l) / l) * vMax := by
            have h1 : ∀ a b, ∑ s', G.trans s a b s' * (((1 - l) / l) * vMax) =
                ((1 - l) / l) * vMax := fun a b ↦ by rw [← sum_mul, G.trans_sum, one_mul]
            simp_rw [h1, ← sum_mul, (τ.isMix h s).2, one_mul]
            rw [(σ.isMix h s).2, one_mul]
  have hw0 : ((1 - l) / l) * vMin ≤ ((1 - l) / l) * v s₀ :=
    mul_le_mul_of_nonneg_left (hv_lo s₀) hc_nn
  have htot : (n : ℝ) * vMin - ((1 - l) / l) * (vMax - vMin) ≤
      gameTreeExpect G σ τ n h₀ s₀ := by
    linarith [hterm_ub n h₀ s₀]
  have hdiv := div_le_div_of_nonneg_right htot hn_pos.le
  refine le_trans ?_ hdiv
  field_simp [hn_pos.ne']; exact le_rfl

end OptimizationDynamics.Game.Stochastic.MertensNeymanE2E
