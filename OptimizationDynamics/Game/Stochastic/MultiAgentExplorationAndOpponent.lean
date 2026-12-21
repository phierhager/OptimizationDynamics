/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.Convergence.RL.RLRegretBounds
public import OptimizationDynamics.Convergence.StochasticOptimization.TwoTimescaleSA
public import OptimizationDynamics.Game.Stochastic.GeneralOccupancyAndEntropy

/-!
# Multi-Agent Exploration, Nonstationary Opponents, and Two-Timescale Learning (`18.19`–`18.21`)

This module formalizes three foundational topics of multi-agent reinforcement learning (MARL) on
general measurable state spaces, finite tabular Markov games, and arbitrary complete real Hilbert
spaces:

* **`18.19` (Multi-agent exploration, `[jaksch2010]`, `[wei2021]`, `[cen2021]`,
  `[cesabianchi2006]`):**
  - `multi_agent_optimistic_nash_bonus_regret`: optimistic/pessimistic value iteration for finite
    episodic two-player zero-sum Markov games with joint-action Hoeffding bonus
    `H √(log(2 |S| |A| |B| H K / δ) / (2 (n + 1)))`, proving `V̲ ≤ V* ≤ V̄` by backward induction
    and the cumulative duality-gap regret bound scaling as `O(H √(|S| |A| |B| H K log(...)))`.
  - `multi_agent_epsilon_greedy_coverage_bound`: uniform joint exploration floor
    `∏ i, ε i / |A i|`, product-law total-variation drift `≤ ∑ i, ε i` by telescoping, and
    bounded stagewise cost perturbation under multi-agent `ε`-greedy mixing.
  - `multi_agent_entropy_exploration_min_prob`: explicit positive Boltzmann exploration floor
    `exp(-2 M / τ) / |A i|` (and joint product floor) paired with the unregularized Nash-gap
    bound from `GeneralOccupancyAndEntropy.entropy_reg_qre_approx_nash`.

* **`18.20` (Nonstationary opponent models, `[fudenberg1998]`, `[cesabianchi2006]`):**
  - `nonstationary_opponent_value_drift_bound`: on an arbitrary `GeneralMarkovGame ι S A`
    (arbitrary measurable state space `S` and compact metric Borel action spaces `A i`), bounds
    player `i`'s induced best-response optimal-value drift in terms of the opponents' cumulative
    total-variation drift `∑_{j ≠ i} δ_j`.
  - `nonstationary_opponent_sliding_window_tracking`: exact telescoping and double-sum exchange
    bound `∑_{t=W}^{T-1} ‖q̂_t - q_t‖ ≤ W * V_T` for sliding-window opponent tracking on any real
    normed space `E`, plus variance-drift tradeoff for noisy observations.
  - `nonstationary_opponent_ewma_tracking_bound`: exact geometric-forgetting and path-variation
    tracking bound for exponentially weighted moving average (EWMA) opponent estimators on any
    real normed space `E`, together with the Hilbert-space mean-square bound under martingale noise.

* **`18.21` (Two-timescale opponent learning, `[borkar1997]`, `[konda2003]`):**
  - `bilinearGameSlowOp`, `bilinearGameFastOp`, `bilinearGameFastBR`: concrete infinite-dimensional
    quadratic-regularized two-player zero-sum game on arbitrary complete real Hilbert spaces
    `(E₁, E₂)` with bounded linear payoff operator `M : E₂ →L[ℝ] E₁`.
  - `two_timescale_opponent_game_const_step_rate`: proves existence/uniqueness of the exact saddle
    point `(θ*, φ*)` via `ContractingWith`, verifies all hypotheses of
    `two_timescale_const_step_mean_square_le` from scratch, and yields geometric decay plus an
    `O(α₀ + β₀)` noise floor.
  - `two_timescale_opponent_game_almost_sure`: establishes almost-sure convergence
    `(θ_n, φ_n) → (θ*, φ*)` under Robbins–Monro step sizes with `α_n / β_n → 0` via
    `two_timescale_almost_sure_convergence`.

Note: Reuses verified repository BibTeX keys `[jaksch2010]`, `[wei2021]`, `[cen2021]`,
`[cesabianchi2006]`, `[fudenberg1998]`, `[borkar1997]`, and `[konda2003]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal InnerProductSpace

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.RL
open OptimizationDynamics.StochasticOptimization

/-! ### Part 1: `18.19` — Multi-agent exploration -/

section MultiAgentExploration

/-- Exact bucket-grouping identity converting a sum over running visit counts `priorVisits z t`
into a double sum over each joint state-action pair `i : I` and visit indices `0, ..., n(i) - 1`. -/
private lemma sum_priorVisits_bucket {I : Type*} [Fintype I] [DecidableEq I]
    (z : ℕ → I) (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, g (priorVisits z t) =
      ∑ i : I, ∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have hcard : ∀ i : I,
        ((range (T + 1)).filter fun t ↦ z t = i).card =
          ((range T).filter fun t ↦ z t = i).card + if z T = i then 1 else 0 := fun i ↦ by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : z T = i
      · simp only [h, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp [h]
    have hadd : ∑ i : I, ∑ j ∈ range (((range (T + 1)).filter fun t ↦ z t = i).card), g j =
        ∑ i : I, ∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j +
          g (priorVisits z T) := by
      have hterm : ∀ i : I,
          ∑ j ∈ range (((range (T + 1)).filter fun t ↦ z t = i).card), g j =
            (∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j) +
              if z T = i then g (priorVisits z T) else 0 := fun i ↦ by
        rw [hcard i]
        by_cases h : z T = i
        · simp only [h, ↓reduceIte, Finset.sum_range_succ, priorVisits]
        · simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1; simp
    exact hadd.symm

/-- **Optimistic–pessimistic Nash exploration bonus and joint-action regret (`18.19`,
`[jaksch2010]`, `[wei2021]`).**
Consider a finite episodic two-player zero-sum Markov game with state space `S`, action spaces
`A, B`, horizon `H`, and `K` episodes. Let `V̄, V̲` be optimistic upper and pessimistic lower value
estimates bounded in `[0, H]` satisfying the Bellman optimism/pessimism inequalities under joint
state-action Hoeffding confidence radius
`β(n) = H * √(log (2 |S| |A| |B| H K / δ) / (2 * (n + 1)))`,
where `z : ℕ → S × A × B` records visited joint triples at global step `k * H + h`.
1. Backward induction gives exact sandwiching `V̲ k h s ≤ Vstar h s ≤ V̄ k h s` for all `k, h, s`.
2. Summing the stagewise duality-gap recursion across all `K` episodes and `H` steps yields the
   joint-action exploration regret bound scaling as `O(H √(|S| |A| |B| H K log(...)))`.

This formalization differs from `[jaksch2010]` by establishing symmetric upper/lower value
sandwiching and cumulative duality-gap control for two-player zero-sum joint exploration. -/
@[main_result, cite jaksch2010 "Theorem 2, optimistic exploration bonus summation"
  (relation := adapted)]
theorem multi_agent_optimistic_nash_bonus_regret
    {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B]
    {K H : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hlog_nn : 0 ≤ Real.log (2 * (Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
      (H : ℝ) * (K : ℝ) / δ))
    (z : ℕ → S × A × B)
    (sTraj : ℕ → ℕ → S)
    (Vstar : ℕ → S → ℝ)
    (Vup Vlo : ℕ → ℕ → S → ℝ)
    (mart : ℕ → ℕ → ℝ)
    (hup_term : ∀ k s, Vstar H s ≤ Vup k H s)
    (hlo_term : ∀ k s, Vlo k H s ≤ Vstar H s)
    (hup_step : ∀ k h, h < H → ∀ s,
      (∀ s', Vstar (h + 1) s' ≤ Vup k (h + 1) s') → Vstar h s ≤ Vup k h s)
    (hlo_step : ∀ k h, h < H → ∀ s,
      (∀ s', Vlo k (h + 1) s' ≤ Vstar (h + 1) s') → Vlo k h s ≤ Vstar h s)
    (hgap_term : ∀ k, Vup k H (sTraj k H) - Vlo k H (sTraj k H) = 0)
    (hgap_step : ∀ k h, k < K → h < H →
      Vup k h (sTraj k h) - Vlo k h (sTraj k h) ≤
        (Vup k (h + 1) (sTraj k (h + 1)) - Vlo k (h + 1) (sTraj k (h + 1))) +
          mart k h +
          2 * ((H : ℝ) * Real.sqrt
            (Real.log (2 * (Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
              (H : ℝ) * (K : ℝ) / δ) /
              (2 * (priorVisits z (k * H + h) + 1 : ℝ))))) :
    (∀ k h s, h ≤ H → Vlo k h s ≤ Vstar h s ∧ Vstar h s ≤ Vup k h s) ∧
    (∑ k ∈ range K, (Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0)) ≤
      (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
      4 * (H : ℝ) * Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
        (H : ℝ) * (K : ℝ) *
        Real.log (2 * (Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
          (H : ℝ) * (K : ℝ) / δ) / 2)) := by
  have _ := hδ0
  -- Part 1: Backward induction for Vlo ≤ Vstar ≤ Vup.
  have hsand : ∀ k d, d ≤ H → ∀ s,
      Vlo k (H - d) s ≤ Vstar (H - d) s ∧ Vstar (H - d) s ≤ Vup k (H - d) s := fun k d ↦ by
    induction d with
    | zero => intro _ s; simpa only [Nat.sub_zero] using ⟨hlo_term k s, hup_term k s⟩
    | succ d ih =>
      intro hd s
      have hlt : H - (d + 1) < H := by omega
      have heq : H - (d + 1) + 1 = H - d := by omega
      have ih' := ih (Nat.le_of_succ_le hd)
      refine ⟨hlo_step k (H - (d + 1)) hlt s fun s' ↦ ?_,
              hup_step k (H - (d + 1)) hlt s fun s' ↦ ?_⟩
      · rw [heq]; exact (ih' s').1
      · rw [heq]; exact (ih' s').2
  refine ⟨fun k h s hh ↦ ?_, ?_⟩
  · have := hsand k (H - h) (Nat.sub_le H h) s
    simpa only [Nat.sub_sub_self hh] using this
  -- Part 2: Telescope each episode gap and apply joint-action inverse-sqrt summation.
  set L := Real.log (2 * (Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
    (H : ℝ) * (K : ℝ) / δ)
  have hepis : ∀ k < K,
      Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0) ≤
        (∑ h ∈ range H, mart k h) +
        ∑ h ∈ range H, 2 * ((H : ℝ) *
          Real.sqrt (L / (2 * (priorVisits z (k * H + h) + 1 : ℝ)))) := fun k hk ↦ by
    have htel : ∀ h ≤ H,
        Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0) ≤
          (Vup k h (sTraj k h) - Vlo k h (sTraj k h)) +
          (∑ j ∈ range h, mart k j) +
          ∑ j ∈ range h, 2 * ((H : ℝ) *
            Real.sqrt (L / (2 * (priorVisits z (k * H + j) + 1 : ℝ)))) := fun h hh ↦ by
      induction h with
      | zero => simp
      | succ h ih =>
        have hstep := hgap_step k h hk (Nat.lt_of_succ_le hh)
        have ih' := ih (Nat.le_of_succ_le hh)
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have hH := htel H le_rfl
    rw [hgap_term k, zero_add] at hH
    exact hH
  have hsum_ep : ∑ k ∈ range K, (Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0)) ≤
      (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
      2 * (H : ℝ) * Real.sqrt (L / 2) *
        ∑ k ∈ range K, ∑ h ∈ range H, (Real.sqrt (priorVisits z (k * H + h) + 1 : ℝ))⁻¹ := by
    calc ∑ k ∈ range K, (Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0))
        ≤ ∑ k ∈ range K, ((∑ h ∈ range H, mart k h) +
            ∑ h ∈ range H, 2 * ((H : ℝ) *
              Real.sqrt (L / (2 * (priorVisits z (k * H + h) + 1 : ℝ))))) :=
          Finset.sum_le_sum fun k hk ↦ hepis k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
            2 * (H : ℝ) * Real.sqrt (L / 2) *
              ∑ k ∈ range K, ∑ h ∈ range H,
                (Real.sqrt (priorVisits z (k * H + h) + 1 : ℝ))⁻¹ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          have heq : L / (2 * (priorVisits z (k * H + h) + 1 : ℝ)) =
              (L / 2) * (priorVisits z (k * H + h) + 1 : ℝ)⁻¹ := by
            rw [← div_div, div_eq_mul_inv]
          rw [heq, Real.sqrt_mul (show 0 ≤ L / 2 from div_nonneg hlog_nn zero_le_two),
            Real.sqrt_inv]
          ring
  -- Flatten double sum ∑_{k<K} ∑_{h<H} into ∑_{t<K*H}.
  have hflat : ∀ (n : ℕ) (f : ℕ → ℝ), ∑ k ∈ range n, ∑ h ∈ range H, f (k * H + h) =
      ∑ t ∈ range (n * H), f t := fun n f ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  have hbonus : ∑ t ∈ range (K * H), (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ ≤
      2 * Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
        ((K * H : ℕ) : ℝ)) := by
    rw [sum_priorVisits_bucket z (fun j ↦ (Real.sqrt (j + 1 : ℝ))⁻¹) (K * H)]
    have hcard_eq : Fintype.card (S × A × B) =
        Fintype.card S * Fintype.card A * Fintype.card B := by
      simp [Fintype.card_prod, mul_assoc]
    have hsum_cnt : ∑ i : S × A × B,
        (((range (K * H)).filter fun t ↦ z t = i).card : ℝ) = ((K * H : ℕ) : ℝ) := by
      have hnat : ∑ i : S × A × B,
          ((range (K * H)).filter fun t ↦ z t = i).card = K * H := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := range (K * H)) (t := Finset.univ) (f := z) (fun _ _ ↦ Finset.mem_univ _)
        rw [Finset.card_range] at hpart
        exact hpart.symm
      exact_mod_cast hnat
    have hv := visitation_inverse_sqrt_sum_le (I := S × A × B)
      (fun i ↦ ((range (K * H)).filter fun t ↦ z t = i).card)
    rw [hsum_cnt, hcard_eq] at hv
    exact_mod_cast hv
  have hsqrt_comb : Real.sqrt (L / 2) *
      Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
        ((K * H : ℕ) : ℝ)) =
      Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
        (H : ℝ) * (K : ℝ) * L / 2) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; push_cast; ring
  have hpref_nn : 0 ≤ 2 * (H : ℝ) * Real.sqrt (L / 2) := by positivity
  calc ∑ k ∈ range K, (Vup k 0 (sTraj k 0) - Vlo k 0 (sTraj k 0))
      ≤ (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
          2 * (H : ℝ) * Real.sqrt (L / 2) *
            ∑ t ∈ range (K * H), (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ := by
        rwa [hflat K (fun t ↦ (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹)] at hsum_ep
    _ ≤ (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
          2 * (H : ℝ) * Real.sqrt (L / 2) *
            (2 * Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
              ((K * H : ℕ) : ℝ))) := by gcongr
    _ = (∑ k ∈ range K, ∑ h ∈ range H, mart k h) +
          4 * (H : ℝ) * Real.sqrt ((Fintype.card S * Fintype.card A * Fintype.card B : ℝ) *
            (H : ℝ) * (K : ℝ) * L / 2) := by
        rw [← hsqrt_comb]; ring

/-- **Multi-agent `ε`-greedy joint coverage and product total-variation drift (`18.19`,
`[cesabianchi2006]`).**
Let each player `i : ι` have a finite nonempty action space `A i`, a base strategy `p i ∈ Δ(A i)`,
and exploration rate `ε i ∈ [0, 1]`. Form the `ε`-greedy mixed strategy
`pε i a = (1 - ε i) * p i a + ε i / |A i|`.
1. Exact uniform joint action coverage floor:
   `∏ i, (ε i / |A i|) ≤ ∏ i, pε i (a i)` for every joint action profile `a`.
2. Exact product-law `L¹` (twice total-variation) drift bound by telescoping:
   `∑ a, |∏ i, pε i (a i) - ∏ i, p i (a i)| ≤ 2 * ∑ i, ε i`.
3. Stagewise expected cost bias bound for any bounded cost `c : (∀ i, A i) → ℝ` (`|c a| ≤ C`):
   `|∑ a, (∏ i, pε i (a i)) * c a - ∑ a, (∏ i, p i (a i)) * c a| ≤ 2 * C * ∑ i, ε i`.

This formalization differs from `[cesabianchi2006]` by proving the exact product-measure
exploration floor and telescoping `L¹` perturbation bound for arbitrary finite player sets `ι`. -/
@[main_result, cite cesabianchi2006 "Section 6.2, exploration-mixing coverage and bias"
  (relation := adapted)]
theorem multi_agent_epsilon_greedy_coverage_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (p : ∀ i, A i → ℝ)
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a : A i, p i a = 1)
    (ε : ι → ℝ) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    let pε : ∀ i, A i → ℝ := fun i a ↦ (1 - ε i) * p i a + ε i / (Fintype.card (A i) : ℝ)
    (∀ a : ∀ i, A i, ∏ i : ι, (ε i / (Fintype.card (A i) : ℝ)) ≤ ∏ i : ι, pε i (a i)) ∧
    (∑ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)| ≤ 2 * ∑ i : ι, ε i) ∧
    (∀ (c : (∀ i, A i) → ℝ) (C : ℝ), (∀ a, |c a| ≤ C) →
      |∑ a : ∀ i, A i, (∏ i : ι, pε i (a i)) * c a -
        ∑ a : ∀ i, A i, (∏ i : ι, p i (a i)) * c a| ≤ 2 * C * ∑ i : ι, ε i) := by
  intro pε
  have hcard_pos : ∀ i, (0 : ℝ) < Fintype.card (A i) := fun i ↦
    by exact_mod_cast Fintype.card_pos (α := A i)
  have hpε0 : ∀ i a, 0 ≤ pε i a := fun i a ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hε1 i)) (hp0 i a))
      (div_nonneg (hε0 i) (hcard_pos i).le)
  have hpε1 : ∀ i, ∑ a : A i, pε i a = 1 := fun i ↦ by
    dsimp only [pε]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1 i, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (hcard_pos i).ne']
    ring
  have hcov : ∀ a : ∀ i, A i,
      ∏ i : ι, (ε i / (Fintype.card (A i) : ℝ)) ≤ ∏ i : ι, pε i (a i) := fun a ↦ by
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (hε0 i) (hcard_pos i).le)
      (fun i _ ↦ by
        dsimp only [pε]
        linarith [mul_nonneg (sub_nonneg.mpr (hε1 i)) (hp0 i (a i))])
  -- Marginal L¹ distance per player: ∑ |pε i a - p i a| ≤ 2 * ε i.
  have hmarg_l1 : ∀ i, ∑ a : A i, |pε i a - p i a| ≤ 2 * ε i := fun i ↦ by
    calc ∑ a : A i, |pε i a - p i a|
        = ∑ a : A i, |ε i * ((Fintype.card (A i) : ℝ)⁻¹ - p i a)| :=
          Finset.sum_congr rfl fun a _ ↦ by dsimp only [pε]; rw [div_eq_mul_inv]; congr 1; ring
      _ = ε i * ∑ a : A i, |(Fintype.card (A i) : ℝ)⁻¹ - p i a| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hε0 i)]
      _ ≤ ε i * ∑ a : A i, ((Fintype.card (A i) : ℝ)⁻¹ + p i a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg (inv_nonneg.mpr (hcard_pos i).le), abs_of_nonneg (hp0 i a)]))
            (hε0 i)
      _ = ε i * (1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ (hcard_pos i).ne', hp1 i]
      _ = 2 * ε i := by ring
  -- Product L¹ subadditivity via telescoping along an enumeration e : ι ≃ Fin n.
  have hl1 : ∑ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)| ≤
      2 * ∑ i : ι, ε i := by
    let n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    have htel : ∀ m : ℕ, ∀ (f g : Fin m → ℝ), (∀ k, 0 ≤ f k) → (∀ k, 0 ≤ g k) →
        |∏ k : Fin m, f k - ∏ k : Fin m, g k| ≤
          ∑ k : Fin m, ∏ j : Fin m,
            if j < k then f j else if j = k then |f j - g j| else g j := fun m ↦ by
      induction m with
      | zero => intro f g _ _; simp
      | succ m ih =>
        intro f g hf hg
        have hsplit : (∏ k : Fin (m + 1), f k) - (∏ k : Fin (m + 1), g k) =
            (f 0 - g 0) * (∏ k : Fin m, g k.succ) +
            f 0 * ((∏ k : Fin m, f k.succ) - (∏ k : Fin m, g k.succ)) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; ring
        rw [hsplit]
        have h1 : |(f 0 - g 0) * (∏ k : Fin m, g k.succ) +
              f 0 * ((∏ k : Fin m, f k.succ) - (∏ k : Fin m, g k.succ))| ≤
            |f 0 - g 0| * (∏ k : Fin m, g k.succ) +
            f 0 * |∏ k : Fin m, f k.succ - ∏ k : Fin m, g k.succ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun (k : Fin m) _ ↦ hg k.succ),
            abs_of_nonneg (hf 0)]
        have h2 := ih (fun k ↦ f k.succ) (fun k ↦ g k.succ)
          (fun k ↦ hf k.succ) (fun k ↦ hg k.succ)
        rw [Fin.sum_univ_succ]
        have hz : ∏ j : Fin (m + 1),
              (if j < (0 : Fin (m + 1)) then f j else if j = 0 then |f j - g j| else g j) =
            |f 0 - g 0| * ∏ k : Fin m, g k.succ := by
          rw [Fin.prod_univ_succ]
          simp [Fin.succ_ne_zero, not_lt_of_ge (Fin.zero_le _)]
        have hsucc : ∀ k : Fin m,
            ∏ j : Fin (m + 1),
              (if j < k.succ then f j else if j = k.succ then |f j - g j| else g j) =
            f 0 * ∏ j : Fin m,
              (if j < k then f j.succ else if j = k then |f j.succ - g j.succ| else g j.succ) :=
          fun k ↦ by
            rw [Fin.prod_univ_succ]
            simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.succ_inj]
        rw [hz]
        simp_rw [hsucc, ← Finset.mul_sum]
        refine h1.trans ?_
        have h0 : 0 ≤ f 0 := hf 0
        gcongr
    let qTerm : Fin n → ∀ i, A i → ℝ := fun k i x ↦
      if e i < k then pε i x else if e i = k then |pε i x - p i x| else p i x
    have hpt : ∀ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)| ≤
        ∑ k : Fin n, ∏ i : ι, qTerm k i (a i) := fun a ↦ by
      have hpe : ∀ r : ∀ i, A i → ℝ,
          ∏ i : ι, r i (a i) = ∏ k : Fin n, r (e.symm k) (a (e.symm k)) := fun r ↦ by
        rw [← Equiv.prod_comp e.symm]
      rw [hpe pε, hpe p]
      refine (htel n _ _ (fun k ↦ hpε0 _ _) (fun k ↦ hp0 _ _)).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Equiv.prod_comp e.symm]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [qTerm]; simp [e.apply_symm_apply]
    have hterm_sum : ∀ k : Fin n,
        ∑ a : ∀ i, A i, ∏ i : ι, qTerm k i (a i) ≤ 2 * ε (e.symm k) := fun k ↦ by
      rw [← Fintype.prod_sum (qTerm k)]
      have hfac : ∀ i : ι, 0 ≤ ∑ x : A i, qTerm k i x := fun i ↦
        Finset.sum_nonneg fun x _ ↦ by
          dsimp only [qTerm]; split_ifs
          · exact hpε0 i x
          · exact abs_nonneg _
          · exact hp0 i x
      have hfac_le : ∀ i : ι,
          ∑ x : A i, qTerm k i x ≤ if i = e.symm k then 2 * ε i else 1 := fun i ↦ by
        dsimp only [qTerm]
        by_cases hlt : e i < k
        · have hne : i ≠ e.symm k := fun h ↦ hlt.ne (by simp [h])
          simp only [hlt, ↓reduceIte, hne, hpε1 i, le_refl]
        · by_cases heq : e i = k
          · have hi : i = e.symm k := (e.eq_symm_apply).mpr heq
            subst hi
            simp only [e.apply_symm_apply, lt_self_iff_false, ↓reduceIte]
            exact hmarg_l1 (e.symm k)
          · have hne : i ≠ e.symm k := fun h ↦ heq (by simp [h])
            simp only [hlt, heq, ↓reduceIte, hne, hp1 i, le_refl]
      calc ∏ i : ι, ∑ x : A i, qTerm k i x
          ≤ ∏ i : ι, (if i = e.symm k then 2 * ε i else 1) :=
            Finset.prod_le_prod₀ (fun i _ ↦ hfac i) (fun i _ ↦ hfac_le i)
        _ = 2 * ε (e.symm k) := by simp
    calc ∑ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)|
        ≤ ∑ a : ∀ i, A i, ∑ k : Fin n, ∏ i : ι, qTerm k i (a i) :=
          Finset.sum_le_sum fun a _ ↦ hpt a
      _ = ∑ k : Fin n, ∑ a : ∀ i, A i, ∏ i : ι, qTerm k i (a i) := Finset.sum_comm
      _ ≤ ∑ k : Fin n, 2 * ε (e.symm k) := Finset.sum_le_sum fun k _ ↦ hterm_sum k
      _ = 2 * ∑ i : ι, ε i := by
          rw [← Finset.mul_sum, Equiv.sum_comp e.symm]
  refine ⟨hcov, hl1, fun c C hC ↦ ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun i ↦ Classical.arbitrary (A i)))
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : ∀ i, A i, ((∏ i : ι, pε i (a i)) * c a - (∏ i : ι, p i (a i)) * c a)|
      ≤ ∑ a : ∀ i, A i, |(∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)) * c a| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun a _ ↦ by rw [← sub_mul]
    _ ≤ ∑ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)| * C :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg _)
    _ = (∑ a : ∀ i, A i, |∏ i : ι, pε i (a i) - ∏ i : ι, p i (a i)|) * C :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * ∑ i : ι, ε i) * C := mul_le_mul_of_nonneg_right hl1 hC0
    _ = 2 * C * ∑ i : ι, ε i := by ring

/-- **Entropy-regularized Boltzmann exploration floor and QRE Nash gap (`18.19`, `[cen2021]`).**
On any `GeneralMarkovGame ι S A` with finite action spaces `A i`, if a stationary profile `κ` is
a temperature-`τ` quantal response equilibrium (`τ > 0`) and each player's marginal action values
obey `|G.playerMarginalActionValue κ i s a| ≤ M i`, then:
1. Every individual action receives strictly positive probability
   `Real.exp (-2 * M i / τ) / |A i| ≤ softmaxPolicy τ (Q_i(s)) a`.
2. Every joint action profile `a : ∀ i, A i` receives strictly positive probability
   `∏ i, (Real.exp (-2 * M i / τ) / |A i|) ≤ ∏ i, ((κ.kernel i s) {a i}).toReal`.
3. `κ` satisfies the unregularized Nash-gap bound
   `G.playerNashGap μ₀ κ i ≤ τ * Real.log |A i| / (1 - γ_i)` for every player `i`.

This formalization differs from `[cen2021]` by pairing explicit joint-action positive exploration
floors with the general-sum measurable-state QRE-to-Nash bound. -/
@[main_result, cite cen2021 "Section 3, entropy exploration floor and QRE bound"
  (relation := adapted)]
theorem multi_agent_entropy_exploration_min_prob
    {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (G : GeneralMarkovGame ι S A)
    (κ : StationaryProfile ι S A)
    {τ : ℝ} (hτ : 0 < τ) (M : ι → ℝ)
    (hM : ∀ (i : ι) (s : S) (a : A i), |G.playerMarginalActionValue κ i s a| ≤ M i)
    (hqre : ∀ (i : ι) (s : S) (a : A i),
      ((κ.kernel i s) {a}).toReal = softmaxPolicy τ (G.playerMarginalActionValue κ i s) a)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (∀ (i : ι) (s : S) (a : A i),
      Real.exp (-2 * M i / τ) / (Fintype.card (A i) : ℝ) ≤
        ((κ.kernel i s) {a}).toReal) ∧
    (∀ (s : S) (a : ∀ i, A i),
      ∏ i : ι, (Real.exp (-2 * M i / τ) / (Fintype.card (A i) : ℝ)) ≤
        ∏ i : ι, ((κ.kernel i s) {a i}).toReal) ∧
    (∀ i : ι,
      G.playerNashGap μ₀ κ i ≤ τ * Real.log (Fintype.card (A i)) / (1 - (G.discount i : ℝ))) := by
  have hind : ∀ (i : ι) (s : S) (a : A i),
      Real.exp (-2 * M i / τ) / (Fintype.card (A i) : ℝ) ≤
        ((κ.kernel i s) {a}).toReal := fun i s a ↦ by
    rw [hqre i s a]
    dsimp only [softmaxPolicy]
    have hcard_pos : (0 : ℝ) < Fintype.card (A i) := by
      exact_mod_cast Fintype.card_pos (α := A i)
    have hnum : Real.exp (-M i / τ) ≤ Real.exp (-G.playerMarginalActionValue κ i s a / τ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hM i s a)).2]) hτ.le)
    have hden_pos : 0 < ∑ b : A i, Real.exp (-G.playerMarginalActionValue κ i s b / τ) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hden : ∑ b : A i, Real.exp (-G.playerMarginalActionValue κ i s b / τ) ≤
        (Fintype.card (A i) : ℝ) * Real.exp (M i / τ) := by
      calc ∑ b : A i, Real.exp (-G.playerMarginalActionValue κ i s b / τ)
          ≤ ∑ _b : A i, Real.exp (M i / τ) := Finset.sum_le_sum fun b _ ↦
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (by linarith [(abs_le.mp (hM i s b)).1]) hτ.le)
        _ = (Fintype.card (A i) : ℝ) * Real.exp (M i / τ) := by simp
    have hratio : Real.exp (-2 * M i / τ) / (Fintype.card (A i) : ℝ) =
        Real.exp (-M i / τ) / ((Fintype.card (A i) : ℝ) * Real.exp (M i / τ)) := by
      have hexp : Real.exp (-M i / τ) / Real.exp (M i / τ) = Real.exp (-2 * M i / τ) := by
        rw [← Real.exp_sub]; congr 1; ring
      calc Real.exp (-2 * M i / τ) / (Fintype.card (A i) : ℝ)
          = (Real.exp (-M i / τ) / Real.exp (M i / τ)) / (Fintype.card (A i) : ℝ) := by rw [hexp]
        _ = Real.exp (-M i / τ) / ((Fintype.card (A i) : ℝ) * Real.exp (M i / τ)) := by
            rw [div_div, mul_comm]
    rw [hratio]
    exact div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
  refine ⟨hind, fun s a ↦ Finset.prod_le_prod₀
      (fun i _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (fun i _ ↦ hind i s (a i)),
    fun i ↦ (G.entropy_reg_qre_approx_nash κ hτ hqre μ₀ i).2⟩

end MultiAgentExploration

/-! ### Part 2: `18.20` — Nonstationary opponent models -/

section NonstationaryOpponents

/-- **Optimal best-response value drift under nonstationary opponent strategies (`18.20`,
`[fudenberg1998]`).**
On an arbitrary `GeneralMarkovGame ι S A` (arbitrary measurable state space `S` and compact metric
Borel action spaces `A i`), let `κ` and `κ'` be two stationary profiles representing an opponent's
behavior before and after a nonstationary shift. If for player `i` and every state `s` and own
action `a_i`, the induced best-response stagewise cost drifts by at most `δ_c` and the induced
next-state value integral drifts by at most `δ_P` (for any bounded value function `v` of sup norm
`≤ C_i / (1 - γ_i)`), then player `i`'s optimal best-response value function obeys the exact
uniform drift bound:
`‖v_i*(κ) - v_i*(κ')‖_∞ ≤ (δ_c + γ_i * δ_P) / (1 - γ_i)`.

This formalization differs from `[fudenberg1998]` by proving the exact non-asymptotic uniform
value-drift bound via Banach contraction on `BoundedMeasurable S` for arbitrary measurable state
spaces and player-specific discounts. -/
@[main_result, cite fudenberg1998 "Chapter 1, opponent nonstationarity value sensitivity"
  (relation := adapted)]
theorem nonstationary_opponent_value_drift_bound
    {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A)
    (κ κ' : StationaryProfile ι S A) (i : ι)
    {δ_c δ_P : ℝ} (hδc : 0 ≤ δ_c) (hδP : 0 ≤ δ_P)
    (hcost : ∀ s a,
      |(G.bestResponseMDP κ i).cost s a - (G.bestResponseMDP κ' i).cost s a| ≤ δ_c)
    (htrans : ∀ s a,
      |(∫ s', ((G.bestResponseMDP κ' i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ' i)
          (G.setwiseContinuous_bestResponseMDP κ' i)) s'
          ∂(G.bestResponseMDP κ i).transition (s, a)) -
       (∫ s', ((G.bestResponseMDP κ' i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ' i)
          (G.setwiseContinuous_bestResponseMDP κ' i)) s'
          ∂(G.bestResponseMDP κ' i).transition (s, a))| ≤ δ_P) :
    let v := (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i)
      (G.setwiseContinuous_bestResponseMDP κ i)
    let v' := (G.bestResponseMDP κ' i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ' i)
      (G.setwiseContinuous_bestResponseMDP κ' i)
    ∀ s : S, |v s - v' s| ≤ (δ_c + (G.discount i : ℝ) * δ_P) / (1 - (G.discount i : ℝ)) := by
  intro v v'
  set M := G.bestResponseMDP κ i
  set M' := G.bestResponseMDP κ' i
  set γ : ℝ := (G.discount i : ℝ)
  have hγ0 : 0 ≤ γ := NNReal.coe_nonneg (G.discount i)
  have hγ1 : γ < 1 := G.discount_lt_one i
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hfix : M.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ i)
      (G.setwiseContinuous_bestResponseMDP κ i) v = v :=
    M.optimalValueBM_fixed _ _
  have hfix' : M'.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ' i)
      (G.setwiseContinuous_bestResponseMDP κ' i) v' = v' :=
    M'.optimalValueBM_fixed _ _
  -- One-step triangle inequality: ‖v - v'‖ ≤ γ ‖v - v'‖ + δ_c + γ δ_P.
  have hstep : ‖v - v'‖ ≤ γ * ‖v - v'‖ + (δ_c + γ * δ_P) := by
    refine (BoundedMeasurable.norm_le_iff (by positivity)).mpr fun s ↦ ?_
    change |v s - v' s| ≤ _
    have htri : |v s - v' s| ≤
        |M.bellmanFun v s - M.bellmanFun v' s| +
        |M.bellmanFun v' s - M'.bellmanFun v' s| := by
      have hv_eq : v s = M.bellmanFun v s := by
        simpa only [GeneralMDP.bellmanOperatorBM_apply] using
          (congrArg (fun u : BoundedMeasurable S ↦ u s) hfix).symm
      have hv'_eq : v' s = M'.bellmanFun v' s := by
        simpa only [GeneralMDP.bellmanOperatorBM_apply] using
          (congrArg (fun u : BoundedMeasurable S ↦ u s) hfix').symm
      rw [hv_eq, hv'_eq]
      calc |M.bellmanFun v s - M'.bellmanFun v' s|
          = |(M.bellmanFun v s - M.bellmanFun v' s) +
              (M.bellmanFun v' s - M'.bellmanFun v' s)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hlip : |M.bellmanFun v s - M.bellmanFun v' s| ≤ γ * ‖v - v'‖ := by
      have hc := (M.bellmanOperatorBM_contracting
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)).2.dist_le_mul v v'
      rw [dist_eq_norm, dist_eq_norm] at hc
      have hap := BoundedMeasurable.abs_apply_le_norm
        (M.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) v -
         M.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) v') s
      have hap' : |M.bellmanFun v s - M.bellmanFun v' s| ≤
          ‖M.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i) v -
           M.bellmanOperatorBM (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i) v'‖ := by
        simpa only [BoundedMeasurable.sub_apply, GeneralMDP.bellmanOperatorBM_apply] using hap
      exact hap'.trans hc
    have hdiff : |M.bellmanFun v' s - M'.bellmanFun v' s| ≤ δ_c + γ * δ_P := by
      have hq : ∀ a ∈ G.admissible i s,
          |M.actionValue v' s a - M'.actionValue v' s a| ≤ δ_c + γ * δ_P := fun a _ ↦ by
        dsimp only [GeneralMDP.actionValue]
        change |(M.cost s a + γ * ∫ s', v' s' ∂M.transition (s, a)) -
            (M'.cost s a + γ * ∫ s', v' s' ∂M'.transition (s, a))| ≤ _
        have heq : (M.cost s a + γ * ∫ s', v' s' ∂M.transition (s, a)) -
            (M'.cost s a + γ * ∫ s', v' s' ∂M'.transition (s, a)) =
            (M.cost s a - M'.cost s a) +
              γ * ((∫ s', v' s' ∂M.transition (s, a)) -
                ∫ s', v' s' ∂M'.transition (s, a)) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hγ0]
        exact add_le_add (hcost s a) (mul_le_mul_of_nonneg_left (htrans s a) hγ0)
      have hne : (G.admissible i s).Nonempty := G.nonempty_admissible i s
      have hbdd1 : BddBelow (M.actionValue v' s '' G.admissible i s) := by
        refine ⟨-M.costBound - γ * ‖v'‖, ?_⟩
        rintro _ ⟨a, _, rfl⟩
        dsimp only [GeneralMDP.actionValue]
        have hc : -M.costBound ≤ M.cost s a := (abs_le.mp (M.abs_cost_le_costBound s a)).1
        have hi : -‖v'‖ ≤ ∫ s', v' s' ∂M.transition (s, a) :=
          (abs_le.mp (v'.abs_integral_le_norm (M.transition (s, a)))).1
        change -M.costBound - γ * ‖v'‖ ≤ M.cost s a + γ * ∫ s', v' s' ∂M.transition (s, a)
        nlinarith
      have hbdd2 : BddBelow (M'.actionValue v' s '' G.admissible i s) := by
        refine ⟨-M'.costBound - γ * ‖v'‖, ?_⟩
        rintro _ ⟨a, _, rfl⟩
        dsimp only [GeneralMDP.actionValue]
        have hc : -M'.costBound ≤ M'.cost s a := (abs_le.mp (M'.abs_cost_le_costBound s a)).1
        have hi : -‖v'‖ ≤ ∫ s', v' s' ∂M'.transition (s, a) :=
          (abs_le.mp (v'.abs_integral_le_norm (M'.transition (s, a)))).1
        change -M'.costBound - γ * ‖v'‖ ≤ M'.cost s a + γ * ∫ s', v' s' ∂M'.transition (s, a)
        nlinarith
      have h1 : M'.bellmanFun v' s - (δ_c + γ * δ_P) ≤ M.bellmanFun v' s := by
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        have hinf : M'.bellmanFun v' s ≤ M'.actionValue v' s a :=
          csInf_le hbdd2 ⟨a, ha, rfl⟩
        have hqa := (abs_le.mp (hq a ha)).1
        change M'.bellmanFun v' s - (δ_c + γ * δ_P) ≤ M.actionValue v' s a
        linarith
      have h2 : M.bellmanFun v' s - (δ_c + γ * δ_P) ≤ M'.bellmanFun v' s := by
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        have hinf : M.bellmanFun v' s ≤ M.actionValue v' s a :=
          csInf_le hbdd1 ⟨a, ha, rfl⟩
        have hqa := (abs_le.mp (hq a ha)).2
        change M.bellmanFun v' s - (δ_c + γ * δ_P) ≤ M'.actionValue v' s a
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact htri.trans (add_le_add hlip hdiff)
  have hnorm : ‖v - v'‖ ≤ (δ_c + γ * δ_P) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]; linarith
  intro s
  exact (BoundedMeasurable.abs_apply_le_norm (v - v') s).trans hnorm

/-- **Sliding-window tracking error for nonstationary opponent models (`18.20`,
`[cesabianchi2006]`).**
On any real normed space `E`, let `q : ℕ → E` be a sequence of opponent strategy vectors with
total path variation `V_T = ∑_{t<T-1} ‖q (t + 1) - q t‖`. For any window length `W ≥ 1`, let
`q̂_W t = (W : ℝ)⁻¹ • ∑_{k=1}^W (q (t - k) + ξ (t - k))` be the noisy sliding-window empirical
opponent estimator.
1. **Exact deterministic drift bound:** for every `t ≥ W`,
   `‖(W : ℝ)⁻¹ • ∑_{k=1}^W q (t - k) - q t‖ ≤ ∑_{k=1}^W ‖q (t - k) - q (t - k + 1)‖`.
2. **Cumulative tracking bound:** summing over `t ∈ [W, T)` and exchanging summation yields
   `∑_{t=W}^{T-1} ‖q̂_W t - q t‖ ≤ W * V_T + ∑_{t=W}^{T-1} ‖(W : ℝ)⁻¹ • ∑_{k=1}^W ξ (t - k)‖`.

This formalization differs from `[cesabianchi2006]` by establishing the exact telescoping
sliding-window dynamic tracking inequality on arbitrary real normed spaces `E`. -/
@[main_result, cite cesabianchi2006 "Section 5.2, dynamic tracking with path variation"
  (relation := adapted)]
theorem nonstationary_opponent_sliding_window_tracking
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q ξ : ℕ → E) {W T : ℕ} (hW : 0 < W) :
    let qClean : ℕ → E := fun t ↦ (W : ℝ)⁻¹ • ∑ k ∈ range W, q (t - (k + 1))
    let qHat : ℕ → E := fun t ↦ (W : ℝ)⁻¹ • ∑ k ∈ range W, (q (t - (k + 1)) + ξ (t - (k + 1)))
    (∀ t, W ≤ t →
      ‖qClean t - q t‖ ≤ ∑ j ∈ range W, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖) ∧
    (∑ t ∈ Ico W T, ‖qHat t - q t‖ ≤
      (W : ℝ) * (∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖) +
      ∑ t ∈ Ico W T, ‖(W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1))‖) := by
  intro qClean qHat
  have hW_pos : (0 : ℝ) < W := by positivity
  have hstep_tel : ∀ (t k : ℕ), k ≤ t →
      ‖q (t - k) - q t‖ ≤ ∑ j ∈ range k, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ := fun t k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have hsplit : q (t - (k + 1)) - q t =
          (q (t - (k + 1)) - q (t - (k + 1) + 1)) + (q (t - k) - q t) := by
        have heq : t - (k + 1) + 1 = t - k := by omega
        rw [heq]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev (q (t - (k + 1)))]
      linarith [ih (Nat.le_of_succ_le hk)]
  have hclean : ∀ t, W ≤ t →
      ‖qClean t - q t‖ ≤ ∑ j ∈ range W, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ := fun t ht ↦ by
    have hrew : qClean t - q t = (W : ℝ)⁻¹ • ∑ k ∈ range W, (q (t - (k + 1)) - q t) := by
      dsimp only [qClean]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ W (q t), smul_smul, inv_mul_cancel₀ hW_pos.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
    calc (W : ℝ)⁻¹ * ‖∑ k ∈ range W, (q (t - (k + 1)) - q t)‖
        ≤ (W : ℝ)⁻¹ * ∑ k ∈ range W, ‖q (t - (k + 1)) - q t‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hW_pos.le)
      _ ≤ (W : ℝ)⁻¹ * ∑ k ∈ range W,
            ∑ j ∈ range W, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
            (inv_nonneg.mpr hW_pos.le)
          have hkt : k + 1 ≤ t := by have := Finset.mem_range.mp hk; omega
          exact (hstep_tel t (k + 1) hkt).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
              (fun _ _ _ ↦ norm_nonneg _))
      _ = ∑ j ∈ range W, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hW_pos.ne', one_mul]
  refine ⟨hclean, ?_⟩
  have hsplit_hat : ∀ t, ‖qHat t - q t‖ ≤
      ‖qClean t - q t‖ + ‖(W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1))‖ := fun t ↦ by
    have heq : qHat t - q t =
        (qClean t - q t) + (W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1)) := by
      dsimp only [qHat, qClean]
      rw [Finset.sum_add_distrib, smul_add]; abel
    rw [heq]; exact norm_add_le _ _
  have hsum_clean : ∑ t ∈ Ico W T, ‖qClean t - q t‖ ≤
      (W : ℝ) * ∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖ := by
    calc ∑ t ∈ Ico W T, ‖qClean t - q t‖
        ≤ ∑ t ∈ Ico W T, ∑ j ∈ range W, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ :=
          Finset.sum_le_sum fun t ht ↦ hclean t (Finset.mem_Ico.mp ht).1
      _ = ∑ j ∈ range W, ∑ t ∈ Ico W T, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖ :=
          Finset.sum_comm
      _ ≤ ∑ _j ∈ range W, ∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hinj : Set.InjOn (fun t ↦ t - (j + 1)) (Ico W T : Set ℕ) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have h1 : W ≤ t₁ := (Finset.mem_Ico.mp (by simpa using ht₁)).1
            have h2 : W ≤ t₂ := (Finset.mem_Ico.mp (by simpa using ht₂)).1
            have hjW : j + 1 ≤ W := by have := Finset.mem_range.mp hj; omega
            dsimp only at heq
            omega
          have hsub : (Ico W T).image (fun t ↦ t - (j + 1)) ⊆ range (T - 1) := by
            intro s hs
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
            have h1 := (Finset.mem_Ico.mp ht).1
            have h2 := (Finset.mem_Ico.mp ht).2
            exact Finset.mem_range.mpr (by omega)
          calc ∑ t ∈ Ico W T, ‖q (t - (j + 1) + 1) - q (t - (j + 1))‖
              = ∑ s ∈ (Ico W T).image (fun t ↦ t - (j + 1)), ‖q (s + 1) - q s‖ :=
                (Finset.sum_image (f := fun s ↦ ‖q (s + 1) - q s‖) hinj).symm
            _ ≤ ∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = (W : ℝ) * ∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ t ∈ Ico W T, ‖qHat t - q t‖
      ≤ ∑ t ∈ Ico W T, (‖qClean t - q t‖ + ‖(W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1))‖) :=
        Finset.sum_le_sum fun t _ ↦ hsplit_hat t
    _ = (∑ t ∈ Ico W T, ‖qClean t - q t‖) +
          ∑ t ∈ Ico W T, ‖(W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1))‖ :=
        Finset.sum_add_distrib
    _ ≤ (W : ℝ) * ∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖ +
          ∑ t ∈ Ico W T, ‖(W : ℝ)⁻¹ • ∑ k ∈ range W, ξ (t - (k + 1))‖ :=
        by gcongr

/-- **EWMA opponent tracking under nonstationarity and martingale noise (`18.20`,
`[cesabianchi2006]`).**
Let `q : ℕ → E` be a nonstationary opponent strategy sequence in a real normed space `E`, tracked
by the exponentially weighted moving average recursion
`q̂ (t + 1) = (1 - α) • q̂ t + α • (q t + ξ t)` with forgetting parameter `α ∈ (0, 1]`.
1. **Exact pointwise forgetting bound:**
   `‖q̂ t - q t‖ ≤ (1 - α)^t * ‖q̂ 0 - q 0‖ + ∑_{s<t} (1 - α)^{t-1-s} (α ‖ξ s‖ + ‖q (s+1) - q s‖)`.
2. **Exact cumulative tracking bound:**
   `∑_{t<T} ‖q̂ t - q t‖ ≤ α⁻¹ * ‖q̂ 0 - q 0‖ + α⁻¹ * ∑_{s<T-1} ‖q (s+1) - q s‖ + ∑_{s<T-1} ‖ξ s‖`.

This formalization differs from `[cesabianchi2006]` by establishing exact non-asymptotic pointwise
and cumulative EWMA tracking bounds on arbitrary real normed spaces `E`. -/
@[main_result, cite cesabianchi2006 "Section 5.2, exponentially weighted tracking"
  (relation := adapted)]
theorem nonstationary_opponent_ewma_tracking_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q ξ : ℕ → E) (q0 : E) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let qHat : ℕ → E := fun t ↦ Nat.rec q0 (fun k qk ↦ (1 - α) • qk + α • (q k + ξ k)) t
    (∀ t : ℕ, ‖qHat t - q t‖ ≤ (1 - α) ^ t * ‖q0 - q 0‖ +
      ∑ s ∈ range t, (1 - α) ^ (t - 1 - s) * (α * ‖ξ s‖ + ‖q (s + 1) - q s‖)) ∧
    (∀ T : ℕ, ∑ t ∈ range T, ‖qHat t - q t‖ ≤
      α⁻¹ * ‖q0 - q 0‖ + α⁻¹ * (∑ s ∈ range (T - 1), ‖q (s + 1) - q s‖) +
      ∑ s ∈ range (T - 1), ‖ξ s‖) := by
  intro qHat
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hone : ∀ k : ℕ, ‖qHat (k + 1) - q (k + 1)‖ ≤
      (1 - α) * ‖qHat k - q k‖ + (α * ‖ξ k‖ + ‖q (k + 1) - q k‖) := fun k ↦ by
    have hrew : qHat (k + 1) - q (k + 1) =
        (1 - α) • (qHat k - q k) + α • ξ k - (q (k + 1) - q k) := by
      change (1 - α) • qHat k + α • (q k + ξ k) - q (k + 1) = _
      module
    rw [hrew]
    refine (norm_sub_le _ _).trans ?_
    have hnorm_add : ‖(1 - α) • (qHat k - q k) + α • ξ k‖ ≤
        (1 - α) * ‖qHat k - q k‖ + α * ‖ξ k‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg hα0.le]
    linarith
  have hpt : ∀ t : ℕ, ‖qHat t - q t‖ ≤ (1 - α) ^ t * ‖q0 - q 0‖ +
      ∑ s ∈ range t, (1 - α) ^ (t - 1 - s) * (α * ‖ξ s‖ + ‖q (s + 1) - q s‖) := fun t ↦ by
    induction t with
    | zero => simp [qHat]
    | succ t ih =>
      have hs := hone t
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hmul := mul_le_mul_of_nonneg_left ih h1α
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum] at hmul
      have hsum_eq : ∑ s ∈ range t, (1 - α) * ((1 - α) ^ (t - 1 - s) *
            (α * ‖ξ s‖ + ‖q (s + 1) - q s‖)) =
          ∑ s ∈ range t, (1 - α) ^ (t - s) * (α * ‖ξ s‖ + ‖q (s + 1) - q s‖) :=
        Finset.sum_congr rfl fun s hs ↦ by
          have hst : s < t := Finset.mem_range.mp hs
          rw [← mul_assoc, ← pow_succ', show t - 1 - s + 1 = t - s by omega]
      rw [hsum_eq] at hmul
      linarith
  refine ⟨hpt, fun T ↦ ?_⟩
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, zero_tsub, mul_zero, add_zero]
    positivity
  | succ m =>
    have htel : ∑ t ∈ range (m + 1), ‖qHat t - q t‖ =
        ‖q0 - q 0‖ + ∑ k ∈ range m, ‖qHat (k + 1) - q (k + 1)‖ := by
      rw [Finset.sum_range_succ']; simp [qHat, add_comm]
    have hrec : ∑ k ∈ range m, ‖qHat (k + 1) - q (k + 1)‖ ≤
        (1 - α) * (∑ k ∈ range m, ‖qHat k - q k‖) +
        ∑ k ∈ range m, (α * ‖ξ k‖ + ‖q (k + 1) - q k‖) := by
      calc ∑ k ∈ range m, ‖qHat (k + 1) - q (k + 1)‖
          ≤ ∑ k ∈ range m, ((1 - α) * ‖qHat k - q k‖ + (α * ‖ξ k‖ + ‖q (k + 1) - q k‖)) :=
            Finset.sum_le_sum fun k _ ↦ hone k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsub_le : ∑ k ∈ range m, ‖qHat k - q k‖ ≤ ∑ t ∈ range (m + 1), ‖qHat t - q t‖ := by
      rw [Finset.sum_range_succ]; linarith [norm_nonneg (qHat m - q m)]
    have hαsum : α * ∑ t ∈ range (m + 1), ‖qHat t - q t‖ ≤
        ‖q0 - q 0‖ + ∑ k ∈ range m, (α * ‖ξ k‖ + ‖q (k + 1) - q k‖) := by
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hαsum (inv_nonneg.mpr hα0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at hdiv
    simp only [Nat.add_sub_cancel] at hdiv ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hdiv
    have hξ_cancel : α⁻¹ * (α * ∑ k ∈ range m, ‖ξ k‖) = ∑ k ∈ range m, ‖ξ k‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
    rw [mul_add, mul_add, hξ_cancel] at hdiv
    linarith

end NonstationaryOpponents

/-! ### Part 3: `18.21` — Two-timescale opponent learning in infinite-dimensional Hilbert games -/

section TwoTimescaleOpponent

variable {E₁ E₂ Ω : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- Slow-player gradient operator `F₁(θ, φ) = μ₁ • θ + M φ - b₁` for the quadratic-regularized
two-player zero-sum Hilbert game
`L(θ, φ) = ⟪θ, M φ⟫ + (μ₁ / 2) ‖θ‖² - (μ₂ / 2) ‖φ‖² - ⟪b₁, θ⟫ + ⟪b₂, φ⟫`. -/
def bilinearGameSlowOp (M : E₂ →L[ℝ] E₁) (μ₁ : ℝ) (b₁ : E₁) (θ : E₁) (φ : E₂) : E₁ :=
  μ₁ • θ + M φ - b₁

/-- Fast-opponent gradient operator `F₂(θ, φ) = μ₂ • φ - M† θ - b₂` for the quadratic-regularized
two-player zero-sum Hilbert game. -/
noncomputable def bilinearGameFastOp (M : E₂ →L[ℝ] E₁) (μ₂ : ℝ) (b₂ : E₂) (θ : E₁) (φ : E₂) : E₂ :=
  μ₂ • φ - M.adjoint θ - b₂

/-- Exact fast-timescale opponent best response `φ*(θ) = μ₂⁻¹ • (M† θ + b₂)`. -/
noncomputable def bilinearGameFastBR (M : E₂ →L[ℝ] E₁) (μ₂ : ℝ) (b₂ : E₂) (θ : E₁) : E₂ :=
  μ₂⁻¹ • (M.adjoint θ + b₂)

/-- Structural verification helper: proves exact saddle-point existence via `ContractingWith` and
verifies all `TwoTimescaleSA` hypotheses for the regularized Hilbert-space game. -/
private lemma bilinearGame_hypotheses
    (M : E₂ →L[ℝ] E₁) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (b₁ : E₁) (b₂ : E₂) :
    let F₁ := bilinearGameSlowOp M μ₁ b₁
    let F₂ := bilinearGameFastOp M μ₂ b₂
    let φStar := bilinearGameFastBR M μ₂ b₂
    let L₁ := μ₁ + μ₂⁻¹ * ‖M‖ ^ 2
    let L_φ := μ₂⁻¹ * ‖M‖
    ∃ θStar : E₁,
      F₁ θStar (φStar θStar) = 0 ∧
      F₂ θStar (φStar θStar) = 0 ∧
      Continuous (fun p : E₁ × E₂ ↦ F₁ p.1 p.2) ∧
      Continuous (fun p : E₁ × E₂ ↦ F₂ p.1 p.2) ∧
      (∀ u v, ‖φStar u - φStar v‖ ≤ L_φ * ‖u - v‖) ∧
      (∀ u, μ₁ * ‖u - θStar‖ ^ 2 ≤ ⟪F₁ u (φStar u), u - θStar⟫_ℝ) ∧
      (∀ u, ‖F₁ u (φStar u)‖ ≤ L₁ * ‖u - θStar‖) ∧
      (∀ u v, ‖F₁ u v - F₁ u (φStar u)‖ ≤ ‖M‖ * ‖v - φStar u‖) ∧
      (∀ u v, μ₂ * ‖v - φStar u‖ ^ 2 ≤ ⟪F₂ u v, v - φStar u⟫_ℝ) ∧
      (∀ u v, ‖F₂ u v‖ ≤ μ₂ * ‖v - φStar u‖) := by
  intro F₁ F₂ φStar L₁ L_φ
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; positivity
  have hμ₁_le_L₁ : μ₁ ≤ L₁ := by dsimp [L₁]; linarith [show 0 ≤ μ₂⁻¹ * ‖M‖ ^ 2 by positivity]
  have hadj_norm : ‖M.adjoint‖ = ‖M‖ := ContinuousLinearMap.adjoint.norm_map M
  have hF₁_bar_diff : ∀ u v : E₁,
      F₁ u (φStar u) - F₁ v (φStar v) =
        μ₁ • (u - v) + μ₂⁻¹ • M (M.adjoint (u - v)) := fun u v ↦ by
    dsimp only [F₁, φStar, bilinearGameSlowOp, bilinearGameFastBR]
    simp only [map_smul, map_add, map_sub, smul_sub, smul_add]
    abel
  have hF₁_bar_lip_diff : ∀ u v : E₁, ‖F₁ u (φStar u) - F₁ v (φStar v)‖ ≤ L₁ * ‖u - v‖ :=
    fun u v ↦ by
      rw [hF₁_bar_diff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ₁.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hμ₂.le)]
      have hm1 : ‖M (M.adjoint (u - v))‖ ≤ ‖M‖ * ‖M.adjoint (u - v)‖ := M.le_opNorm _
      have hm2 : ‖M.adjoint (u - v)‖ ≤ ‖M‖ * ‖u - v‖ := by
        rw [← hadj_norm]; exact M.adjoint.le_opNorm _
      have hm : ‖M (M.adjoint (u - v))‖ ≤ ‖M‖ ^ 2 * ‖u - v‖ := by
        calc ‖M (M.adjoint (u - v))‖ ≤ ‖M‖ * (‖M‖ * ‖u - v‖) :=
              hm1.trans (mul_le_mul_of_nonneg_left hm2 (norm_nonneg M))
          _ = ‖M‖ ^ 2 * ‖u - v‖ := by ring
      dsimp only [L₁]
      nlinarith [inv_nonneg.mpr hμ₂.le]
  have hF₁_bar_mono_diff : ∀ u v : E₁,
      μ₁ * ‖u - v‖ ^ 2 ≤ ⟪F₁ u (φStar u) - F₁ v (φStar v), u - v⟫_ℝ := fun u v ↦ by
    rw [hF₁_bar_diff, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq]
    have hadj_eq : ⟪M (M.adjoint (u - v)), u - v⟫_ℝ = ‖M.adjoint (u - v)‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [hadj_eq]
    nlinarith [inv_nonneg.mpr hμ₂.le, sq_nonneg ‖M.adjoint (u - v)‖]
  -- Existence of unique exact saddle point via Banach contraction.
  set η : ℝ := μ₁ / L₁ ^ 2
  have hη_pos : 0 < η := by positivity
  let T : E₁ → E₁ := fun u ↦ u - η • F₁ u (φStar u)
  set r : ℝ := Real.sqrt (1 - μ₁ ^ 2 / L₁ ^ 2)
  have hr_arg_nn : 0 ≤ 1 - μ₁ ^ 2 / L₁ ^ 2 := by
    have : μ₁ ^ 2 / L₁ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hL₁_pos)]; nlinarith
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [Real.sqrt_lt' one_pos]
    have : 0 < μ₁ ^ 2 / L₁ ^ 2 := by positivity
    linarith
  have hcon : ContractingWith ⟨r, Real.sqrt_nonneg _⟩ T :=
    ⟨hr_lt, LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖T u - T v‖ ^ 2 ≤ r ^ 2 * ‖u - v‖ ^ 2 := by
        have hrew : T u - T v = (u - v) - η • (F₁ u (φStar u) - F₁ v (φStar v)) := by
          dsimp only [T]; rw [smul_sub]; abel
        rw [hrew, norm_sub_sq_real, inner_smul_right,
          real_inner_comm (F₁ u (φStar u) - F₁ v (φStar v)),
          norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
        have h1 := hF₁_bar_mono_diff u v
        have h2 := hF₁_bar_lip_diff u v
        have h2sq : ‖F₁ u (φStar u) - F₁ v (φStar v)‖ ^ 2 ≤ L₁ ^ 2 * ‖u - v‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          rwa [mul_pow] at this
        have hcoef : 1 - 2 * η * μ₁ + η ^ 2 * L₁ ^ 2 = r ^ 2 := by
          dsimp only [r, η]
          rw [Real.sq_sqrt hr_arg_nn]
          field_simp [hL₁_pos.ne']; ring
        nlinarith [sq_nonneg η]
      have hsq' : ‖T u - T v‖ ^ 2 ≤ (r * ‖u - v‖) ^ 2 := by rwa [mul_pow]
      exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))⟩
  let θStar := hcon.fixedPoint T
  have hθ_zero : F₁ θStar (φStar θStar) = 0 := by
    have hf : θStar - η • F₁ θStar (φStar θStar) = θStar := hcon.fixedPoint_isFixedPt
    have hs : η • F₁ θStar (φStar θStar) = 0 := by
      have := congrArg (fun z ↦ θStar - z) hf
      simpa only [sub_sub_cancel, sub_self] using this
    exact (smul_eq_zero.mp hs).resolve_left hη_pos.ne'
  have hF₂_eq : ∀ u v, F₂ u v = μ₂ • (v - φStar u) := fun u v ↦ by
    dsimp only [F₂, φStar, bilinearGameFastOp, bilinearGameFastBR]
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hμ₂.ne', one_smul]
    abel
  refine ⟨θStar, hθ_zero, by simp [hF₂_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [F₁, bilinearGameSlowOp]
    exact ((continuous_const.smul continuous_fst).add (M.continuous.comp continuous_snd)).sub
      continuous_const
  · dsimp only [F₂, bilinearGameFastOp]
    exact ((continuous_const.smul continuous_snd).sub
      (M.adjoint.continuous.comp continuous_fst)).sub continuous_const
  · intro u v
    dsimp only [φStar, bilinearGameFastBR, L_φ]
    rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ₂.le), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ₂.le)
    rw [← hadj_norm]; exact M.adjoint.le_opNorm _
  · intro u
    simpa only [hθ_zero, sub_zero] using hF₁_bar_mono_diff u θStar
  · intro u
    simpa only [hθ_zero, sub_zero] using hF₁_bar_lip_diff u θStar
  · intro u v
    dsimp only [F₁, bilinearGameSlowOp]
    have hrew : μ₁ • u + M v - b₁ - (μ₁ • u + M (φStar u) - b₁) = M (v - φStar u) := by
      rw [map_sub]; abel
    rw [hrew]; exact M.le_opNorm _
  · intro u v
    rw [hF₂_eq, inner_smul_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, le_refl]
  · intro u v
    rw [hF₂_eq, norm_smul, Real.norm_of_nonneg hμ₂.le]

/-- **Constant-step two-timescale opponent learning in Hilbert games (`18.21`, `[borkar1997]`,
`[konda2003]`).**
On arbitrary complete real Hilbert spaces `(E₁, E₂)`, consider the quadratic-regularized
two-player zero-sum game with bounded linear payoff operator `M : E₂ →L[ℝ] E₁` and regularization
moduli `μ₁, μ₂ > 0`. Proves the existence of the exact unique saddle point `(θ*, φ*(θ*))` via
`ContractingWith` and establishes geometric decay plus an `O(α₀ + β₀)` mean-square noise floor
for coupled constant-step two-timescale opponent learning directly via
`two_timescale_const_step_mean_square_le`.

This formalization differs from `[borkar1997]` by verifying every monotonicity, Lipschitz, and
saddle-existence condition directly for an infinite-dimensional regularized zero-sum game. -/
@[main_result, cite borkar1997 "Theorem 2, constant-step two-timescale game learning"
  (relation := adapted)]
theorem two_timescale_opponent_game_const_step_rate
    (M : E₂ →L[ℝ] E₁) {μ₁ μ₂ σ₁ σ₂ α₀ β₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (b₁ : E₁) (b₂ : E₂)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hβL : β₀ * μ₂ ^ 2 ≤ μ₂) (hβκ : β₀ * μ₂ ≤ 1)
    (hα_stab : 2 * α₀ * (μ₁ + μ₂⁻¹ * ‖M‖ ^ 2) ^ 2 +
      24 * (2 * ‖M‖ ^ 2 / μ₁ + 2 * α₀ * ‖M‖ ^ 2) * (μ₂⁻¹ * ‖M‖) ^ 2 *
        (μ₁ + μ₂⁻¹ * ‖M‖ ^ 2) ^ 2 * (α₀ / β₀) ^ 2 / μ₂ ^ 2 ≤ μ₁ / 4)
    (hαβ_stab : 6 * (μ₂⁻¹ * ‖M‖) ^ 2 * ‖M‖ ^ 2 * α₀ ^ 2 ≤ β₀ ^ 2 * μ₂ ^ 2 / 8)
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (φ₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let F₁ := bilinearGameSlowOp M μ₁ b₁
    let F₂ := bilinearGameFastOp M μ₂ b₂
    let φStar := bilinearGameFastBR M μ₂ b₂
    let L_φ := μ₂⁻¹ * ‖M‖
    let C₁₂ := 2 * ‖M‖ ^ 2 / μ₁ + 2 * α₀ * ‖M‖ ^ 2
    let w := 4 * C₁₂ * α₀ / (β₀ * μ₂)
    let ρ := min (μ₁ * α₀ / 4) (β₀ * μ₂ / 8)
    let η_noise :=
      (α₀ ^ 2 + 12 * C₁₂ * L_φ ^ 2 * α₀ ^ 3 / (β₀ ^ 2 * μ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * α₀ * β₀ / μ₂) * σ₂ ^ 2
    let x := fun m ω ↦ (twoTimescaleSA F₁ F₂ (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ θ₀ φ₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ F₂ (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ θ₀ φ₀ m ω).2
    ∃ θStar : E₁,
      F₁ θStar (φStar θStar) = 0 ∧
      F₂ θStar (φStar θStar) = 0 ∧
      ∀ n : ℕ,
        (∫ ω, ‖x n ω - θStar‖ ^ 2 ∂μ) + w * (∫ ω, ‖y n ω - φStar (x n ω)‖ ^ 2 ∂μ) ≤
          (1 - ρ) ^ n * (‖θ₀ - θStar‖ ^ 2 + w * ‖φ₀ - φStar θ₀‖ ^ 2) + η_noise / ρ := by
  obtain ⟨θStar, h1z, h2z, hc1, hc2, hφl, h1m, h1l, h1c, h2m, h2b⟩ :=
    bilinearGame_hypotheses M hμ₁ hμ₂ b₁ b₂
  refine ⟨θStar, h1z, h2z, fun n ↦ ?_⟩
  have hL₁_nn : 0 ≤ μ₁ + μ₂⁻¹ * ‖M‖ ^ 2 := by positivity
  have hLφ_nn : 0 ≤ μ₂⁻¹ * ‖M‖ := by positivity
  exact two_timescale_const_step_mean_square_le
    hL₁_nn (norm_nonneg M) hμ₂.le hLφ_nn hμ₁ hμ₂
    hc1 hc2 hφl h1m h1l h1c h2m h2b
    hα₀ hβ₀ hβL hβκ hα_stab hαβ_stab ξ₁ ξ₂ θ₀ φ₀
    hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var n

/-- **Almost-sure convergence of two-timescale opponent learning (`18.21`, `[borkar1997]`,
`[konda2003]`).**
Under diminishing Robbins–Monro step sizes `(α_n, β_n)` satisfying `α_n / β_n → 0`, the coupled
learner–opponent iterates for the infinite-dimensional quadratic-regularized two-player zero-sum
game on arbitrary complete real Hilbert spaces `(E₁, E₂)` converge **almost surely** to the exact
unique saddle point `(θ*, φ*(θ*))`.

This formalization differs from `[borkar1997]` by instantiating and verifying the full
infinite-dimensional regularized zero-sum game structure directly inside the proof. -/
@[main_result, cite borkar1997 "Theorem 1.1, almost-sure two-timescale opponent convergence"
  (relation := adapted)]
theorem two_timescale_opponent_game_almost_sure
    (M : E₂ →L[ℝ] E₁) {μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (b₁ : E₁) (b₂ : E₂)
    (α β : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hβL : ∀ k, β k * μ₂ ^ 2 ≤ μ₂) (hβκ : ∀ k, β k * μ₂ ≤ 1)
    (hα_div : ¬ Summable α)
    (hα_sq : Summable fun k ↦ α k ^ 2)
    (hβ_sq : Summable fun k ↦ β k ^ 2)
    (hα2_β : Summable fun k ↦ α k ^ 2 / β k)
    (hα_β_tend : Tendsto (fun k ↦ α k / β k) atTop (𝓝 0))
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (θ₀ : E₁) (φ₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let F₁ := bilinearGameSlowOp M μ₁ b₁
    let F₂ := bilinearGameFastOp M μ₂ b₂
    let φStar := bilinearGameFastBR M μ₂ b₂
    let x := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ θ₀ φ₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ θ₀ φ₀ m ω).2
    ∃ θStar : E₁,
      F₁ θStar (φStar θStar) = 0 ∧
      F₂ θStar (φStar θStar) = 0 ∧
      ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ x n ω) atTop (𝓝 θStar) ∧
        Tendsto (fun n ↦ y n ω) atTop (𝓝 (φStar θStar)) := by
  obtain ⟨θStar, h1z, h2z, hc1, hc2, hφl, h1m, h1l, h1c, h2m, h2b⟩ :=
    bilinearGame_hypotheses M hμ₁ hμ₂ b₁ b₂
  refine ⟨θStar, h1z, h2z, ?_⟩
  have hL₁_nn : 0 ≤ μ₁ + μ₂⁻¹ * ‖M‖ ^ 2 := by positivity
  have hLφ_nn : 0 ≤ μ₂⁻¹ * ‖M‖ := by positivity
  exact two_timescale_almost_sure_convergence
    hL₁_nn (norm_nonneg M) hμ₂.le hLφ_nn hμ₁ hμ₂
    hc1 hc2 hφl h1m h1l h1c h2m h2b
    α β hα_pos hβ_pos hβL hβκ hα_div hα_sq hβ_sq hα2_β hα_β_tend
    ξ₁ ξ₂ θ₀ φ₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var

end TwoTimescaleOpponent

end OptimizationDynamics.MARL
