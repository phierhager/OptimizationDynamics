/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
import OptimizationDynamics.Convergence.Game.GeneralFTRL
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Multiplayer Optimistic FTRL in Smooth Games (`11.11`)

Extends `optimisticFTRL_rvu_regret_le` to multiplayer games on arbitrary product real normed spaces
`∀ i : ι, E i` (`[syrgkanis2015]`):

1. `IsLambdaMuSmoothGame`: `(λ, μ)`-smoothness condition for finite-player cost games over
   arbitrary strategy sets `K i ⊆ E i`.
2. `optimisticFTRL_multiplayer_rvu_welfare_le`: constant `O(1)` sum-of-regrets bound when every
   player runs `optimisticFTRL` with previous-gradient optimism and step size
   `0 < η ≤ c / (L * √(2 * |ι|))` — all variation terms cancel identically.
3. `optimisticFTRL_smooth_game_welfare_rate`: `O(1 / T)` convergence of average social cost to the
   `(λ / (1 - μ))` price-of-anarchy bound in any `(λ, μ)`-smooth game.
4. `optimisticFTRL_multiplayer_individual_regret_fourth_root`: `O(T^{1/4})` individual regret for
   every player simultaneously under step size `η = T^{-1/4}` (`[syrgkanis2015]`, Theorem 11).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section MultiplayerRVU

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {K : ∀ i, Set (E i)}

/-- A multiplayer cost game `cost : ι → (∀ j, E j) → ℝ` on strategy sets `K j ⊆ E j` is
**`(λ, μ)`-smooth** (`[syrgkanis2015]`) if for all feasible profiles `x` and `xStar`,
`∑ i, cost i (Function.update x i (xStar i)) ≤ lam * ∑ i, cost i xStar + μ * ∑ i, cost i x`. -/
def IsLambdaMuSmoothGame [DecidableEq ι] (K : ∀ i, Set (E i)) (cost : ι → (∀ j, E j) → ℝ)
    (lam μ : ℝ) : Prop :=
  ∀ x xStar : ∀ j, E j, (∀ j, x j ∈ K j) → (∀ j, xStar j ∈ K j) →
    ∑ i : ι, cost i (Function.update x i (xStar i)) ≤
      lam * ∑ i : ι, cost i xStar + μ * ∑ i : ι, cost i x

/-- **Constant `O(1)` sum-of-regrets for multiplayer optimistic FTRL** (`[syrgkanis2015]`):
when each player `i : ι` runs `optimisticFTRL` with `c`-quadratic Fenchel coupling,
previous-gradient predictions (`m 0 i = 0`, `m (t + 1) i = g t i`), Lipschitz gradient variation
`‖g (t + 1) i - g t i‖² ≤ L² * ∑ j, ‖x (t + 1) j - x t j‖²`, and step size
`0 < η ≤ c / (L * √(2 * |ι|))`, all variation terms cancel identically and the sum of regrets
satisfies the horizon-independent bound
`∑ i, ∑_{t < T} g t i (x t i - u i) ≤ (∑ i, (M i).fenchelCoupling (u i) (y₀ i)) / η +`
`(η / (2 * c)) * ∑ i, ‖g 0 i‖²`.
This statement differs from `[syrgkanis2015]` by stating the exact finite-horizon product-space
RVU sum-of-regrets bound directly for `MirrorMapOn` with quadratic Fenchel coupling. -/
@[main_result, cite syrgkanis2015 "Theorem 4, O(1) RVU sum of regrets in multiplayer games"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem optimisticFTRL_multiplayer_rvu_welfare_le
    (M : ∀ i, MirrorMapOn (E i) (K i))
    {c L η : ℝ} (hc : 0 < c) (hL : 0 < L) (hη : 0 < η)
    (hstep_bd : η ≤ c / (L * Real.sqrt (2 * (Fintype.card ι : ℝ))))
    (y₀ : ∀ i, StrongDual ℝ (E i))
    (g : ℕ → ∀ i, StrongDual ℝ (E i))
    (T : ℕ) {u : ∀ i, E i} (hu : ∀ i, u i ∈ K i)
    (hlip : ∀ t, ∀ i,
      ‖g (t + 1) i - g t i‖ ^ 2 ≤
        L ^ 2 * ∑ j : ι,
          ‖optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) (t + 1) -
            optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) t‖ ^ 2)
    (hM : ∀ i, IsQuadraticFenchelCoupling (M i) c) :
    let m : ℕ → ∀ i, StrongDual ℝ (E i) := fun k i ↦ match k with | 0 => 0 | k' + 1 => g k' i
    let x : ℕ → ∀ i, E i := fun t i ↦
      optimisticFTRL (M i) (y₀ i) (fun k ↦ η • g k i) (fun k ↦ η • m k i) t
    ∑ i : ι, ∑ t ∈ range T, g t i (x t i - u i) ≤
      (∑ i : ι, (M i).fenchelCoupling (u i) (y₀ i)) / η +
        η / (2 * c) * ∑ i : ι, ‖g 0 i‖ ^ 2 := by
  intro m x
  have hrvu : ∀ i : ι, ∑ t ∈ range T, g t i (x t i - u i) ≤
      (M i).fenchelCoupling (u i) (y₀ i) / η +
        η / (2 * c) * ∑ t ∈ range T, ‖g t i - m t i‖ ^ 2 -
        c / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) i - x t i‖ ^ 2 := fun i ↦
    optimisticFTRL_rvu_regret_le (hM i) hc hη (y₀ i) (fun k ↦ g k i) (fun k ↦ m k i) T (hu i)
  have hsum_rvu := Finset.sum_le_sum (s := univ) fun i _ ↦ hrvu i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum_rvu
  have hvar_bd : ∑ i : ι, ∑ t ∈ range T, ‖g t i - m t i‖ ^ 2 ≤
      ∑ i : ι, ‖g 0 i‖ ^ 2 +
        (Fintype.card ι : ℝ) * L ^ 2 *
          ∑ i : ι, ∑ t ∈ range (T - 1), ‖x (t + 1) i - x t i‖ ^ 2 := by
    cases T with
    | zero =>
      simp only [range_zero, sum_empty, sum_const_zero, Nat.zero_sub, mul_zero, add_zero]
      exact Finset.sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖g 0 i‖
    | succ n =>
      have hsplit : ∀ i : ι, ∑ t ∈ range (n + 1), ‖g t i - m t i‖ ^ 2 =
          ‖g 0 i‖ ^ 2 + ∑ t ∈ range n, ‖g (t + 1) i - g t i‖ ^ 2 := fun i ↦ by
        rw [Finset.sum_range_succ']
        simp only [m, sub_zero]
        exact add_comm _ _
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      have hinner : ∑ i : ι, ∑ t ∈ range n, ‖g (t + 1) i - g t i‖ ^ 2 ≤
          ∑ _i : ι, ∑ t ∈ range n, L ^ 2 * ∑ j : ι, ‖x (t + 1) j - x t j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hlip t i
      calc ∑ i : ι, ∑ t ∈ range n, ‖g (t + 1) i - g t i‖ ^ 2
          ≤ ∑ _i : ι, ∑ t ∈ range n, L ^ 2 * ∑ j : ι, ‖x (t + 1) j - x t j‖ ^ 2 := hinner
        _ = (Fintype.card ι : ℝ) * L ^ 2 *
              ∑ t ∈ range n, ∑ j : ι, ‖x (t + 1) j - x t j‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ = (Fintype.card ι : ℝ) * L ^ 2 *
              ∑ j : ι, ∑ t ∈ range n, ‖x (t + 1) j - x t j‖ ^ 2 := by
            rw [Finset.sum_comm]
  have hcancel : η / (2 * c) * ((Fintype.card ι : ℝ) * L ^ 2) ≤ c / (4 * η) := by
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : 0 < L * Real.sqrt (2 * (Fintype.card ι : ℝ)) := by positivity
    rw [le_div_iff₀ hden_pos] at hstep_bd
    have hsq : η ^ 2 * (2 * (Fintype.card ι : ℝ) * L ^ 2) ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hstep_bd 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstab_nn : 0 ≤ ∑ i : ι, ∑ t ∈ range (T - 1), ‖x (t + 1) i - x t i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul_var : η / (2 * c) * ∑ i : ι, ∑ t ∈ range T, ‖g t i - m t i‖ ^ 2 ≤
      η / (2 * c) * ∑ i : ι, ‖g 0 i‖ ^ 2 +
        η / (2 * c) * ((Fintype.card ι : ℝ) * L ^ 2) *
          ∑ i : ι, ∑ t ∈ range (T - 1), ‖x (t + 1) i - x t i‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hvar_bd (by positivity : 0 ≤ η / (2 * c))
    linarith
  nlinarith

/-- **`O(1/T)` social-cost convergence in `(λ, μ)`-smooth games** (`[syrgkanis2015]`):
when players run `optimisticFTRL` with previous-gradient optimism in a `(λ, μ)`-smooth game
(`μ < 1`) with subgradients `g t i` of `x_i ↦ cost i (update (x t) i x_i)` at `x t i`, the
time-averaged social cost converges at rate `O(1 / T)` to `(λ / (1 - μ)) * ∑ i, cost i xStar`.
This statement differs from `[syrgkanis2015]` by combining `(λ, μ)`-smoothness with the exact
product-space optimistic FTRL RVU sum-of-regrets bound. -/
@[main_result, cite syrgkanis2015 "Theorem 4, O(1/T) social welfare in smooth games"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := ergodic)]
theorem optimisticFTRL_smooth_game_welfare_rate [DecidableEq ι]
    (M : ∀ i, MirrorMapOn (E i) (K i))
    {cost : ι → (∀ j, E j) → ℝ} {lam μ c L η : ℝ}
    (hsmooth : IsLambdaMuSmoothGame K cost lam μ) (hμ : μ < 1)
    (hc : 0 < c) (hL : 0 < L) (hη : 0 < η)
    (hstep_bd : η ≤ c / (L * Real.sqrt (2 * (Fintype.card ι : ℝ))))
    (y₀ : ∀ i, StrongDual ℝ (E i))
    (g : ℕ → ∀ i, StrongDual ℝ (E i))
    {T : ℕ} (hT : 0 < T) {xStar : ∀ i, E i} (hxStar : ∀ i, xStar i ∈ K i)
    (hsub : ∀ t i,
      cost i (fun j ↦ optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
        (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) t) -
      cost i (Function.update
        (fun j ↦ optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
          (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) t) i (xStar i)) ≤
      g t i (optimisticFTRL (M i) (y₀ i) (fun k ↦ η • g k i)
        (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' i) t - xStar i))
    (hlip : ∀ t, ∀ i,
      ‖g (t + 1) i - g t i‖ ^ 2 ≤
        L ^ 2 * ∑ j : ι,
          ‖optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) (t + 1) -
            optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) t‖ ^ 2)
    (hM : ∀ i, IsQuadraticFenchelCoupling (M i) c) :
    let m : ℕ → ∀ i, StrongDual ℝ (E i) := fun k i ↦ match k with | 0 => 0 | k' + 1 => g k' i
    let x : ℕ → ∀ i, E i := fun t i ↦
      optimisticFTRL (M i) (y₀ i) (fun k ↦ η • g k i) (fun k ↦ η • m k i) t
    (∑ t ∈ range T, ∑ i : ι, cost i (x t)) / (T : ℝ) ≤
      (lam / (1 - μ)) * (∑ i : ι, cost i xStar) +
        ((∑ i : ι, (M i).fenchelCoupling (xStar i) (y₀ i)) / η +
          η / (2 * c) * ∑ i : ι, ‖g 0 i‖ ^ 2) / ((1 - μ) * (T : ℝ)) := by
  intro m x
  set C₀ : ℝ := (∑ i : ι, (M i).fenchelCoupling (xStar i) (y₀ i)) / η +
    η / (2 * c) * ∑ i : ι, ‖g 0 i‖ ^ 2
  have hreg := optimisticFTRL_multiplayer_rvu_welfare_le M hc hL hη hstep_bd y₀ g T hxStar hlip hM
  have hcost_sum : ∑ t ∈ range T, ∑ i : ι,
      (cost i (x t) - cost i (Function.update (x t) i (xStar i))) ≤ C₀ := by
    calc ∑ t ∈ range T, ∑ i : ι, (cost i (x t) - cost i (Function.update (x t) i (xStar i)))
        ≤ ∑ t ∈ range T, ∑ i : ι, g t i (x t i - xStar i) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hsub t i
      _ = ∑ i : ι, ∑ t ∈ range T, g t i (x t i - xStar i) := Finset.sum_comm
      _ ≤ C₀ := hreg
  have hsm_sum : ∑ t ∈ range T, ∑ i : ι, cost i (Function.update (x t) i (xStar i)) ≤
      (T : ℝ) * (lam * ∑ i : ι, cost i xStar) + μ * ∑ t ∈ range T, ∑ i : ι, cost i (x t) := by
    have h1 := Finset.sum_le_sum (s := range T) fun t _ ↦
      hsmooth (x t) xStar (fun j ↦ (M j).choice_mem _) hxStar
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    exact h1
  have hcomb : (1 - μ) * ∑ t ∈ range T, ∑ i : ι, cost i (x t) ≤
      (T : ℝ) * (lam * ∑ i : ι, cost i xStar) + C₀ := by
    simp_rw [Finset.sum_sub_distrib] at hcost_sum
    linarith
  have h1m : 0 < 1 - μ := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ (1 - μ) * (T : ℝ))
  have hlhs : ((1 - μ) * ∑ t ∈ range T, ∑ i : ι, cost i (x t)) / ((1 - μ) * (T : ℝ)) =
      (∑ t ∈ range T, ∑ i : ι, cost i (x t)) / (T : ℝ) := by field_simp [h1m.ne', hT_pos.ne']
  have hrhs : ((T : ℝ) * (lam * ∑ i : ι, cost i xStar) + C₀) / ((1 - μ) * (T : ℝ)) =
      (lam / (1 - μ)) * (∑ i : ι, cost i xStar) + C₀ / ((1 - μ) * (T : ℝ)) := by
    field_simp [h1m.ne', hT_pos.ne']
  linarith

/-- **`O(T^{1/4})` individual regret for multiplayer optimistic FTRL** (`[syrgkanis2015]`):
when all players run `optimisticFTRL` with step size `η = (T : ℝ) ^ (-1/4)` (i.e.,
`η = (Real.sqrt (Real.sqrt T))⁻¹`), bounded dual gradients `‖g t i‖ ≤ G`, and Lipschitz gradient
variation `‖g (t + 1) i - g t i‖² ≤ L² * ∑ j, ‖x (t + 1) j - x t j‖²`, every single player `i`
simultaneously enjoys `O(T^{1/4})` individual regret:
`∑_{t < T} g t i (x t i - u i) ≤ (F_i + G² / (2 c) + 9 |ι| L² G² / (8 c³)) * T^{1/4}`
(for all `T ≥ 1`).
This statement differs from `[syrgkanis2015]` by deriving the explicit `T^{1/4}` individual
regret constant directly from `norm_choice_sub_le_of_isQuadratic` and
`optimisticFTRL_rvu_regret_le`. -/
@[main_result, cite syrgkanis2015 "Theorem 11, O(T^(1/4)) individual regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem optimisticFTRL_multiplayer_individual_regret_fourth_root
    (M : ∀ i, MirrorMapOn (E i) (K i))
    {c L G : ℝ} (hc : 0 < c) (_hL : 0 ≤ L) (hG : 0 ≤ G)
    (y₀ : ∀ i, StrongDual ℝ (E i))
    (g : ℕ → ∀ i, StrongDual ℝ (E i))
    {T : ℕ} (hT : 0 < T) (i : ι) {u : E i} (hu : u ∈ K i)
    (hM : ∀ j, IsQuadraticFenchelCoupling (M j) c)
    (hg_bd : ∀ t < T, ∀ j, ‖g t j‖ ≤ G)
    (hlip : ∀ t, t + 1 < T →
      let η : ℝ := (Real.sqrt (Real.sqrt (T : ℝ)))⁻¹
      ‖g (t + 1) i - g t i‖ ^ 2 ≤
        L ^ 2 * ∑ j : ι,
          ‖optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) (t + 1) -
            optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j)
              (fun k ↦ η • match k with | 0 => 0 | k' + 1 => g k' j) t‖ ^ 2) :
    let η : ℝ := (Real.sqrt (Real.sqrt (T : ℝ)))⁻¹
    let m : ℕ → ∀ j, StrongDual ℝ (E j) := fun k j ↦ match k with | 0 => 0 | k' + 1 => g k' j
    let x : ℕ → ∀ j, E j := fun t j ↦
      optimisticFTRL (M j) (y₀ j) (fun k ↦ η • g k j) (fun k ↦ η • m k j) t
    ∑ t ∈ range T, g t i (x t i - u) ≤
      ((M i).fenchelCoupling u (y₀ i) + G ^ 2 / (2 * c) +
        9 * (Fintype.card ι : ℝ) * L ^ 2 * G ^ 2 / (8 * c ^ 3)) *
        Real.sqrt (Real.sqrt (T : ℝ)) := by
  intro η m x
  set q : ℝ := Real.sqrt (Real.sqrt (T : ℝ))
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hq_ge1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hT_ge1)
  have hq_pos : 0 < q := by linarith
  have hη_pos : 0 < η := inv_pos.mpr hq_pos
  have hη_le1 : η ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
  have hq4 : q ^ 4 = (T : ℝ) := by
    have h1 : q ^ 2 = Real.sqrt (T : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Real.sqrt (T : ℝ) ^ 2 := by rw [h1]
      _ = (T : ℝ) := Real.sq_sqrt (by linarith)
  have hrvu := optimisticFTRL_rvu_regret_le (hM i) hc hη_pos (y₀ i) (fun k ↦ g k i)
    (fun k ↦ m k i) T hu
  have hstab_nn : 0 ≤ c / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) i - x t i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmove : ∀ t, t + 1 < T → ∀ j : ι, ‖x (t + 1) j - x t j‖ ≤ 3 * η * G / (2 * c) := by
    intro t ht j
    have hch := norm_choice_sub_le_of_isQuadratic (hM j) hc
      (dualAveragingScore (y₀ j) (fun k ↦ η • g k j) (t + 1) - η • m (t + 1) j)
      (dualAveragingScore (y₀ j) (fun k ↦ η • g k j) t - η • m t j)
    have hdiff : (dualAveragingScore (y₀ j) (fun k ↦ η • g k j) (t + 1) - η • m (t + 1) j) -
        (dualAveragingScore (y₀ j) (fun k ↦ η • g k j) t - η • m t j) =
        η • (m t j - g t j - m (t + 1) j) := by
      rw [dualAveragingScore_succ]; simp only [smul_sub]; abel
    have hmt : ‖m t j‖ ≤ G := by
      cases t with
      | zero => simp [m, hG]
      | succ k => exact hg_bd k (by omega) j
    have hmt1 : ‖m (t + 1) j‖ ≤ G := hg_bd t (by omega) j
    have hgt : ‖g t j‖ ≤ G := hg_bd t (by omega) j
    have hnorm : ‖η • (m t j - g t j - m (t + 1) j)‖ ≤ 3 * η * G := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      have htri : ‖m t j - g t j - m (t + 1) j‖ ≤ 3 * G := by
        calc ‖m t j - g t j - m (t + 1) j‖
            ≤ ‖m t j - g t j‖ + ‖m (t + 1) j‖ := norm_sub_le _ _
          _ ≤ (‖m t j‖ + ‖g t j‖) + ‖m (t + 1) j‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (G + G) + G := by linarith
          _ = 3 * G := by ring
      nlinarith
    exact hch.trans (by rw [hdiff]; exact div_le_div_of_nonneg_right hnorm (by positivity))
  have hvar_bd : ∑ t ∈ range T, ‖g t i - m t i‖ ^ 2 ≤
      G ^ 2 + (T : ℝ) * (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    rw [Finset.sum_range_succ']
    have h0 : ‖g 0 i - m 0 i‖ ^ 2 ≤ G ^ 2 := by
      simpa [m] using pow_le_pow_left₀ (norm_nonneg _) (hg_bd 0 hT i) 2
    have hrest : ∑ t ∈ range n, ‖g (t + 1) i - m (t + 1) i‖ ^ 2 ≤
        (n : ℝ) * (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by
      calc ∑ t ∈ range n, ‖g (t + 1) i - m (t + 1) i‖ ^ 2
          ≤ ∑ _t ∈ range n, (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht' : t + 1 < n + 1 := by have := Finset.mem_range.mp ht; omega
            refine (hlip t ht').trans ?_
            calc L ^ 2 * ∑ j : ι, ‖x (t + 1) j - x t j‖ ^ 2
                ≤ L ^ 2 * ∑ _j : ι, (3 * η * G / (2 * c)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
                    pow_le_pow_left₀ (norm_nonneg _) (hmove t ht' j) 2) (sq_nonneg L)
              _ = (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ = (n : ℝ) * (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2 := by positivity
    nlinarith
  have hη_pow : η / (2 * c) * ((T : ℝ) * (Fintype.card ι : ℝ) * L ^ 2 *
      (3 * η * G / (2 * c)) ^ 2) =
      9 * (Fintype.card ι : ℝ) * L ^ 2 * G ^ 2 / (8 * c ^ 3) * q := by
    have hηT : η ^ 3 * (T : ℝ) = q := by
      have hη_def : η = q⁻¹ := rfl
      rw [hη_def, ← hq4]
      field_simp [hq_pos.ne']
    calc η / (2 * c) * ((T : ℝ) * (Fintype.card ι : ℝ) * L ^ 2 * (3 * η * G / (2 * c)) ^ 2)
        = (9 * (Fintype.card ι : ℝ) * L ^ 2 * G ^ 2 / (8 * c ^ 3)) * (η ^ 3 * (T : ℝ)) := by
          field_simp [hc.ne']; ring
      _ = 9 * (Fintype.card ι : ℝ) * L ^ 2 * G ^ 2 / (8 * c ^ 3) * q := by rw [hηT]
  have h1 : (M i).fenchelCoupling u (y₀ i) / η = (M i).fenchelCoupling u (y₀ i) * q := by
    dsimp only [η]; rw [div_inv_eq_mul]
  have h2 : η / (2 * c) * G ^ 2 ≤ G ^ 2 / (2 * c) * q := by
    have hηq : η ≤ q := hη_le1.trans hq_ge1
    have heq : η / (2 * c) * G ^ 2 = G ^ 2 / (2 * c) * η := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hηq (by positivity)
  have hvar_mul : η / (2 * c) * ∑ t ∈ range T, ‖g t i - m t i‖ ^ 2 ≤
      η / (2 * c) * G ^ 2 +
        9 * (Fintype.card ι : ℝ) * L ^ 2 * G ^ 2 / (8 * c ^ 3) * q := by
    have h0 := mul_le_mul_of_nonneg_left hvar_bd (by positivity : 0 ≤ η / (2 * c))
    rw [mul_add, hη_pow] at h0
    exact h0
  linarith [hrvu, hstab_nn, hvar_mul, h1, h2]

end MultiplayerRVU

end OptimizationDynamics.Game
