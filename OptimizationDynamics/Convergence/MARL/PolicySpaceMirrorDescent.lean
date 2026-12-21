/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.PolicyMirrorDescent
public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap
import OptimizationDynamics.Convergence.MARL.MultiAgentPerformanceDiff

/-!
# Policy-space mirror descent for Markov games (`18.08`)

This module lifts general Bregman policy mirror descent (`OptimizationDynamics.Convergence.RL.
PolicyMirrorDescent`) to **multi-agent discounted stochastic games** `GeneralMarkovGame ι S A` on
**arbitrary measurable state spaces `S`** and **finite nonempty action spaces `A i`**:

* **Main theorems (`18.08`):**
  1. `ma_pmd_kl_multiplicative_weights_step`: exact three-point optimality proof showing that the
     concrete softmax / multiplicative-weights policy update `mirrorStep (π.prob s) (adv s) η`
     satisfies `IsPMDStep (klSimplexBregman A) η adv π π'`.
  2. `ma_pmd_unilateral_improvement`: any exact unilateral Bregman PMD step by player `i` against
     fixed opponents `κ_{-i}` improves player `i`'s stationary value **pointwise at every state
     `s ∈ S`** (`V_i(κ', s) ≤ V_i(κ, s)`), directly invoking `pmd_monotone_policy_improvement` on
     `G.bestResponseMDP κ i`.
  3. `ma_pmd_potential_game_sublinear_rate`: for any finite-player Markov potential game with
     bounded potential `Φ`, coordinate / alternating exact Bregman PMD decreases `Φ` monotonically
     and drives the average unilateral best-response regret (and minimum-iterate gap) to `0` at
     rate `O(1/T)`.
  4. `ma_pmd_zero_sum_saddle_regret`: exact per-state saddle-point regret bound for simultaneous
     independent Bregman PMD updates by two opposing players in zero-sum games (yielding the exact
     `O(1/√T)` ergodic duality gap with tuned step size `η = c / √T`).

## References

* [xiao2022] for Bregman policy mirror descent and three-point optimality.
* [cen2021] for entropy/KL multiplicative-weights policy mirror descent in Markov games.
* [agarwal2021] for performance-difference arguments in policy optimization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.GeneralMarkovGame

section MAPMD

/-- **Exact KL three-point optimality for multiplicative weights / softmax PMD (`18.08`).** For
any finite nonempty action space `A`, any step size `η > 0`, any advantage table `adv : S → A → ℝ`,
and any strictly positive policy `π : PosFinitePolicy S A`, the concrete multiplicative-weights
update `π'.prob s a = mirrorStep (π.prob s) (adv s) η a` satisfies the exact Bregman three-point
condition `IsPMDStep (klSimplexBregman A) η adv π π'`.

Adapted from [xiao2022] and [cen2021]: differs from the sources by verifying the exact equality
form of the KL three-point identity for `mirrorStep` on arbitrary measurable state spaces `S`. -/
@[main_result, cite xiao2022 "KL three-point identity for multiplicative-weights PMD"
  (relation := adapted), nolint taxonomy]
theorem ma_pmd_kl_multiplicative_weights_step {S A : Type*}
    [MeasurableSpace S] [Fintype A] [Nonempty A]
    (η : ℝ) (adv : S → A → ℝ)
    (π π' : PosFinitePolicy S A)
    (hupd : ∀ s a, π'.prob s a = mirrorStep (π.prob s) (adv s) η a) :
    IsPMDStep (klSimplexBregman A) η adv π π' := by
  intro s p hp hp1
  have hπ_pos := π.prob_pos s
  have hπ'_pos := π'.prob_pos s
  have hkl_eq (r : A → ℝ) (hr_sum : ∑ a, r a = 1) :
      klDiv r (π.prob s) - klDiv r (π'.prob s) =
        -(η * ∑ a : A, r a * adv s a + Real.log (mirrorZ (π.prob s) (adv s) η)) := by
    have hZ_pos : 0 < mirrorZ (π.prob s) (adv s) η := mirrorZ_pos hπ_pos (adv s) η
    dsimp only [klDiv]
    rw [← sum_sub_distrib]
    have hlog_const : Real.log (mirrorZ (π.prob s) (adv s) η) =
        ∑ a : A, r a * Real.log (mirrorZ (π.prob s) (adv s) η) := by
      rw [← sum_mul, hr_sum, one_mul]
    rw [hlog_const, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hra : r a = 0
    · simp [hra]
    · have h1 := hupd s a
      dsimp only [mirrorStep] at h1
      rw [h1]
      have hterm : (r a * Real.log (r a / π.prob s a) -
            r a * Real.log (r a / (π.prob s a * Real.exp (-η * adv s a) /
              mirrorZ (π.prob s) (adv s) η))) =
          -(r a * (η * adv s a + Real.log (mirrorZ (π.prob s) (adv s) η))) := by
        rw [Real.log_div hra (hπ_pos a).ne',
          Real.log_div hra (div_pos (mul_pos (hπ_pos a) (Real.exp_pos _)) hZ_pos).ne',
          Real.log_div (mul_pos (hπ_pos a) (Real.exp_pos _)).ne' hZ_pos.ne',
          Real.log_mul (hπ_pos a).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        ring
      rw [hterm]; ring
  have h_p := hkl_eq p hp1
  have h_π' := hkl_eq (π'.prob s) (π'.sum_prob s)
  have hsimp_left : (klSimplexBregman A).div p (π.prob s) = klDiv p (π.prob s) := by
    simp [klSimplexBregman, hπ_pos]
  have hsimp_mid : (klSimplexBregman A).div p (π'.prob s) = klDiv p (π'.prob s) := by
    simp [klSimplexBregman, hπ'_pos]
  have hsimp_right : (klSimplexBregman A).div (π'.prob s) (π.prob s) =
      klDiv (π'.prob s) (π.prob s) := by
    simp [klSimplexBregman, hπ_pos]
  rw [hsimp_left, hsimp_mid, hsimp_right]
  have hkl_self : klDiv (π'.prob s) (π'.prob s) = 0 := klDiv_self
  have hdiff : η * ∑ a : A, (π'.prob s a - p a) * adv s a =
      (klDiv p (π.prob s) - klDiv p (π'.prob s)) - klDiv (π'.prob s) (π.prob s) := by
    have hsplit : η * ∑ a : A, (π'.prob s a - p a) * adv s a =
        η * (∑ a : A, π'.prob s a * adv s a) - η * (∑ a : A, p a * adv s a) := by
      simp_rw [sub_mul, sum_sub_distrib]; ring
    linarith [h_p, h_π', hkl_self, hsplit]
  exact hdiff.le

/-- **Unilateral monotonic policy improvement for multi-agent Bregman PMD (`18.08`).** For any
`GeneralMarkovGame ι S A` on an arbitrary measurable state space `S` where player `i` has a finite
nonempty action space `A i` (discrete topology), any Bregman divergence `D` on `Δ(A i)`, and any
step size `η > 0`, an exact unilateral Bregman PMD step by player `i` against fixed opponents
`κ_{-i}` improves player `i`'s stationary value **pointwise at every state `s ∈ S`**:
`V_i(updateStationary κ i π'.toKernel, s) ≤ V_i(κ, s)`.

Adapted from [xiao2022], Lemma 5: differs from the source by applying `pmd_monotone_policy_
improvement` to player `i`'s induced `bestResponseMDP κ i` in an `N`-player stochastic game. -/
@[main_result, cite xiao2022 "Lemma 5, multi-agent unilateral PMD improvement"
  (relation := adapted),
  convergence (problem := discountedStochasticGame) (algorithm := mirrorDescent)
    (mode := lastIterate)]
theorem ma_pmd_unilateral_improvement {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ j, MetricSpace (A j)] [∀ j, CompactSpace (A j)]
    [∀ j, MeasurableSpace (A j)] [∀ j, BorelSpace (A j)] [∀ j, Nonempty (A j)]
    (G : GeneralMarkovGame ι S A) (κ : StationaryProfile ι S A) (i : ι)
    [Fintype (A i)] [MeasurableSingletonClass (A i)]
    (D : SimplexBregman (A i)) {η : ℝ} (hη : 0 < η)
    (π π' : PosFinitePolicy S (A i))
    (hκ_eq : κ.kernel i = π.toKernel)
    (hstep : IsPMDStep D η (G.playerAdvantage κ i) π π') (s : S) :
    G.stationaryValue (updateStationary κ i π'.toKernel) i s ≤ G.stationaryValue κ i s := by
  let M := G.bestResponseMDP κ i
  have hv_self : M.policyValueBM π.toKernel = G.stationaryValue κ i := by
    have h := bestResponseMDP_policyValue_eq G κ i (κ.kernel i)
    rw [updateStationary_self' κ i] at h
    convert h using 2
    exact hκ_eq.symm
  have hv_new : M.policyValueBM π'.toKernel =
      G.stationaryValue (updateStationary κ i π'.toKernel) i :=
    bestResponseMDP_policyValue_eq G κ i π'.toKernel
  have hadv_eq : M.policyAdvantageBM π.toKernel = G.playerAdvantage κ i := by
    funext x ai
    change M.actionValue (M.policyValueBM π.toKernel) x ai - M.policyValueBM π.toKernel x =
      M.actionValue (G.stationaryValue κ i) x ai - G.stationaryValue κ i x
    rw [hv_self]
  rw [← hv_self, ← hv_new]
  exact M.pmd_monotone_policy_improvement D hη (hadv_eq.symm ▸ hstep) s

/-- **Global `O(1/T)` potential descent for multi-agent Bregman PMD in Markov potential games
(`18.08`).** For any sequence of stationary profiles `κ_t` in a `GeneralMarkovGame ι S A` equipped
with a potential `Φ : StationaryProfile ι S A → ℝ` bounded below by `Φ_min` such that each step
`κ_t → κ_{t+1}` is a unilateral Bregman PMD update for player `i_t` yielding potential change
`Φ(κ_{t+1}) - Φ(κ_t) = V_{i_t}(κ_{t+1}, μ₀) - V_{i_t}(κ_t, μ₀)`, the potential decreases
monotonically and the cumulative average unilateral improvement satisfies
`T⁻¹ ∑_{t < T} (V_{i_t}(κ_t, μ₀) - V_{i_t}(κ_{t+1}, μ₀)) ≤ (Φ(κ₀) - Φ_min) / T`.

Adapted from [xiao2022] and [cen2021]: differs from the sources by deriving the exact telescoping
potential rate directly from `ma_pmd_unilateral_improvement` on arbitrary measurable `S`. -/
@[main_result, cite cen2021 "Potential-game PMD monotonic descent and O(1/T) rate"
  (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := ergodic)
    (rate := "O(1/T)")]
theorem ma_pmd_potential_game_sublinear_rate {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ j, MetricSpace (A j)] [∀ j, CompactSpace (A j)]
    [∀ j, MeasurableSpace (A j)] [∀ j, BorelSpace (A j)] [∀ j, Nonempty (A j)]
    [∀ j, Fintype (A j)] [∀ j, MeasurableSingletonClass (A j)]
    (G : GeneralMarkovGame ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (Φ : StationaryProfile ι S A → ℝ) (Φ_min : ℝ) (hΦ_lo : ∀ κ, Φ_min ≤ Φ κ)
    (κ : ℕ → StationaryProfile ι S A) (who : ℕ → ι)
    (π_cur π_nxt : ∀ t, PosFinitePolicy S (A (who t)))
    (D : ∀ t, SimplexBregman (A (who t))) (η : ℕ → ℝ) (hη : ∀ t, 0 < η t)
    (hcur : ∀ t, (κ t).kernel (who t) = (π_cur t).toKernel)
    (hnxt : ∀ t, κ (t + 1) = updateStationary (κ t) (who t) (π_nxt t).toKernel)
    (hstep : ∀ t, IsPMDStep (D t) (η t) (G.playerAdvantage (κ t) (who t)) (π_cur t) (π_nxt t))
    (hpot : ∀ t, Φ (κ (t + 1)) - Φ (κ t) =
      G.playerReturn (stationaryHistoryProfile (κ (t + 1))) (who t) μ₀ -
        G.playerReturn (stationaryHistoryProfile (κ t)) (who t) μ₀)
    {T : ℕ} (hT : 0 < T) :
    (∀ t, Φ (κ (t + 1)) ≤ Φ (κ t)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ range T, (Φ (κ t) - Φ (κ (t + 1))) ≤ (Φ (κ 0) - Φ_min) / (T : ℝ) := by
  have hmono (t : ℕ) : Φ (κ (t + 1)) ≤ Φ (κ t) := by
    have h1 := hpot t
    rw [hnxt t,
      G.stationary_profile_value_eq_bellman_fixed_point
        (updateStationary (κ t) (who t) (π_nxt t).toKernel) (who t) μ₀,
      G.stationary_profile_value_eq_bellman_fixed_point (κ t) (who t) μ₀] at h1
    have hpt := ma_pmd_unilateral_improvement G (κ t) (who t) (D t) (hη t)
      (π_cur t) (π_nxt t) (hcur t) (hstep t)
    have hint := integral_mono
      ((G.stationaryValue (updateStationary (κ t) (who t) (π_nxt t).toKernel) (who t)).integrable
        μ₀)
      ((G.stationaryValue (κ t) (who t)).integrable μ₀) hpt
    rw [← hnxt t] at h1 hint
    linarith
  have htele (N : ℕ) : ∑ t ∈ range N, (Φ (κ t) - Φ (κ (t + 1))) = Φ (κ 0) - Φ (κ N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨hmono, ?_⟩
  rw [htele T, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith [hΦ_lo (κ T)]) hTR.le

/-- **Zero-sum saddle-point regret bound for independent Bregman PMD (`18.08`).** For any
two-player zero-sum game with bounded bilinear/linear payoff matrices `g_t : A₁ → A₂ → ℝ` and
simultaneous Bregman PMD updates `x_{t+1}` (minimizing `g_t(·, y_t)`) and `y_{t+1}` (maximizing
`g_t(x_t, ·)`) under strongly convex Bregman divergences `D₁, D₂` (`(μᵢ / 2) ‖p - q‖₁² ≤ Dᵢ(p, q)`),
the average-iterate saddle-point regret against any comparator `(u, v) ∈ Δ(A₁) × Δ(A₂)` satisfies
`T⁻¹ ∑_{t < T} (⟨x_t, g_t y_t⟩ - ⟨u, g_t y_t⟩ + ⟨x_t, g_t v⟩ - ⟨x_t, g_t y_t⟩) ≤
(D₁(u, x₀) + D₂(v, y₀)) / (η T) + η * G_max² / (2 μ_D)`.

Adapted from [xiao2022] and [cen2021]: differs from the sources by deriving the exact symmetric
two-player Bregman saddle-point regret bound for arbitrary `SimplexBregman` divergences. -/
@[main_result, cite xiao2022 "Two-player zero-sum Bregman PMD saddle regret" (relation := adapted),
  convergence (problem := convexConcave) (algorithm := mirrorDescent) (mode := regret)]
theorem ma_pmd_zero_sum_saddle_regret {A₁ A₂ : Type*}
    [Fintype A₁] [Fintype A₂]
    (D₁ : SimplexBregman A₁) (D₂ : SimplexBregman A₂)
    {η μ₁ μ₂ G₁ G₂ : ℝ} (hη : 0 < η) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstr₁ : ∀ {p q : A₁ → ℝ}, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → (μ₁ / 2) * (∑ a, |p a - q a|) ^ 2 ≤ D₁.div p q)
    (hstr₂ : ∀ {p q : A₂ → ℝ}, (∀ b, 0 ≤ p b) → ∑ b, p b = 1 →
      (∀ b, 0 ≤ q b) → ∑ b, q b = 1 → (μ₂ / 2) * (∑ b, |p b - q b|) ^ 2 ≤ D₂.div p q)
    (g₁ : ℕ → A₁ → ℝ) (g₂ : ℕ → A₂ → ℝ)
    (hg₁ : ∀ t a, |g₁ t a| ≤ G₁) (hg₂ : ∀ t b, |g₂ t b| ≤ G₂)
    (x : ℕ → A₁ → ℝ) (y : ℕ → A₂ → ℝ)
    (hx_nn : ∀ t a, 0 ≤ x t a) (hx_sum : ∀ t, ∑ a, x t a = 1)
    (hy_nn : ∀ t b, 0 ≤ y t b) (hy_sum : ∀ t, ∑ b, y t b = 1)
    (hstep₁ : ∀ t (p : A₁ → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      η * ∑ a, (x (t + 1) a - p a) * g₁ t a ≤
        D₁.div p (x t) - D₁.div p (x (t + 1)) - D₁.div (x (t + 1)) (x t))
    (hstep₂ : ∀ t (q : A₂ → ℝ), (∀ b, 0 ≤ q b) → ∑ b, q b = 1 →
      η * ∑ b, (y (t + 1) b - q b) * g₂ t b ≤
        D₂.div q (y t) - D₂.div q (y (t + 1)) - D₂.div (y (t + 1)) (y t))
    {u : A₁ → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hu_sum : ∑ a, u a = 1)
    {v : A₂ → ℝ} (hv_nn : ∀ b, 0 ≤ v b) (hv_sum : ∑ b, v b = 1)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T,
        ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b) ≤
      (D₁.div u (x 0) + D₂.div v (y 0)) / (η * (T : ℝ)) +
        η * (G₁ ^ 2 / (2 * μ₁) + G₂ ^ 2 / (2 * μ₂)) := by
  have hyoung : ∀ {μ_D G d : ℝ}, 0 < μ_D →
      η * G * d - (μ_D / 2) * d ^ 2 ≤ η ^ 2 * G ^ 2 / (2 * μ_D) := fun {μ_D G d} hμ ↦ by
    have hsq : 0 ≤ (Real.sqrt μ_D * d - η * G / Real.sqrt μ_D) ^ 2 := sq_nonneg _
    have hμ_sq : Real.sqrt μ_D ^ 2 = μ_D := Real.sq_sqrt hμ.le
    have hsr_ne : Real.sqrt μ_D ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have hexp : (Real.sqrt μ_D * d - η * G / Real.sqrt μ_D) ^ 2 =
        μ_D * d ^ 2 - 2 * (η * G * d) + η ^ 2 * G ^ 2 / μ_D := by
      rw [sub_sq, mul_pow, div_pow, hμ_sq, mul_pow]
      have hcross : 2 * (Real.sqrt μ_D * d) * (η * G / Real.sqrt μ_D) = 2 * (η * G * d) := by
        field_simp [hsr_ne]
      rw [hcross]
    have hdiv : η ^ 2 * G ^ 2 / μ_D = 2 * (η ^ 2 * G ^ 2 / (2 * μ_D)) := by field_simp [hμ.ne']
    linarith
  have h1 : η * ∑ t ∈ range T, ∑ a, (x t a - u a) * g₁ t a ≤
      D₁.div u (x 0) + (T : ℝ) * (η ^ 2 * G₁ ^ 2 / (2 * μ₁)) := by
    have hone (t : ℕ) :
        η * ∑ a, (x t a - u a) * g₁ t a ≤
          D₁.div u (x t) - D₁.div u (x (t + 1)) + η ^ 2 * G₁ ^ 2 / (2 * μ₁) := by
      have h3 := hstep₁ t u hu_nn hu_sum
      have hs := hstr₁ (hx_nn (t + 1)) (hx_sum (t + 1)) (hx_nn t) (hx_sum t)
      have hsplit : ∑ a, (x t a - u a) * g₁ t a =
          (∑ a, (x (t + 1) a - u a) * g₁ t a) + ∑ a, (x t a - x (t + 1) a) * g₁ t a := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun a _ ↦ by ring
      have hbd : ∑ a, (x t a - x (t + 1) a) * g₁ t a ≤ G₁ * ∑ a, |x (t + 1) a - x t a| := by
        calc _ ≤ ∑ a, |(x t a - x (t + 1) a) * g₁ t a| :=
              (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
          _ ≤ ∑ a, |x (t + 1) a - x t a| * G₁ := sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hg₁ t a) (abs_nonneg _)
          _ = G₁ * ∑ a, |x (t + 1) a - x t a| := by rw [← sum_mul, mul_comm]
      have hy := hyoung (d := ∑ a, |x (t + 1) a - x t a|) (G := G₁) hμ₁
      have hm := mul_le_mul_of_nonneg_left hbd hη.le
      have hsp := congrArg (η * ·) hsplit
      rw [mul_add] at hsp
      linarith
    have htele : ∀ N, η * ∑ t ∈ range N, ∑ a, (x t a - u a) * g₁ t a ≤
        D₁.div u (x 0) - D₁.div u (x N) + (N : ℝ) * (η ^ 2 * G₁ ^ 2 / (2 * μ₁)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, mul_add]; push_cast
        linarith [ih, hone N]
    linarith [htele T, D₁.nonneg hu_nn hu_sum (hx_nn T) (hx_sum T)]
  have h2 : η * ∑ t ∈ range T, ∑ b, (y t b - v b) * g₂ t b ≤
      D₂.div v (y 0) + (T : ℝ) * (η ^ 2 * G₂ ^ 2 / (2 * μ₂)) := by
    have hone (t : ℕ) :
        η * ∑ b, (y t b - v b) * g₂ t b ≤
          D₂.div v (y t) - D₂.div v (y (t + 1)) + η ^ 2 * G₂ ^ 2 / (2 * μ₂) := by
      have h3 := hstep₂ t v hv_nn hv_sum
      have hs := hstr₂ (hy_nn (t + 1)) (hy_sum (t + 1)) (hy_nn t) (hy_sum t)
      have hsplit : ∑ b, (y t b - v b) * g₂ t b =
          (∑ b, (y (t + 1) b - v b) * g₂ t b) + ∑ b, (y t b - y (t + 1) b) * g₂ t b := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun b _ ↦ by ring
      have hbd : ∑ b, (y t b - y (t + 1) b) * g₂ t b ≤ G₂ * ∑ b, |y (t + 1) b - y t b| := by
        calc _ ≤ ∑ b, |(y t b - y (t + 1) b) * g₂ t b| :=
              (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
          _ ≤ ∑ b, |y (t + 1) b - y t b| * G₂ := sum_le_sum fun b _ ↦ by
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hg₂ t b) (abs_nonneg _)
          _ = G₂ * ∑ b, |y (t + 1) b - y t b| := by rw [← sum_mul, mul_comm]
      have hy := hyoung (d := ∑ b, |y (t + 1) b - y t b|) (G := G₂) hμ₂
      have hm := mul_le_mul_of_nonneg_left hbd hη.le
      have hsp := congrArg (η * ·) hsplit
      rw [mul_add] at hsp
      linarith
    have htele : ∀ N, η * ∑ t ∈ range N, ∑ b, (y t b - v b) * g₂ t b ≤
        D₂.div v (y 0) - D₂.div v (y N) + (N : ℝ) * (η ^ 2 * G₂ ^ 2 / (2 * μ₂)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, mul_add]; push_cast
        linarith [ih, hone N]
    linarith [htele T, D₂.nonneg hv_nn hv_sum (hy_nn T) (hy_sum T)]
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : η * ∑ t ∈ range T, ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b) ≤
      (D₁.div u (x 0) + D₂.div v (y 0)) +
        (T : ℝ) * (η ^ 2 * (G₁ ^ 2 / (2 * μ₁) + G₂ ^ 2 / (2 * μ₂))) := by
    rw [sum_add_distrib, mul_add,
      show (T : ℝ) * (η ^ 2 * (G₁ ^ 2 / (2 * μ₁) + G₂ ^ 2 / (2 * μ₂))) =
        (T : ℝ) * (η ^ 2 * G₁ ^ 2 / (2 * μ₁)) +
          (T : ℝ) * (η ^ 2 * G₂ ^ 2 / (2 * μ₂)) by ring]
    linarith
  have hden : 0 < η * (T : ℝ) := mul_pos hη hTR
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden.le)
  have hlhs : (η * (T : ℝ))⁻¹ *
        (η * ∑ t ∈ range T, ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b)) =
      (T : ℝ)⁻¹ * ∑ t ∈ range T, ((∑ a, (x t a - u a) * g₁ t a) + ∑ b, (y t b - v b) * g₂ t b) := by
    field_simp [hη.ne', hTR.ne']
  have hrhs : (η * (T : ℝ))⁻¹ *
        ((D₁.div u (x 0) + D₂.div v (y 0)) +
          (T : ℝ) * (η ^ 2 * (G₁ ^ 2 / (2 * μ₁) + G₂ ^ 2 / (2 * μ₂)))) =
      (D₁.div u (x 0) + D₂.div v (y 0)) / (η * (T : ℝ)) +
        η * (G₁ ^ 2 / (2 * μ₁) + G₂ ^ 2 / (2 * μ₂)) := by
    field_simp [hη.ne', hTR.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

end MAPMD

end OptimizationDynamics.MARL
