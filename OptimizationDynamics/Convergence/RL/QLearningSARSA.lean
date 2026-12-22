/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
import OptimizationDynamics.Probability.RobbinsSiegmund
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Asynchronous Q-Learning and GLIE SARSA Convergence (`15.09`–`15.10`)

Formalizes almost-sure convergence of asynchronous tabular Q-learning and single-step on-policy
SARSA on finite discounted Markov decision processes (`[watkins1992]`, `[tsitsiklis1994]`,
`[jaakkola1994]`, `[singh2000]`):

* **Stochastic contraction engine:**
  - `async_noise_ae_tendsto_zero`: for any random `ℱ`-adapted step sizes `0 ≤ α_n ≤ 1` and
    conditionally centered noise `ξ_n` with `μ[ξ_n² | ℱ_n] ≤ M_ξ²`, the recursion
    `W_{n+1} = (1 - α_n) W_n + α_n ξ_n` satisfies `W_n → 0` a.s. on `{∑ α_n = ∞, ∑ α_n² < ∞}`,
    proved via `MeasureTheory.robbinsSiegmund`.
  - `pathwise_sup_norm_contraction_with_noise`: deterministic Jaakkola–Jordan–Singh / Tsitsiklis
    contraction-with-vanishing-perturbation lemma on any finite type `ι`.
  - `async_sup_norm_sa_ae_tendsto`: general almost-sure convergence of asynchronous stochastic
    approximation for any `γ`-contraction `T : (ι → ℝ) → (ι → ℝ)` in the supremum norm with
    random `ℱ`-adapted step sizes `α_n(i) ∈ [0, 1]` and vanishing drift perturbation `e_n → 0`.

* **`15.09` (Q-learning convergence):**
  - `bellmanQOpt`: `(T* Q)(s, a) = r(s, a) + γ ∑_{s'} P(s, a, s') max_{a'} Q(s', a')`.
  - `bellman_q_optimality_contraction`: `γ`-contraction in `ℓ_∞` and unique fixed point `Q*`.
  - `q_learning_asynchronous_almost_sure_convergence`: full asynchronous stochastic Q-learning
    converges `Q_n → Q*` almost surely under random `ℱ`-adapted `α_n(s, a) ∈ [0, 1]`,
    `∑_n α_n(s, a) = ∞`, and `∑_n α_n(s, a)² < ∞` a.s.

* **`15.10` (SARSA convergence):**
  - `bellmanQPolicy`: `(T^π Q)(s, a) = r(s, a) + γ ∑_{s', a'} P(s, a, s') π(s', a') Q(s', a')`.
  - `sarsa_policy_bellman_contraction`: `γ`-contraction in `ℓ_∞`, unique fixed point `Q^π`, and
    `ℓ_1` policy sensitivity bound.
  - `sarsa_fixed_policy_almost_sure_convergence`: asynchronous on-policy SARSA under any fixed
    policy `π` converges `Q_n → Q^π` almost surely.
  - `sarsa_glie_almost_sure_convergence`: asynchronous GLIE SARSA converges `Q_n → Q*` almost
    surely whenever the expected greedy gap tends to `0` a.s.
  - `glie_epsilon_greedy_gap_bound`: explicit `ε_n`-greedy policies with `ε_n → 0` satisfy the
    GLIE greedy-gap condition.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology

namespace OptimizationDynamics.RL.QLearningSARSA

/-! ### Part 1: Finite discounted MDP and Bellman operators -/

/-- A finite discounted Markov decision process with reward `r`, stochastic transition kernel `P`,
and discount factor `γ ∈ [0, 1)`. -/
structure FiniteDiscountedMDP (S A : Type*) [Fintype S] [Fintype A] [Nonempty A] where
  /-- One-step reward function `r(s, a)`. -/
  reward : S → A → ℝ
  /-- Transition probabilities `P(s, a, s')`. -/
  trans : S → A → S → ℝ
  /-- Discount factor `γ`. -/
  discount : ℝ
  /-- Nonnegativity of transition probabilities. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- Rows of the transition kernel sum to `1`. -/
  trans_sum : ∀ s a, ∑ s' : S, trans s a s' = 1
  /-- Nonnegativity of discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict discount contraction `γ < 1`. -/
  discount_lt_one : discount < 1

attribute [nolint provenance taxonomy] FiniteDiscountedMDP.trans_nonneg
  FiniteDiscountedMDP.trans_sum FiniteDiscountedMDP.discount_nonneg
  FiniteDiscountedMDP.discount_lt_one FiniteDiscountedMDP.mk.inj
  FiniteDiscountedMDP.mk.injEq FiniteDiscountedMDP.mk.sizeOf_spec

/-- A stationary randomized policy `π(s, a)` on finite state and action spaces. -/
structure StationaryPolicy (S A : Type*) [Fintype A] where
  /-- Action probabilities `π(s, a)`. -/
  prob : S → A → ℝ
  /-- Nonnegativity of action probabilities. -/
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  /-- Action probabilities sum to `1` at every state. -/
  prob_sum : ∀ s, ∑ a : A, prob s a = 1

attribute [nolint provenance taxonomy] StationaryPolicy.prob_nonneg
  StationaryPolicy.prob_sum StationaryPolicy.mk.inj
  StationaryPolicy.mk.injEq StationaryPolicy.mk.sizeOf_spec

/-- Maximum Q-value `max_{a'} Q(s', a')` at state `s'`. -/
noncomputable def maxQ {S A : Type*} [Fintype A] [Nonempty A] (Q : S → A → ℝ) (s' : S) : ℝ :=
  univ.sup' univ_nonempty fun a' ↦ Q s' a'

private lemma abs_maxQ_sub_le {S A : Type*} [Fintype A] [Nonempty A]
    (Q₁ Q₂ : S → A → ℝ) (s' : S) {d : ℝ} (hd : ∀ a', |Q₁ s' a' - Q₂ s' a'| ≤ d) :
    |maxQ Q₁ s' - maxQ Q₂ s'| ≤ d := by
  have h1 : maxQ Q₁ s' ≤ maxQ Q₂ s' + d := by
    refine Finset.sup'_le _ _ fun a' _ ↦ ?_
    have hle : Q₁ s' a' - Q₂ s' a' ≤ d := (le_abs_self _).trans (hd a')
    have hsup : Q₂ s' a' ≤ maxQ Q₂ s' := Finset.le_sup' (fun b ↦ Q₂ s' b) (mem_univ a')
    linarith
  have h2 : maxQ Q₂ s' ≤ maxQ Q₁ s' + d := by
    refine Finset.sup'_le _ _ fun a' _ ↦ ?_
    have hle : Q₂ s' a' - Q₁ s' a' ≤ d := by
      have h' := hd a'; rw [abs_sub_comm] at h'; exact (le_abs_self _).trans h'
    have hsup : Q₁ s' a' ≤ maxQ Q₁ s' := Finset.le_sup' (fun b ↦ Q₁ s' b) (mem_univ a')
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Optimality Q-Bellman operator
`(T* Q)(s, a) = r(s, a) + γ ∑_{s'} P(s, a, s') max_{a'} Q(s', a')`. -/
noncomputable def bellmanQOpt {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : FiniteDiscountedMDP S A) (Q : S × A → ℝ) (p : S × A) : ℝ :=
  M.reward p.1 p.2 + M.discount * ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry Q) s'

/-- Policy evaluation Q-Bellman operator
`(T^π Q)(s, a) = r(s, a) + γ ∑_{s'} P(s, a, s') ∑_{a'} π(s', a') Q(s', a')`. -/
noncomputable def bellmanQPolicy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : FiniteDiscountedMDP S A) (π : StationaryPolicy S A) (Q : S × A → ℝ) (p : S × A) : ℝ :=
  M.reward p.1 p.2 +
    M.discount * ∑ s' : S, M.trans p.1 p.2 s' * ∑ a' : A, π.prob s' a' * Q (s', a')

/-! ### Part 2: Asynchronous stochastic contraction engine -/

/-- Almost-sure convergence to `0` of a scalar noise recursion
`W (n + 1) = (1 - α n) * W n + α n * ξ n` with random `ℱ`-adapted step sizes `0 ≤ α n ≤ 1` and
conditionally centered noise `μ[ξ n | ℱ n] = 0`, `μ[ξ n ^ 2 | ℱ n] ≤ Mξ ^ 2`. -/
private lemma async_noise_ae_tendsto_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {α W ξ : ℕ → Ω → ℝ} {Mξ : ℝ}
    (hαm : StronglyAdapted ℱ α) (hWm : StronglyAdapted ℱ W)
    (hα0 : ∀ n ω, 0 ≤ α n ω) (hα1 : ∀ n ω, α n ω ≤ 1)
    (hW0 : MemLp (W 0) 2 μ) (hξ : ∀ n, MemLp (ξ n) 2 μ)
    (hupd : ∀ n ω, W (n + 1) ω = (1 - α n ω) * W n ω + α n ω * ξ n ω)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ξ n ω ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Mξ ^ 2) :
    ∀ᵐ ω ∂μ, (¬ Summable fun n ↦ α n ω) → (Summable fun n ↦ α n ω ^ 2) →
      Tendsto (fun n ↦ W n ω) atTop (𝓝 0) := by
  have hL2 : ∀ n, MemLp (W n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hW0
    | succ n ih =>
      refine (ih.norm.add (hξ n).norm).of_le
        ((hWm (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [hupd n ω]
      have h1 : 0 ≤ 1 - α n ω := sub_nonneg.mpr (hα1 n ω)
      have h2 : 0 ≤ α n ω := hα0 n ω
      have hnn : 0 ≤ ‖W n ω‖ + ‖ξ n ω‖ := by positivity
      change ‖(1 - α n ω) * W n ω + α n ω * ξ n ω‖ ≤ ‖‖W n ω‖ + ‖ξ n ω‖‖
      rw [Real.norm_of_nonneg hnn]
      calc ‖(1 - α n ω) * W n ω + α n ω * ξ n ω‖
          ≤ |(1 - α n ω) * W n ω| + |α n ω * ξ n ω| := abs_add_le _ _
        _ = (1 - α n ω) * ‖W n ω‖ + α n ω * ‖ξ n ω‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, Real.norm_eq_abs,
              Real.norm_eq_abs]
        _ ≤ 1 * ‖W n ω‖ + 1 * ‖ξ n ω‖ := by
            gcongr <;> linarith [hα0 n ω, hα1 n ω]
        _ = ‖W n ω‖ + ‖ξ n ω‖ := by ring
  let V : ℕ → Ω → ℝ := fun n ω ↦ W n ω ^ 2
  let b : ℕ → Ω → ℝ := fun n ω ↦ Mξ ^ 2 * α n ω ^ 2
  let c : ℕ → Ω → ℝ := fun n ω ↦ α n ω * W n ω ^ 2
  have hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + 0) * V n ω + b n ω - c n ω := by
    intro n
    have hcoeff_m : StronglyMeasurable[ℱ n] fun ω ↦ 2 * α n ω * (1 - α n ω) * W n ω :=
      (((stronglyMeasurable_const.mul (hαm n)).mul (stronglyMeasurable_const.sub (hαm n))).mul
        (hWm n))
    have hW2_m : StronglyMeasurable[ℱ n] fun ω ↦ (1 - α n ω) ^ 2 * W n ω ^ 2 :=
      ((stronglyMeasurable_const.sub (hαm n)).pow 2).mul ((hWm n).pow 2)
    have hα2_m : StronglyMeasurable[ℱ n] fun ω ↦ α n ω ^ 2 := (hαm n).pow 2
    have hW2_int : Integrable (fun ω ↦ (1 - α n ω) ^ 2 * W n ω ^ 2) μ := by
      refine (hL2 n).norm.integrable_sq.mono' (hW2_m.mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have h1 : 0 ≤ 1 - α n ω := sub_nonneg.mpr (hα1 n ω)
      have hsq : (1 - α n ω) ^ 2 ≤ 1 := by nlinarith [hα0 n ω, hα1 n ω]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (W n ω)]
    have hcross_int : Integrable (fun ω ↦ (2 * α n ω * (1 - α n ω) * W n ω) * ξ n ω) μ := by
      refine ((hL2 n).norm.integrable_sq.add (hξ n).norm.integrable_sq).mono'
        ((hcoeff_m.mono (ℱ.le n)).aestronglyMeasurable.mul (hξ n).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      have hbd : |2 * α n ω * (1 - α n ω)| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [hα0 n ω, hα1 n ω])]
        nlinarith [sq_nonneg (α n ω - 1 / 2)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |2 * α n ω * (1 - α n ω)| * |W n ω| * |ξ n ω|
          ≤ 1 * |W n ω| * |ξ n ω| := by gcongr
        _ ≤ ‖W n ω‖ ^ 2 + ‖ξ n ω‖ ^ 2 := by
            simp only [Real.norm_eq_abs]
            nlinarith [sq_nonneg (|W n ω| - |ξ n ω|), abs_nonneg (W n ω), abs_nonneg (ξ n ω)]
    have hnoise_int : Integrable (fun ω ↦ α n ω ^ 2 * ξ n ω ^ 2) μ := by
      have hξ2_int : Integrable (fun ω ↦ ξ n ω ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hξ n).norm.integrable_sq
      refine hξ2_int.mono'
        ((hα2_m.mono (ℱ.le n)).aestronglyMeasurable.mul hξ2_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      have hsq : α n ω ^ 2 ≤ 1 := by nlinarith [hα0 n ω, hα1 n ω]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (ξ n ω)]
    have hdecomp : V (n + 1) =
        ((fun ω ↦ (1 - α n ω) ^ 2 * W n ω ^ 2) +
          (fun ω ↦ (2 * α n ω * (1 - α n ω) * W n ω) * ξ n ω)) +
        (fun ω ↦ α n ω ^ 2 * ξ n ω ^ 2) := funext fun ω ↦ by
      dsimp only [V, Pi.add_apply]; rw [hupd n ω]; ring
    have hce_add1 := condExp_add (hW2_int.add hcross_int) hnoise_int (ℱ n)
    have hce_add2 := condExp_add hW2_int hcross_int (ℱ n)
    have hce_W2 : μ[fun ω ↦ (1 - α n ω) ^ 2 * W n ω ^ 2 | ℱ n] =
        fun ω ↦ (1 - α n ω) ^ 2 * W n ω ^ 2 := condExp_of_stronglyMeasurable (ℱ.le n) hW2_m hW2_int
    have hce_cross : μ[fun ω ↦ (2 * α n ω * (1 - α n ω) * W n ω) * ξ n ω | ℱ n] =ᵐ[μ] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left hcoeff_m hcross_int
        ((hξ n).integrable (by norm_num))
      filter_upwards [hp, hmean n] with ω hω hm
      change μ[(fun ω' ↦ 2 * α n ω' * (1 - α n ω') * W n ω') * ξ n | ℱ n] ω = 0
      rw [hω, Pi.mul_apply, hm, Pi.zero_apply, mul_zero]
    have hce_noise : μ[fun ω ↦ α n ω ^ 2 * ξ n ω ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Mξ ^ 2 * α n ω ^ 2 := by
      have hξ2_int : Integrable (fun ω ↦ ξ n ω ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hξ n).norm.integrable_sq
      have hp := condExp_mul_of_stronglyMeasurable_left hα2_m hnoise_int hξ2_int
      filter_upwards [hp, hvar n] with ω hω hv
      change μ[(fun ω' ↦ α n ω' ^ 2) * (fun ω' ↦ ξ n ω' ^ 2) | ℱ n] ω ≤ Mξ ^ 2 * α n ω ^ 2
      rw [hω, Pi.mul_apply]
      calc α n ω ^ 2 * (μ[fun ω' ↦ ξ n ω' ^ 2 | ℱ n]) ω
          ≤ α n ω ^ 2 * Mξ ^ 2 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
        _ = Mξ ^ 2 * α n ω ^ 2 := by ring
    rw [hdecomp]
    filter_upwards [hce_add1, hce_add2, hce_cross, hce_noise] with ω ha1 ha2 hcr hn
    simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 hcr ⊢
    rw [ha1, ha2, hce_W2, hcr, add_zero]
    have hle1 : (1 - α n ω) ^ 2 ≤ 1 - α n ω := by nlinarith [hα0 n ω, hα1 n ω]
    have hmul : (1 - α n ω) ^ 2 * W n ω ^ 2 ≤ (1 - α n ω) * W n ω ^ 2 :=
      mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
    dsimp only [V, b, c]
    linarith
  have hrs := MeasureTheory.robbinsSiegmund (μ := μ) (ℱ := ℱ)
    (V := V) (a := fun _ _ ↦ 0) (b := b) (c := c)
    (fun n ↦ (hWm n).pow 2) (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ stronglyMeasurable_const.mul ((hαm n).pow 2))
    (fun n ↦ (hαm n).mul ((hWm n).pow 2))
    (fun n ω ↦ sq_nonneg _) (fun _ _ ↦ le_rfl)
    (fun n ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n ω ↦ mul_nonneg (hα0 n ω) (sq_nonneg _))
    (fun n ↦ (hL2 n).norm.integrable_sq.congr (ae_of_all _ fun ω ↦ by
      simp only [V, Real.norm_eq_abs, sq_abs]))
    hstep
  filter_upwards [hrs] with ω hω hns hsq
  obtain ⟨⟨l, hl⟩, hcsum⟩ := hω (summable_zero) (hsq.mul_left (Mξ ^ 2))
  have hV0 : Tendsto (fun n ↦ W n ω ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_not_summable_of_summable_mul (fun n ↦ sq_nonneg _) (fun n ↦ hα0 n ω)
      hns hl hcsum
  have hsqrt : Tendsto (fun n ↦ |W n ω|) atTop (𝓝 0) := by
    have h := hV0.sqrt
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hsqrt)

/-- Deterministic asynchronous contraction-with-vanishing-perturbation lemma on a finite set `ι`
(`Jaakkola–Jordan–Singh` / `Tsitsiklis`). -/
private lemma pathwise_sup_norm_contraction_with_noise {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℕ → ι → ℝ} {u : ℕ → ι → ℝ} {e : ℕ → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hα0 : ∀ n i, 0 ≤ α n i) (hα1 : ∀ n i, α n i ≤ 1)
    (hαs : ∀ i, ¬ Summable fun n ↦ α n i)
    (he0 : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n i, |u (n + 1) i| ≤
      (1 - α n i) * |u n i| + α n i * (γ * (univ.sup' univ_nonempty fun j ↦ |u n j|) + e n)) :
    ∀ i : ι, Tendsto (fun n ↦ u n i) atTop (𝓝 0) := by
  let supU : ℕ → ℝ := fun n ↦ univ.sup' univ_nonempty fun j ↦ |u n j|
  have hsup_nn : ∀ n, 0 ≤ supU n := fun n ↦
    let ⟨i₀⟩ := ‹Nonempty ι›
    (abs_nonneg (u n i₀)).trans (Finset.le_sup' (fun j ↦ |u n j|) (mem_univ i₀))
  -- Global uniform bound M0 on supU n.
  obtain ⟨B, hB⟩ := he.bddAbove_range
  have hBle : ∀ n, e n ≤ B := fun n ↦ hB ⟨n, rfl⟩
  have hBnn : 0 ≤ B := (he0 0).trans (hBle 0)
  let M0 : ℝ := max (supU 0) (B / (1 - γ))
  have hM0_bd : ∀ n, supU n ≤ M0 := fun n ↦ by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 : 0 ≤ 1 - α n i := sub_nonneg.mpr (hα1 n i)
      have h2 : γ * M0 + B ≤ M0 := by
        have hBM : B / (1 - γ) ≤ M0 := le_max_right _ _
        have := (div_le_iff₀ (sub_pos.mpr hγ1)).mp hBM
        linarith
      calc |u (n + 1) i|
          ≤ (1 - α n i) * |u n i| + α n i * (γ * supU n + e n) := hrec n i
        _ ≤ (1 - α n i) * M0 + α n i * (γ * M0 + B) := by
            have hu_le : |u n i| ≤ M0 := (Finset.le_sup' (fun j ↦ |u n j|) (mem_univ i)).trans ih
            exact add_le_add (mul_le_mul_of_nonneg_left hu_le h1)
              (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ih hγ0) (hBle n))
                (hα0 n i))
        _ ≤ (1 - α n i) * M0 + α n i * M0 := by gcongr; exact hα0 n i
        _ = M0 := by ring
  -- Contraction step: if supU n ≤ M for n ≥ N, then supU n ≤ β * M eventually.
  let ρ : ℝ := (1 + γ) / 2
  let β : ℝ := (3 + γ) / 4
  have hρ_gt : γ < ρ := by dsimp only [ρ]; linarith
  have hβ_gt : ρ < β := by dsimp only [ρ, β]; linarith
  have hβ_lt : β < 1 := by dsimp only [β]; linarith
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  have hstep_shrink : ∀ M : ℝ, 0 < M → ∀ N : ℕ, (∀ n ≥ N, supU n ≤ M) →
      ∃ N' : ℕ, N ≤ N' ∧ ∀ n ≥ N', supU n ≤ β * M := by
    intro M hM N hN
    obtain ⟨Ne, hNe⟩ := Metric.tendsto_atTop.mp he ((ρ - γ) * M) (by nlinarith)
    let N₁ := max N Ne
    have he_small : ∀ n ≥ N₁, e n ≤ (ρ - γ) * M := fun n hn ↦ by
      have h := hNe n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 n)] at h
      exact h.le
    -- 1D inductive decay on each coordinate i starting from N₁.
    have hdecay : ∀ (i : ι) (k : ℕ),
        |u (N₁ + k) i| ≤ ρ * M + (1 - ρ) * M * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i)) := by
      intro i k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero,
          mul_one]
        have huN : |u N₁ i| ≤ M :=
          (Finset.le_sup' (fun j ↦ |u N₁ j|) (mem_univ i)).trans (hN N₁ (le_max_left _ _))
        linarith
      | succ k ih =>
        have h1 : 0 ≤ 1 - α (N₁ + k) i := sub_nonneg.mpr (hα1 (N₁ + k) i)
        have h2 : 0 ≤ α (N₁ + k) i := hα0 (N₁ + k) i
        have hsu : supU (N₁ + k) ≤ M := hN (N₁ + k) (by omega)
        have hek : e (N₁ + k) ≤ (ρ - γ) * M := he_small (N₁ + k) (by omega)
        have hexp : 1 - α (N₁ + k) i ≤ Real.exp (-(α (N₁ + k) i)) := by
          linarith [Real.add_one_le_exp (-(α (N₁ + k) i))]
        calc |u (N₁ + (k + 1)) i|
            = |u ((N₁ + k) + 1) i| := by rw [Nat.add_assoc]
          _ ≤ (1 - α (N₁ + k) i) * |u (N₁ + k) i| +
                α (N₁ + k) i * (γ * supU (N₁ + k) + e (N₁ + k)) := hrec (N₁ + k) i
          _ ≤ (1 - α (N₁ + k) i) * |u (N₁ + k) i| + α (N₁ + k) i * (ρ * M) := by
              gcongr; nlinarith
          _ ≤ (1 - α (N₁ + k) i) *
                (ρ * M + (1 - ρ) * M * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i))) +
                α (N₁ + k) i * (ρ * M) := by gcongr
          _ = ρ * M + (1 - ρ) * M *
                ((1 - α (N₁ + k) i) * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i))) := by ring
          _ ≤ ρ * M + (1 - ρ) * M *
                (Real.exp (-(α (N₁ + k) i)) * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i))) := by
              have h1ρ : 0 ≤ (1 - ρ) * M := by dsimp only [ρ]; nlinarith
              gcongr
          _ = ρ * M + (1 - ρ) * M * Real.exp (-(∑ t ∈ range (k + 1), α (N₁ + t) i)) := by
              rw [← Real.exp_add, Finset.sum_range_succ, neg_add]; ring_nf
    -- Since ∑ α(N₁ + t, i) = ∞ for each i, pick K_i large enough.
    have hK_each : ∀ i : ι, ∃ K : ℕ, ∀ k ≥ K,
        (1 - ρ) * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i)) ≤ β - ρ := by
      intro i
      have hdiv : ¬ Summable fun t ↦ α (N₁ + t) i := fun hs ↦
        hαs i ((summable_nat_add_iff N₁).mp (by simpa only [Nat.add_comm] using hs))
      have hsum_top : Tendsto (fun k ↦ ∑ t ∈ range k, α (N₁ + t) i) atTop atTop :=
        not_summable_iff_tendsto_nat_atTop_of_nonneg (fun t ↦ hα0 (N₁ + t) i) |>.mp hdiv
      have hexp0 : Tendsto (fun k ↦ (1 - ρ) * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i)))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)).const_mul
          (1 - ρ)
      obtain ⟨K, hK⟩ := ((tendsto_order.mp hexp0).2 (β - ρ)
        (sub_pos.mpr hβ_gt)).exists_forall_of_atTop
      exact ⟨K, fun k hk ↦ (hK k hk).le⟩
    choose K hK using hK_each
    let Kmax := univ.sup K
    refine ⟨N₁ + Kmax, by omega, fun n hn ↦ Finset.sup'_le _ _ fun i _ ↦ ?_⟩
    let k := n - N₁
    have hnk : N₁ + k = n := by omega
    have hk_ge : K i ≤ k := (Finset.le_sup (mem_univ i)).trans (by omega)
    rw [← hnk]
    calc |u (N₁ + k) i|
        ≤ ρ * M + (1 - ρ) * M * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i)) := hdecay i k
      _ = ρ * M + ((1 - ρ) * Real.exp (-(∑ t ∈ range k, α (N₁ + t) i))) * M := by ring
      _ ≤ ρ * M + (β - ρ) * M := by
          gcongr; exact hK i k hk_ge
      _ = β * M := by ring
  -- Iterate shrinking to obtain supU n ≤ β^j * M0 eventually.
  have hiter : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, supU n ≤ β ^ j * M0 := by
    intro j
    by_cases hM0 : M0 = 0
    · exact ⟨0, fun n _ ↦ by simpa [hM0] using hM0_bd n⟩
    · have hM0_pos : 0 < M0 := lt_of_le_of_ne (by exact (hsup_nn 0).trans (hM0_bd 0)) (Ne.symm hM0)
      induction j with
      | zero => exact ⟨0, fun n _ ↦ by simpa using hM0_bd n⟩
      | succ j ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨N', _, hN'⟩ := hstep_shrink (β ^ j * M0) (by positivity) N hN
        exact ⟨N', fun n hn ↦ by
          have := hN' n hn
          rwa [pow_succ', mul_assoc]⟩
  intro i
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Tendsto (fun j : ℕ ↦ β ^ j * M0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nn hβ_lt).mul_const M0
  obtain ⟨j, hj⟩ := (tendsto_order.mp hpow0).2 ε hε |>.exists
  obtain ⟨N, hN⟩ := hiter j
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
  exact ((Finset.le_sup' (fun k ↦ |u n k|) (mem_univ i)).trans (hN n hn)).trans_lt hj

/-- General asynchronous stochastic approximation convergence for any `γ`-contraction `T` in the
supremum norm on a finite set `ι`, with random `ℱ`-adapted step sizes `0 ≤ α_n(i) ≤ 1`,
conditionally centered noise `ξ_n(i)` (`μ[ξ_n(i)² | ℱ_n] ≤ M_ξ²`), and vanishing drift
perturbation `e_n(i) → 0`. -/
@[folklore, nolint taxonomy]
theorem async_sup_norm_sa_ae_tendsto {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {T : (ι → ℝ) → (ι → ℝ)} {xStar : ι → ℝ} {γ Mξ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hfix : T xStar = xStar)
    (hcon : ∀ x y : ι → ℝ, ∀ i : ι,
      |T x i - T y i| ≤ γ * (univ.sup' univ_nonempty fun j ↦ |x j - y j|))
    {α X ξ e : ℕ → Ω → ι → ℝ}
    (hαm : ∀ i, StronglyAdapted ℱ fun n ω ↦ α n ω i)
    (_hXm : ∀ i, StronglyAdapted ℱ fun n ω ↦ X n ω i)
    (hα0 : ∀ n ω i, 0 ≤ α n ω i) (hα1 : ∀ n ω i, α n ω i ≤ 1)
    (_hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 μ)
    (hξ : ∀ n i, MemLp (fun ω ↦ ξ n ω i) 2 μ)
    (hξm : ∀ n i, StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω i)
    (hupd : ∀ n ω i, X (n + 1) ω i =
      (1 - α n ω i) * X n ω i + α n ω i * (T (X n ω) i + ξ n ω i + e n ω i))
    (hmean : ∀ n i, μ[fun ω ↦ ξ n ω i | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n i, μ[fun ω ↦ ξ n ω i ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Mξ ^ 2)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i : ι, ¬ Summable fun n ↦ α n ω i)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i : ι, Summable fun n ↦ α n ω i ^ 2)
    (he0 : ∀ᵐ ω ∂μ, ∀ i : ι, Tendsto (fun n ↦ e n ω i) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ i : ι, Tendsto (fun n ↦ X n ω i) atTop (𝓝 (xStar i)) := by
  let W : ℕ → Ω → ι → ℝ := fun n ↦
    Nat.rec (fun _ _ ↦ 0) (fun k prev ω i ↦ (1 - α k ω i) * prev ω i + α k ω i * ξ k ω i) n
  have hWm : ∀ i, StronglyAdapted ℱ fun n ω ↦ W n ω i := fun i n ↦ by
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      exact ((stronglyMeasurable_const.sub ((hαm i n).mono (ℱ.mono (Nat.le_succ n)))).mul
        (ih.mono (ℱ.mono (Nat.le_succ n)))).add
        (((hαm i n).mono (ℱ.mono (Nat.le_succ n))).mul (hξm n i))
  have hW_zero : ∀ᵐ ω ∂μ, ∀ i : ι, Tendsto (fun n ↦ W n ω i) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [async_noise_ae_tendsto_zero (hαm i) (hWm i)
      (fun n ω ↦ hα0 n ω i) (fun n ω ↦ hα1 n ω i)
      (memLp_const 0) (fun n ↦ hξ n i) (fun _ _ ↦ rfl) (fun n ↦ hmean n i) (fun n ↦ hvar n i),
      hα_div, hα_sq] with ω hω hd hsq
    exact hω (hd i) (hsq i)
  filter_upwards [hW_zero, hα_div, he0] with ω hWω hdivω heω
  let u : ℕ → ι → ℝ := fun n i ↦ X n ω i - xStar i - W n ω i
  let p : ℕ → ℝ := fun n ↦
    γ * (univ.sup' univ_nonempty fun j ↦ |W n ω j|) +
      (univ.sup' univ_nonempty fun j ↦ |e n ω j|)
  have hp_nn : ∀ n, 0 ≤ p n := fun n ↦ by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have h1 : 0 ≤ univ.sup' univ_nonempty fun j ↦ |W n ω j| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |W n ω j|) (mem_univ j₀))
    have h2 : 0 ≤ univ.sup' univ_nonempty fun j ↦ |e n ω j| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |e n ω j|) (mem_univ j₀))
    dsimp only [p]; nlinarith
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    have hWsup : Tendsto (fun n ↦ univ.sup' univ_nonempty fun j ↦ |W n ω j|) atTop (𝓝 0) := by
      have : ∀ j : ι, Tendsto (fun n ↦ |W n ω j|) atTop (𝓝 0) := fun j ↦
        by simpa using (hWω j).abs
      rw [Metric.tendsto_atTop]; intro ε hε
      choose K hK using fun j ↦ Metric.tendsto_atTop.mp (this j) ε hε
      refine ⟨univ.sup K, fun n hn ↦ ?_⟩
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        ((abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |W n ω j|) (mem_univ j₀)))]
      have hlt : univ.sup' univ_nonempty (fun j ↦ |W n ω j|) < ε :=
        (Finset.sup'_lt_iff univ_nonempty).mpr fun j _ ↦ by
          have := hK j n ((Finset.le_sup (mem_univ j)).trans hn)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at this
      exact hlt
    have hEsup : Tendsto (fun n ↦ univ.sup' univ_nonempty fun j ↦ |e n ω j|) atTop (𝓝 0) := by
      have : ∀ j : ι, Tendsto (fun n ↦ |e n ω j|) atTop (𝓝 0) := fun j ↦
        by simpa using (heω j).abs
      rw [Metric.tendsto_atTop]; intro ε hε
      choose K hK using fun j ↦ Metric.tendsto_atTop.mp (this j) ε hε
      refine ⟨univ.sup K, fun n hn ↦ ?_⟩
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        ((abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |e n ω j|) (mem_univ j₀)))]
      exact (Finset.sup'_lt_iff univ_nonempty).mpr fun j _ ↦ by
        have := hK j n ((Finset.le_sup (mem_univ j)).trans hn)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at this
    simpa [p] using (hWsup.const_mul γ).add hEsup
  have hrec_u : ∀ n i, |u (n + 1) i| ≤
      (1 - α n ω i) * |u n i| + α n ω i * (γ * (univ.sup' univ_nonempty fun j ↦ |u n j|) + p n) :=
    fun n i ↦ by
      have hstep : u (n + 1) i =
          (1 - α n ω i) * u n i + α n ω i * (T (X n ω) i - T xStar i + e n ω i) := by
        dsimp only [u, W]; rw [hupd n ω i, hfix]; ring
      rw [hstep]
      have h1 : 0 ≤ 1 - α n ω i := sub_nonneg.mpr (hα1 n ω i)
      have h2 : 0 ≤ α n ω i := hα0 n ω i
      have hsup_tri : (univ.sup' univ_nonempty fun j ↦ |X n ω j - xStar j|) ≤
          (univ.sup' univ_nonempty fun j ↦ |u n j|) +
          (univ.sup' univ_nonempty fun j ↦ |W n ω j|) := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hsplit : X n ω j - xStar j = u n j + W n ω j := by dsimp only [u]; ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add
          (Finset.le_sup' (fun k ↦ |u n k|) (mem_univ j))
          (Finset.le_sup' (fun k ↦ |W n ω k|) (mem_univ j)))
      have hTbd : |T (X n ω) i - T xStar i + e n ω i| ≤
          γ * (univ.sup' univ_nonempty fun j ↦ |u n j|) + p n := by
        calc |T (X n ω) i - T xStar i + e n ω i|
            ≤ |T (X n ω) i - T xStar i| + |e n ω i| := abs_add_le _ _
          _ ≤ γ * (univ.sup' univ_nonempty fun j ↦ |X n ω j - xStar j|) +
                (univ.sup' univ_nonempty fun j ↦ |e n ω j|) :=
              add_le_add (hcon (X n ω) xStar i)
                (Finset.le_sup' (fun k ↦ |e n ω k|) (mem_univ i))
          _ ≤ γ * ((univ.sup' univ_nonempty fun j ↦ |u n j|) +
                (univ.sup' univ_nonempty fun j ↦ |W n ω j|)) +
                (univ.sup' univ_nonempty fun j ↦ |e n ω j|) := by gcongr
          _ = γ * (univ.sup' univ_nonempty fun j ↦ |u n j|) + p n := by dsimp only [p]; ring
      calc |(1 - α n ω i) * u n i + α n ω i * (T (X n ω) i - T xStar i + e n ω i)|
          ≤ |(1 - α n ω i) * u n i| + |α n ω i * (T (X n ω) i - T xStar i + e n ω i)| :=
            abs_add_le _ _
        _ = (1 - α n ω i) * |u n i| + α n ω i * |T (X n ω) i - T xStar i + e n ω i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ (1 - α n ω i) * |u n i| +
              α n ω i * (γ * (univ.sup' univ_nonempty fun j ↦ |u n j|) + p n) := by gcongr
  have hu_tend := pathwise_sup_norm_contraction_with_noise hγ0 hγ1
    (fun n i ↦ hα0 n ω i) (fun n i ↦ hα1 n ω i) hdivω hp_nn hp_tend hrec_u
  intro i
  have hsum : Tendsto (fun n ↦ u n i + W n ω i + xStar i) atTop (𝓝 (0 + 0 + xStar i)) :=
    ((hu_tend i).add (hWω i)).add tendsto_const_nhds
  simpa only [u, sub_add_cancel, zero_add] using hsum

/-! ### Part 3: `15.09` — Q-learning convergence (`[watkins1992]`, `[tsitsiklis1994]`,
`[jaakkola1994]`) -/

/-- **Bellman Q-optimality contraction and unique fixed point (`15.09`, `[watkins1992]`).**
On any finite discounted MDP `(S, A)`, `bellmanQOpt M` is a `γ`-contraction in the supremum norm
and admits a unique optimal action-value function `Q*`.

This formalization differs from `[watkins1992]` by stating the Banach fixed-point theorem directly
on the product space `S × A → ℝ` with its supremum norm. -/
@[main_result, cite watkins1992 "Section 3, Q-Bellman optimality contraction"
  (relation := adapted), nolint taxonomy]
theorem bellman_q_optimality_contraction {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : FiniteDiscountedMDP S A) :
    (∀ Q₁ Q₂ : S × A → ℝ, ∀ p : S × A,
      |bellmanQOpt M Q₁ p - bellmanQOpt M Q₂ p| ≤
        M.discount * (univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|)) ∧
    ∃ QStar : S × A → ℝ, bellmanQOpt M QStar = QStar ∧
      ∀ Q : S × A → ℝ, bellmanQOpt M Q = Q → Q = QStar := by
  have hlip : ∀ Q₁ Q₂ : S × A → ℝ, ∀ p : S × A,
      |bellmanQOpt M Q₁ p - bellmanQOpt M Q₂ p| ≤
        M.discount * (univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|) := by
    intro Q₁ Q₂ p
    set d := univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|
    dsimp only [bellmanQOpt]
    have hdiff : M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
          maxQ (Function.curry Q₁) s' -
        (M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
          maxQ (Function.curry Q₂) s') =
        M.discount * ∑ s', M.trans p.1 p.2 s' *
          (maxQ (Function.curry Q₁) s' - maxQ (Function.curry Q₂) s') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
    calc |∑ s', M.trans p.1 p.2 s' *
            (maxQ (Function.curry Q₁) s' - maxQ (Function.curry Q₂) s')|
        ≤ ∑ s', |M.trans p.1 p.2 s' *
            (maxQ (Function.curry Q₁) s' - maxQ (Function.curry Q₂) s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', M.trans p.1 p.2 s' *
            |maxQ (Function.curry Q₁) s' - maxQ (Function.curry Q₂) s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (M.trans_nonneg p.1 p.2 s')]
      _ ≤ ∑ s', M.trans p.1 p.2 s' * d := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left
            (abs_maxQ_sub_le _ _ s' fun a' ↦ Finset.le_sup' (fun q ↦ |Q₁ q - Q₂ q|)
              (mem_univ (s', a')))
            (M.trans_nonneg p.1 p.2 s')
      _ = (∑ s', M.trans p.1 p.2 s') * d := (Finset.sum_mul _ _ _).symm
      _ = d := by rw [M.trans_sum p.1 p.2, one_mul]
  have hcon : ContractingWith ⟨M.discount, M.discount_nonneg⟩ (bellmanQOpt M) := by
    refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
    change dist (bellmanQOpt M Q₁) (bellmanQOpt M Q₂) ≤ M.discount * dist Q₁ Q₂
    rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
    intro p
    rw [Real.dist_eq]
    refine (hlip Q₁ Q₂ p).trans (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg)
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    simpa only [Real.dist_eq] using dist_le_pi_dist Q₁ Q₂ q
  exact ⟨hlip, hcon.fixedPoint _, hcon.fixedPoint_isFixedPt, fun Q hQ ↦ hcon.fixedPoint_unique hQ⟩

/-- **Almost-sure convergence of asynchronous Q-learning (`15.09`, `[tsitsiklis1994]`,
`[jaakkola1994]`).** On any finite discounted MDP `(S, A)` with optimal Q-function `Q*`, let
`Q_{n+1}(s, a) = (1 - α_n(s, a)) Q_n(s, a) + α_n(s, a) ((T* Q_n)(s, a) + ξ_n(s, a))`
with random `ℱ`-adapted step sizes `0 ≤ α_n(s, a) ≤ 1` satisfying `∑_n α_n(s, a) = ∞` and
`∑_n α_n(s, a)² < ∞` a.s. for every `(s, a)`, and conditionally centered martingale-difference noise
`ξ_n(s, a)` with uniformly bounded conditional second moment `μ[ξ_n(s, a)² | ℱ_n] ≤ M_ξ²`.
Then `Q_n(s, a) → Q*(s, a)` almost surely for all `(s, a)`.

This formalization differs from `[tsitsiklis1994]` and `[jaakkola1994]` by packaging the
sup-norm contraction and Robbins–Siegmund noise decay explicitly on a general finite-measure
filtered probability space. -/
@[main_result, cite tsitsiklis1994 "Theorem 4, asynchronous Q-learning convergence"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)]
theorem q_learning_asynchronous_almost_sure_convergence
    {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    (M : FiniteDiscountedMDP S A) {QStar : S × A → ℝ} (hfix : bellmanQOpt M QStar = QStar)
    {Mξ : ℝ} {α Q ξ : ℕ → Ω → S × A → ℝ}
    (hαm : ∀ p, StronglyAdapted ℱ fun n ω ↦ α n ω p)
    (hQm : ∀ p, StronglyAdapted ℱ fun n ω ↦ Q n ω p)
    (hα0 : ∀ n ω p, 0 ≤ α n ω p) (hα1 : ∀ n ω p, α n ω p ≤ 1)
    (hQ0 : ∀ p, MemLp (fun ω ↦ Q 0 ω p) 2 μ)
    (hξ : ∀ n p, MemLp (fun ω ↦ ξ n ω p) 2 μ)
    (hξm : ∀ n p, StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω p)
    (hupd : ∀ n ω p, Q (n + 1) ω p =
      (1 - α n ω p) * Q n ω p + α n ω p * (bellmanQOpt M (Q n ω) p + ξ n ω p))
    (hmean : ∀ n p, μ[fun ω ↦ ξ n ω p | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n p, μ[fun ω ↦ ξ n ω p ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Mξ ^ 2)
    (hα_div : ∀ᵐ ω ∂μ, ∀ p : S × A, ¬ Summable fun n ↦ α n ω p)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ p : S × A, Summable fun n ↦ α n ω p ^ 2) :
    ∀ᵐ ω ∂μ, ∀ p : S × A, Tendsto (fun n ↦ Q n ω p) atTop (𝓝 (QStar p)) :=
  async_sup_norm_sa_ae_tendsto M.discount_nonneg M.discount_lt_one hfix
    (bellman_q_optimality_contraction M).1 hαm hQm hα0 hα1 hQ0 hξ hξm
    (fun n ω p ↦ by simpa only [add_zero] using hupd n ω p)
    hmean hvar hα_div hα_sq (ae_of_all _ fun _ _ ↦ tendsto_const_nhds)

/-! ### Part 4: `15.10` — SARSA convergence (`[singh2000]`) -/

/-- **Policy evaluation Q-Bellman contraction and policy sensitivity (`15.10`, `[singh2000]`).**
On any finite discounted MDP `(S, A)`:
1. For every stationary policy `π`, `bellmanQPolicy M π` is a `γ`-contraction in `ℓ_∞` with a
   unique fixed point `Q^π`;
2. For any two policies `π₁, π₂`,
   `|(T^{π₁} Q)(s, a) - (T^{π₂} Q)(s, a)| ≤ γ * ‖Q‖_∞ * max_{s'} ∑_{a'} |π₁(s', a') - π₂(s', a')|`.

This formalization differs from `[singh2000]` by exposing the exact `ℓ_∞` contraction and `ℓ_1`
policy-perturbation bound on arbitrary finite discounted MDPs. -/
@[main_result, cite singh2000 "Section 3, SARSA operator contraction and sensitivity"
  (relation := adapted), nolint taxonomy]
theorem sarsa_policy_bellman_contraction {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : FiniteDiscountedMDP S A) (π : StationaryPolicy S A) :
    (∀ Q₁ Q₂ : S × A → ℝ, ∀ p : S × A,
      |bellmanQPolicy M π Q₁ p - bellmanQPolicy M π Q₂ p| ≤
        M.discount * (univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|)) ∧
    (∃ Qπ : S × A → ℝ, bellmanQPolicy M π Qπ = Qπ ∧
      ∀ Q : S × A → ℝ, bellmanQPolicy M π Q = Q → Q = Qπ) ∧
    (∀ (π₂ : StationaryPolicy S A) (Q : S × A → ℝ) (p : S × A),
      |bellmanQPolicy M π Q p - bellmanQPolicy M π₂ Q p| ≤
        M.discount * (univ.sup' univ_nonempty fun q : S × A ↦ |Q q|) *
          (univ.sup' univ_nonempty fun s' : S ↦ ∑ a' : A, |π.prob s' a' - π₂.prob s' a'|)) := by
  have hlip : ∀ Q₁ Q₂ : S × A → ℝ, ∀ p : S × A,
      |bellmanQPolicy M π Q₁ p - bellmanQPolicy M π Q₂ p| ≤
        M.discount * (univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|) := by
    intro Q₁ Q₂ p
    set d := univ.sup' univ_nonempty fun q : S × A ↦ |Q₁ q - Q₂ q|
    dsimp only [bellmanQPolicy]
    have hdiff : M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
          ∑ a', π.prob s' a' * Q₁ (s', a') -
        (M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
          ∑ a', π.prob s' a' * Q₂ (s', a')) =
        M.discount * ∑ s', M.trans p.1 p.2 s' *
          ∑ a', π.prob s' a' * (Q₁ (s', a') - Q₂ (s', a')) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
    calc |∑ s', M.trans p.1 p.2 s' * ∑ a', π.prob s' a' * (Q₁ (s', a') - Q₂ (s', a'))|
        ≤ ∑ s', |M.trans p.1 p.2 s' * ∑ a', π.prob s' a' * (Q₁ (s', a') - Q₂ (s', a'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', M.trans p.1 p.2 s' * ∑ a', π.prob s' a' * d := Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (M.trans_nonneg p.1 p.2 s')]
          refine mul_le_mul_of_nonneg_left ?_ (M.trans_nonneg p.1 p.2 s')
          calc |∑ a', π.prob s' a' * (Q₁ (s', a') - Q₂ (s', a'))|
              ≤ ∑ a', |π.prob s' a' * (Q₁ (s', a') - Q₂ (s', a'))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a', π.prob s' a' * d := Finset.sum_le_sum fun a' _ ↦ by
                rw [abs_mul, abs_of_nonneg (π.prob_nonneg s' a')]
                exact mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun q ↦ |Q₁ q - Q₂ q|) (mem_univ (s', a')))
                  (π.prob_nonneg s' a')
      _ = d := by
          simp_rw [← Finset.sum_mul, π.prob_sum, one_mul]
          rw [← Finset.sum_mul, M.trans_sum p.1 p.2, one_mul]
  have hcon : ContractingWith ⟨M.discount, M.discount_nonneg⟩ (bellmanQPolicy M π) := by
    refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
    change dist (bellmanQPolicy M π Q₁) (bellmanQPolicy M π Q₂) ≤ M.discount * dist Q₁ Q₂
    rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
    intro p; rw [Real.dist_eq]
    refine (hlip Q₁ Q₂ p).trans (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg)
    exact Finset.sup'_le _ _ fun q _ ↦ by simpa only [Real.dist_eq] using dist_le_pi_dist Q₁ Q₂ q
  refine ⟨hlip,
    ⟨hcon.fixedPoint _, hcon.fixedPoint_isFixedPt, fun Q hQ ↦ hcon.fixedPoint_unique hQ⟩, ?_⟩
  intro π₂ Q p
  set qM := univ.sup' univ_nonempty fun q : S × A ↦ |Q q|
  set l1 := univ.sup' univ_nonempty fun s' : S ↦ ∑ a' : A, |π.prob s' a' - π₂.prob s' a'|
  dsimp only [bellmanQPolicy]
  have hdiff : M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
        ∑ a', π.prob s' a' * Q (s', a') -
      (M.reward p.1 p.2 + M.discount * ∑ s', M.trans p.1 p.2 s' *
        ∑ a', π₂.prob s' a' * Q (s', a')) =
      M.discount * ∑ s', M.trans p.1 p.2 s' *
        ∑ a', (π.prob s' a' - π₂.prob s' a') * Q (s', a') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun a' _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  calc |∑ s', M.trans p.1 p.2 s' * ∑ a', (π.prob s' a' - π₂.prob s' a') * Q (s', a')|
      ≤ ∑ s', |M.trans p.1 p.2 s' * ∑ a', (π.prob s' a' - π₂.prob s' a') * Q (s', a')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', M.trans p.1 p.2 s' * (qM * l1) := Finset.sum_le_sum fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (M.trans_nonneg p.1 p.2 s')]
        refine mul_le_mul_of_nonneg_left ?_ (M.trans_nonneg p.1 p.2 s')
        calc |∑ a', (π.prob s' a' - π₂.prob s' a') * Q (s', a')|
            ≤ ∑ a', |(π.prob s' a' - π₂.prob s' a') * Q (s', a')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a', |π.prob s' a' - π₂.prob s' a'| * qM := Finset.sum_le_sum fun a' _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun q ↦ |Q q|) (mem_univ (s', a'))) (abs_nonneg _)
          _ = (∑ a', |π.prob s' a' - π₂.prob s' a'|) * qM := (Finset.sum_mul _ _ _).symm
          _ ≤ l1 * qM := by
              have hqM : 0 ≤ qM := by
                have hne : Nonempty (S × A) := inferInstance
                obtain ⟨q₀⟩ := hne
                exact (abs_nonneg _).trans (Finset.le_sup' (fun q ↦ |Q q|) (mem_univ q₀))
              exact mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun s ↦ ∑ a', |π.prob s a' - π₂.prob s a'|) (mem_univ s')) hqM
          _ = qM * l1 := mul_comm _ _
    _ = qM * l1 := by rw [← Finset.sum_mul, M.trans_sum p.1 p.2, one_mul]

/-- **Fixed-policy asynchronous SARSA convergence (`15.10`, `[singh2000]`).** For any fixed
stationary policy `π`, asynchronous on-policy SARSA converges `Q_n(s, a) → Q^π(s, a)` almost
surely under random `ℱ`-adapted step sizes `α_n(s, a) ∈ [0, 1]`, `∑_n α_n(s, a) = ∞`, and
`∑_n α_n(s, a)² < ∞` a.s.

This formalization differs from `[singh2000]` by stating the fixed-policy theorem as a direct
corollary of `async_sup_norm_sa_ae_tendsto` on arbitrary finite-measure filtered spaces. -/
@[main_result, cite singh2000 "Section 3, fixed-policy SARSA(0) convergence" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)]
theorem sarsa_fixed_policy_almost_sure_convergence
    {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    (M : FiniteDiscountedMDP S A) (π : StationaryPolicy S A)
    {Qπ : S × A → ℝ} (hfix : bellmanQPolicy M π Qπ = Qπ)
    {Mξ : ℝ} {α Q ξ : ℕ → Ω → S × A → ℝ}
    (hαm : ∀ p, StronglyAdapted ℱ fun n ω ↦ α n ω p)
    (hQm : ∀ p, StronglyAdapted ℱ fun n ω ↦ Q n ω p)
    (hα0 : ∀ n ω p, 0 ≤ α n ω p) (hα1 : ∀ n ω p, α n ω p ≤ 1)
    (hQ0 : ∀ p, MemLp (fun ω ↦ Q 0 ω p) 2 μ)
    (hξ : ∀ n p, MemLp (fun ω ↦ ξ n ω p) 2 μ)
    (hξm : ∀ n p, StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω p)
    (hupd : ∀ n ω p, Q (n + 1) ω p =
      (1 - α n ω p) * Q n ω p + α n ω p * (bellmanQPolicy M π (Q n ω) p + ξ n ω p))
    (hmean : ∀ n p, μ[fun ω ↦ ξ n ω p | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n p, μ[fun ω ↦ ξ n ω p ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Mξ ^ 2)
    (hα_div : ∀ᵐ ω ∂μ, ∀ p : S × A, ¬ Summable fun n ↦ α n ω p)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ p : S × A, Summable fun n ↦ α n ω p ^ 2) :
    ∀ᵐ ω ∂μ, ∀ p : S × A, Tendsto (fun n ↦ Q n ω p) atTop (𝓝 (Qπ p)) :=
  async_sup_norm_sa_ae_tendsto M.discount_nonneg M.discount_lt_one hfix
    (sarsa_policy_bellman_contraction M π).1 hαm hQm hα0 hα1 hQ0 hξ hξm
    (fun n ω p ↦ by simpa only [add_zero] using hupd n ω p)
    hmean hvar hα_div hα_sq (ae_of_all _ fun _ _ ↦ tendsto_const_nhds)

/-- **GLIE asynchronous SARSA convergence (`15.10`, `[singh2000]`).** On any finite discounted MDP
`(S, A)` with optimal action-value function `Q*`, let `π_n(ω)` be a sequence of behavior policies
whose expected greedy gap at every next state `s'`,
`∑_{a'} π_n(ω)(s', a') * (max_b Q_n(ω)(s', b) - Q_n(ω)(s', a'))`,
converges to `0` almost surely (Greedy in the Limit with Infinite Exploration). Under random
`ℱ`-adapted step sizes `0 ≤ α_n(s, a) ≤ 1` with `∑_n α_n(s, a) = ∞` and `∑_n α_n(s, a)² < ∞` a.s.,
and conditionally centered noise `ξ_n(s, a)` with `μ[ξ_n(s, a)² | ℱ_n] ≤ M_ξ²`, the asynchronous
SARSA iterates converge almost surely to `Q*`.

This formalization differs from `[singh2000]` by expressing GLIE directly via the vanishing
expected greedy gap `(T^{π_n} Q_n) - (T* Q_n) → 0` a.s. inside `async_sup_norm_sa_ae_tendsto`. -/
@[main_result, cite singh2000 "Theorem 1, GLIE SARSA(0) convergence" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)]
theorem sarsa_glie_almost_sure_convergence
    {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    (M : FiniteDiscountedMDP S A) {QStar : S × A → ℝ} (hfix : bellmanQOpt M QStar = QStar)
    {Mξ : ℝ} {α Q ξ : ℕ → Ω → S × A → ℝ} (π : ℕ → Ω → StationaryPolicy S A)
    (hαm : ∀ p, StronglyAdapted ℱ fun n ω ↦ α n ω p)
    (hQm : ∀ p, StronglyAdapted ℱ fun n ω ↦ Q n ω p)
    (hα0 : ∀ n ω p, 0 ≤ α n ω p) (hα1 : ∀ n ω p, α n ω p ≤ 1)
    (hQ0 : ∀ p, MemLp (fun ω ↦ Q 0 ω p) 2 μ)
    (hξ : ∀ n p, MemLp (fun ω ↦ ξ n ω p) 2 μ)
    (hξm : ∀ n p, StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω p)
    (hupd : ∀ n ω p, Q (n + 1) ω p =
      (1 - α n ω p) * Q n ω p + α n ω p * (bellmanQPolicy M (π n ω) (Q n ω) p + ξ n ω p))
    (hmean : ∀ n p, μ[fun ω ↦ ξ n ω p | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n p, μ[fun ω ↦ ξ n ω p ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Mξ ^ 2)
    (hα_div : ∀ᵐ ω ∂μ, ∀ p : S × A, ¬ Summable fun n ↦ α n ω p)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ p : S × A, Summable fun n ↦ α n ω p ^ 2)
    (hglie : ∀ᵐ ω ∂μ, ∀ s' : S,
      Tendsto (fun n ↦ ∑ a' : A, (π n ω).prob s' a' *
        (maxQ (Function.curry (Q n ω)) s' - Q n ω (s', a'))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ p : S × A, Tendsto (fun n ↦ Q n ω p) atTop (𝓝 (QStar p)) := by
  let e : ℕ → Ω → S × A → ℝ := fun n ω p ↦
    bellmanQPolicy M (π n ω) (Q n ω) p - bellmanQOpt M (Q n ω) p
  have he_tend : ∀ᵐ ω ∂μ, ∀ p : S × A, Tendsto (fun n ↦ e n ω p) atTop (𝓝 0) := by
    filter_upwards [hglie] with ω hω p
    have hgap_nn : ∀ n s', 0 ≤ ∑ a' : A, (π n ω).prob s' a' *
        (maxQ (Function.curry (Q n ω)) s' - Q n ω (s', a')) := fun n s' ↦
      Finset.sum_nonneg fun a' _ ↦ mul_nonneg ((π n ω).prob_nonneg s' a')
        (sub_nonneg.mpr (Finset.le_sup' (fun b ↦ Q n ω (s', b)) (mem_univ a')))
    have he_eq : ∀ n, |e n ω p| =
        M.discount * ∑ s' : S, M.trans p.1 p.2 s' *
          ∑ a' : A, (π n ω).prob s' a' *
            (maxQ (Function.curry (Q n ω)) s' - Q n ω (s', a')) := fun n ↦ by
      have hdiff : e n ω p =
          -(M.discount * ∑ s' : S, M.trans p.1 p.2 s' *
            ∑ a' : A, (π n ω).prob s' a' *
              (maxQ (Function.curry (Q n ω)) s' - Q n ω (s', a'))) := by
        dsimp only [e, bellmanQPolicy, bellmanQOpt]
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg,
          ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← mul_sub, ← mul_neg]
        congr 1
        rw [Finset.sum_congr rfl fun a' _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib,
          ← Finset.sum_mul, (π n ω).prob_sum s', one_mul]
        ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg M.discount_nonneg
        (Finset.sum_nonneg fun s' _ ↦ mul_nonneg (M.trans_nonneg p.1 p.2 s') (hgap_nn n s')))]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [Real.norm_eq_abs, he_eq]
    have hsum : Tendsto (fun n ↦ ∑ s' : S, M.trans p.1 p.2 s' *
        ∑ a' : A, (π n ω).prob s' a' * (maxQ (Function.curry (Q n ω)) s' - Q n ω (s', a')))
        atTop (𝓝 (∑ s' : S, M.trans p.1 p.2 s' * 0)) :=
      tendsto_finsetSum univ fun s' _ ↦ (hω s').const_mul _
    simpa using hsum.const_mul M.discount
  exact async_sup_norm_sa_ae_tendsto M.discount_nonneg M.discount_lt_one hfix
    (bellman_q_optimality_contraction M).1 hαm hQm hα0 hα1 hQ0 hξ hξm
    (fun n ω p ↦ by rw [hupd n ω p]; dsimp only [e]; ring)
    hmean hvar hα_div hα_sq he_tend

/-- **Explicit `ε`-greedy GLIE gap bound (`15.10`, `[singh2000]`).** Any `ε`-greedy policy putting
probability `1 - ε + ε / |A|` on a greedy action `a* ∈ argmax_a Q(s, a)` and `ε / |A|` on every
other action (`0 ≤ ε ≤ 1`) has expected greedy gap at most `2 * ε * ‖Q‖_∞`. Thus `ε_n → 0` with
uniformly bounded `‖Q_n‖_∞ ≤ M` implies the GLIE condition of `sarsa_glie_almost_sure_convergence`.

This formalization differs from `[singh2000]` by isolating the exact deterministic `2 ε ‖Q‖_∞`
greedy-gap bound for arbitrary finite action spaces. -/
@[main_result, cite singh2000 "Section 4, ε-greedy GLIE condition" (relation := adapted),
  nolint taxonomy]
theorem glie_epsilon_greedy_gap_bound {S A : Type*} [Fintype A] [Nonempty A]
    (π : StationaryPolicy S A) (Q : S × A → ℝ) (s : S) (aStar : A) {ε M : ℝ}
    (hε0 : 0 ≤ ε)
    (hgreedy : Q (s, aStar) = maxQ (Function.curry Q) s)
    (hprob : ∀ a : A, a ≠ aStar → π.prob s a = ε / Fintype.card A)
    (hbd : ∀ a : A, |Q (s, a)| ≤ M) :
    ∑ a : A, π.prob s a * (maxQ (Function.curry Q) s - Q (s, a)) ≤ 2 * ε * M := by
  classical
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hbd aStar)
  have hgap : ∀ a : A, maxQ (Function.curry Q) s - Q (s, a) ≤ 2 * M := fun a ↦ by
    have h1 : Q (s, aStar) ≤ M := (le_abs_self _).trans (hbd aStar)
    have h2 : -M ≤ Q (s, a) := neg_le_of_abs_le (hbd a)
    linarith [hgreedy]
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  calc ∑ a : A, π.prob s a * (maxQ (Function.curry Q) s - Q (s, a))
      = ∑ a ∈ univ.erase aStar, π.prob s a * (maxQ (Function.curry Q) s - Q (s, a)) := by
        rw [← Finset.add_sum_erase univ _ (mem_univ aStar), hgreedy, sub_self, mul_zero, zero_add]
    _ = ∑ a ∈ univ.erase aStar, (ε / Fintype.card A) * (maxQ (Function.curry Q) s - Q (s, a)) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [hprob a (Finset.ne_of_mem_erase ha)]
    _ ≤ ∑ _a ∈ univ.erase aStar, (ε / Fintype.card A) * (2 * M) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hgap a) (div_nonneg hε0 hcard.le)
    _ ≤ ∑ _a : A, (ε / Fintype.card A) * (2 * M) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = (Fintype.card A : ℝ) * ((ε / Fintype.card A) * (2 * M)) := by simp
    _ = 2 * ε * M := by field_simp [hcard.ne']

end OptimizationDynamics.RL.QLearningSARSA
