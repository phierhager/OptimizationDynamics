/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.KLUCB
public import OptimizationDynamics.Geometry.Simplex.Entropy
import OptimizationDynamics.Meta.Provenance

/-!
# Information-Theoretic Analysis of Thompson Sampling (`12.10`)

Formalizes the Russo–Van Roy information-theoretic Bayesian regret theory for Thompson sampling
(`[russo2016]`):

1. **General information-ratio Bayesian regret (`ts_bayesian_regret_of_info_ratio`)**:
   If per-step expected regret `r t` and mutual information `info t` satisfy `(r t)² ≤ Γ * info t`
   and `∑ t ∈ range T, info t ≤ I_total`, then by Cauchy–Schwarz
   `∑ t ∈ range T, r t ≤ √(Γ * T * I_total)`.
2. **Entropy-capped Bayesian regret (`ts_bayesian_regret_entropy_bound`)**:
   Using `OptimizationDynamics.negEntropy` and `relativeEntropy_nonneg_of_mem`, Shannon entropy of
   any prior `p ∈ simplex I` satisfies `-negEntropy p ≤ log |I|`, yielding
   `∑ t ∈ range T, r t ≤ √(Γ * T * log |I|)`.
3. **One-step finite-action information-ratio bound (`ts_information_ratio_le_half_card`)**:
   For any finite action set `I` (`|I| = K`), any posterior distribution `p` over the optimal arm
   `A*` (so Thompson sampling plays `A_t ~ p`), and Bernoulli/`[0, 1]` expected reward matrix
   `μ : I → I → ℝ` with marginal `μ_bar b = ∑ a, p a * μ a b`, binary Pinsker's inequality
   `bernoulliKL_pinsker` yields Russo–Van Roy's sharp bound:
   `(∑ a, p a * (μ a a - μ_bar a))² ≤ (K / 2) * ∑ a, p a * ∑ b, p b * kl(μ a b, μ_bar b)`.
4. **End-to-end finite-action `O(√(K T log K))` Thompson sampling regret**
   (`ts_finite_action_bayesian_regret_le`).
5. **Sequential probability-space version** (`ts_sequential_prob_bayesian_regret_le`) on any
   probability space `[IsProbabilityMeasure μ]`.
-/

@[expose] public section

open Finset MeasureTheory

namespace OptimizationDynamics.OnlineLearning

/-- Shannon entropy of any simplex distribution is bounded above by `log |I|`, proved directly
from Gibbs' inequality `relativeEntropy_nonneg_of_mem` against the uniform barycenter. -/
@[folklore, nolint taxonomy]
lemma neg_negEntropy_le_log_card {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ} (hp : p ∈ simplex I) :
    -negEntropy p ≤ Real.log (Fintype.card I) := by
  have hK : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  let u : I → ℝ := fun _ ↦ 1 / (Fintype.card I : ℝ)
  have hu : u ∈ positiveSimplex I := by
    refine ⟨fun _ ↦ by dsimp [u]; positivity, ?_⟩
    simp [u]
  have hkl := relativeEntropy_nonneg_of_mem hp hu
  have heq : relativeEntropy p u = negEntropy p + Real.log (Fintype.card I) := by
    dsimp [relativeEntropy, negEntropy, u]
    have hlog : Real.log (1 / (Fintype.card I : ℝ)) = -Real.log (Fintype.card I) := by
      rw [one_div, Real.log_inv]
    simp_rw [hlog, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
  linarith

/-- Finite Cauchy–Schwarz inequality: `(∑ k ∈ s, a k)² ≤ |s| * ∑ k ∈ s, a k²`. -/
@[folklore, nolint taxonomy]
lemma sq_sum_le_card_mul_sum_sq_ts {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ k ∈ s, a k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, a k ^ 2 := by
  have hnn : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, (a k - a l) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ k ∈ s, ∑ l ∈ s, (a k - a l) ^ 2 =
      2 * ((s.card : ℝ) * ∑ k ∈ s, a k ^ 2 - (∑ k ∈ s, a k) ^ 2) := by
    calc ∑ k ∈ s, ∑ l ∈ s, (a k - a l) ^ 2
        = ∑ k ∈ s, ((s.card : ℝ) * a k ^ 2 - (2 * a k) * ∑ l ∈ s, a l + ∑ l ∈ s, a l ^ 2) :=
          sum_congr rfl fun k _ ↦ by
            simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
              ← mul_sum]
      _ = 2 * ((s.card : ℝ) * ∑ k ∈ s, a k ^ 2 - (∑ k ∈ s, a k) ^ 2) := by
          have hmid : ∑ k ∈ s, (2 * a k) * ∑ l ∈ s, a l = 2 * (∑ k ∈ s, a k) ^ 2 := by
            rw [← sum_mul, ← mul_sum]; ring
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid, sum_const, nsmul_eq_mul]
          ring
  linarith

/-- **Russo–Van Roy information-ratio Bayesian regret bound** (`[russo2016]`, Proposition 1):
if expected one-step regret `r t ≥ 0` and information gain `info t ≥ 0` satisfy
`(r t)² ≤ Γ * info t` for all `t < T` and cumulative information gain is bounded by
`∑ t ∈ range T, info t ≤ I_total`, then `∑ t ∈ range T, r t ≤ √(Γ * T * I_total)`.
This statement differs from `[russo2016]` by stating the exact Cauchy–Schwarz information-ratio
aggregation on arbitrary nonnegative sequences. -/
@[main_result, cite russo2016 "Proposition 1, information-ratio Bayesian regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "sqrt(Gamma*T*I_total)")]
theorem ts_bayesian_regret_of_info_ratio {r info : ℕ → ℝ} {Γ I_total : ℝ} {T : ℕ}
    (hΓ : 0 ≤ Γ) (hr_nn : ∀ t < T, 0 ≤ r t)
    (hratio : ∀ t < T, (r t) ^ 2 ≤ Γ * info t)
    (hinfo_sum : ∑ t ∈ range T, info t ≤ I_total) :
    ∑ t ∈ range T, r t ≤ Real.sqrt (Γ * (T : ℝ) * I_total) := by
  have hcs := sq_sum_le_card_mul_sum_sq_ts (range T) r
  rw [card_range] at hcs
  have hsum_sq : ∑ t ∈ range T, (r t) ^ 2 ≤ Γ * I_total := by
    calc ∑ t ∈ range T, (r t) ^ 2
        ≤ ∑ t ∈ range T, Γ * info t := sum_le_sum fun t ht ↦ hratio t (mem_range.mp ht)
      _ = Γ * ∑ t ∈ range T, info t := by rw [← mul_sum]
      _ ≤ Γ * I_total := mul_le_mul_of_nonneg_left hinfo_sum hΓ
  have hsq : (∑ t ∈ range T, r t) ^ 2 ≤ Γ * (T : ℝ) * I_total := by
    calc (∑ t ∈ range T, r t) ^ 2
        ≤ (T : ℝ) * ∑ t ∈ range T, (r t) ^ 2 := hcs
      _ ≤ (T : ℝ) * (Γ * I_total) := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg T)
      _ = Γ * (T : ℝ) * I_total := by ring
  have hnn : 0 ≤ ∑ t ∈ range T, r t := sum_nonneg fun t ht ↦ hr_nn t (mem_range.mp ht)
  exact (Real.le_sqrt hnn (by linarith [sq_nonneg (∑ t ∈ range T, r t)])).mpr hsq

/-- **Entropy-capped Russo–Van Roy Bayesian regret bound** (`[russo2016]`, Proposition 1):
when cumulative mutual information is bounded by the Shannon entropy `-negEntropy p` of the prior
`p ∈ simplex I` over optimal actions `I`, Gibbs' inequality gives `-negEntropy p ≤ log |I|`,
hence `∑ t ∈ range T, r t ≤ √(Γ * T * log |I|)`.
This statement differs from `[russo2016]` by reusing `negEntropy` and
`relativeEntropy_nonneg_of_mem` from `OptimizationDynamics.Geometry.Simplex.Entropy`. -/
@[main_result, cite russo2016 "Proposition 1, entropy-capped Bayesian regret" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "sqrt(Gamma*T*log|I|)")]
theorem ts_bayesian_regret_entropy_bound {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ} (hp : p ∈ simplex I)
    {r info : ℕ → ℝ} {Γ : ℝ} {T : ℕ}
    (hΓ : 0 ≤ Γ) (hr_nn : ∀ t < T, 0 ≤ r t)
    (hratio : ∀ t < T, (r t) ^ 2 ≤ Γ * info t)
    (hinfo_ent : ∑ t ∈ range T, info t ≤ -negEntropy p) :
    ∑ t ∈ range T, r t ≤ Real.sqrt (Γ * (T : ℝ) * Real.log (Fintype.card I)) :=
  ts_bayesian_regret_of_info_ratio hΓ hr_nn hratio
    (hinfo_ent.trans (neg_negEntropy_le_log_card hp))

/-- **Russo–Van Roy sharp finite-action information-ratio bound `Γ ≤ K / 2`**
(`[russo2016]`, Proposition 3): for any finite action set `I` (`|I| = K`), any posterior `p ∈ Δ(I)`
over the optimal arm `A*` (so Thompson sampling selects `A ~ p`), and any `[0, 1]` expected reward
matrix `μ : I → I → ℝ` with marginal `μ_bar b = ∑ a, p a * μ a b ∈ (0, 1)`, binary Pinsker's
inequality yields
`(∑ a, p a * (μ a a - μ_bar a))² ≤ (K / 2) * ∑ a, p a * ∑ b, p b * kl(μ a b, μ_bar b)`.
This statement differs from `[russo2016]` by proving the sharp `K / 2` inequality directly from
`bernoulliKL_pinsker` and finite Cauchy–Schwarz. -/
@[main_result, cite russo2016 "Proposition 3, finite-action information ratio <= K/2"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "(K/2)*I(A*;(A,R))")]
theorem ts_information_ratio_le_half_card {I : Type*} [Fintype I]
    {p : I → ℝ} (hp : p ∈ simplex I)
    {μ : I → I → ℝ}
    (hμ_mem : ∀ a b, μ a b ∈ Set.Icc (0 : ℝ) 1)
    (hbar_pos : ∀ b, 0 < ∑ a, p a * μ a b)
    (hbar_lt1 : ∀ b, ∑ a, p a * μ a b < 1) :
    (∑ a, p a * (μ a a - ∑ c, p c * μ c a)) ^ 2 ≤
      ((Fintype.card I : ℝ) / 2) *
        ∑ a, p a * ∑ b, p b * bernoulliKL (μ a b) (∑ c, p c * μ c b) := by
  let μ_bar : I → ℝ := fun b ↦ ∑ c, p c * μ c b
  have hcs := sq_sum_le_card_mul_sum_sq_ts univ (fun a ↦ p a * (μ a a - μ_bar a))
  have hcard : (univ : Finset I).card = Fintype.card I := card_univ
  rw [hcard] at hcs
  have hterm : ∀ a : I,
      (p a * (μ a a - μ_bar a)) ^ 2 =
        p a * (p a * (μ a a - μ_bar a) ^ 2) := fun a ↦ by ring
  have hdiag_le : ∑ a : I, (p a * (μ a a - μ_bar a)) ^ 2 ≤
      ∑ a : I, p a * ∑ b : I, p b * (μ a b - μ_bar b) ^ 2 := by
    refine sum_le_sum fun a _ ↦ ?_
    rw [hterm a]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 a)
    exact single_le_sum (f := fun b ↦ p b * (μ a b - μ_bar b) ^ 2)
      (fun b _ ↦ mul_nonneg (hp.1 b) (sq_nonneg _)) (mem_univ a)
  have hpinsker : ∑ a : I, p a * ∑ b : I, p b * (μ a b - μ_bar b) ^ 2 ≤
      (1 / 2) * ∑ a : I, p a * ∑ b : I, p b * bernoulliKL (μ a b) (μ_bar b) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 / 2) (p a), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 a)
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 / 2) (p b), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 b)
    have h := bernoulliKL_pinsker (hμ_mem a b).1 (hμ_mem a b).2 (hbar_pos b) (hbar_lt1 b)
    linarith
  calc (∑ a, p a * (μ a a - μ_bar a)) ^ 2
      ≤ (Fintype.card I : ℝ) * ∑ a, (p a * (μ a a - μ_bar a)) ^ 2 := hcs
    _ ≤ (Fintype.card I : ℝ) * ∑ a, p a * ∑ b, p b * (μ a b - μ_bar b) ^ 2 :=
        mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _)
    _ ≤ (Fintype.card I : ℝ) *
          ((1 / 2) * ∑ a, p a * ∑ b, p b * bernoulliKL (μ a b) (μ_bar b)) :=
        mul_le_mul_of_nonneg_left hpinsker (Nat.cast_nonneg _)
    _ = ((Fintype.card I : ℝ) / 2) *
          ∑ a, p a * ∑ b, p b * bernoulliKL (μ a b) (μ_bar b) := by ring

/-- **End-to-end finite-action `O(√(K T log K))` Thompson sampling Bayesian regret bound**
(`[russo2016]`, Proposition 3): combining `ts_bayesian_regret_entropy_bound` with
`Γ = |I| / 2` yields `∑ t ∈ range T, r t ≤ √((|I| / 2) * T * log |I|)`.
This statement differs from `[russo2016]` by instantiating the exact `K / 2` constant directly from
`ts_bayesian_regret_entropy_bound`. -/
@[main_result, cite russo2016 "Proposition 3, O(sqrt(K T log K)) Thompson sampling regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "sqrt((K/2)*T*log K)")]
theorem ts_finite_action_bayesian_regret_le {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ} (hp : p ∈ simplex I)
    {r info : ℕ → ℝ} {T : ℕ}
    (hr_nn : ∀ t < T, 0 ≤ r t)
    (hratio : ∀ t < T, (r t) ^ 2 ≤ ((Fintype.card I : ℝ) / 2) * info t)
    (hinfo_ent : ∑ t ∈ range T, info t ≤ -negEntropy p) :
    ∑ t ∈ range T, r t ≤
      Real.sqrt (((Fintype.card I : ℝ) / 2) * (T : ℝ) * Real.log (Fintype.card I)) :=
  ts_bayesian_regret_entropy_bound hp (by positivity) hr_nn hratio hinfo_ent

/-- **Sequential probability-space Russo–Van Roy Bayesian regret bound** (`[russo2016]`):
on any probability space `(Ω, μ)` with random per-step regrets `Δ : ℕ → Ω → ℝ` satisfying
`∫ ω, Δ t ω ∂μ ≥ 0` and `(∫ ω, Δ t ω ∂μ)² ≤ Γ * info t` with `∑ t < T, info t ≤ log |I|`,
linearity of expectation and `ts_bayesian_regret_of_info_ratio` yield
`∫ ω, ∑ t ∈ range T, Δ t ω ∂μ ≤ √(Γ * T * log |I|)`.
This statement differs from `[russo2016]` by connecting Bochner expectations on arbitrary
probability spaces directly to the information-ratio aggregation. -/
@[main_result, cite russo2016 "Proposition 1, sequential probability Bayesian regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "sqrt(Gamma*T*log|I|)")]
theorem ts_sequential_prob_bayesian_regret_le {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (μ : Measure Ω)
    {Δ : ℕ → Ω → ℝ} {info : ℕ → ℝ} {Γ : ℝ} {T : ℕ}
    (hΓ : 0 ≤ Γ)
    (hint : ∀ t < T, Integrable (Δ t) μ)
    (hnn : ∀ t < T, 0 ≤ ∫ ω, Δ t ω ∂μ)
    (hratio : ∀ t < T, (∫ ω, Δ t ω ∂μ) ^ 2 ≤ Γ * info t)
    (hinfo_sum : ∑ t ∈ range T, info t ≤ Real.log (Fintype.card I)) :
    ∫ ω, ∑ t ∈ range T, Δ t ω ∂μ ≤ Real.sqrt (Γ * (T : ℝ) * Real.log (Fintype.card I)) := by
  rw [integral_finsetSum (range T) (fun t ht ↦ hint t (mem_range.mp ht))]
  exact ts_bayesian_regret_of_info_ratio hΓ hnn hratio hinfo_sum

end OptimizationDynamics.OnlineLearning
