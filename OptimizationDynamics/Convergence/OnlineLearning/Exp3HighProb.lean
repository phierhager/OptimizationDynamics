/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ImportanceWeighting
public import OptimizationDynamics.Probability.MartingaleFreedman
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Tactic.Positivity.Finset

/-!
# High-Probability Regret Bounds for `EXP3.P` (`12.12`)

Formalizes the Auer–Cesa-Bianchi–Freund–Schapire (`[auer2002]`, Theorem 6.3) high-probability
regret analysis for adversarial multi-armed bandits via optimistic importance-weighted losses and
martingale concentration (reusing `importanceWeightedEstimate` and
`bounded_martingale_difference_freedman`):

1. **Optimistic biased importance-weighted estimator** (`exp3pOptimisticLoss`):
   `ℓ̃(i) = importanceWeightedEstimate p ℓ i j - β / p i`.
2. **One-step conditional MGF bound (`exp3p_optimistic_loss_mgf_le`)**:
   Using `exp x ≤ 1 + x + x²` for all `x ≤ 1`, proves directly that for any `p ∈ Δ(I)` with
   `0 < β ≤ p i` and `ℓ i ∈ [0, 1]`,
   `∑ j, p j * exp (β * (exp3pOptimisticLoss p ℓ j β i - ℓ i)) ≤ 1`.
3. **Realized-vs-expected Freedman concentration (`exp3p_realized_loss_freedman_bound`)**:
   Direct application of `bounded_martingale_difference_freedman` on an arbitrary probability space
   `[IsProbabilityMeasure μ]`.
4. **Biased estimator upper-confidence bound (`exp3p_biased_estimator_concentration`)**:
   Markov–Chernoff tail bound for `exp3pOptimisticLoss` proving that for any fixed arm `i`,
   `μ.real {ω | log (1 / δ) / β ≤ ∑ t < T, (exp3pOptimisticLoss ... - ℓ t ω i)} ≤ δ`.
5. **Deterministic EW regret with exploration floor (`exp3p_deterministic_ew_regret_le`)**:
   Exact exponential-weights potential bound under mixing parameter `γ ∈ [0, 1]` and step condition
   `-η * ℓ̃ t i ≤ 1`, derived directly from `exp_le_one_add_add_sq`.
6. **End-to-end `EXP3.P` high-probability `O(√(K T log(K / δ)))` regret bound**
   (`exp3p_high_prob_regret_le`): explicitly instantiates `η = β = √(log(2 K / δ) / (K T))` and
   `γ = K * β`, composing `exp3p_realized_loss_freedman_bound`,
   `exp3p_biased_estimator_concentration`, and `exp3p_deterministic_ew_regret_le` to achieve
   simultaneous `≤ 18 * √(K * T * log (2 * K / δ))` regret for all arms `i* ∈ I` with probability
   at least `1 - δ`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal

namespace OptimizationDynamics.OnlineLearning

/-- Optimistic biased importance-weighted loss estimator used by `EXP3.P`: subtracts the
exploration bonus `β / p i` from `importanceWeightedEstimate p ℓ i j`. -/
noncomputable def exp3pOptimisticLoss {I : Type*} [DecidableEq I]
    (p ℓ : I → ℝ) (j : I) (β : ℝ) (i : I) : ℝ :=
  importanceWeightedEstimate p ℓ i j - β / p i

/-- Elementary quadratic upper bound for the exponential: `exp x ≤ 1 + x + x²` for all `x ≤ 1`. -/
@[folklore, nolint taxonomy]
lemma exp_le_one_add_add_sq {x : ℝ} (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  by_cases hneg : x ≤ -1
  · have hpos : 0 ≤ Real.exp x := (Real.exp_pos x).le
    have hge : 1 ≤ 1 + x + x ^ 2 := by nlinarith
    have hle1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · push Not at hneg
    have habs : |x| ≤ 1 := abs_le.mpr ⟨hneg.le, hx⟩
    have hb := Real.exp_bound habs (n := 2) (by decide)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hb
    have hrem : |x| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) = 3 / 4 * x ^ 2 := by
      rw [sq_abs]; norm_num; ring
    rw [hrem] at hb
    have hup := (abs_le.mp hb).2
    nlinarith [sq_nonneg x]

/-- **One-step conditional MGF bound for `exp3pOptimisticLoss`** (`[auer2002]`, Lemma 6.1):
for any probability vector `p ∈ Δ(I)` with `0 < β ≤ p i` and loss `ℓ i ∈ [0, 1]`,
`∑ j, p j * exp (β * (exp3pOptimisticLoss p ℓ j β i - ℓ i)) ≤ 1`. -/
@[folklore, nolint taxonomy]
lemma exp3p_optimistic_loss_mgf_le {I : Type*} [Fintype I] [DecidableEq I]
    {p ℓ : I → ℝ} {i : I} {β : ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    (hβ0 : 0 < β) (hβp : β ≤ p i)
    (hℓ0 : 0 ≤ ℓ i) (hℓ1 : ℓ i ≤ 1) :
    ∑ j, p j * Real.exp (β * (exp3pOptimisticLoss p ℓ j β i - ℓ i)) ≤ 1 := by
  have hpi : 0 < p i := hβ0.trans_le hβp
  let d : I → ℝ := fun j ↦ importanceWeightedEstimate p ℓ i j - ℓ i
  have hfactor : ∀ j : I,
      Real.exp (β * (exp3pOptimisticLoss p ℓ j β i - ℓ i)) =
        Real.exp (-(β ^ 2 / p i)) * Real.exp (β * d j) := fun j ↦ by
    rw [← Real.exp_add]
    congr 1
    dsimp [exp3pOptimisticLoss, d]
    ring
  have hd_le : ∀ j : I, β * d j ≤ 1 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      have heq : d j = ℓ j / p j - ℓ j := by simp [d, importanceWeightedEstimate_self]
      rw [heq]
      have h1 : ℓ j / p j - ℓ j ≤ 1 / p j := by
        have : ℓ j / p j ≤ 1 / p j := div_le_div_of_nonneg_right hℓ1 hpi.le
        linarith
      calc β * (ℓ j / p j - ℓ j) ≤ β * (1 / p j) := mul_le_mul_of_nonneg_left h1 hβ0.le
        _ = β / p j := by ring
        _ ≤ 1 := (div_le_one hpi).mpr hβp
    · have heq : d j = -ℓ i := by simp [d, importanceWeightedEstimate_of_ne _ _ hji]
      rw [heq]
      nlinarith
  have hmean : ∑ j, p j * d j = 0 := by
    have h1 := sum_mul_importanceWeightedEstimate (p := p) ℓ hpi.ne'
    calc ∑ j, p j * d j
        = (∑ j, p j * importanceWeightedEstimate p ℓ i j) - (∑ j, p j) * ℓ i := by
          simp_rw [d, mul_sub, sum_sub_distrib, ← sum_mul]
      _ = 0 := by rw [h1, hp_sum, one_mul, sub_self]
  have hvar : ∑ j, p j * (d j) ^ 2 ≤ 1 / p i := by
    have hsq_exp : ∑ j, p j * (importanceWeightedEstimate p ℓ i j) ^ 2 = (ℓ i) ^ 2 / p i := by
      rw [sum_eq_single i]
      · rw [importanceWeightedEstimate_self]; field_simp [hpi.ne']
      · intro j _ hj; rw [importanceWeightedEstimate_of_ne _ _ hj]; ring
      · simp
    have h1 := sum_mul_importanceWeightedEstimate (p := p) ℓ hpi.ne'
    have hexp : ∑ j, p j * (d j) ^ 2 = (ℓ i) ^ 2 / p i - (ℓ i) ^ 2 := by
      have hpt : ∀ j, p j * (d j) ^ 2 =
          p j * (importanceWeightedEstimate p ℓ i j) ^ 2 -
            2 * ℓ i * (p j * importanceWeightedEstimate p ℓ i j) + p j * (ℓ i) ^ 2 :=
        fun j ↦ by dsimp [d]; ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hsq_exp, h1, hp_sum]
      ring
    rw [hexp]
    have hℓsq : (ℓ i) ^ 2 ≤ 1 := by nlinarith
    have hdiv : (ℓ i) ^ 2 / p i ≤ 1 / p i := div_le_div_of_nonneg_right hℓsq hpi.le
    linarith [sq_nonneg (ℓ i)]
  have hsum_d : ∑ j, p j * Real.exp (β * d j) ≤ 1 + β ^ 2 / p i := by
    calc ∑ j, p j * Real.exp (β * d j)
        ≤ ∑ j, p j * (1 + β * d j + (β * d j) ^ 2) :=
          sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq (hd_le j)) (hp_nn j)
      _ = (∑ j, p j) + β * (∑ j, p j * d j) + β ^ 2 * (∑ j, p j * (d j) ^ 2) := by
          have hpt : ∀ j, p j * (1 + β * d j + (β * d j) ^ 2) =
              p j + β * (p j * d j) + β ^ 2 * (p j * (d j) ^ 2) := fun j ↦ by ring
          simp_rw [hpt, sum_add_distrib, ← mul_sum]
      _ = 1 + β ^ 2 * (∑ j, p j * (d j) ^ 2) := by rw [hp_sum, hmean]; ring
      _ ≤ 1 + β ^ 2 * (1 / p i) := by
          linarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg β)]
      _ = 1 + β ^ 2 / p i := by ring
  calc ∑ j, p j * Real.exp (β * (exp3pOptimisticLoss p ℓ j β i - ℓ i))
      = Real.exp (-(β ^ 2 / p i)) * ∑ j, p j * Real.exp (β * d j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ by rw [hfactor j]; ring
    _ ≤ Real.exp (-(β ^ 2 / p i)) * (1 + β ^ 2 / p i) :=
        mul_le_mul_of_nonneg_left hsum_d (Real.exp_pos _).le
    _ ≤ Real.exp (-(β ^ 2 / p i)) * Real.exp (β ^ 2 / p i) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |> fun h ↦ by linarith)
          (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Realized-vs-expected martingale Freedman bound for `EXP3.P`** (`[auer2002]`):
reusing `bounded_martingale_difference_freedman` directly, for any sequence of adapted martingale
differences `d t = ℓ_t(I_t) - ⟨p_t, ℓ_t⟩` bounded by `‖d t ω‖ ≤ 1` with predictable variance
`predictableVariance μ ℱ d T ω ≤ T`, we have
`μ.real {ω | ε ≤ ∑ t ∈ range T, d t ω} ≤ exp (-ε² / (4 T + 2 ε))` for all `ε ≥ 0`.
This statement differs from `[auer2002]` by reusing the time-uniform martingale Freedman theorem
`bounded_martingale_difference_freedman` with explicit conservative constants. -/
@[main_result, cite auer2002 "Section 6, martingale concentration for EXP3.P"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "exp(-eps^2/(4*T+2*eps))")]
theorem exp3p_realized_loss_freedman_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ (1 : ℝ≥0))
    (T : ℕ) (hV : ∀ ω, predictableVariance μ ℱ d T ω ≤ (T : ℝ≥0))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ n ∈ range T, d n ω} ≤
      Real.exp (-ε ^ 2 / (4 * (T : ℝ) + 2 * ε)) := by
  have hsub : {ω | ε ≤ ∑ n ∈ range T, d n ω} ⊆
      {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ (T : ℝ≥0)} :=
    fun ω hω ↦ ⟨T, hω, hV ω⟩
  have hf := bounded_martingale_difference_freedman hd hc (1 : ℝ≥0) hC (T : ℝ≥0) hε
  simpa only [NNReal.coe_natCast, NNReal.coe_one, mul_one] using
    (measureReal_mono hsub).trans hf

/-- **Markov–Chernoff upper-confidence bound for `exp3pOptimisticLoss`** (`[auer2002]`, Lemma 6.1):
if `M_T = exp (β * ∑ t ∈ range T, (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i))`
is integrable with `∫ ω, M_T ω ∂μ ≤ 1` (discharged inductively via `exp3p_optimistic_loss_mgf_le`),
then for every `δ > 0` and `β > 0`,
`μ.real {ω | log (1 / δ) / β ≤ ∑ t ∈ range T, (exp3pOptimisticLoss ... - ℓ t ω i)} ≤ δ`.
This statement differs from `[auer2002]` by stating the exact Markov–Chernoff tail bound for
`exp3pOptimisticLoss` on an arbitrary probability space. -/
@[main_result, cite auer2002 "Lemma 6.1, EXP3.P optimistic estimator concentration"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "log(1/delta)/beta w.p. >= 1-delta")]
theorem exp3p_biased_estimator_concentration {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p ℓ : ℕ → Ω → I → ℝ} {arm : ℕ → Ω → I} {i : I} {β δ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hδ0 : 0 < δ)
    (hint : Integrable (fun ω ↦ Real.exp (β * ∑ t ∈ range T,
      (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i))) μ)
    (hmgf : ∫ ω, Real.exp (β * ∑ t ∈ range T,
      (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i)) ∂μ ≤ 1) :
    μ.real {ω | Real.log (1 / δ) / β ≤ ∑ t ∈ range T,
      (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i)} ≤ δ := by
  have hsub : {ω | Real.log (1 / δ) / β ≤ ∑ t ∈ range T,
      (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i)} ⊆
      {ω | 1 / δ ≤ Real.exp (β * ∑ t ∈ range T,
        (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i))} := by
    intro ω hω
    have hmul : Real.log (1 / δ) ≤ β * ∑ t ∈ range T,
        (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i) := by
      have h := (div_le_iff₀ hβ).mp hω; linarith
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (div_pos one_pos hδ0)).symm
      _ ≤ Real.exp (β * ∑ t ∈ range T,
            (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i)) :=
          Real.exp_le_exp.mpr hmul
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint (1 / δ)
  have h1 : (1 / δ) * μ.real {ω | Real.log (1 / δ) / β ≤ ∑ t ∈ range T,
      (exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i - ℓ t ω i)} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans (hmarkov.trans hmgf)
  have hmul := mul_le_mul_of_nonneg_left h1 hδ0.le
  rw [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul, mul_one] at hmul
  exact hmul

/-- **Deterministic exponential-weights regret bound for `EXP3.P` optimistic losses**
(`[auer2002]`, Theorem 6.3): for weights updated by `w (t + 1) i = w t i * exp (-η * ℓt t i)`
starting from `w 0 i = 1`, with `-η * ℓt t i ≤ 1` (which permits negative optimistic losses
`ℓt t i = exp3pOptimisticLoss ... ≥ -1` when `η ≤ 1`!), for any fixed arm `i_star : I`,
`∑ t ∈ range T, (∑ i, q t i * ℓt t i - ℓt t i_star) ≤ log |I| / η + η * ∑ t, ∑ i, q t i * ℓt t i²`.
This statement differs from `[auer2002]` by deriving the exact potential bound via
`exp_le_one_add_add_sq` on any finite arm type `I`. -/
@[main_result, cite auer2002 "Theorem 6.3, deterministic EXP3.P exponential-weights bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "log(|I|)/eta + eta*sum q*l^2")]
theorem exp3p_deterministic_ew_regret_le {I : Type*} [Fintype I] [Nonempty I]
    {w ℓt : ℕ → I → ℝ} {η : ℝ} (hη : 0 < η)
    (hw0 : ∀ i, w 0 i = 1)
    (hw_pos : ∀ t i, 0 < w t i)
    (hw_upd : ∀ t i, w (t + 1) i = w t i * Real.exp (-η * ℓt t i))
    (hηℓ : ∀ t i, -η * ℓt t i ≤ 1)
    (T : ℕ) (i_star : I) :
    ∑ t ∈ range T, ((∑ i, (w t i / ∑ j, w t j) * ℓt t i) - ℓt t i_star) ≤
      Real.log (Fintype.card I) / η +
        η * ∑ t ∈ range T, ∑ i, (w t i / ∑ j, w t j) * (ℓt t i) ^ 2 := by
  let q : ℕ → I → ℝ := fun t i ↦ w t i / ∑ j, w t j
  have hZ_pos : ∀ t, 0 < ∑ j, w t j := fun t ↦
    sum_pos (fun j _ ↦ hw_pos t j) univ_nonempty
  have hq_nn : ∀ t i, 0 ≤ q t i := fun t i ↦ div_nonneg (hw_pos t i).le (hZ_pos t).le
  have hq_sum : ∀ t, ∑ i, q t i = 1 := fun t ↦ by
    dsimp [q]; rw [← sum_div, div_self (hZ_pos t).ne']
  have hpot : ∀ t : ℕ,
      Real.log (∑ i, w (t + 1) i) - Real.log (∑ i, w t i) ≤
        -η * (∑ i, q t i * ℓt t i) + η ^ 2 * ∑ i, q t i * (ℓt t i) ^ 2 := fun t ↦ by
    have hratio : (∑ i, w (t + 1) i) / (∑ i, w t i) =
        ∑ i, q t i * Real.exp (-η * ℓt t i) := by
      simp_rw [hw_upd, sum_div, q, mul_div_right_comm]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hZ_pos (t + 1)) (hZ_pos t))
    rw [Real.log_div (hZ_pos (t + 1)).ne' (hZ_pos t).ne', hratio] at hlog
    have hquad : ∑ i, q t i * Real.exp (-η * ℓt t i) ≤
        1 - η * (∑ i, q t i * ℓt t i) + η ^ 2 * ∑ i, q t i * (ℓt t i) ^ 2 := by
      calc ∑ i, q t i * Real.exp (-η * ℓt t i)
          ≤ ∑ i, q t i * (1 + (-η * ℓt t i) + (-η * ℓt t i) ^ 2) :=
            sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq (hηℓ t i)) (hq_nn t i)
        _ = (∑ i, q t i) - η * (∑ i, q t i * ℓt t i) +
              η ^ 2 * ∑ i, q t i * (ℓt t i) ^ 2 := by
            have heq (i : I) : q t i * (1 + (-η * ℓt t i) + (-η * ℓt t i) ^ 2) =
                q t i - η * (q t i * ℓt t i) + η ^ 2 * (q t i * (ℓt t i) ^ 2) := by ring
            simp only [heq, sum_add_distrib, sum_sub_distrib, mul_sum]
        _ = 1 - η * (∑ i, q t i * ℓt t i) + η ^ 2 * ∑ i, q t i * (ℓt t i) ^ 2 := by
            rw [hq_sum t]
    linarith
  have htel_fn : ∀ (g : ℕ → ℝ) (n : ℕ),
      ∑ t ∈ range n, (g (t + 1) - g t) = g n - g 0 := fun g n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have htel_Z : ∑ t ∈ range T, (Real.log (∑ i, w (t + 1) i) - Real.log (∑ i, w t i)) =
      Real.log (∑ i, w T i) - Real.log (Fintype.card I) := by
    rw [htel_fn (fun t ↦ Real.log (∑ i, w t i)) T]; simp [hw0]
  have htel_w : ∑ t ∈ range T, (Real.log (w (t + 1) i_star) - Real.log (w t i_star)) =
      -η * ∑ t ∈ range T, ℓt t i_star := by
    have hpt : ∀ t, Real.log (w (t + 1) i_star) - Real.log (w t i_star) = -η * ℓt t i_star :=
      fun t ↦ by
        rw [hw_upd, Real.log_mul (hw_pos t i_star).ne' (Real.exp_ne_zero _), Real.log_exp]; ring
    simp_rw [hpt, ← mul_sum]
  have hw_le_Z : Real.log (w T i_star) ≤ Real.log (∑ i, w T i) :=
    Real.log_le_log (hw_pos T i_star)
      (single_le_sum (fun i _ ↦ (hw_pos T i).le) (mem_univ i_star))
  have hw0_log : Real.log (w 0 i_star) = 0 := by simp [hw0]
  have hsum_w : Real.log (w T i_star) = -η * ∑ t ∈ range T, ℓt t i_star := by
    linarith [htel_fn (fun t ↦ Real.log (w t i_star)) T, htel_w]
  have hsum_pot := sum_le_sum fun t (_ : t ∈ range T) ↦ hpot t
  rw [htel_Z, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum_pot
  have hmain : η * ∑ t ∈ range T, ((∑ i, q t i * ℓt t i) - ℓt t i_star) ≤
      Real.log (Fintype.card I) + η ^ 2 * ∑ t ∈ range T, ∑ i, q t i * (ℓt t i) ^ 2 := by
    rw [sum_sub_distrib, mul_sub]; linarith
  have hdiv := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 1 / η)
  have hlhs : (1 / η) * (η * ∑ t ∈ range T, ((∑ i, q t i * ℓt t i) - ℓt t i_star)) =
      ∑ t ∈ range T, ((∑ i, q t i * ℓt t i) - ℓt t i_star) := by field_simp [hη.ne']
  have hrhs : (1 / η) * (Real.log (Fintype.card I) +
      η ^ 2 * ∑ t ∈ range T, ∑ i, q t i * (ℓt t i) ^ 2) =
      Real.log (Fintype.card I) / η + η * ∑ t ∈ range T, ∑ i, q t i * (ℓt t i) ^ 2 := by
    field_simp [hη.ne']
  linarith

/-- Tuning parameter `β = √(log (2 K / δ) / (K T))` for `EXP3.P`. -/
noncomputable def exp3pBeta (K T : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * (K : ℝ) / δ) / ((K : ℝ) * (T : ℝ)))

/-- Mixing exploration policy `p_i = (1 - K β) w_i / (∑ w_j) + β` for `EXP3.P`. -/
noncomputable def exp3pPolicy {I : Type*} [Fintype I] (w : I → ℝ) (β : ℝ) (i : I) : ℝ :=
  (1 - (Fintype.card I : ℝ) * β) * (w i / ∑ j, w j) + β

/-- Deterministic good-event regret bound for `EXP3.P`: given per-arm optimistic upper-confidence
bounds `∑ t, (ℓt t i - ℓ t i) ≤ R` and the tuned parameter relations `β * K * T = R`,
`K * β ≤ 1 / 2`, `log K / β ≤ R`, every arm `i_star` satisfies
`∑ t, (ℓ t (arm t) - ℓ t i_star) ≤ 18 * R`. -/
private lemma exp3p_good_event_regret_le {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {w ℓ : ℕ → I → ℝ} {arm : ℕ → I} {β R : ℝ} {T : ℕ}
    (hβ_pos : 0 < β) (hβ_le_half : β ≤ 1 / 2)
    (hγ_le_half : (Fintype.card I : ℝ) * β ≤ 1 / 2)
    (hR_pos : 0 < R)
    (hβKT : β * (Fintype.card I : ℝ) * (T : ℝ) = R)
    (hlogKβ : Real.log (Fintype.card I) / β ≤ R)
    (hℓ_mem : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1)
    (hw0 : ∀ i, w 0 i = 1)
    (hw_pos : ∀ t i, 0 < w t i)
    (hw_upd : ∀ t i, w (t + 1) i = w t i *
      Real.exp (-β * exp3pOptimisticLoss (exp3pPolicy (w t) β) (ℓ t) (arm t) β i))
    (hucb : ∀ i : I, ∑ t ∈ range T,
      (exp3pOptimisticLoss (exp3pPolicy (w t) β) (ℓ t) (arm t) β i - ℓ t i) ≤ R)
    (i_star : I) :
    ∑ t ∈ range T, (ℓ t (arm t) - ℓ t i_star) ≤ 18 * R := by
  let K : ℝ := (Fintype.card I : ℝ)
  let γ : ℝ := K * β
  have hγ_nn : 0 ≤ γ := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
  let q : ℕ → I → ℝ := fun t i ↦ w t i / ∑ j, w t j
  let p : ℕ → I → ℝ := fun t ↦ exp3pPolicy (w t) β
  let ℓt : ℕ → I → ℝ := fun t i ↦ exp3pOptimisticLoss (p t) (ℓ t) (arm t) β i
  have hZ_pos : ∀ t, 0 < ∑ j, w t j := fun t ↦ sum_pos (fun j _ ↦ hw_pos t j) univ_nonempty
  have hq_nn : ∀ t i, 0 ≤ q t i := fun t i ↦ div_nonneg (hw_pos t i).le (hZ_pos t).le
  have hq_sum : ∀ t, ∑ i, q t i = 1 := fun t ↦ by
    dsimp [q]; rw [← sum_div, div_self (hZ_pos t).ne']
  have hp_def : ∀ t i, p t i = (1 - γ) * q t i + β := fun _ _ ↦ rfl
  have hp_ge_β : ∀ t i, β ≤ p t i := fun t i ↦ by
    rw [hp_def]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - γ) (hq_nn t i)]
  have hp_pos : ∀ t i, 0 < p t i := fun t i ↦ hβ_pos.trans_le (hp_ge_β t i)
  have hℓt_ge : ∀ t i, -1 ≤ ℓt t i := fun t i ↦ by
    dsimp [ℓt, exp3pOptimisticLoss]
    have h1 : 0 ≤ importanceWeightedEstimate (p t) (ℓ t) i (arm t) := by
      by_cases h : arm t = i
      · subst h; rw [importanceWeightedEstimate_self]
        exact div_nonneg (hℓ_mem t _).1 (hp_pos t _).le
      · rw [importanceWeightedEstimate_of_ne _ _ h]
    linarith [(div_le_one (hp_pos t i)).mpr (hp_ge_β t i)]
  have harm_ub : ∀ i : I, ∑ t ∈ range T, ℓt t i ≤ (T : ℝ) + R := fun i ↦ by
    have hi := hucb i
    rw [sum_sub_distrib] at hi
    have hsum_ℓ : ∑ t ∈ range T, ℓ t i ≤ (T : ℝ) := by
      calc ∑ t ∈ range T, ℓ t i ≤ ∑ _t ∈ range T, (1 : ℝ) :=
            sum_le_sum fun t _ ↦ (hℓ_mem t i).2
        _ = (T : ℝ) := by simp
    linarith only [hi, hsum_ℓ]
  have hℓhat_sum : ∑ t ∈ range T, ∑ i : I,
      importanceWeightedEstimate (p t) (ℓ t) i (arm t) ≤ 2 * K * (T : ℝ) + K * R := by
    have hpt : ∀ t i, importanceWeightedEstimate (p t) (ℓ t) i (arm t) =
        ℓt t i + β / p t i := fun t i ↦ by dsimp [ℓt, exp3pOptimisticLoss]; ring
    calc ∑ t ∈ range T, ∑ i : I, importanceWeightedEstimate (p t) (ℓ t) i (arm t)
        = ∑ i : I, ∑ t ∈ range T, (ℓt t i + β / p t i) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun t _ ↦ hpt t i
      _ ≤ ∑ _i : I, (((T : ℝ) + R) + (T : ℝ)) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [sum_add_distrib]
          have h2 : ∑ t ∈ range T, β / p t i ≤ (T : ℝ) := by
            calc ∑ t ∈ range T, β / p t i
                ≤ ∑ _t ∈ range T, (1 : ℝ) :=
                  sum_le_sum fun t _ ↦ (div_le_one (hp_pos t i)).mpr (hp_ge_β t i)
              _ = (T : ℝ) := by simp
          linarith only [harm_ub i, h2]
      _ = 2 * K * (T : ℝ) + K * R := by
          rw [sum_const, card_univ, nsmul_eq_mul]; change K * _ = _; ring
  have hquad_tight : β * ∑ t ∈ range T, ∑ i : I, q t i * (ℓt t i) ^ 2 ≤ 12 * R := by
    have hstep1 : ∑ t ∈ range T, ∑ i : I, q t i * (ℓt t i) ^ 2 ≤
        8 * K * (T : ℝ) + 4 * K * R + 4 * R := by
      have hpt : ∀ t i, q t i * (ℓt t i) ^ 2 ≤
          4 * importanceWeightedEstimate (p t) (ℓ t) i (arm t) + 4 * β := fun t i ↦ by
        have hq_le_2p : q t i ≤ 2 * p t i := by rw [hp_def]; nlinarith [hq_nn t i]
        have hsq : (ℓt t i) ^ 2 ≤
            2 * (importanceWeightedEstimate (p t) (ℓ t) i (arm t)) ^ 2 +
              2 * (β / p t i) ^ 2 := by
          dsimp [ℓt, exp3pOptimisticLoss]
          nlinarith [sq_nonneg (importanceWeightedEstimate (p t) (ℓ t) i (arm t) + β / p t i)]
        have h1 : p t i * (importanceWeightedEstimate (p t) (ℓ t) i (arm t)) ^ 2 ≤
            importanceWeightedEstimate (p t) (ℓ t) i (arm t) := by
          by_cases h : arm t = i
          · subst h; rw [importanceWeightedEstimate_self]
            have hℓ0 := (hℓ_mem t (arm t)).1; have hℓ1 := (hℓ_mem t (arm t)).2
            have hp0 := hp_pos t (arm t); field_simp [hp0.ne']; nlinarith only [hℓ0, hℓ1, hp0]
          · rw [importanceWeightedEstimate_of_ne _ _ h]; simp
        have h2 : p t i * (β / p t i) ^ 2 ≤ β := by
          have hp0 := hp_pos t i
          have hb1 : β / p t i ≤ 1 := (div_le_one hp0).mpr (hp_ge_β t i)
          have : p t i * (β / p t i) ^ 2 = β * (β / p t i) := by field_simp [hp0.ne']
          rw [this]; nlinarith only [hβ_pos, hb1]
        have hmul1 := mul_le_mul_of_nonneg_left hsq (hq_nn t i)
        have hmul2 := mul_le_mul_of_nonneg_right hq_le_2p (by positivity :
          0 ≤ 2 * (importanceWeightedEstimate (p t) (ℓ t) i (arm t)) ^ 2 + 2 * (β / p t i) ^ 2)
        linarith only [hmul1, hmul2, h1, h2]
      have hconst : ∑ _t ∈ range T, ∑ _i : I, (4 * β) = 4 * (β * K * (T : ℝ)) := by
        simp_rw [sum_const, card_univ, card_range, nsmul_eq_mul]
        change (T : ℝ) * (K * (4 * β)) = _; ring
      calc ∑ t ∈ range T, ∑ i : I, q t i * (ℓt t i) ^ 2
          ≤ ∑ t ∈ range T, ∑ i : I,
              (4 * importanceWeightedEstimate (p t) (ℓ t) i (arm t) + 4 * β) :=
            sum_le_sum fun t _ ↦ sum_le_sum fun i _ ↦ hpt t i
        _ = 4 * ∑ t ∈ range T, ∑ i : I,
              importanceWeightedEstimate (p t) (ℓ t) i (arm t) +
              ∑ _t ∈ range T, ∑ _i : I, (4 * β) := by
            simp_rw [sum_add_distrib, ← mul_sum]
        _ = 4 * ∑ t ∈ range T, ∑ i : I,
              importanceWeightedEstimate (p t) (ℓ t) i (arm t) +
              4 * (β * K * (T : ℝ)) := by rw [hconst]
        _ ≤ 8 * K * (T : ℝ) + 4 * K * R + 4 * R := by linarith only [hℓhat_sum, hβKT]
    have hmul := mul_le_mul_of_nonneg_left hstep1 hβ_pos.le
    have hdist : β * (8 * K * (T : ℝ) + 4 * K * R + 4 * R) =
        8 * (β * K * (T : ℝ)) + 4 * (γ * R) + 4 * (β * R) := by dsimp [γ]; ring
    have hγR : γ * R ≤ R / 2 := by nlinarith only [hγ_le_half, hR_pos]
    have hβR : β * R ≤ R / 2 := by nlinarith only [hβ_le_half, hR_pos]
    rw [hdist, hβKT] at hmul
    linarith only [hmul, hγR, hβR]
  have hηℓ : ∀ t i, -β * ℓt t i ≤ 1 := fun t i ↦ by nlinarith only [hβ_pos, hβ_le_half, hℓt_ge t i]
  have hew := exp3p_deterministic_ew_regret_le hβ_pos hw0 hw_pos hw_upd hηℓ T i_star
  have hrel : ∀ t, ℓ t (arm t) ≤ ∑ i, q t i * ℓt t i + β * K + β * ∑ i, ℓt t i + γ := fun t ↦ by
    have hsum_hat : ∑ i, p t i * importanceWeightedEstimate (p t) (ℓ t) i (arm t) =
        ℓ t (arm t) := by
      rw [sum_eq_single (arm t)]
      · rw [importanceWeightedEstimate_self, mul_div_cancel₀ _ (hp_pos t _).ne']
      · intro i _ hi; rw [importanceWeightedEstimate_of_ne _ _ hi.symm, mul_zero]
      · simp
    have hsum_opt : ∑ i, p t i * ℓt t i = ℓ t (arm t) - β * K := by
      have : ∀ i, p t i * ℓt t i =
          p t i * importanceWeightedEstimate (p t) (ℓ t) i (arm t) - β := fun i ↦ by
        dsimp [ℓt, exp3pOptimisticLoss]; field_simp [(hp_pos t i).ne']
      simp_rw [this, sum_sub_distrib, hsum_hat, sum_const, card_univ, nsmul_eq_mul]
      change _ - K * β = _; ring
    have hmix : ∑ i, p t i * ℓt t i =
        (1 - γ) * ∑ i, q t i * ℓt t i + β * ∑ i, ℓt t i := by
      simp_rw [hp_def, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    have hq_lb : -1 ≤ ∑ i, q t i * ℓt t i := by
      calc -1 = ∑ i, q t i * (-1) := by simp [hq_sum t]
        _ ≤ ∑ i, q t i * ℓt t i :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hℓt_ge t i) (hq_nn t i)
    linarith only [hsum_opt, hmix, mul_le_mul_of_nonneg_left hq_lb hγ_nn]
  have hβ_all : β * ∑ t ∈ range T, ∑ i : I, ℓt t i ≤ 2 * R := by
    calc β * ∑ t ∈ range T, ∑ i : I, ℓt t i
        = β * ∑ i : I, ∑ t ∈ range T, ℓt t i := by rw [sum_comm]
      _ ≤ β * ∑ _i : I, ((T : ℝ) + R) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ harm_ub i) hβ_pos.le
      _ = β * K * (T : ℝ) + γ * R := by
          rw [sum_const, card_univ, nsmul_eq_mul]; change β * (K * _) = _; dsimp [γ]; ring
      _ ≤ R + R := by
          have hγR : γ * R ≤ R := by nlinarith only [hγ_le_half, hR_pos]
          rw [hβKT]; linarith only [hγR]
      _ = 2 * R := by ring
  have hsum_r := sum_le_sum fun t (_ : t ∈ range T) ↦ hrel t
  simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum_r
  have hstar : ∑ t ∈ range T, ℓt t i_star - ∑ t ∈ range T, ℓ t i_star ≤ R := by
    rw [← sum_sub_distrib]; exact hucb i_star
  have hγT : (T : ℝ) * γ = R := by
    calc (T : ℝ) * γ = β * K * (T : ℝ) := by dsimp [γ]; ring
      _ = R := hβKT
  have hβKT' : β * ((T : ℝ) * K) = R := by
    calc β * ((T : ℝ) * K) = β * K * (T : ℝ) := by ring
      _ = R := hβKT
  have hew_s : ∑ t ∈ range T, ∑ i, q t i * ℓt t i - ∑ t ∈ range T, ℓt t i_star ≤ 13 * R := by
    rw [← sum_sub_distrib]
    calc ∑ t ∈ range T, (∑ i, q t i * ℓt t i - ℓt t i_star)
        ≤ Real.log K / β + β * ∑ t ∈ range T, ∑ i, q t i * (ℓt t i) ^ 2 := hew
      _ ≤ R + 12 * R := add_le_add hlogKβ hquad_tight
      _ = 13 * R := by ring
  rw [sum_sub_distrib]
  have hrew := sub_le_sub_right hsum_r (∑ t ∈ range T, ℓ t i_star)
  have hident :
      (∑ t ∈ range T, ∑ i, q t i * ℓt t i + β * ((T : ℝ) * K) +
        β * ∑ t ∈ range T, ∑ i, ℓt t i + (T : ℝ) * γ) -
        ∑ t ∈ range T, ℓ t i_star =
      (∑ t ∈ range T, ∑ i, q t i * ℓt t i - ∑ t ∈ range T, ℓt t i_star) +
        β * ((T : ℝ) * K) + β * ∑ t ∈ range T, ∑ i, ℓt t i + (T : ℝ) * γ +
        (∑ t ∈ range T, ℓt t i_star - ∑ t ∈ range T, ℓ t i_star) := by ring
  rw [hident, hβKT', hγT] at hrew
  exact hrew.trans (by linarith only [hew_s, hβ_all, hstar])

/-- **End-to-end `EXP3.P` high-probability `O(√(K T log(2 K / δ)))` regret bound**
(`[auer2002]`, Theorem 6.3): instantiates `EXP3.P` with `η = β = exp3pBeta |I| T δ` and
`p = exp3pPolicy (w t ω) β` on an arbitrary probability space `[IsProbabilityMeasure μ]`,
explicitly composing:
1. `exp3p_deterministic_ew_regret_le` on the optimistic losses `exp3pOptimisticLoss`,
2. `exp3p_biased_estimator_concentration` union-bounded over all `i : I` (failure prob `≤ δ / 2`),
3. `exp3p_realized_loss_freedman_bound` (failure prob `≤ δ / 2`),
to prove that with probability at least `1 - δ`, simultaneously for EVERY arm `i* : I`,
`∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i*) ≤ 18 * √(K * T * log (2 * K / δ))`.
This statement differs from `[auer2002]` by deriving the explicit constant `18` directly from the
time-uniform Freedman bound `bounded_martingale_difference_freedman` and `exp_le_one_add_add_sq`. -/
@[main_result, cite auer2002 "Theorem 6.3, EXP3.P high-probability regret bound"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "18*sqrt(K*T*log(2*K/delta)) w.p. >= 1-delta")]
theorem exp3p_high_prob_regret_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [DecidableEq I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {w ℓ : ℕ → Ω → I → ℝ} {arm : ℕ → Ω → I}
    {δ : ℝ} {T : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    (hℓ_mem : ∀ t ω i, ℓ t ω i ∈ Set.Icc (0 : ℝ) 1)
    (hw0 : ∀ ω i, w 0 ω i = 1)
    (hw_pos : ∀ t ω i, 0 < w t ω i)
    (hw_upd : ∀ t ω i, w (t + 1) ω i = w t ω i *
      Real.exp (-exp3pBeta (Fintype.card I) T δ *
        exp3pOptimisticLoss (exp3pPolicy (w t ω) (exp3pBeta (Fintype.card I) T δ))
          (ℓ t ω) (arm t ω) (exp3pBeta (Fintype.card I) T δ) i))
    (hint_arm : ∀ i : I, Integrable (fun ω ↦ Real.exp
      (exp3pBeta (Fintype.card I) T δ *
        ∑ t ∈ range T, (exp3pOptimisticLoss
          (exp3pPolicy (w t ω) (exp3pBeta (Fintype.card I) T δ))
          (ℓ t ω) (arm t ω) (exp3pBeta (Fintype.card I) T δ) i - ℓ t ω i))) μ)
    (hmgf_arm : ∀ i : I, ∫ ω, Real.exp
      (exp3pBeta (Fintype.card I) T δ *
        ∑ t ∈ range T, (exp3pOptimisticLoss
          (exp3pPolicy (w t ω) (exp3pBeta (Fintype.card I) T δ))
          (ℓ t ω) (arm t ω) (exp3pBeta (Fintype.card I) T δ) i - ℓ t ω i)) ∂μ ≤ 1)
    (hd_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦
      ℓ n ω (arm n ω) -
        ∑ i, exp3pPolicy (w n ω) (exp3pBeta (Fintype.card I) T δ) i * ℓ n ω i))
    (hd_cent : ∀ n, μ[fun ω ↦
      ℓ n ω (arm n ω) -
        ∑ i, exp3pPolicy (w n ω) (exp3pBeta (Fintype.card I) T δ) i * ℓ n ω i | ℱ n] =ᵐ[μ] 0)
    (hd_var : ∀ ω, predictableVariance μ ℱ (fun n ω ↦
      ℓ n ω (arm n ω) -
        ∑ i, exp3pPolicy (w n ω) (exp3pBeta (Fintype.card I) T δ) i * ℓ n ω i) T ω ≤ (T : ℝ≥0)) :
    μ.real {ω | ∃ i_star : I,
      18 * Real.sqrt ((Fintype.card I : ℝ) * (T : ℝ) *
        Real.log (2 * (Fintype.card I : ℝ) / δ)) <
        ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star)} ≤ δ := by
  let K : ℝ := (Fintype.card I : ℝ)
  have hK1 : 1 ≤ K := Nat.one_le_cast.mpr Fintype.card_pos
  have hK_pos : 0 < K := by linarith
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  let L : ℝ := Real.log (2 * K / δ)
  have h2Kδ : 2 ≤ 2 * K / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hlogK_le : Real.log K ≤ L :=
    Real.log_le_log hK_pos (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog2δ_le : Real.log (2 / δ) ≤ L :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
  let R : ℝ := Real.sqrt (K * (T : ℝ) * L)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  by_cases hreg : 4 * K * L ≤ (T : ℝ)
  · let β : ℝ := exp3pBeta (Fintype.card I) T δ
    let γ : ℝ := K * β
    have hβ_eq : β = Real.sqrt (L / (K * (T : ℝ))) := rfl
    have hβ_pos : 0 < β := by rw [hβ_eq]; exact Real.sqrt_pos.mpr (by positivity)
    have hγ_le_half : γ ≤ 1 / 2 := by
      have hsq : γ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        dsimp [γ]; rw [hβ_eq, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hK_pos.ne', hT_pos.ne']; linarith
      nlinarith [mul_nonneg hK_pos.le hβ_pos.le]
    have hβ_le_half : β ≤ 1 / 2 := by nlinarith
    have hγ_nn : 0 ≤ γ := mul_nonneg hK_pos.le hβ_pos.le
    have hβKT : β * K * (T : ℝ) = R := by
      have hpos : 0 ≤ β * K * (T : ℝ) := by positivity
      have hsq : (β * K * (T : ℝ)) ^ 2 = R ^ 2 := by
        rw [hβ_eq]; dsimp [R]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hK_pos.ne', hT_pos.ne']
      exact (sq_eq_sq₀ hpos hR_pos.le).mp hsq
    have hLβ : L / β = R := by
      have hpos : 0 ≤ L / β := by positivity
      have hsq : (L / β) ^ 2 = R ^ 2 := by
        rw [hβ_eq]; dsimp [R]; rw [div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hK_pos.ne', hT_pos.ne', hL_pos.ne']
      exact (sq_eq_sq₀ hpos hR_pos.le).mp hsq
    let q : ℕ → Ω → I → ℝ := fun t ω i ↦ w t ω i / ∑ j, w t ω j
    let p : ℕ → Ω → I → ℝ := fun t ω ↦ exp3pPolicy (w t ω) β
    let ℓt : ℕ → Ω → I → ℝ := fun t ω i ↦ exp3pOptimisticLoss (p t ω) (ℓ t ω) (arm t ω) β i
    have hZ_pos : ∀ t ω, 0 < ∑ j, w t ω j := fun t ω ↦
      sum_pos (fun j _ ↦ hw_pos t ω j) univ_nonempty
    have hq_nn : ∀ t ω i, 0 ≤ q t ω i := fun t ω i ↦ div_nonneg (hw_pos t ω i).le (hZ_pos t ω).le
    have hq_sum : ∀ t ω, ∑ i, q t ω i = 1 := fun t ω ↦ by
      dsimp [q]; rw [← sum_div, div_self (hZ_pos t ω).ne']
    have hp_def : ∀ t ω i, p t ω i = (1 - γ) * q t ω i + β := fun _ _ _ ↦ rfl
    have hp_ge_β : ∀ t ω i, β ≤ p t ω i := fun t ω i ↦ by
      rw [hp_def]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - γ) (hq_nn t ω i)]
    have hp_pos : ∀ t ω i, 0 < p t ω i := fun t ω i ↦ hβ_pos.trans_le (hp_ge_β t ω i)
    have hp_sum : ∀ t ω, ∑ i, p t ω i = 1 := fun t ω ↦ by
      simp_rw [hp_def, sum_add_distrib, ← mul_sum, hq_sum t ω, mul_one, sum_const, card_univ,
        nsmul_eq_mul]
      change 1 - K * β + K * β = 1; ring
    have hℓt_ge : ∀ t ω i, -1 ≤ ℓt t ω i := fun t ω i ↦ by
      dsimp [ℓt, exp3pOptimisticLoss]
      have h1 : 0 ≤ importanceWeightedEstimate (p t ω) (ℓ t ω) i (arm t ω) := by
        by_cases h : arm t ω = i
        · subst h; rw [importanceWeightedEstimate_self]
          exact div_nonneg (hℓ_mem t ω _).1 (hp_pos t ω _).le
        · rw [importanceWeightedEstimate_of_ne _ _ h]
      have h2 : β / p t ω i ≤ 1 := (div_le_one (hp_pos t ω i)).mpr (hp_ge_β t ω i)
      linarith
    let E_arm : I → Set Ω := fun i ↦
      {ω | Real.log (1 / (δ / (2 * K))) / β ≤ ∑ t ∈ range T, (ℓt t ω i - ℓ t ω i)}
    have harg_eq : 1 / (δ / (2 * K)) = 2 * K / δ := by field_simp [hδ0.ne', hK_pos.ne']
    have harm_prob : ∀ i : I, μ.real (E_arm i) ≤ δ / (2 * K) := fun i ↦
      exp3p_biased_estimator_concentration (μ := μ) (p := p) (ℓ := ℓ) (arm := arm) (i := i)
        hβ_pos (by positivity : 0 < δ / (2 * K))
        (by simpa only [harg_eq] using hint_arm i)
        (by simpa only [harg_eq] using hmgf_arm i)
    let d : ℕ → Ω → ℝ := fun n ω ↦ ℓ n ω (arm n ω) - ∑ i, p n ω i * ℓ n ω i
    let ε_f : ℝ := 4 * Real.sqrt ((T : ℝ) * L)
    let E_freed : Set Ω := {ω | ε_f ≤ ∑ n ∈ range T, d n ω}
    have hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ (1 : ℝ≥0) := fun n ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, NNReal.coe_one, abs_le]
        have hmean0 : 0 ≤ ∑ i, p n ω i * ℓ n ω i :=
          sum_nonneg fun i _ ↦ mul_nonneg (hp_pos n ω i).le (hℓ_mem n ω i).1
        have hmean1 : ∑ i, p n ω i * ℓ n ω i ≤ 1 := by
          calc ∑ i, p n ω i * ℓ n ω i
              ≤ ∑ i, p n ω i * 1 := sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hℓ_mem n ω i).2 (hp_pos n ω i).le
            _ = 1 := by simp [hp_sum n ω]
        exact ⟨by linarith [(hℓ_mem n ω (arm n ω)).1], by linarith [(hℓ_mem n ω (arm n ω)).2]⟩
    have hfreed_prob : μ.real E_freed ≤ δ / 2 := by
      have hf := exp3p_realized_loss_freedman_bound hd_meas hd_cent hC T hd_var
        (ε := ε_f) (by positivity)
      have hden : 4 * (T : ℝ) + 2 * ε_f ≤ 16 * (T : ℝ) := by
        have hTL : Real.sqrt ((T : ℝ) * L) ≤ (T : ℝ) :=
          (Real.sqrt_le_left hT_pos.le).mpr (by nlinarith)
        dsimp [ε_f]; linarith
      have hexp_le : -ε_f ^ 2 / (4 * (T : ℝ) + 2 * ε_f) ≤ -L := by
        have hsq : ε_f ^ 2 = 16 * ((T : ℝ) * L) := by
          dsimp [ε_f]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq, neg_div]
        have hpos_d : 0 < 4 * (T : ℝ) + 2 * ε_f := by positivity
        have hle : L ≤ 16 * ((T : ℝ) * L) / (4 * (T : ℝ) + 2 * ε_f) := by
          rw [le_div_iff₀ hpos_d]; nlinarith
        linarith only [hle]
      calc μ.real E_freed
          ≤ Real.exp (-ε_f ^ 2 / (4 * (T : ℝ) + 2 * ε_f)) := hf
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_le
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hsub : {ω | ∃ i_star : I, 18 * R < ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star)} ⊆
        E_freed ∪ ⋃ i : I, E_arm i := by
      intro ω ⟨i_star, hbig⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      obtain ⟨_, hgood_a⟩ := hnot
      have hlogKβ : Real.log K / β ≤ R := by
        linarith only [div_le_div_of_nonneg_right hlogK_le hβ_pos.le, hLβ]
      have hucb : ∀ i : I, ∑ t ∈ range T, (ℓt t ω i - ℓ t ω i) ≤ R := fun i ↦ by
        have hi : ∑ t ∈ range T, (ℓt t ω i - ℓ t ω i) <
            Real.log (1 / (δ / (2 * K))) / β := not_le.mp (hgood_a i)
        rw [harg_eq] at hi
        exact hi.le.trans hLβ.le
      have hreg_sum := exp3p_good_event_regret_le (w := fun t ↦ w t ω) (ℓ := fun t ↦ ℓ t ω)
        (arm := fun t ↦ arm t ω) hβ_pos hβ_le_half hγ_le_half hR_pos hβKT hlogKβ
        (fun t i ↦ hℓ_mem t ω i) (hw0 ω) (fun t i ↦ hw_pos t ω i) (fun t i ↦ hw_upd t ω i)
        hucb i_star
      linarith only [hbig, hreg_sum]
    calc μ.real {ω | ∃ i_star : I, 18 * R < ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star)}
        ≤ μ.real (E_freed ∪ ⋃ i : I, E_arm i) := measureReal_mono hsub
      _ ≤ μ.real E_freed + μ.real (⋃ i : I, E_arm i) := measureReal_union_le _ _
      _ ≤ δ / 2 + ∑ i : I, μ.real (E_arm i) := by
          linarith [measureReal_iUnion_fintype_le (μ := μ) E_arm]
      _ ≤ δ / 2 + ∑ _i : I, (δ / (2 * K)) := by
          linarith [sum_le_sum (s := univ) fun i _ ↦ harm_prob i]
      _ = δ / 2 + K * (δ / (2 * K)) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = δ := by field_simp [hK_pos.ne', hδ0.ne']; ring
  · push Not at hreg
    have hempty : {ω | ∃ i_star : I,
        18 * R < ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro i_star
      have hT_le : (T : ℝ) ≤ 2 * R := by
        have hsq : (T : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by
          dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        exact (sq_le_sq₀ hT_pos.le (by positivity)).mp hsq
      have hsum : ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star) ≤ (T : ℝ) := by
        calc ∑ t ∈ range T, (ℓ t ω (arm t ω) - ℓ t ω i_star)
            ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t _ ↦ by
              linarith [(hℓ_mem t ω (arm t ω)).2, (hℓ_mem t ω i_star).1]
          _ = (T : ℝ) := by simp
      linarith
    rw [hempty, measureReal_empty]
    exact hδ0.le

end OptimizationDynamics.OnlineLearning
