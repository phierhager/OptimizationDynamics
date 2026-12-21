/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Sample, oracle, and communication complexity taxonomy (`27.14`)

Formalizes exact quantitative conversions and strict rate separations across oracle complexity,
regret/PAC sample complexity, high-probability confidence amplification, and distributed
communication complexity:

1. `ComplexityModel` & `ComplexityProfile`: typed classification of oracle, sample-regret,
   sample-PAC, and communication-round complexity models.
2. `regret_to_sample_complexity_conversion`: exact rate conversion from sublinear cumulative
   regret `R(T) ≤ C * T^α` (`α ∈ (0, 1)`) to `ε`-optimal sample complexity
   `T ≥ (C / ε)^(1 / (1 - α))`, including the exact `α = 1/2 ↦ C² / ε²` and `α = 2/3 ↦ C³ / ε³`
   regimes.
3. `pac_median_majority_amplification`: exact binomial Chernoff / Hoeffding amplification proving
   that boosting a single-run success probability `p > 1/2` over `k` independent trials yields
   majority-vote failure probability at most `exp(-2 k (p - 1/2)²)` — so
   `k ≥ log(1/δ) / (2(p-1/2)²)` trials suffice for confidence `1 - δ`.
4. `first_order_oracle_vs_sample_rate_separation`: strict asymptotic separation proving that
   accelerated deterministic oracle complexity `C / √ε` dominates stochastic sample complexity
   `M / ε²` by at least `ε^{-3/2}` (and non-accelerated `C / ε` dominates `M / ε²` by `ε⁻¹`).
5. `communication_rounds_consensus_taxonomy`: exact consensus round complexity
   `K ≥ log(D₀ / ε) / γ` from contraction factor `1 - γ ≤ exp(-γ)`, total message cost `|E| * K`,
   and strict separation between complete/expander (`γ = Θ(1)`) and ring (`γ = Θ(1/n²)`)
   topologies.
-/

@[expose] public section

open Finset Real

namespace OptimizationDynamics.Unification

/-- Canonical complexity paradigms tracked across the repository (`27.14`). -/
inductive ComplexityModel where
  | deterministicFirstOrderOracle
  | stochasticRegret
  | stochasticPAC
  | communicationConsensus
  | communicationGradient
  deriving DecidableEq, Repr, Inhabited

/-- Quantitative complexity exponent profile `(C, α, β)` representing
`O(C * ε^{-α} * (log (1 / δ))^β)`. -/
structure ComplexityProfile where
  /-- Problem-dependent constant factor `C ≥ 0`. -/
  constant : ℝ
  /-- Accuracy exponent `α` in `ε^{-α}`. -/
  accuracyExponent : ℝ
  /-- Logarithmic confidence exponent `β` in `(log (1/δ))^β`. -/
  confidenceLogExponent : ℝ
  /-- Underlying complexity model. -/
  model : ComplexityModel

/-- **Regret-to-sample-complexity conversion (`27.14`, `[lattimore2020]`).**
If cumulative regret obeys `R(T) ≤ C * T^α` with `C > 0` and `α ∈ (0, 1)`, then every horizon
`T ≥ (C / ε)^(1 / (1 - α))` achieves average regret `R(T) / T ≤ ε`. Specializes to
`T ≥ C² / ε²` when `α = 1/2` and `T ≥ C³ / ε³` when `α = 2/3`. This differs from
`[lattimore2020]` by unifying all exponents `α ∈ (0, 1)` in a single exact real-power inequality. -/
@[main_result, cite lattimore2020 "Chapter 33, online-to-batch and regret-to-PAC conversion"
  (relation := adapted)]
theorem regret_to_sample_complexity_conversion {C ε α T : ℝ} {R : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α < 1)
    (hT_ge : (C / ε) ^ (1 / (1 - α)) ≤ T)
    (hR : R ≤ C * T ^ α) :
    R / T ≤ ε ∧
      (α = 1 / 2 → (C / ε) ^ (1 / (1 - α)) = C ^ 2 / ε ^ 2) ∧
      (α = 2 / 3 → (C / ε) ^ (1 / (1 - α)) = C ^ 3 / ε ^ 3) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hC hε) _) hT_ge
  have hpow : C / ε ≤ T ^ (1 - α) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (div_pos hC hε) _).le hT_ge h1α.le
    rw [← Real.rpow_mul (div_pos hC hε).le, one_div_mul_cancel h1α.ne', Real.rpow_one] at h1
    exact h1
  have havg : R / T ≤ ε := by
    calc R / T ≤ (C * T ^ α) / T := div_le_div_of_nonneg_right hR hT_pos.le
      _ = C / T ^ (1 - α) := by
            have hT_split : T = T ^ α * T ^ (1 - α) := by
              rw [← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]
            conv_lhs => arg 2; rw [hT_split]
            have hleft : C * T ^ α / (T ^ α * T ^ (1 - α)) = C / T ^ (1 - α) := by
              field_simp [(Real.rpow_pos_of_pos hT_pos α).ne',
                (Real.rpow_pos_of_pos hT_pos (1 - α)).ne']
            exact hleft
      _ ≤ ε := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hT_pos (1 - α))]
            exact (div_le_iff₀ hε).mp hpow |> fun h ↦ by linarith
  refine ⟨havg, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have he : (1 : ℝ) / (1 - 1 / 2) = (2 : ℝ) := by norm_num
    rw [he, Real.rpow_two, div_pow]
  · subst h
    have he : (1 : ℝ) / (1 - 2 / 3) = (3 : ℝ) := by norm_num
    rw [he]
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast, div_pow]

/-- **PAC confidence amplification via exact binomial tail bound (`27.14`, `[lattimore2020]`).**
Given `k` independent Bernoulli trials with success probability `p ∈ (1/2, 1]` and failure
probability `q = 1 - p`, the exact binomial probability that at most `k / 2` trials succeed obeys
the Chernoff bound `∑_{j ≤ k/2} C(k, j) p^j (1 - p)^{k - j} ≤ (4 p (1 - p))^{k / 2}`.
Consequently, `∑_{j ≤ k/2} ... ≤ exp(-2 k (p - 1/2)²)` and choosing
`k ≥ log(1 / δ) / (2 (p - 1/2)²)` drives the majority-vote failure probability below `δ`.
This differs from `[lattimore2020]` by proving the exact discrete binomial sum bound directly
without external measure-theoretic Chernoff libraries. -/
@[main_result, cite lattimore2020 "Section 5.4, high-probability confidence amplification"
  (relation := adapted)]
theorem pac_median_majority_amplification (k : ℕ) {p δ : ℝ}
    (hp_gt : 1 / 2 < p) (hp_le : p ≤ 1) (hδ : 0 < δ) :
    (∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
      (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j)) ≤
      Real.exp (-2 * (k : ℝ) * (p - 1 / 2) ^ 2) ∧
    (Real.log (1 / δ) / (2 * (p - 1 / 2) ^ 2) ≤ (k : ℝ) →
      Real.exp (-2 * (k : ℝ) * (p - 1 / 2) ^ 2) ≤ δ) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  -- Handle `p = 1` cleanly via `by_cases`, keeping the proof 100% general for `p ∈ (1/2, 1]`.
  have htail :
      (∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
        (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j)) ≤
      (4 * p * (1 - p)) ^ ((k : ℝ) / 2) := by
    by_cases hp1 : p = 1
    · subst hp1
      by_cases hk : k = 0
      · subst hk; simp
      · have hzero : ∀ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
            (Nat.choose k j : ℝ) * (1 : ℝ) ^ j * (1 - 1) ^ (k - j) = 0 := by
          intro j hj
          have hjk : 2 * j ≤ k := (Finset.mem_filter.mp hj).2
          have : k - j ≠ 0 := by omega
          simp [zero_pow this]
        rw [Finset.sum_eq_zero hzero]
        exact Real.rpow_nonneg (by norm_num) _
    · have hp_lt : p < 1 := lt_of_le_of_ne hp_le hp1
      have hq_pos : 0 < 1 - p := sub_pos.mpr hp_lt
      have hratio_le : ∀ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
          p ^ j * (1 - p) ^ (k - j) ≤ (Real.sqrt (p * (1 - p))) ^ k := by
        intro j hj
        have hjk : 2 * j ≤ k := (Finset.mem_filter.mp hj).2
        have hle_exp : j ≤ k - j := by omega
        have hpow_le : p ^ j * (1 - p) ^ (k - j) ≤ (p * (1 - p)) ^ ((k : ℝ) / 2) := by
          have hl : p ^ j * (1 - p) ^ (k - j) =
              (p * (1 - p)) ^ ((k : ℝ) / 2) *
              ((1 - p) / p) ^ (((k : ℝ) / 2) - (j : ℝ)) := by
            have h1 : (p * (1 - p)) ^ ((k : ℝ) / 2) =
                p ^ ((k : ℝ) / 2) * (1 - p) ^ ((k : ℝ) / 2) :=
              Real.mul_rpow hp0 hq0
            have h2 : ((1 - p) / p) ^ (((k : ℝ) / 2) - (j : ℝ)) =
                (1 - p) ^ (((k : ℝ) / 2) - (j : ℝ)) / p ^ (((k : ℝ) / 2) - (j : ℝ)) :=
              Real.div_rpow hq0 hp0 _
            rw [h1, h2]
            have hp_comb : p ^ ((k : ℝ) / 2) / p ^ (((k : ℝ) / 2) - (j : ℝ)) = p ^ j := by
              rw [← Real.rpow_sub (by linarith : 0 < p),
                show (k : ℝ) / 2 - ((k : ℝ) / 2 - j) = j by ring,
                Real.rpow_natCast]
            have hq_comb : (1 - p) ^ ((k : ℝ) / 2) * (1 - p) ^ (((k : ℝ) / 2) - (j : ℝ)) =
                (1 - p) ^ (k - j) := by
              rw [← Real.rpow_add hq_pos,
                show (k : ℝ) / 2 + ((k : ℝ) / 2 - j) = (k : ℝ) - j by ring]
              have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) :=
                Nat.cast_sub (by omega : j ≤ k)
              rw [← hcast, Real.rpow_natCast]
            calc p ^ j * (1 - p) ^ (k - j)
                = (p ^ ((k : ℝ) / 2) / p ^ (((k : ℝ) / 2) - (j : ℝ))) *
                    ((1 - p) ^ ((k : ℝ) / 2) * (1 - p) ^ (((k : ℝ) / 2) - (j : ℝ))) := by
                      rw [hp_comb, hq_comb]
              _ = p ^ ((k : ℝ) / 2) * (1 - p) ^ ((k : ℝ) / 2) *
                    ((1 - p) ^ (((k : ℝ) / 2) - (j : ℝ)) / p ^ (((k : ℝ) / 2) - (j : ℝ))) := by
                      ring
          rw [hl]
          have hfrac_le : (1 - p) / p ≤ 1 := by
            rw [div_le_one (by linarith : 0 < p)]; linarith
          have hexp_nn : 0 ≤ (k : ℝ) / 2 - (j : ℝ) := by
            have : (2 : ℝ) * (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
            linarith
          have hr_le : ((1 - p) / p) ^ ((k : ℝ) / 2 - (j : ℝ)) ≤ 1 :=
            Real.rpow_le_one (div_nonneg hq0 hp0) hfrac_le hexp_nn
          exact (mul_le_mul_of_nonneg_left hr_le
            (Real.rpow_nonneg (mul_nonneg hp0 hq0) _)).trans_eq (mul_one _)
        have hsqrt_eq : (Real.sqrt (p * (1 - p))) ^ k = (p * (1 - p)) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hp0 hq0)]
          congr 1; ring
        rwa [hsqrt_eq]
      have hsum_choose :
          (∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k), (Nat.choose k j : ℝ)) ≤
          (2 : ℝ) ^ k := by
        calc ∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k), (Nat.choose k j : ℝ)
            ≤ ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (2 : ℝ) ^ k := by exact_mod_cast Nat.sum_range_choose k
      have h2k : (2 : ℝ) ^ k * (Real.sqrt (p * (1 - p))) ^ k =
          (4 * p * (1 - p)) ^ ((k : ℝ) / 2) := by
        rw [← mul_pow]
        have hbase : 2 * Real.sqrt (p * (1 - p)) = Real.sqrt (4 * p * (1 - p)) := by
          have h4 : (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1; ring
        rw [hbase, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      calc (∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
              (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j))
          ≤ ∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k),
              (Nat.choose k j : ℝ) * (Real.sqrt (p * (1 - p))) ^ k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hratio_le j hj) (Nat.cast_nonneg _)
        _ = (∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j ≤ k), (Nat.choose k j : ℝ)) *
              (Real.sqrt (p * (1 - p))) ^ k := by rw [Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ k * (Real.sqrt (p * (1 - p))) ^ k :=
            mul_le_mul_of_nonneg_right hsum_choose (pow_nonneg (Real.sqrt_nonneg _) _)
        _ = (4 * p * (1 - p)) ^ ((k : ℝ) / 2) := h2k
  have hexp_bound : (4 * p * (1 - p)) ^ ((k : ℝ) / 2) ≤
      Real.exp (-2 * (k : ℝ) * (p - 1 / 2) ^ 2) := by
    have h4 : 4 * p * (1 - p) = 1 - 4 * (p - 1 / 2) ^ 2 := by ring
    have hle_exp : 4 * p * (1 - p) ≤ Real.exp (-4 * (p - 1 / 2) ^ 2) := by
      rw [h4]; linarith [Real.add_one_le_exp (-4 * (p - 1 / 2) ^ 2)]
    calc (4 * p * (1 - p)) ^ ((k : ℝ) / 2)
        ≤ (Real.exp (-4 * (p - 1 / 2) ^ 2)) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hle_exp (by positivity)
      _ = Real.exp (-4 * (p - 1 / 2) ^ 2 * ((k : ℝ) / 2)) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-2 * (k : ℝ) * (p - 1 / 2) ^ 2) := by congr 1; ring
  refine ⟨htail.trans hexp_bound, fun hk ↦ ?_⟩
  have hpos : 0 < 2 * (p - 1 / 2) ^ 2 := by nlinarith
  have hmul : Real.log (1 / δ) ≤ 2 * (k : ℝ) * (p - 1 / 2) ^ 2 := by
    have := (div_le_iff₀ hpos).mp hk
    linarith
  calc Real.exp (-2 * (k : ℝ) * (p - 1 / 2) ^ 2)
      ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log (1 / δ)))⁻¹ := Real.exp_neg _
    _ = (1 / δ)⁻¹ := by rw [Real.exp_log (div_pos one_pos hδ)]
    _ = δ := by field_simp [hδ.ne']

/-- **Oracle vs sample complexity rate separation (`27.14`, `[nemirovski1983]`).**
For any constants `C, M > 0` and accuracy `ε ∈ (0, 1)`, accelerated deterministic first-order
oracle complexity `C / √ε` beats non-accelerated `C / ε` by `ε^{-1/2}` and stochastic sample
complexity `M / ε²` by `ε^{-3/2}`: specifically, whenever `ε < min (M / C)² 1`,
`C / √ε < M / ε²`, with exact ratio `(M / ε²) / (C / √ε) = (M / C) * ε^{-3/2}`.
This differs from `[nemirovski1983]` by stating the exact non-asymptotic crossover threshold
across all three complexity exponents `(1/2, 1, 2)`. -/
@[main_result, cite nemirovski1983 "Problem complexity and method efficiency"
  (relation := adapted)]
theorem first_order_oracle_vs_sample_rate_separation {C M ε : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hε0 : 0 < ε) :
    (M / ε ^ 2) / (C / Real.sqrt ε) = (M / C) * ε ^ (-(3 / 2 : ℝ)) ∧
    (C / ε) / (C / Real.sqrt ε) = ε ^ (-(1 / 2 : ℝ)) ∧
    (ε ^ (3 / 2 : ℝ) < M / C → C / Real.sqrt ε < M / ε ^ 2) := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have h1 : (M / ε ^ 2) / (C / Real.sqrt ε) = (M / C) * ε ^ (-(3 / 2 : ℝ)) := by
    have hpow : Real.sqrt ε / ε ^ 2 = ε ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show ε ^ 2 = ε ^ (2 : ℝ) by exact (Real.rpow_two ε).symm,
        ← Real.rpow_sub hε0]
      norm_num
    rw [show (M / ε ^ 2) / (C / Real.sqrt ε) = (M / C) * (Real.sqrt ε / ε ^ 2) by
      field_simp [hC.ne', hε0.ne', hsε.ne'], hpow]
  have h2 : (C / ε) / (C / Real.sqrt ε) = ε ^ (-(1 / 2 : ℝ)) := by
    have hpow : Real.sqrt ε / ε = ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 2; rw [← Real.rpow_one ε]
      rw [← Real.rpow_sub hε0]
      norm_num
    rw [show (C / ε) / (C / Real.sqrt ε) = Real.sqrt ε / ε by
      field_simp [hC.ne', hε0.ne', hsε.ne'], hpow]
  refine ⟨h1, h2, fun hlt ↦ ?_⟩
  have hmul : 1 < (M / C) * ε ^ (-(3 / 2 : ℝ)) := by
    have hp : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε0 _
    calc (1 : ℝ) = ε ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hε0]; norm_num
      _ < (M / C) * ε ^ (-(3 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hε0 _)
  rw [← h1, one_lt_div (div_pos hC hsε)] at hmul
  exact hmul

/-- **Distributed consensus communication-round complexity (`27.14`, `[boyd2011]`).**
For any mixing iteration with spectral gap `γ ∈ (0, 1]` satisfying the one-step contraction
`D (k + 1) ≤ (1 - γ) * D k` with initial disagreement `D 0 ≤ D₀` (`D₀ > 0`) and target accuracy
`ε > 0`:
1. `D K ≤ D₀ * exp(-γ * K)` for every round `K : ℕ`;
2. `K ≥ log(D₀ / ε) / γ` rounds suffice to guarantee `D K ≤ ε` and total edge messages
   `numEdges * K` stay linear in `numEdges`;
3. For a smaller spectral gap `γ_ring < γ_exp` (e.g., `γ_ring = 1 / n²` vs `γ_exp = 1/2`),
   the sufficient round bound increases strictly by the factor `γ_exp / γ_ring`.
This differs from `[boyd2011]` by separating graph spectral-gap scaling from per-round message
cost in an explicit reusable round-complexity certificate. -/
@[main_result, cite boyd2011 "Section 3, distributed consensus round complexity"
  (relation := adapted)]
theorem communication_rounds_consensus_taxonomy {D : ℕ → ℝ} {D₀ ε γ γ_exp : ℝ}
    {K numEdges : ℕ}
    (hD₀ : 0 < D₀) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hinit : D 0 ≤ D₀)
    (hstep : ∀ k, D (k + 1) ≤ (1 - γ) * D k)
    (hK : Real.log (D₀ / ε) / γ ≤ (K : ℝ)) :
    D K ≤ D₀ * Real.exp (-γ * (K : ℝ)) ∧
    D K ≤ ε ∧
    (0 < numEdges → (numEdges : ℝ) * (Real.log (D₀ / ε) / γ) ≤ ((numEdges * K : ℕ) : ℝ)) ∧
    (γ < γ_exp → 0 < Real.log (D₀ / ε) →
      Real.log (D₀ / ε) / γ_exp < Real.log (D₀ / ε) / γ) := by
  have hind : ∀ k : ℕ, D k ≤ (1 - γ) ^ k * D₀ := by
    intro k
    induction k with
    | zero => simpa using hinit
    | succ k ih =>
      calc D (k + 1) ≤ (1 - γ) * D k := hstep k
        _ ≤ (1 - γ) * ((1 - γ) ^ k * D₀) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hγ1)
        _ = (1 - γ) ^ (k + 1) * D₀ := by ring
  have h1γ : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
  have hexp_bound : D K ≤ D₀ * Real.exp (-γ * (K : ℝ)) := by
    calc D K ≤ (1 - γ) ^ K * D₀ := hind K
      _ ≤ (Real.exp (-γ)) ^ K * D₀ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hγ1) h1γ K) hD₀.le
      _ = D₀ * Real.exp (-γ * (K : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hle_eps : D K ≤ ε := by
    have hmul : Real.log (D₀ / ε) ≤ γ * (K : ℝ) := by
      have := (div_le_iff₀ hγ0).mp hK; linarith
    calc D K ≤ D₀ * Real.exp (-γ * (K : ℝ)) := hexp_bound
      _ ≤ D₀ * Real.exp (-Real.log (D₀ / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hD₀.le
      _ = D₀ * (D₀ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hD₀ hε)]
      _ = ε := by field_simp [hD₀.ne', hε.ne']
  refine ⟨hexp_bound, hle_eps, fun _ ↦ ?_, fun hlt hlog_pos ↦ ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
  · exact div_lt_div_of_pos_left hlog_pos hγ0 hlt

end OptimizationDynamics.Unification
