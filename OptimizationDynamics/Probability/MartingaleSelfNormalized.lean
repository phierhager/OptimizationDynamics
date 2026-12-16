/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.MartingaleFreedman
import OptimizationDynamics.Meta.Provenance

/-! # Variance-adaptive confidence from original martingale differences

A summable allocation of failure probabilities calibrates the actual
predictable-variance crossing bounds simultaneously across variance levels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

namespace OptimizationDynamics

/-- A positive, summable confidence allocation over variance levels. -/
noncomputable def confidenceAllocation (δ : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  δ / (((j : ℝ≥0) + 1) * ((j : ℝ≥0) + 2))

/-- The full allocated failure probability equals the original confidence budget. -/
theorem confidenceAllocation_hasSum (δ : ℝ≥0) : HasSum (confidenceAllocation δ) δ := by
  have hbase : HasSum (fun j : ℕ ↦ 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).2
    have hid (j : ℕ) : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) j -
          (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (j + 1) := by
      simp only [Nat.cast_add, Nat.cast_one]
      have h₁ : 0 < (j : ℝ) + 1 := by positivity
      have h₂ : 0 < (j : ℝ) + 2 := by positivity
      field_simp
      ring
    have htel (N : ℕ) : (∑ j ∈ range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) =
        1 - 1 / ((N : ℝ) + 1) := by
      simp_rw [hid]
      rw [sum_range_sub']
      norm_num
    simp_rw [htel]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply NNReal.hasSum_coe.mp
  simpa only [confidenceAllocation, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat, mul_one, mul_one_div] using
    hbase.mul_left (δ : ℝ)

/-- A conservative two-sided radius for an original variance budget and failure level. -/
noncomputable def varianceConfidenceRadius (C v δ : ℝ≥0) : ℝ :=
  2 * Real.sqrt ((v : ℝ) * Real.log (2 / (δ : ℝ))) + 2 * (C : ℝ) * Real.log (2 / (δ : ℝ))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}

/-- Calibrating the actual time-uniform Freedman event gives an explicit radius
at the original confidence level, without a supplied variance or MGF certificate. -/
theorem bounded_martingale_difference_variance_confidence
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v δ : ℝ≥0) (hv : 0 < v)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ∃ N, varianceConfidenceRadius C v δ ≤ |∑ n ∈ range N, d n ω| ∧
      predictableVariance μ ℱ d N ω ≤ v} ≤ δ := by
  let L := Real.log (2 / (δ : ℝ))
  have hδR : 0 < (δ : ℝ) := hδ
  have hvR : 0 < (v : ℝ) := hv
  have hδR1 : (δ : ℝ) ≤ 1 := hδ1
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hδR).2 (by linarith))
  let r := varianceConfidenceRadius C v δ
  have hr : 0 ≤ r := by dsimp only [r, varianceConfidenceRadius]; positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (v : ℝ) * L by positivity)
  have hD : 0 < 4 * (v : ℝ) + 2 * (C : ℝ) * r := by positivity
  have hbound : L * (4 * (v : ℝ) + 2 * (C : ℝ) * r) ≤ r ^ 2 := by
    dsimp only [r, varianceConfidenceRadius]
    change L * (4 * (v : ℝ) + 2 * (C : ℝ) *
      (2 * Real.sqrt ((v : ℝ) * L) + 2 * (C : ℝ) * L)) ≤
        (2 * Real.sqrt ((v : ℝ) * L) + 2 * (C : ℝ) * L) ^ 2
    nlinarith [show 0 ≤ (C : ℝ) * L * Real.sqrt ((v : ℝ) * L) by positivity]
  have hexp : -r ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * r) ≤ -L := by
    rw [neg_div, neg_le_neg_iff]
    exact (le_div_iff₀ hD).2 hbound
  have hcal : 2 * Real.exp (-L) = (δ : ℝ) := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  calc
    μ.real {ω | ∃ N, r ≤ |∑ n ∈ range N, d n ω| ∧ predictableVariance μ ℱ d N ω ≤ v} ≤
        2 * Real.exp (-r ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * r)) :=
      bounded_martingale_difference_freedman_two_sided hd hc C hC v hr
    _ ≤ 2 * Real.exp (-L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = δ := hcal


/-- **Time-uniform, variance-adaptive confidence by summable peeling.** The
confidence event holds simultaneously across all dyadic variance budgets and
all horizons. The variance level may therefore be selected after observing the
original predictable variance. No deterministic variance bound is assumed. -/
@[folklore]
theorem bounded_martingale_difference_self_normalized_levels
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v₀ δ : ℝ≥0) (hv₀ : 0 < v₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ∃ j N,
      varianceConfidenceRadius C ((2 : ℝ≥0) ^ j * v₀) (confidenceAllocation δ j) ≤
        |∑ n ∈ range N, d n ω| ∧
      predictableVariance μ ℱ d N ω ≤ (2 : ℝ≥0) ^ j * v₀} ≤ δ := by
  let E (j : ℕ) : Set Ω := {ω | ∃ N,
    varianceConfidenceRadius C ((2 : ℝ≥0) ^ j * v₀) (confidenceAllocation δ j) ≤
      |∑ n ∈ range N, d n ω| ∧
    predictableVariance μ ℱ d N ω ≤ (2 : ℝ≥0) ^ j * v₀}
  have halloc (j : ℕ) : 0 < confidenceAllocation δ j := by
    dsimp only [confidenceAllocation]
    positivity
  have halloc1 (j : ℕ) : confidenceAllocation δ j ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simp only [confidenceAllocation, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
    apply (div_le_iff₀ (by positivity :
      0 < ((j : ℝ) + 1) * ((j : ℝ) + 2))).2
    have hδR1 : (δ : ℝ) ≤ 1 := hδ1
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlevel (j : ℕ) : μ.real (E j) ≤ confidenceAllocation δ j :=
    bounded_martingale_difference_variance_confidence hd hc C hC _ _
      (mul_pos (pow_pos (by norm_num) _) hv₀) (halloc j) (halloc1 j)
  have hmeasure (j : ℕ) : μ (E j) ≤ (confidenceAllocation δ j : ENNReal) := by
    have h := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (E j))
      (confidenceAllocation δ j).coe_nonneg).2 (hlevel j)
    simpa using h
  have hbound : μ (⋃ j, E j) ≤ (δ : ENNReal) :=
    (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum hmeasure).trans_eq
      (ENNReal.tsum_coe_eq (confidenceAllocation_hasSum δ)))
  have hEq : (⋃ j, E j) = {ω | ∃ j N,
      varianceConfidenceRadius C ((2 : ℝ≥0) ^ j * v₀) (confidenceAllocation δ j) ≤
        |∑ n ∈ range N, d n ω| ∧
      predictableVariance μ ℱ d N ω ≤ (2 : ℝ≥0) ^ j * v₀} := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hbound
  simpa only [hEq, ENNReal.coe_toReal, measureReal_def] using hreal


/-- A dyadic level selected from the observed variance, with no supplied bound. -/
noncomputable def dyadicVarianceIndex (v₀ : ℝ≥0) (x : ℝ) : ℕ :=
  if x ≤ v₀ then 0 else
    Classical.choose (exists_nat_pow_near (le_max_left 1 (x / (v₀ : ℝ)))
      (by norm_num : (1 : ℝ) < 2)) + 1

/-- The selected level covers the original variance and costs at most twice the
larger of that variance and the original positive regularization. -/
theorem dyadicVarianceIndex_spec (v₀ : ℝ≥0) (hv₀ : 0 < v₀) (x : ℝ) :
    x ≤ (((2 : ℝ≥0) ^ dyadicVarianceIndex v₀ x * v₀ : ℝ≥0) : ℝ) ∧
      (((2 : ℝ≥0) ^ dyadicVarianceIndex v₀ x * v₀ : ℝ≥0) : ℝ) ≤
        2 * max (v₀ : ℝ) x := by
  by_cases hx : x ≤ v₀
  · simp only [dyadicVarianceIndex, ite_eq_left hx, pow_zero, one_mul]
    exact ⟨hx, by linarith [le_max_left (v₀ : ℝ) x, v₀.coe_nonneg]⟩
  · let hnear := exists_nat_pow_near (le_max_left 1 (x / (v₀ : ℝ)))
      (by norm_num : (1 : ℝ) < 2)
    let n := Classical.choose hnear
    have hn := Classical.choose_spec hnear
    have hvR : 0 < (v₀ : ℝ) := hv₀
    have hxgt : (v₀ : ℝ) < x := lt_of_not_ge hx
    have hmax : max 1 (x / (v₀ : ℝ)) = x / (v₀ : ℝ) :=
      max_eq_right ((le_div_iff₀ hvR).2 (by simpa only [one_mul] using hxgt.le))
    have hpow : (2 : ℝ) ^ n ≤ x / (v₀ : ℝ) ∧ x / (v₀ : ℝ) < (2 : ℝ) ^ (n + 1) := by
      change (2 : ℝ) ^ n ≤ max 1 (x / (v₀ : ℝ)) ∧
        max 1 (x / (v₀ : ℝ)) < (2 : ℝ) ^ (n + 1) at hn
      rw [hmax] at hn
      exact hn
    have hlo := (le_div_iff₀ hvR).mp hpow.1
    have hhi := (div_lt_iff₀ hvR).mp hpow.2
    simp only [dyadicVarianceIndex, ite_eq_right hx, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_ofNat]
    change x ≤ (2 : ℝ) ^ (n + 1) * v₀ ∧ (2 : ℝ) ^ (n + 1) * v₀ ≤ 2 * max (v₀ : ℝ) x
    refine ⟨hhi.le, ?_⟩
    rw [pow_succ, max_eq_right hxgt.le]
    nlinarith

/-- The actual variance selects the confidence radius through the proved dyadic
cover and the summable original failure allocation. -/
noncomputable def selfNormalizedRadius (C v₀ δ : ℝ≥0) (x : ℝ) : ℝ :=
  varianceConfidenceRadius C ((2 : ℝ≥0) ^ dyadicVarianceIndex v₀ x * v₀)
    (confidenceAllocation δ (dyadicVarianceIndex v₀ x))

/-- **Self-normalized confidence at every horizon.** The radius is computed from
the actual original predictable variance. Original bounded martingale differences
and the chosen confidence level derive this all-time probability bound; no
variance-budget certificate or level-selection hypothesis is supplied. -/
@[main_result, folklore]
theorem bounded_martingale_difference_self_normalized
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v₀ δ : ℝ≥0) (hv₀ : 0 < v₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ∃ N,
      selfNormalizedRadius C v₀ δ (predictableVariance μ ℱ d N ω) ≤
        |∑ n ∈ range N, d n ω|} ≤ δ := by
  have hsub : {ω | ∃ N,
      selfNormalizedRadius C v₀ δ (predictableVariance μ ℱ d N ω) ≤
        |∑ n ∈ range N, d n ω|} ⊆
      {ω | ∃ j N,
        varianceConfidenceRadius C ((2 : ℝ≥0) ^ j * v₀) (confidenceAllocation δ j) ≤
          |∑ n ∈ range N, d n ω| ∧
        predictableVariance μ ℱ d N ω ≤ (2 : ℝ≥0) ^ j * v₀} := by
    intro ω ⟨N, hN⟩
    exact ⟨dyadicVarianceIndex v₀ (predictableVariance μ ℱ d N ω), N, hN,
      (dyadicVarianceIndex_spec v₀ hv₀ (predictableVariance μ ℱ d N ω)).1⟩
  exact (measureReal_mono hsub).trans
    (bounded_martingale_difference_self_normalized_levels hd hc C hC v₀ δ hv₀ hδ hδ1)

end OptimizationDynamics
