/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.IrreducibleConcentration
import OptimizationDynamics.Convergence.MarkovChain.VarianceCentralLimit
import Mathlib.Tactic.NormNum

/-! # Original graph data construct biases and state-dependent confidence budgets -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology OptimizationDynamics
  OptimizationDynamics.FiniteProbability
open scoped NNReal

namespace OptimizationDynamicsTest.IrreducibleConcentration

private def K : Matrix Bool Bool ℝ :=
  fun s t ↦ if s then 1 / 2 else if t then 1 / 4 else 3 / 4

private lemma hK (s : Bool) : K s ∈ simplex Bool := by
  constructor
  · intro t; cases s <;> cases t <;> norm_num [K]
  · cases s <;> norm_num [K, Fintype.sum_bool]

private lemma hI : Matrix.IsIrreducible K := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hK s).1 t)).2
  intro s t
  exact ⟨1, by norm_num, by cases s <;> cases t <;> norm_num [K]⟩

private def g (s : Bool) : ℝ := if s then 1 else 0
private def q (s : Bool) : ℝ := if s then 4 / 9 else 1 / 3

private lemma pi_values {π : Bool → ℝ} (hπ : IsInvariant K π) :
    π false = 2 / 3 ∧ π true = 1 / 3 := by
  have hsum := hπ.1.2
  have hfix := congrFun hπ.2 true
  norm_num [mix, K, Fintype.sum_bool] at hsum hfix
  constructor <;> linarith

private lemma mean_g {π : Bool → ℝ} (hπ : IsInvariant K π) : expectation π g = 1 / 3 := by
  simp [expectation, g, (pi_values hπ).2]

private lemma bias_values {π b : Bool → ℝ} (hπ : IsInvariant K π)
    (hc : expectation π b = 0)
    (hP : b - markovOperator K b = g - fun _ ↦ expectation π g) :
    b false = -4 / 9 ∧ b true = 8 / 9 := by
  obtain ⟨hfalse, htrue⟩ := pi_values hπ
  have h0 := congrFun hP false
  have h1 := congrFun hP true
  norm_num [FiniteProbability.markovOperator, expectation, K, g, Fintype.sum_bool,
    hfalse, htrue] at hc h0 h1
  constructor <;> linarith

private lemma bias_norm {b : Bool → ℝ} (hb : b false = -4 / 9 ∧ b true = 8 / 9) :
    ‖b‖ = (8 / 9 : ℝ) := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro s
    cases s <;> norm_num [hb.1, hb.2]
  · simpa only [hb.2, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9)]
      using norm_le_pi_norm b true

private lemma native_variance {b : Bool → ℝ}
    (hb : b false = -4 / 9 ∧ b true = 8 / 9) (s : Bool) :
    variance b (toKernel hK s) = q s := by
  rw [variance_toKernel hK b s]
  cases s <;> norm_num [expectation, K, q, Fintype.sum_bool, hb.1, hb.2]

-- The original native row variances differ. The actual Gaussian variance is
-- their invariant average 10/27, derived from raw graph data and the constructed
-- original bias, rather than supplied as a variance convergence certificate.
example (μ : ProbabilityMeasure Bool) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        ((∑ k ∈ range n, g (ω k)) - (n : ℝ) * (1 / 3)))
      atTop (id : ℝ → ℝ) (fun _ ↦ markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool))
      (gaussianReal 0 (10 / 27)) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ := markovChain_irreducible_gaussian_limit hK hI
  obtain ⟨b, hc, hP, hlimit⟩ := hsolve g
  have hb := bias_values hπ hc hP
  have hv : expectation π (fun s ↦ variance b (toKernel hK s)) = 10 / 27 := by
    simp only [native_variance hb]
    norm_num [expectation, q, Fintype.sum_bool, (pi_values hπ).1, (pi_values hπ).2]
  have hvn : (expectation π (fun s ↦ variance b (toKernel hK s))).toNNReal =
      (10 / 27 : ℝ≥0) := by
    rw [hv]
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  simpa only [mean_g hπ, hvn] using hlimit μ

private lemma variance_max {b : Bool → ℝ}
    (hb : b false = -4 / 9 ∧ b true = 8 / 9) :
    (rowVarianceBound hK b : ℝ) = 4 / 9 := by
  have hu : rowVarianceBound hK b ≤ (4 / 9 : ℝ≥0) := by
    change (univ.sup fun s ↦ (variance b (toKernel hK s)).toNNReal) ≤ _
    apply Finset.sup_le
    intro s _hs
    apply Real.toNNReal_le_iff_le_coe.mpr
    rw [native_variance hb s]
    cases s <;> norm_num [q]
  have hl := variance_toKernel_le_rowVarianceBound hK b true
  rw [native_variance hb true] at hl
  exact le_antisymm (by exact_mod_cast hu) (by simpa [q] using hl)

-- Native graph data construct the actual bias. Its original equations derive
-- the bias values and hence the exact maximum native variance 4/9, rather than
-- the larger squared sup norm 64/81.
example (μ : ProbabilityMeasure Bool) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real
      {ω | 2 * (8 / 9 : ℝ) / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 3|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (4 * (4 / 9 : ℝ) + 4 * (8 / 9) * ε)) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ := markovChain_irreducible_bernstein hK hI
  obtain ⟨b, hc, hP, htail⟩ := hsolve g
  have hb := bias_values hπ hc hP
  simpa only [bias_norm hb, variance_max hb, mean_g hπ] using htail μ N hN ε hε

-- The all-time budget uses different original variances in the two original
-- states, with the bias derived from the original graph data.
example (μ : ProbabilityMeasure Bool) (v : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real {ω | ∃ N > 0,
      (2 * (8 / 9 : ℝ) + r) / N ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 3| ∧
        (∑ k ∈ range N, q (ω k)) ≤ v} ≤
      2 * Real.exp (-r ^ 2 / (4 * (v : ℝ) + 4 * (8 / 9 : ℝ) * r)) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ := markovChain_irreducible_freedman hK hI
  obtain ⟨b, hc, hP, htail⟩ := hsolve g
  have hb := bias_values hπ hc hP
  simpa only [bias_norm hb, native_variance hb, mean_g hπ] using htail μ v r hr

-- No variance budget is supplied here: the same native original row-variance
-- sum selects the radius at every actual positive horizon.
example (μ : ProbabilityMeasure Bool) (v₀ δ : ℝ≥0)
    (hv₀ : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real {ω | ∃ N > 0,
      (2 * (8 / 9 : ℝ) + selfNormalizedRadius (2 * (8 / 9 : ℝ≥0)) v₀ δ
        (∑ k ∈ range N, q (ω k))) / N ≤
          |(∑ k ∈ range N, g (ω k)) / N - 1 / 3|} ≤ δ := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ := markovChain_irreducible_self_normalized hK hI
  obtain ⟨b, hc, hP, htail⟩ := hsolve g
  have hb := bias_values hπ hc hP
  have hn : ‖b‖₊ = (8 / 9 : ℝ≥0) := Subtype.ext (bias_norm hb)
  simpa only [bias_norm hb, hn, native_variance hb, mean_g hπ] using htail μ v₀ δ hv₀ hδ hδ1

private def toggle : Matrix Bool Bool ℝ := fun s t ↦ if t = !s then 1 else 0

private lemma hToggle (s : Bool) : toggle s ∈ simplex Bool := by
  constructor
  · intro t; cases s <;> cases t <;> norm_num [toggle]
  · cases s <;> norm_num [toggle, Fintype.sum_bool]

private lemma toggle_irreducible : Matrix.IsIrreducible toggle := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hToggle s).1 t)).2
  intro s t
  cases s <;> cases t
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, toggle, Fintype.sum_bool]⟩
  · exact ⟨1, by norm_num, by norm_num [toggle]⟩
  · exact ⟨1, by norm_num, by norm_num [toggle]⟩
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, toggle, Fintype.sum_bool]⟩

-- The same raw irreducible theorem includes periodic chains and a zero
-- asymptotic variance; deterministic row variances vanish for any constructed bias.
example (μ : ProbabilityMeasure Bool) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        ((∑ k ∈ range n, g (ω k)) - (n : ℝ) * (1 / 2)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ markovTrajectoryMeasure (toKernel hToggle) (μ : Measure Bool))
      (gaussianReal 0 0) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ :=
    markovChain_irreducible_gaussian_limit hToggle toggle_irreducible
  obtain ⟨b, _hc, _hP, hlimit⟩ := hsolve g
  have hsum := hπ.1.2
  have hfix := congrFun hπ.2 true
  norm_num [mix, toggle, Fintype.sum_bool] at hsum hfix
  have htrue : π true = 1 / 2 := by linarith
  have hmean : expectation π g = 1 / 2 := by simp [expectation, g, htrue]
  have hv (s : Bool) : variance b (toKernel hToggle s) = 0 := by
    rw [variance_toKernel hToggle b s]
    cases s <;> simp [expectation, toggle]
  have hvmean : expectation π (fun s ↦ variance b (toKernel hToggle s)) = 0 := by
    simp only [hv, expectation, mul_zero, sum_const_zero]
  simpa only [hmean, hvmean, Real.toNNReal_zero] using hlimit μ

-- Periodicity is allowed. The constructed centered bias has norm 1/4, but all
-- native original row variances are zero because the original rows are deterministic.
example (μ : ProbabilityMeasure Bool) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hToggle) (μ : Measure Bool)).real
      {ω | 2 * (1 / 4 : ℝ) / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 2|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (4 * (1 / 4 : ℝ) * ε)) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ :=
    markovChain_irreducible_bernstein hToggle toggle_irreducible
  obtain ⟨b, hc, hP, htail⟩ := hsolve g
  have hsum := hπ.1.2
  have hfix := congrFun hπ.2 true
  norm_num [mix, toggle, Fintype.sum_bool] at hsum hfix
  have hfalse : π false = 1 / 2 := by linarith
  have htrue : π true = 1 / 2 := by linarith
  have hmean : expectation π g = 1 / 2 := by simp [expectation, g, htrue]
  have h0 := congrFun hP false
  norm_num [FiniteProbability.markovOperator, expectation, g, toggle, Fintype.sum_bool,
    hfalse, htrue] at hc h0
  have hb0 : b false = -1 / 4 := by linarith
  have hb1 : b true = 1 / 4 := by linarith
  have hnorm : ‖b‖ = (1 / 4 : ℝ) := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
      intro s; cases s <;> norm_num [hb0, hb1]
    · simpa only [hb1, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        using norm_le_pi_norm b true
  have hv (s : Bool) : variance b (toKernel hToggle s) = 0 := by
    rw [variance_toKernel hToggle b s]
    cases s <;> norm_num [expectation, toggle, Fintype.sum_bool, hb0, hb1]
  have hmax : rowVarianceBound hToggle b = 0 := by
    simp [rowVarianceBound, hv]
  simpa only [hmean, hnorm, hmax, NNReal.coe_zero, mul_zero, zero_add]
    using htail μ N hN ε hε

end OptimizationDynamicsTest.IrreducibleConcentration
