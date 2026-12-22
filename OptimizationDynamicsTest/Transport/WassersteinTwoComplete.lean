/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoComplete
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Actual quadratic Gaussian transport limits

Original same-noise pair laws couple N(a,1) and N(b,1). Their derived quadratic
mean jump costs give a summable construction for a_n = 2^(-n), with the exact
tail bound. The original W2 metric is complete; its constructed Cauchy limit is
the non-Dirac N(0,1), independently identified by the original coupling bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace OptimizationDynamicsTest.WassersteinTwoComplete

private def pair (a b : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map (fun x ↦ (x + a, x + b))

private lemma pair_coupling (a b : ℝ) :
    IsCoupling (pair a b) (gaussianReal a 1) (gaussianReal b 1) := by
  constructor
  · rw [pair, Measure.map_map measurable_fst (by fun_prop)]
    simpa [Function.comp_def, add_comm] using
      (gaussianReal_map_const_add (μ := 0) (v := 1) a)
  · rw [pair, Measure.map_map measurable_snd (by fun_prop)]
    simpa [Function.comp_def, add_comm] using
      (gaussianReal_map_const_add (μ := 0) (v := 1) b)

private lemma pair_cost (a b : ℝ) :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂pair a b) = edist a b ^ 2 := by
  rw [pair, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
  simp

private lemma root_square (r : ℝ≥0∞) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
  simpa only [one_div, Nat.cast_ofNat] using
    ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) r

private def point (a : ℝ) : WassersteinTwoProbability (0 : ℝ) :=
  ⟨(gaussianReal a 1).toProbabilityMeasure, by
    apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
    calc
      _ = eLpNorm (fun x : ℝ ↦ dist x 0) 2 (gaussianReal a 1) :=
        (ProbabilityTheory.eLpNorm_dist_two (gaussianReal a 1) id (fun _ ↦ 0) (by fun_prop)).symm
      _ = eLpNorm (id : ℝ → ℝ) 2 (gaussianReal a 1) := by
        simpa only [dist_zero_right, id_eq] using
          (eLpNorm_norm (μ := gaussianReal a 1) (p := 2) id aestronglyMeasurable_id)
      _ < ∞ := (memLp_id_gaussianReal (μ := a) (v := 1) 2).eLpNorm_lt_top⟩

private lemma point_lipschitz : LipschitzWith 1 point := by
  intro a b
  change wassersteinTwoEDist (gaussianReal a 1) (gaussianReal b 1) ≤
    (1 : ℝ≥0∞) * edist a b
  rw [one_mul]
  calc
    _ ≤ (∫⁻ p, edist p.1 p.2 ^ 2 ∂pair a b) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (wassersteinTwoCost_le_lintegral (pair_coupling a b)) (by norm_num)
    _ = _ := by rw [pair_cost, root_square]

private def mean (n : ℕ) : ℝ := (1 / 2) ^ n
private def pairs (n : ℕ) : Measure (ℝ × ℝ) := pair (mean n) (mean (n + 1))

private lemma cost (n : ℕ) :
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂pairs n) ^ (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [pairs, pair_cost, root_square, edist_dist, Real.dist_eq]
  have h : |mean n - mean (n + 1)| = (1 / 2 : ℝ) ^ (n + 1) := by
    unfold mean
    rw [pow_succ]
    have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [h, ENNReal.ofReal_pow (by positivity)]
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma tail_cost (n : ℕ) :
    (∑' m, (∫⁻ p, edist p.1 p.2 ^ 2 ∂pairs (n + m)) ^ (1 / 2 : ℝ)) = (2⁻¹ : ℝ≥0∞) ^ n := by
  simp_rw [cost, show ∀ m : ℕ, n + m + 1 = n + (m + 1) from fun _ ↦ by omega,
    pow_add, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  simp only [pow_one]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- Supplied original adjacent pair laws construct a genuine probability limit,
the exact geometric transport bound, and native weak convergence. -/
example : ∃ ν : ProbabilityMeasure ℝ,
    (∀ n, wassersteinTwoEDist (gaussianReal (mean n) 1) (ν : Measure ℝ) ≤
      (2⁻¹ : ℝ≥0∞) ^ n) ∧
      Tendsto (fun n ↦ (gaussianReal (mean n) 1).toProbabilityMeasure) atTop (𝓝 ν) := by
  have hsum : (∑' n, (∫⁻ p, edist p.1 p.2 ^ 2 ∂pairs n) ^ (1 / 2 : ℝ)) < ∞ := by
    simpa using show (∑' n, (∫⁻ p, edist p.1 p.2 ^ 2 ∂pairs (0 + n)) ^ (1 / 2 : ℝ)) < ∞ by
      rw [tail_cost]
      norm_num
  obtain ⟨ν, hb, _, hw⟩ := exists_wassersteinTwo_limit_of_summable_couplings
    (fun n ↦ gaussianReal (mean n) 1) pairs
    (fun n ↦ pair_coupling (mean n) (mean (n + 1))) hsum
  exact ⟨ν, fun n ↦ (hb n).trans_eq (tail_cost n), hw⟩

/-- Native completeness constructs the Cauchy limit in the original W2 metric.
An independent same-noise bound identifies its underlying law as N(0,1), which
is distinct from every Dirac probability. No compact-state hypothesis is used. -/
example : ∃ ν : WassersteinTwoProbability (0 : ℝ),
    Tendsto (fun n ↦ point (mean n)) atTop (𝓝 ν) ∧
      (ν.toProbabilityMeasure : Measure ℝ) = gaussianReal 0 1 ∧
      ∀ x : ℝ, (ν.toProbabilityMeasure : Measure ℝ) ≠ Measure.dirac x := by
  have ht : Tendsto mean atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : CauchySeq (fun n ↦ point (mean n)) :=
    point_lipschitz.uniformContinuous.comp_cauchySeq ht.cauchySeq
  obtain ⟨ν, hν⟩ := cauchySeq_tendsto_of_complete hc
  have he : ν = point 0 := tendsto_nhds_unique hν (point_lipschitz.continuous.tendsto 0 |>.comp ht)
  refine ⟨ν, hν, ?_, ?_⟩
  · rw [he]
    rfl
  · intro x hx
    rw [he] at hx
    change gaussianReal 0 1 = Measure.dirac x at hx
    rw [← gaussianReal_zero_var x] at hx
    have := (gaussianReal_ext_iff.mp hx).2
    norm_num at this


end OptimizationDynamicsTest.WassersteinTwoComplete
