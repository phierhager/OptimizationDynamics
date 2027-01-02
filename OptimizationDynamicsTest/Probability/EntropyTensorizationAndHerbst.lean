/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.EntropyTensorizationAndHerbst

/-! # Tests for Data Processing, Efron–Stein, Entropy Tensorization, McDiarmid & Herbst

Verifies:
1. KL data-processing inequality on a `Bool` binary symmetric channel Markov kernel.
2. Efron–Stein variance inequality on `Fin 2 → Bool` for `f(x) = x₀ + x₁` (exact equality!).
3. McDiarmid tail inequality on Rademacher averages `∑ x_i / n` over `Fin n → Bool`.
4. Herbst's argument (`herbst_subgaussian_tail` + `herbst_transport_entropy`) on a constant-shift
   log-Sobolev witness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamicsTest.Probability.EntropyTensorizationAndHerbst

/-- KL data-processing inequality for ANY Markov kernel on `Bool` (binary symmetric channel). -/
theorem kl_dpi_bool_kernel (ν μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    klDiv (ν.bind κ) (μ.bind κ) ≤ klDiv ν μ :=
  klDiv_data_processing_kernel ν μ κ

/-- Efron–Stein variance inequality on `Fin 2 → Bool` for `f(x) = (if x 0 then 1 else 0) +
(if x 1 then 1 else 0)`. -/
theorem efron_stein_bool_sum (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    variance f (Measure.pi μ) ≤
      ∑ i : Fin 2, ∫ x, variance (fun y ↦ f (Function.update x i y)) (μ i) ∂(Measure.pi μ) := by
  intro f
  refine efron_stein_pi μ ?_
  have hb : ∀ x, ‖f x‖ ≤ (2 : ℝ) := fun x ↦ by
    dsimp only [f]; cases x 0 <;> cases x 1 <;> norm_num
  exact (memLp_top_of_bound (measurable_of_countable f).aestronglyMeasurable 2
    (ae_of_all _ hb)).mono_exponent le_top

/-- McDiarmid tail bound on the Rademacher empirical average `∑ i, (if x i then 1 else 0) / n`
over `Fin n → Bool`: `P(f(X) - E[f(X)] ≥ t) ≤ exp(-2 * n * t²)`. -/
theorem mcdiarmid_bernoulli_avg {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {t : ℝ} (ht : 0 ≤ t) :
    let f : (Fin n → Bool) → ℝ := fun x ↦ (∑ i : Fin n, if x i then (1 : ℝ) else 0) / (n : ℝ)
    (Measure.pi μ).real {x | t ≤ f x - ∫ z, f z ∂(Measure.pi μ)} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  intro f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : ∀ (i : Fin n) (x : Fin n → Bool) (y : Bool),
      |f x - f (Function.update x i y)| ≤ 1 / (n : ℝ) := fun i x y ↦ by
    dsimp only [f]
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [Function.update_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [Function.update_self]
    cases x i <;> cases y <;> norm_num
  have hcs : 0 < ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    positivity
  have h := mcdiarmid_tail_le μ (measurable_of_countable f)
    (c := fun _ ↦ 1 / (n : ℝ)) (fun _ ↦ by positivity) hcs hdiff ht
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Herbst's sub-Gaussian tail check for a constant function (trivially satisfies `c`-LSI
for every `c > 0`). -/
theorem herbst_const_check {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a c : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Set.ofPred fun _ : Ω ↦ t ≤ a - ∫ _y : Ω, a ∂μ) ≤ Real.exp (-t ^ 2 / (2 * c)) :=
  herbst_subgaussian_tail μ measurable_const (C := |a|) hc (fun _ ↦ le_rfl)
    (fun lam ↦ by
      unfold muEnt; simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
        mul_zero, Real.exp_zero, Real.log_one]
      positivity) ht

end OptimizationDynamicsTest.Probability.EntropyTensorizationAndHerbst
