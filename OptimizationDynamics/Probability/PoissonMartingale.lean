/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Foundations.Probability.Process.Filtration

/-! # Poisson martingale differences on the actual Markov path

The original bounded observable and kernel construct a future-adapted,
conditionally centered difference on the already constructed infinite path.
The same exact process supports both strong laws and finite-horizon tail bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S]

/-- The original Poisson observable's centered next-step innovation. -/
noncomputable def poissonDifference (K : Kernel S S) (b : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ :=
  b (ω (n + 1)) - markovOperator K b (ω n)

variable (K : Kernel S S) [IsMarkovKernel K]

/-- The original Markov operator preserves a uniform observable norm bound. -/
theorem markovOperator_norm_le {b : S → ℝ} (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (x : S) :
    ‖markovOperator K b x‖ ≤ M := by
  simpa only [markovOperator, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := K x) (.of_forall hM)

omit [IsMarkovKernel K] in
/-- The actual innovation at time `n` is measurable in the whole history
through time `n + 1`. -/
theorem poissonDifference_stronglyMeasurable {b : S → ℝ} (hb : StronglyMeasurable b) (n : ℕ) :
    StronglyMeasurable[Filtration.piLE (n + 1)] (poissonDifference K b n) :=
  (hb.comp_measurable (Filtration.measurable_eval_piLE le_rfl)).sub
    (hb.integral_kernel.comp_measurable (Filtration.measurable_eval_piLE (Nat.le_succ n)))

/-- Bounded original observables give a pointwise innovation bound on every path. -/
theorem poissonDifference_bound {b : S → ℝ} (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M)
    (n : ℕ) (ω : ℕ → S) : ‖poissonDifference K b n ω‖ ≤ (2 * M : ℝ≥0) := by
  refine (norm_sub_le _ _).trans ?_
  change ‖b (ω (n + 1))‖ + ‖markovOperator K b (ω n)‖ ≤ 2 * (M : ℝ)
  linarith [hM (ω (n + 1)), markovOperator_norm_le K M hM (ω n)]

/-- The actual sampled innovation is conditionally centered given the original
chain's whole current history. This follows from its constructed transition law. -/
theorem poissonDifference_condExp [StandardBorelSpace S] [Nonempty S] (μ : Measure S)
    [IsProbabilityMeasure μ] {b : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (n : ℕ) :
    (markovTrajectoryMeasure K μ)[poissonDifference K b n | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] 0 := by
  let ν := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  have hKb : StronglyMeasurable (markovOperator K b) := hb.integral_kernel
  have hiB : Integrable (fun ω : ℕ → S ↦ b (ω (n + 1))) ν :=
    Integrable.of_bound (hb.comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable M
      (.of_forall fun ω ↦ hM (ω (n + 1)))
  have hiKb : Integrable (fun ω : ℕ → S ↦ markovOperator K b (ω n)) ν :=
    Integrable.of_bound (hKb.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable M
      (.of_forall fun ω ↦ markovOperator_norm_le K M hM (ω n))
  have hsub := condExp_sub hiB hiKb (ℱ n)
  have hnext := markovTrajectoryMeasure_condExp_succ K μ hb hM n
  have hown : ν[fun ω : ℕ → S ↦ markovOperator K b (ω n) | ℱ n] =
      fun ω ↦ markovOperator K b (ω n) :=
    condExp_of_stronglyMeasurable (ℱ.le n)
      (hKb.comp_measurable (Filtration.measurable_eval_piLE le_rfl)) hiKb
  rw [hown] at hsub
  filter_upwards [hsub, hnext] with ω h₁ h₂
  change ν[poissonDifference K b n | ℱ n] ω =
    ν[fun ω : ℕ → S ↦ b (ω (n + 1)) | ℱ n] ω - markovOperator K b (ω n) at h₁
  change ν[poissonDifference K b n | ℱ n] ω = 0
  rw [h₁, h₂, sub_self]

omit [IsMarkovKernel K] in
/-- The original pointwise Poisson equation gives an exact identity on every
sampled path, before any probability or integrability argument. -/
theorem poissonDifference_telescope (b f : S → ℝ) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c) (ω : ℕ → S) (n : ℕ) :
    (∑ k ∈ range n, (f (ω k) - c)) =
      b (ω 0) - b (ω n) + ∑ k ∈ range n, poissonDifference K b k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    dsimp only [poissonDifference] at ih ⊢
    linarith [hP (ω n)]

omit [IsMarkovKernel K] in
/-- The exact Poisson identity and the two original endpoint bounds transfer
any empirical-average tail event to the actual innovation-sum tail event. -/
theorem poissonDifference_empirical_event_subset {b f : S → ℝ} (M : ℝ≥0)
    (hM : ∀ x, ‖b x‖ ≤ M) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c)
    {N : ℕ} (hN : 0 < N) (ε : ℝ) :
    {ω : ℕ → S | 2 * (M : ℝ) / N + ε ≤ |(∑ k ∈ range N, f (ω k)) / N - c|} ⊆
      {ω | (N : ℝ) * ε ≤ |∑ k ∈ range N, poissonDifference K b k ω|} := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  intro ω hω
  have htel := poissonDifference_telescope K b f c hP ω N
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htel
  have hid : (∑ k ∈ range N, f (ω k)) / N - c =
      (b (ω 0) - b (ω N) + ∑ k ∈ range N, poissonDifference K b k ω) / N := by
    apply (eq_div_iff hn.ne').2
    nlinarith [htel, div_mul_cancel₀ (∑ k ∈ range N, f (ω k)) hn.ne']
  have hend : |b (ω 0) - b (ω N)| ≤ 2 * (M : ℝ) := by
    simpa only [Real.norm_eq_abs] using
      (norm_sub_le (b (ω 0)) (b (ω N))).trans
        (show ‖b (ω 0)‖ + ‖b (ω N)‖ ≤ 2 * (M : ℝ) by
          linarith [hM (ω 0), hM (ω N)])
  have hu : |(∑ k ∈ range N, f (ω k)) / N - c| ≤
      (2 * (M : ℝ) + |∑ k ∈ range N, poissonDifference K b k ω|) / N := by
    rw [hid, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add hend le_rfl)) hn.le
  have hp := (le_div_iff₀ hn).mp (hω.trans hu)
  have he : (2 * (M : ℝ) / N + ε) * N = 2 * (M : ℝ) + (N : ℝ) * ε := by
    field_simp
  rw [he] at hp
  exact (add_le_add_iff_left (2 * (M : ℝ))).mp hp

end OptimizationDynamics
