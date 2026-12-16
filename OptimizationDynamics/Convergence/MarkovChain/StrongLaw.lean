/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.ForMathlib.Probability.Process.Filtration
import OptimizationDynamics.ForMathlib.Probability.Martingale.StrongLaw
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Probability.FiniteInvariant
public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Probability.FinitePoisson

/-! # Almost-sure ergodic averages on actual Markov paths

A bounded Poisson solution and the original kernel's proved conditional
transition identity construct a bounded martingale difference sequence. Its
strong law and the exact Poisson telescoping identity give the actual sampled
empirical limit. Original finite Doeblin rows construct the invariant law and
the Poisson solution, so neither is an input to the finite-chain result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- A bounded original Poisson solution gives an almost-sure empirical-average
limit along the actual path constructed from the original Markov kernel. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "almost-sure sampled empirical-average convergence")]
theorem markovChain_poisson_strong_law (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c) :
    ∀ᵐ ω ∂markovTrajectoryMeasure K μ,
      Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 c) := by
  let ν := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  let d : ℕ → (ℕ → S) → ℝ := fun n ω ↦ b (ω (n + 1)) - markovOperator K b (ω n)
  have hKb : StronglyMeasurable (markovOperator K b) := hb.integral_kernel
  have hKM (x : S) : ‖markovOperator K b x‖ ≤ M := by
    simpa only [markovOperator, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K x) (.of_forall hM)
  have hd (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d n) :=
    (hb.comp_measurable (Filtration.measurable_eval_piLE le_rfl)).sub
      (hKb.comp_measurable (Filtration.measurable_eval_piLE (Nat.le_succ n)))
  have hiB (n : ℕ) : Integrable (fun ω : ℕ → S ↦ b (ω n)) ν :=
    Integrable.of_bound (hb.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable M
      (.of_forall fun ω ↦ hM (ω n))
  have hiKb (n : ℕ) : Integrable (fun ω : ℕ → S ↦ markovOperator K b (ω n)) ν :=
    Integrable.of_bound (hKb.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable M
      (.of_forall fun ω ↦ hKM (ω n))
  have hc (n : ℕ) : ν[d n | ℱ n] =ᵐ[ν] 0 := by
    have hsub := condExp_sub (hiB (n + 1)) (hiKb n) (ℱ n)
    have hnext := markovTrajectoryMeasure_condExp_succ K μ hb hM n
    have hown : ν[fun ω : ℕ → S ↦ markovOperator K b (ω n) | ℱ n] =
        fun ω ↦ markovOperator K b (ω n) :=
      condExp_of_stronglyMeasurable (ℱ.le n)
        (hKb.comp_measurable (Filtration.measurable_eval_piLE le_rfl)) (hiKb n)
    rw [hown] at hsub
    filter_upwards [hsub, hnext] with ω h₁ h₂
    change ν[d n | ℱ n] ω = ν[fun ω : ℕ → S ↦ b (ω (n + 1)) | ℱ n] ω -
      markovOperator K b (ω n) at h₁
    change ν[d n | ℱ n] ω = 0
    rw [h₁, h₂, sub_self]
  have hbound (n : ℕ) : ∀ᵐ ω ∂ν, ‖d n ω‖ ≤ (2 * M : ℝ≥0) := by
    apply Eventually.of_forall
    intro ω
    change ‖b (ω (n + 1)) - markovOperator K b (ω n)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    change ‖b (ω (n + 1))‖ + ‖markovOperator K b (ω n)‖ ≤ 2 * (M : ℝ)
    linarith [hM (ω (n + 1)), hKM (ω n)]
  have hSL := martingale_difference_strong_law_of_bound hd hc (2 * M) hbound
  filter_upwards [hSL] with ω hω
  have htel (n : ℕ) : (∑ k ∈ range n, (f (ω k) - c)) =
      b (ω 0) - b (ω n) + ∑ k ∈ range n, d k ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      dsimp only [d]
      linarith [hP (ω n)]
  have hEnd : Tendsto (fun n : ℕ ↦ (b (ω 0) - b (ω n)) / (n : ℝ)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ ↦ (2 * (M : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm (fun n ↦ ?_) hz
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact (norm_sub_le _ _).trans (by linarith [hM (ω 0), hM (ω n)])
  have hlim : Tendsto (fun n : ℕ ↦ (b (ω 0) - b (ω n)) / (n : ℝ) +
      (∑ k ∈ range n, d k ω) / (n : ℝ) + c) atTop (𝓝 c) := by
    simpa using (hEnd.add hω).add_const c
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := htel n
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at he
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

end OptimizationDynamics

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Almost-sure ergodic theorem for original finite Doeblin chains.** Original
stochastic rows and a positive common minorization construct an invariant law
whose expectation is the almost-sure sampled empirical limit from every initial
probability. The Poisson solution is constructed from the original rows. This
differs from [norris1997], Section 1.10, by using common minorization, allowing
transient states, and constructing the Poisson bias before the sampled-path limit. -/
@[main_result, cite norris1997 "Section 1.10, ergodic theorem" (relation := adapted),
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "almost-sure actual sampled empirical averages")]
theorem markovChain_sampled_ergodic_strong_law {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hminor : ∀ s t, δ * η t ≤ K s t) :
    ∃ π, IsInvariant K π ∧ ∀ (f : S → ℝ) (μ : ProbabilityMeasure S),
      ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure S),
        Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 (expectation π f)) := by
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  refine ⟨π, hπ, fun f μ ↦ ?_⟩
  let b := poissonBias K π f
  have hb : StronglyMeasurable b := (measurable_of_countable b).stronglyMeasurable
  have hP := poissonBias_equation hK hη hδ hδ1 hminor hπ f
  apply markovChain_poisson_strong_law (toKernel hK) (μ : Measure S) hb ‖b‖₊
    (fun x ↦ norm_le_pi_norm b x) (expectation π f)
  intro x
  have hx := congrFun hP x
  simpa only [Pi.sub_apply, markovOperator, OptimizationDynamics.markovOperator, integral_toKernel]
    using hx

end OptimizationDynamics.FiniteProbability
