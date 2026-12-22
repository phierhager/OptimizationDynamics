/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Foundations.Probability.Martingale.StrongLaw
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Probability.FiniteInvariant
public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Probability.PoissonMartingale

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
  let d := poissonDifference K b
  have hd (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d n) :=
    poissonDifference_stronglyMeasurable K hb n
  have hc (n : ℕ) : ν[d n | ℱ n] =ᵐ[ν] 0 :=
    poissonDifference_condExp K μ hb M hM n
  have hbound (n : ℕ) : ∀ᵐ ω ∂ν, ‖d n ω‖ ≤ (2 * M : ℝ≥0) :=
    .of_forall (poissonDifference_bound K M hM n)
  have hSL := martingale_difference_strong_law_of_bound hd hc (2 * M) hbound
  filter_upwards [hSL] with ω hω
  have htel (n : ℕ) : (∑ k ∈ range n, (f (ω k) - c)) =
      b (ω 0) - b (ω n) + ∑ k ∈ range n, d k ω :=
    poissonDifference_telescope K b f c hP ω n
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
