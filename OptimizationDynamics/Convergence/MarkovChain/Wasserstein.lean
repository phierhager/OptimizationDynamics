/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Probability.FosterLyapunov

/-! # Wasserstein mixing of actual Markov laws

Original kernel couplings contract actual marginal iterates. A strict contraction
gives Wasserstein and weak convergence and finite-moment invariant-law uniqueness.
Original random updates on proper metric spaces also construct the invariant law
from a single finite noise-displacement moment, by the proved Foster theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [PseudoMetricSpace S]
  [SecondCountableTopology S] [OpensMeasurableSpace S]
  (K : Kernel S S) [IsMarkovKernel K] (C : Kernel (S × S) (S × S)) [IsMarkovKernel C]

omit [PseudoMetricSpace S] [SecondCountableTopology S] [OpensMeasurableSpace S] in
private lemma iterate_invariant (π : ProbabilityMeasure S) (hπ : K.Invariant (π : Measure S))
    (n : ℕ) : (probabilityPush K)^[n] π = π := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    exact Subtype.ext hπ

/-- Actual chain laws approach a native invariant law at the original coupling rate. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "q^n times the initial Wasserstein-1 cost")]
theorem markovChain_wasserstein_error_bound
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ π : ProbabilityMeasure S) (hπ : K.Invariant (π : Measure S)) (n : ℕ) :
    wassersteinOneEDist ((probabilityPush K)^[n] μ : Measure S) (π : Measure S) ≤
      (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (π : Measure S) := by
  simpa only [iterate_invariant K π hπ] using coupling_wasserstein_iterate_bound K C hC q hD μ π n

/-- Strict contraction makes the Wasserstein distance between actual evolving
laws tend to zero whenever their initial Wasserstein distance is finite. -/
@[main_result, folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "geometric contraction at rate q < 1")]
theorem markovChain_wasserstein_pair_convergence
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0) (hq : q < 1)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ ν : ProbabilityMeasure S) (hW : wassersteinOneEDist (μ : Measure S) (ν : Measure S) ≠ ∞) :
    Tendsto (fun n ↦ wassersteinOneEDist ((probabilityPush K)^[n] μ : Measure S)
      ((probabilityPush K)^[n] ν : Measure S)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    have hpow := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ≥0) ≤ q from zero_le) hq)
    simpa only [Function.comp_def, ENNReal.coe_pow, ENNReal.coe_zero] using hpow
  have hb : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n *
      wassersteinOneEDist (μ : Measure S) (ν : Measure S)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hW)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
    (coupling_wasserstein_iterate_bound K C hC q hD μ ν)

/-- A strict original kernel coupling gives weak convergence of the actual
chain laws to a native invariant law at finite initial Wasserstein distance. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "weak convergence from geometric Wasserstein contraction")]
theorem markovChain_wasserstein_weak_convergence
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0) (hq : q < 1)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ π : ProbabilityMeasure S) (hπ : K.Invariant (π : Measure S))
    (hW : wassersteinOneEDist (μ : Measure S) (π : Measure S) ≠ ∞) :
    Tendsto (fun n ↦ (probabilityPush K)^[n] μ) atTop (𝓝 π) := by
  apply ProbabilityMeasure.tendsto_of_wassersteinOneEDist
  simpa only [iterate_invariant K π hπ] using
    markovChain_wasserstein_pair_convergence K C hC q hq hD μ π hW

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MetricSpace S]
  [SecondCountableTopology S] [BorelSpace S]
  (K : Kernel S S) [IsMarkovKernel K] (C : Kernel (S × S) (S × S)) [IsMarkovKernel C]

/-- A strict original coupling permits at most one invariant probability in
each finite Wasserstein-distance class. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "uniqueness in each finite Wasserstein-distance class")]
theorem markovChain_wasserstein_invariant_unique
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0) (hq : q < 1)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ π : ProbabilityMeasure S) (hμ : K.Invariant (μ : Measure S))
    (hπ : K.Invariant (π : Measure S))
    (hW : wassersteinOneEDist (μ : Measure S) (π : Measure S) ≠ ∞) : μ = π := by
  have ht := markovChain_wasserstein_pair_convergence K C hC q hq hD μ π hW
  simp only [iterate_invariant K μ hμ, iterate_invariant K π hπ] at ht
  exact (ProbabilityMeasure.wassersteinOneEDist_eq_zero_iff μ π).mp
    (tendsto_nhds_unique tendsto_const_nhds ht)

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.Kernel

variable {S N : Type*} [MeasurableSpace S] [MetricSpace S] [ProperSpace S]
  [SecondCountableTopology S] [BorelSpace S] [MeasurableSpace N]

/-- **Mixing of original contractive random updates.** A measurable update, its
statewise strict Lipschitz bound, and a finite original noise displacement at one
anchor construct the actual invariant probability. Its first moment is finite,
it is unique among finite-first-moment invariant laws, and every original law
with finite first moment converges weakly to it with a geometric Wasserstein bound. -/
@[main_result, folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "constructed invariant law and geometric mixing")]
theorem randomMap_invariant_wasserstein_mixing (ν : ProbabilityMeasure N) {F : S × N → S}
    (hF : Measurable F) (q : ℝ≥0) (hq : q < 1)
    (hLip : ∀ ξ, LipschitzWith q (fun x ↦ F (x, ξ))) (o : S) (b : ℝ≥0)
    (hb : ∫⁻ ξ, edist (F (o, ξ)) o ∂(ν : Measure N) ≤ b) :
    letI := isMarkovKernel_randomMap ν hF
    ∃ π : ProbabilityMeasure S,
      (randomMap ν F).Invariant (π : Measure S) ∧
      (∫⁻ x, edist x o ∂(π : Measure S) ≤ (b / (1 - q) : ℝ≥0)) ∧
      (∀ μ : ProbabilityMeasure S, (randomMap ν F).Invariant (μ : Measure S) →
        (∫⁻ x, edist x o ∂(μ : Measure S)) < ∞ → μ = π) ∧
      ∀ μ : ProbabilityMeasure S, (∫⁻ x, edist x o ∂(μ : Measure S)) < ∞ →
        (∀ n : ℕ, wassersteinOneEDist
          ((probabilityPush (randomMap ν F))^[n] μ : Measure S) (π : Measure S) ≤
          (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (π : Measure S)) ∧
        Tendsto (fun n ↦ (probabilityPush (randomMap ν F))^[n] μ) atTop (𝓝 π) := by
  have := isMarkovKernel_randomMap ν hF
  have := isMarkovKernel_synchronousKernel ν hF
  have hrows := continuous_randomMap ν hF (fun ξ ↦ (hLip ξ).continuous)
  have hD (x : S) : ∫⁻ y, (nndist y o : ℝ≥0∞) ∂randomMap ν F x ≤
      q * (nndist x o : ℝ≥0∞) + b := by
    simpa only [edist_nndist] using
      (lintegral_edist_randomMap_le ν hF q hLip x o).trans (add_le_add le_rfl hb)
  have hc (R : ℝ≥0) : IsCompact {x | nndist x o ≤ R} := by
    convert isCompact_closedBall o (R : ℝ) using 1
    ext x
    simp only [Metric.mem_closedBall]
    exact NNReal.coe_le_coe
  obtain ⟨π, hπ, hm⟩ := foster_lyapunov_invariant_probability (randomMap ν F) hrows
    (V := fun x ↦ nndist x o) (by fun_prop) hc q b hq hD o
  have hmoment : ∫⁻ x, edist x o ∂(π : Measure S) ≤ (b / (1 - q) : ℝ≥0) := by
    simpa only [nndist_self, zero_add, ← edist_nndist] using hm
  have hfinite : (∫⁻ x, edist x o ∂(π : Measure S)) < ∞ :=
    hmoment.trans_lt ENNReal.coe_lt_top
  have hC := isCoupling_synchronousKernel ν hF
  have hcontract := lintegral_edist_synchronousKernel_le ν hF q hLip
  refine ⟨π, hπ, hmoment, ?_, ?_⟩
  · intro μ hμ hfin
    exact markovChain_wasserstein_invariant_unique _ _ hC q hq hcontract μ π hμ hπ
      (wassersteinOneEDist_lt_top o hfin hfinite).ne
  · intro μ hfin
    exact ⟨markovChain_wasserstein_error_bound _ _ hC q hcontract μ π hπ,
      markovChain_wasserstein_weak_convergence _ _ hC q hq hcontract μ π hπ
        (wassersteinOneEDist_lt_top o hfin hfinite).ne⟩

end ProbabilityTheory.Kernel
