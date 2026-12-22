/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.One
import OptimizationDynamics.Foundations.Probability.Wasserstein.CountableGluing
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import Mathlib.Analysis.Normed.Group.Completeness
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed transport limits and completeness of W1

Countable gluing of the original adjacent couplings and native state-space
completeness construct a measurable almost-sure path limit. Its actual pushforward
law has the original transport tail bounds and converges natively weakly. A fast
subsequence of any Cauchy sequence in the existing W1 metric then converges to an
actual finite-first-moment probability. No limit law or completeness of a
probability metric is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ProbabilityTheory
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

/-- A finite expected jump sum constructs a measurable actual path limit with
original tail bounds, using native completeness and measurable a.e. limits. -/
theorem exists_measurable_path_limit_of_summable_expected_jumps (o : X) (Γ : Measure (ℕ → X))
    (hE : (∑' n, ∫⁻ ω, edist (ω n) (ω (n + 1)) ∂Γ) < ∞) :
    ∃ L : (ℕ → X) → X, Measurable L ∧
      (∀ᵐ ω ∂Γ, Tendsto ω atTop (𝓝 (L ω))) ∧
      ∀ n : ℕ, (∫⁻ ω, edist (ω n) (L ω) ∂Γ) ≤
        ∑' m, ∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ∂Γ := by
  classical
  have hmeas : Measurable (fun ω : ℕ → X ↦ ∑' n, edist (ω n) (ω (n + 1))) :=
    Measurable.tsum (fun n ↦ by fun_prop)
  have hsum : (∫⁻ ω : ℕ → X, ∑' n, edist (ω n) (ω (n + 1)) ∂Γ) < ∞ := by
    rw [lintegral_tsum (fun n ↦ by fun_prop)]
    exact hE
  have hfinite := ae_lt_top hmeas hsum.ne
  let lim : (ℕ → X) → X := fun ω ↦ if h : CauchySeq ω then
    Classical.choose (cauchySeq_tendsto_of_complete h) else o
  have hl : ∀ᵐ ω ∂Γ, Tendsto ω atTop (𝓝 (lim ω)) := by
    filter_upwards [hfinite] with ω hω
    have hc : CauchySeq ω := cauchySeq_of_edist_le_of_tsum_ne_top
      (fun n ↦ edist (ω n) (ω (n + 1))) (fun _ ↦ le_rfl) hω.ne
    simpa only [lim, dite_eq_left hc] using
      Classical.choose_spec (cauchySeq_tendsto_of_complete hc)
  have hL : AEMeasurable lim Γ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (measurable_pi_apply n).aemeasurable) hl
  let L := hL.mk lim
  have hm : Measurable L := hL.measurable_mk
  have hlim : ∀ᵐ ω ∂Γ, Tendsto ω atTop (𝓝 (L ω)) := by
    filter_upwards [hl, hL.ae_eq_mk] with ω hω heq
    simpa only [heq] using hω
  refine ⟨L, hm, hlim, fun n ↦ ?_⟩
  calc
    _ ≤ ∫⁻ ω : ℕ → X, ∑' m, edist (ω (n + m)) (ω (n + m + 1)) ∂Γ := by
      apply lintegral_mono_ae
      filter_upwards [hlim] with ω hω
      exact edist_le_tsum_of_edist_le_of_tendsto
        (fun k ↦ edist (ω k) (ω (k + 1))) (fun _ ↦ le_rfl) hω n
    _ = _ := lintegral_tsum (fun m ↦ by fun_prop)

/-- Actual law limit and native weak convergence from summable original adjacent
coupling costs. No limit measure, path, first moment or weak limit is assumed. -/
@[main_result, folklore]
theorem exists_wassersteinOne_limit_of_summable_couplings
    (μ : ℕ → Measure X) (π : ℕ → Measure (X × X))
    [∀ n, IsProbabilityMeasure (μ n)] (hπ : ∀ n, IsCoupling (π n) (μ n) (μ (n + 1)))
    (hcost : (∑' n, ∫⁻ p, edist p.1 p.2 ∂π n) < ∞) :
    ∃ ν : ProbabilityMeasure X,
      (∀ n, wassersteinOneEDist (μ n) (ν : Measure X) ≤
        ∑' m, ∫⁻ p, edist p.1 p.2 ∂π (n + m)) ∧
      Tendsto (fun n ↦ wassersteinOneEDist (μ n) (ν : Measure X)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop (𝓝 ν) := by
  obtain ⟨Γ, hprob, h₁, h₂⟩ := exists_measure_chain_coupling μ π hπ
  let : IsProbabilityMeasure Γ := hprob
  have he (n : ℕ) : (∫⁻ ω, edist (ω n) (ω (n + 1)) ∂Γ) =
      ∫⁻ p, edist p.1 p.2 ∂π n := by
    have hh := lintegral_map (μ := Γ)
      (by fun_prop : Measurable (fun p : X × X ↦ edist p.1 p.2))
      (by fun_prop : Measurable (fun ω : ℕ → X ↦ (ω n, ω (n + 1))))
    rw [h₂ n] at hh
    exact hh.symm
  let o : X := Classical.choice (nonempty_of_isProbabilityMeasure (μ 0))
  obtain ⟨L, hL, _, hb⟩ := exists_measurable_path_limit_of_summable_expected_jumps o Γ
    (by simpa only [he] using hcost)
  let ν : ProbabilityMeasure X := ⟨Γ.map L, inferInstance⟩
  have hbound (n : ℕ) : wassersteinOneEDist (μ n) (ν : Measure X) ≤
      ∑' m, ∫⁻ p, edist p.1 p.2 ∂π (n + m) := by
    have hm : Measurable (fun ω : ℕ → X ↦ (ω n, L ω)) :=
      (measurable_pi_apply n).prodMk hL
    have hγ : IsCoupling (Γ.map (fun ω ↦ (ω n, L ω))) (μ n) (ν : Measure X) := by
      constructor
      · rw [Measure.map_map measurable_fst hm]
        exact h₁ n
      · rw [Measure.map_map measurable_snd hm]
        rfl
    calc
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂Γ.map (fun ω ↦ (ω n, L ω)) :=
        wassersteinOneEDist_le_lintegral hγ
      _ = ∫⁻ ω, edist (ω n) (L ω) ∂Γ := lintegral_map (by fun_prop) hm
      _ ≤ ∑' m, ∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ∂Γ := hb n
      _ = _ := by simp only [he]
  have ht : Tendsto (fun n ↦ ∑' m, ∫⁻ p, edist p.1 p.2 ∂π (n + m)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using ENNReal.tendsto_sum_nat_add
      (fun n ↦ ∫⁻ p, edist p.1 p.2 ∂π n) hcost.ne
  have hW := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ ↦ zero_le) hbound
  exact ⟨ν, hbound, hW, ProbabilityMeasure.tendsto_of_wassersteinOneEDist hW⟩

omit [CompleteSpace X] in
/-- Finite original coupling cost and a finite first-marginal moment derive the
finite second-marginal moment. Normalization and an optimal plan are unnecessary. -/
theorem IsCoupling.firstMoment_lt_top_right {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) (o : X)
    (hcost : (∫⁻ p, edist p.1 p.2 ∂π) < ∞)
    (hμ : (∫⁻ x, edist x o ∂μ) < ∞) : (∫⁻ x, edist x o ∂ν) < ∞ := by
  calc
    _ = ∫⁻ p, edist p.2 o ∂π := by
      rw [← hπ.map_snd]
      exact lintegral_map (by fun_prop) measurable_snd
    _ ≤ ∫⁻ p, (edist p.2 p.1 + edist p.1 o) ∂π :=
      lintegral_mono fun p ↦ edist_triangle p.2 p.1 o
    _ = (∫⁻ p, edist p.1 p.2 ∂π) + ∫⁻ x, edist x o ∂μ := by
      rw [lintegral_add_left (by fun_prop)]
      congr 1
      · exact lintegral_congr_ae (ae_of_all _ fun p ↦ edist_comm p.2 p.1)
      · rw [← hπ.map_fst]
        exact (lintegral_map (μ := π)
          (by fun_prop : Measurable (fun x : X ↦ edist x o)) measurable_fst).symm
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hcost, hμ⟩

namespace WassersteinOneProbability

/-- The actual original W1 metric on finite-first-moment probabilities is complete
when the underlying second-countable Borel metric space is complete. A limit
probability and its finite moment are constructed from original optimal couplings. -/
@[main_result, folklore]
instance instCompleteSpace (o : X) : CompleteSpace (WassersteinOneProbability o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨φ, hφ, hsum⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq u hu
  let μ n : Measure X := ((u (φ n)).toProbabilityMeasure : Measure X)
  let (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  choose π hπ hc using fun n ↦ exists_optimal_wassersteinOneCoupling (μ n) (μ (n + 1))
  have hcost : (∑' n, ∫⁻ p, edist p.1 p.2 ∂π n) < ∞ := by
    simp_rw [hc]
    change (∑' n, edist (u (φ n)) (u (φ (n + 1)))) < ∞
    have hs : Summable (fun n ↦ dist (u (φ n)) (u (φ (n + 1)))) :=
      hsum.congr (fun n ↦ dist_comm _ _)
    simpa only [edist_dist] using hs.tsum_ofReal_lt_top
  obtain ⟨ν, hb, hlim, _⟩ := exists_wassersteinOne_limit_of_summable_couplings μ π hπ hcost
  have hfin : wassersteinOneEDist (μ 0) (ν : Measure X) < ∞ :=
    (hb 0).trans_lt (by simpa using hcost)
  obtain ⟨γ, hγ, he⟩ := exists_optimal_wassersteinOneCoupling (μ 0) (ν : Measure X)
  let v : WassersteinOneProbability o :=
    ⟨ν, hγ.firstMoment_lt_top_right o (he ▸ hfin) (u (φ 0)).finiteMoment⟩
  refine ⟨v, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  exact hlim

end WassersteinOneProbability
end ProbabilityTheory
