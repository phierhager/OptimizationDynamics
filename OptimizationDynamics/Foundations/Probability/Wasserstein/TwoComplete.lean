/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
import OptimizationDynamics.Foundations.Probability.Wasserstein.OneComplete
import OptimizationDynamics.Foundations.Probability.Wasserstein.CountableGluing
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import Mathlib.Analysis.Normed.Group.Completeness
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed quadratic transport limits and W2 completeness

Actual countable joint laws and the shared measurable path-limit construction
supply the limit probability. Native L2 Minkowski and Fatou retain the original
quadratic transport tail bounds. Optimal adjacent plans on a fast Cauchy
subsequence then construct a limit in the original second-moment W2 domain.
Its finite moment is derived from the actual plan, without a supplied law,
probability-metric completeness or compactness of the state space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Finset
open scoped ENNReal
namespace ProbabilityTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

private theorem root_tail (Γ : Measure (ℕ → X)) (L : (ℕ → X) → X) (hL : Measurable L)
    (hlim : ∀ᵐ ω ∂Γ, Tendsto ω atTop (𝓝 (L ω))) (n : ℕ) :
    (∫⁻ ω, edist (ω n) (L ω) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) ≤
      ∑' m, (∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
  have hm (m : ℕ) : AEStronglyMeasurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m))) Γ :=
    (by fun_prop : Measurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m)))).aestronglyMeasurable
  have hl : AEStronglyMeasurable (fun ω : ℕ → X ↦ dist (ω n) (L ω)) Γ :=
    ((measurable_pi_apply n).dist hL).aestronglyMeasurable
  rw [← eLpNorm_dist_two Γ _ _ hl]
  have hb (m : ℕ) : eLpNorm (fun ω : ℕ → X ↦ dist (ω n) (ω (n + m))) 2 Γ ≤
      ∑' k, (∫⁻ ω, edist (ω (n + k)) (ω (n + k + 1)) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ eLpNorm (∑ k ∈ range m, fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) 2 Γ := by
        apply eLpNorm_mono_real (hm m)
        intro ω
        simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Finset.sum_apply]
        simpa only [Nat.add_zero, Nat.add_assoc] using
          dist_le_range_sum_dist (fun k ↦ ω (n + k)) m
      _ ≤ ∑ k ∈ range m, eLpNorm (fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) 2 Γ := eLpNorm_sum_le (by norm_num)
      _ ≤ ∑' k, eLpNorm (fun ω : ℕ → X ↦
          dist (ω (n + k)) (ω (n + k + 1))) 2 Γ := ENNReal.sum_le_tsum _
      _ = _ := by
        congr 1
        funext k
        exact eLpNorm_dist_two Γ _ _ ((by fun_prop : Measurable
          (fun ω : ℕ → X ↦ dist (ω (n + k)) (ω (n + k + 1)))).aestronglyMeasurable)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Filter.Eventually.of_forall hb) hm hl
  filter_upwards [hlim] with ω hω
  have ht : Tendsto (fun m ↦ ω (n + m)) atTop (𝓝 (L ω)) := by
    simpa only [Function.comp_def, Nat.add_comm] using hω.comp (tendsto_add_atTop_nat n)
  exact tendsto_const_nhds.dist ht


variable [CompleteSpace X]

/-- Original adjacent probability couplings with summable quadratic mean jumps
construct an actual native probability limit, with original W2 tail bounds and
native weak convergence. No input moments, optimal plans or limit are assumed. -/
@[main_result, folklore]
theorem exists_wassersteinTwo_limit_of_summable_couplings
    (μ : ℕ → Measure X) (π : ℕ → Measure (X × X))
    [∀ n, IsProbabilityMeasure (μ n)] (hπ : ∀ n, IsCoupling (π n) (μ n) (μ (n + 1)))
    (hcost : (∑' n, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π n) ^ (1 / 2 : ℝ)) < ∞) :
    ∃ ν : ProbabilityMeasure X,
      (∀ n, wassersteinTwoEDist (μ n) (ν : Measure X) ≤
        ∑' m, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π (n + m)) ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun n ↦ wassersteinTwoEDist (μ n) (ν : Measure X)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop (𝓝 ν) := by
  obtain ⟨Γ, hprob, h₁, h₂⟩ := exists_measure_chain_coupling μ π hπ
  let : IsProbabilityMeasure Γ := hprob
  have he (n : ℕ) : (∫⁻ ω, edist (ω n) (ω (n + 1)) ^ 2 ∂Γ) =
      ∫⁻ p, edist p.1 p.2 ^ 2 ∂π n := by
    have hh := lintegral_map (μ := Γ)
      (by fun_prop : Measurable (fun p : X × X ↦ edist p.1 p.2 ^ 2))
      (by fun_prop : Measurable (fun ω : ℕ → X ↦ (ω n, ω (n + 1))))
    rw [h₂ n] at hh
    exact hh.symm
  have hE : (∑' n, ∫⁻ ω, edist (ω n) (ω (n + 1)) ∂Γ) < ∞ := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ ?_) hcost
    rw [← he]
    exact lintegral_edist_le_root_sq Γ _ _
      ((by fun_prop : Measurable (fun ω : ℕ → X ↦ dist (ω n) (ω (n + 1)))).aestronglyMeasurable)
  let o : X := Classical.choice (nonempty_of_isProbabilityMeasure (μ 0))
  obtain ⟨L, hL, hlim, _⟩ := exists_measurable_path_limit_of_summable_expected_jumps o Γ hE
  let ν : ProbabilityMeasure X := ⟨Γ.map L, inferInstance⟩
  have hb (n : ℕ) : wassersteinTwoEDist (μ n) (ν : Measure X) ≤
      ∑' m, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π (n + m)) ^ (1 / 2 : ℝ) := by
    have hm : Measurable (fun ω : ℕ → X ↦ (ω n, L ω)) :=
      (measurable_pi_apply n).prodMk hL
    have hγ : IsCoupling (Γ.map (fun ω ↦ (ω n, L ω))) (μ n) (ν : Measure X) := by
      constructor
      · rw [Measure.map_map measurable_fst hm]
        exact h₁ n
      · rw [Measure.map_map measurable_snd hm]
        rfl
    calc
      _ ≤ (∫⁻ p, edist p.1 p.2 ^ 2 ∂Γ.map (fun ω ↦ (ω n, L ω))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (wassersteinTwoCost_le_lintegral hγ) (by norm_num)
      _ = (∫⁻ ω, edist (ω n) (L ω) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) := by
        rw [lintegral_map (by fun_prop) hm]
      _ ≤ ∑' m, (∫⁻ ω, edist (ω (n + m)) (ω (n + m + 1)) ^ 2 ∂Γ) ^ (1 / 2 : ℝ) :=
        root_tail Γ L hL hlim n
      _ = _ := by simp only [he]
  have ht : Tendsto (fun n ↦ ∑' m,
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂π (n + m)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using ENNReal.tendsto_sum_nat_add
      (fun n ↦ (∫⁻ p, edist p.1 p.2 ^ 2 ∂π n) ^ (1 / 2 : ℝ)) hcost.ne
  have hW := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ ↦ zero_le) hb
  have hOne : Tendsto (fun n ↦ wassersteinOneEDist (μ n) (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun _ ↦ zero_le)
      (fun _ ↦ wassersteinOneEDist_le_wassersteinTwoEDist)
  exact ⟨ν, hb, hW, ProbabilityMeasure.tendsto_of_wassersteinOneEDist hOne⟩


namespace WassersteinTwoProbability

/-- The original second-moment W2 metric is complete on complete
second-countable Borel metric states. Actual couplings construct the limit law
and derive its finite second moment; no probability-metric completeness is assumed. -/
@[main_result, folklore]
instance instCompleteSpace (o : X) : CompleteSpace (WassersteinTwoProbability o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨φ, hφ, hsum⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq u hu
  let μ n : Measure X := ((u (φ n)).toProbabilityMeasure : Measure X)
  let (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  choose π hπ hc using fun n ↦ exists_optimal_wassersteinTwoCoupling (μ n) (μ (n + 1))
  have hcost : (∑' n, (∫⁻ p, edist p.1 p.2 ^ 2 ∂π n) ^ (1 / 2 : ℝ)) < ∞ := by
    simp_rw [hc]
    change (∑' n, edist (u (φ n)) (u (φ (n + 1)))) < ∞
    have hs : Summable (fun n ↦ dist (u (φ n)) (u (φ (n + 1)))) :=
      hsum.congr (fun n ↦ dist_comm _ _)
    simpa only [edist_dist] using hs.tsum_ofReal_lt_top
  obtain ⟨ν, hb, hlim, _⟩ := exists_wassersteinTwo_limit_of_summable_couplings μ π hπ hcost
  have hroot : wassersteinTwoEDist (μ 0) (ν : Measure X) < ∞ :=
    (hb 0).trans_lt (by simpa using hcost)
  have hfin : wassersteinTwoCost (μ 0) (ν : Measure X) < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hroot
  obtain ⟨γ, hγ, he⟩ := exists_optimal_wassersteinTwoCoupling (μ 0) (ν : Measure X)
  have hswap : (∫⁻ p, edist p.1 p.2 ^ 2 ∂γ.map Prod.swap) =
      wassersteinTwoCost (μ 0) (ν : Measure X) := by
    rw [lintegral_map (by fun_prop) measurable_swap]
    change (∫⁻ p, edist p.2 p.1 ^ 2 ∂γ) = _
    simpa only [edist_comm] using he
  let v : WassersteinTwoProbability o :=
    ⟨ν, hγ.map_swap.secondMoment_lt_top_left o (hswap ▸ hfin) (u (φ 0)).finiteMoment⟩
  refine ⟨v, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  exact hlim


end WassersteinTwoProbability
end ProbabilityTheory
