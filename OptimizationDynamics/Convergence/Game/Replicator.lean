/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.PopulationDynamics
public import OptimizationDynamics.Game.VariationalStability
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Replicator convergence under strict Minty stability

A finite population with a continuous payoff field and a strict Minty solution
has a strictly dissipative relative entropy along entropy mirror flow. The
argument allows comparison with a boundary state of the simplex.
-/

public section

open Set Filter Finset MeasureTheory Topology

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {v : (ι → ℝ) → ι → ℝ} {y : ℝ → StrongDual ℝ (ι → ℝ)} {p : ι → ℝ}

/-- The entropy mirror trajectory, hence the induced replicator trajectory,
converges to a global strict Minty solution. This is the one-population
entropic case of attraction to an evolutionarily stable state in
[mertikopoulos2016], using global strictness of the payoff pairing. -/
@[main_result, cite mertikopoulos2016 "Evolutionary stability under regularized learning"
    (relation := specializes),
  convergence (problem := minty) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem IsMirrorFlow.entropicReplicator_converges_of_strict_minty
    (h : IsMirrorFlow (entropyMirrorMap ι) (populationLoss v) y)
    (hv : ContinuousOn v (simplex ι))
    (hp : IsStrictMintySolution (populationLoss v) (simplex ι) p) :
    Tendsto (fun t ↦ (entropyMirrorMap ι).choice (y t)) atTop (𝓝 p) := by
  let M := entropyMirrorMap ι
  let x (t : ℝ) := M.choice (y t)
  let d (q : ι → ℝ) := populationLoss v q (q - p)
  let E (t : ℝ) := relativeEntropy p (x t)
  have hx t : x t ∈ simplex ι := M.choice_mem (y t)
  have hxpos (t : ℝ) : x t ∈ positiveSimplex ι := softmax_mem_positiveSimplex _
  have hxcont : ContinuousOn x (Ici 0) := by
    have hc : Continuous (M.choice) := by
      change Continuous (fun w : StrongDual ℝ (ι → ℝ) ↦ softmax (simplexScore w))
      exact continuous_softmax.comp (simplexScore (ι := ι)).continuous
    exact hc.comp_continuousOn (fun t ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt)
  have hdcont : ContinuousOn d (simplex ι) := by
    have hdapply (i : ι) : ContinuousOn (fun q ↦ v q i) (simplex ι) :=
      (continuous_apply i).comp_continuousOn hv
    have hdpos (i : ι) : ContinuousOn (fun q : ι → ℝ ↦ q i - p i) (simplex ι) :=
      (continuous_apply i).continuousOn.sub continuousOn_const
    have hd : d = fun q ↦ -(∑ i, v q i * (q i - p i)) := by
      ext q
      simp only [d, populationLoss, neg_apply, simplexPairing_apply, Pi.sub_apply]
    rw [hd]
    exact (continuousOn_finsetSum _ fun i _ ↦ (hdapply i).mul (hdpos i)).neg
  have hdpath : ContinuousOn (fun t ↦ d (x t)) (Ici 0) :=
    hdcont.comp hxcont (fun t _ ↦ hx t)
  have hE := h.antitoneOn_relativeEntropy hp.isMintySolution
  have htarget (δ : ℝ) (hδ : 0 < δ) : ∃ t, 0 ≤ t ∧ dist (x t) p < δ := by
    by_contra! hstay
    let C := simplex ι ∩ {q | δ ≤ dist q p}
    have hC : IsCompact C := isCompact_simplex.inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hmem {t : ℝ} (ht : 0 ≤ t) : x t ∈ C := ⟨hx t, hstay t ht⟩
    obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn ⟨x 0, hmem le_rfl⟩
      (hdcont.mono inter_subset_left)
    have hqp : q ≠ p := by
      intro heq
      have hh : δ ≤ dist q p := hq.2
      rw [heq, dist_self] at hh
      exact hδ.not_ge hh
    have hpos : 0 < d q := hp.2 hq.1 hqp
    have hE₀ : 0 ≤ E 0 := relativeEntropy_nonneg_of_mem hp.mem (hxpos 0)
    let T := E 0 / d q + 1
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hint : IntervalIntegrable (fun t ↦ d (x t)) volume 0 T :=
      (hdpath.mono (fun _ ht ↦ ht.1)).intervalIntegrable_of_Icc hT
    have hl := intervalIntegral.integral_mono_on hT (f := fun _ ↦ d q) intervalIntegrable_const
      hint (fun t ht ↦ hmin (hmem ht.1))
    have hu := h.integral_dissipation_le entropyMirrorMap_hasConjugateGradient hp.mem le_rfl hT hint
    rw [entropyMirrorMap_fenchelCoupling hp.mem] at hu
    change (∫ t in (0 : ℝ)..T, d (x t)) ≤ E 0 at hu
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl
    have heq : T * d q = E 0 + d q := by
      dsimp [T]
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    rw [heq] at hl
    linarith only [hl, hu, hpos]
  have hlim : Tendsto E atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hnear⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_relativeEntropy_self hp.mem) ε hε
    obtain ⟨t, ht, htδ⟩ := htarget δ hδ
    have hlt : E t < ε := by
      simpa only [E, relativeEntropy_self, Real.dist_eq, sub_zero,
        abs_of_nonneg (relativeEntropy_nonneg_of_mem hp.mem (hxpos t))] using hnear htδ
    filter_upwards [eventually_ge_atTop t] with s hs
    have hE' : E s ≤ E t := hE ht (ht.trans hs) hs
    have hn : 0 ≤ E s := relativeEntropy_nonneg_of_mem hp.mem (hxpos s)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
    exact hE'.trans_lt hlt
  apply tendsto_pi_nhds.mpr
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε' : 0 < ε ^ 2 / 4 := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hε')] with t ht
  change dist (x t i) (p i) < ε
  rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
  have hh := sq_sub_le_four_mul_relativeEntropy hp.mem (hxpos t) i
  rw [show (x t i - p i) ^ 2 = (p i - x t i) ^ 2 by ring]
  change (p i - x t i) ^ 2 ≤ 4 * E t at hh
  linarith only [hh, ht]

/-- Convergence of the replicator trajectory induced by entropy mirror flow when the continuous
population payoff has a global strict Minty solution, the strict variational-stability condition
used here. -/
alias Game.replicator_converges_of_strictVariationalStability :=
  IsMirrorFlow.entropicReplicator_converges_of_strict_minty

@[deprecated (since := "2026-12-13")]
alias IsMirrorFlow.tendsto_entropyChoice_of_isStrictMintySolution :=
  OptimizationDynamics.IsMirrorFlow.entropicReplicator_converges_of_strict_minty

@[deprecated (since := "2026-12-13")]
alias IsMirrorFlow.entropicReplicator_converges_of_strictMinty :=
  OptimizationDynamics.IsMirrorFlow.entropicReplicator_converges_of_strict_minty

end OptimizationDynamics
