/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.Barycenter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Actual compact-state barycenters with an independently known weighted value

On the native compact real interval [0,2], input Dirac laws at 0 and 2 have
weights 3/4 and 1/4. The Dirac law at 1/2 attains cost 3/4; native W2 triangle
inequalities give that lower bound against every second-moment law. Both actual
existence interfaces attain this value and the optimizer is neither input law.
Zero weights and an empty target family retain the full original measure domain.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace OptimizationDynamicsTest.WassersteinBarycenter

private abbrev Segment := Set.Icc (0 : ℝ) 2
private def lo : Segment := ⟨0, by norm_num⟩
private def hi : Segment := ⟨2, by norm_num⟩
private def mid : Segment := ⟨1 / 2, by norm_num⟩
private abbrev WP := WassersteinTwoProbability lo
private def atom (x : Segment) : WP := WassersteinTwoProbability.dirac lo x
private lemma atom_dist (x y : Segment) : dist (atom x) (atom y) = |(x : ℝ) - (y : ℝ)| := by
  simpa only [atom, Subtype.dist_eq, Real.dist_eq] using
    (WassersteinTwoProbability.isometry_dirac lo).dist_eq x y
private def weights (b : Bool) : ℝ≥0 := if b then 1 / 4 else 3 / 4
private def targets (b : Bool) : WP := atom (if b then hi else lo)
private def Q (ν : WP) : ℝ :=
  (3 / 4 : ℝ) * dist ν (atom lo) ^ 2 + (1 / 4 : ℝ) * dist ν (atom hi) ^ 2
private lemma Q_lower (ν : WP) : 3 / 4 ≤ Q ν := by
  have hd : dist (atom lo) (atom hi) = 2 := by
    rw [atom_dist]
    norm_num [lo, hi]
  have ht := dist_triangle (atom lo) ν (atom hi)
  rw [hd, dist_comm (atom lo) ν] at ht
  have hs : 4 ≤ (dist ν (atom lo) + dist ν (atom hi)) ^ 2 := by
    nlinarith [sq_nonneg (dist ν (atom lo) + dist ν (atom hi) - 2)]
  unfold Q
  nlinarith [sq_nonneg (3 * dist ν (atom lo) - dist ν (atom hi))]
private lemma Q_mid : Q (atom mid) = 3 / 4 := by
  norm_num [Q, atom_dist, lo, hi, mid]
private lemma Q_lo : Q (atom lo) = 1 := by
  norm_num [Q, atom_dist, lo, hi]
private lemma Q_hi : Q (atom hi) = 3 := by
  norm_num [Q, atom_dist, lo, hi]

/-- The selected measure has the independently known weighted barycenter value
and is neither input law; the lower bound holds against every original W2 law. -/
example : ∃ ν : WP, Q ν = 3 / 4 ∧ (∀ ρ : WP, Q ν ≤ Q ρ) ∧
    ν ≠ atom lo ∧ ν ≠ atom hi := by
  obtain ⟨ν, hν⟩ := exists_wasserstein_metric_barycenter_of_compact lo weights targets
  have heq (ρ : WP) : (∑ i : Bool, (weights i : ℝ) * dist ρ (targets i) ^ 2) = Q ρ := by
    simp [weights, targets, Q, add_comm]
  have hmin (ρ : WP) : Q ν ≤ Q ρ := by simpa only [heq] using hν ρ
  have hval : Q ν = 3 / 4 := le_antisymm ((hmin (atom mid)).trans_eq Q_mid) (Q_lower ν)
  refine ⟨ν, hval, hmin, ?_, ?_⟩
  · intro hn
    rw [hn, Q_lo] at hval
    norm_num at hval
  · intro hn
    rw [hn, Q_hi] at hval
    norm_num at hval

private lemma objective_real (ρ : WP) :
    (wassersteinBarycenterObjective weights
      (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment))
      (ρ.toProbabilityMeasure : Measure Segment)).toReal = Q ρ := by
  rw [wassersteinBarycenterObjective_toReal]
  simp [weights, targets, Q, add_comm]

-- The original unbundled minimizer is compared against the entire original P2 domain.
example : ∃ ν : Measure Segment,
    IsWassersteinBarycenter lo weights
      (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment)) ν ∧
      (wassersteinBarycenterObjective weights
        (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment)) ν).toReal = 3 / 4 := by
  obtain ⟨ν, hν, _⟩ := exists_wasserstein_barycenter_of_compact lo weights
    (fun i ↦ (targets i).toProbabilityMeasure)
  let p : WP := ⟨⟨ν, hν.2.1.1⟩, hν.2.1.2⟩
  have hb := hν.2.2 _ (atom mid).mem_secondMomentProbabilities
  have hr := ENNReal.toReal_mono
    (wassersteinBarycenterObjective_lt_top_of_compact lo weights
      (fun i ↦ (targets i).toProbabilityMeasure) (atom mid).toProbabilityMeasure).ne hb
  change (wassersteinBarycenterObjective weights
    (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment))
    (p.toProbabilityMeasure : Measure Segment)).toReal ≤
      (wassersteinBarycenterObjective weights
        (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment))
        ((atom mid).toProbabilityMeasure : Measure Segment)).toReal at hr
  rw [objective_real, objective_real, Q_mid] at hr
  refine ⟨ν, hν, ?_⟩
  change (wassersteinBarycenterObjective weights
    (fun i ↦ ((targets i).toProbabilityMeasure : Measure Segment))
    (p.toProbabilityMeasure : Measure Segment)).toReal = _
  rw [objective_real]
  exact le_antisymm hr (Q_lower p)

-- Zero weights give an actual valid barycenter without a positive total-weight assumption.
example (μ : Bool → ProbabilityMeasure Segment) : ∃ ν : Measure Segment,
    IsWassersteinBarycenter lo 0 (fun i ↦ (μ i : Measure Segment)) ν ∧
      wassersteinBarycenterObjective 0 (fun i ↦ (μ i : Measure Segment)) ν = 0 := by
  obtain ⟨ν, hν, _⟩ := exists_wasserstein_barycenter_of_compact lo 0 μ
  exact ⟨ν, hν, by simp [wassersteinBarycenterObjective]⟩

private def emptyTargets : Fin 0 → ProbabilityMeasure Segment := Fin.elim0

-- The initial state supplies a law even when the target family itself is empty.
example : ∃ ν : Measure Segment,
    IsWassersteinBarycenter lo (fun _ : Fin 0 ↦ 0)
      (fun i ↦ (emptyTargets i : Measure Segment)) ν ∧
      wassersteinBarycenterObjective (fun _ : Fin 0 ↦ 0)
        (fun i ↦ (emptyTargets i : Measure Segment)) ν = 0 := by
  obtain ⟨ν, hν, _⟩ := exists_wasserstein_barycenter_of_compact lo
    (fun _ : Fin 0 ↦ 0) emptyTargets
  exact ⟨ν, hν, by simp [wassersteinBarycenterObjective]⟩

private def scaledWeights (b : Bool) : ℝ≥0 := if b then 1 else 3
private lemma scaled_objective (ρ : WP) :
    (∑ i : Bool, (scaledWeights i : ℝ) * dist ρ (targets i) ^ 2) = 4 * Q ρ := by
  simp [scaledWeights, targets, Q]
  ring

-- Positive total weight four checks the unnormalized convention beyond the zero-weight case.
example : ∃ ν : WP,
    (∑ i : Bool, (scaledWeights i : ℝ) * dist ν (targets i) ^ 2) = 3 ∧
      ∀ ρ : WP, (∑ i : Bool, (scaledWeights i : ℝ) * dist ν (targets i) ^ 2) ≤
        ∑ i : Bool, (scaledWeights i : ℝ) * dist ρ (targets i) ^ 2 := by
  obtain ⟨ν, hν⟩ := exists_wasserstein_metric_barycenter_of_compact lo scaledWeights targets
  refine ⟨ν, ?_, hν⟩
  have hm := hν (atom mid)
  rw [scaled_objective, scaled_objective, Q_mid] at hm
  rw [scaled_objective]
  nlinarith [Q_lower ν]

end OptimizationDynamicsTest.WassersteinBarycenter
