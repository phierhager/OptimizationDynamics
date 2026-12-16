/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: shared approximate minima, constructed scheduled trajectories and oracle
families, derived smooth models, ordinary compact minima and the existing VI gap.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe.InexactSmooth
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Sequences.ConditionalGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Tactic.Positivity.Finset
public import OptimizationDynamics.VI.Gap
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth

/-! # Objective and true VI gap rates for actual inexact Frank–Wolfe paths -/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- Every feasible approximate-oracle map with the prescribed decaying tolerance
generates an actual path with objective error at most `2 A (1+δ)/(n+2)`, where
`A = L diam(C)^2`. This differs from [paperlib2026z] by constructing the path,
deriving its smooth model and using the shared approximate-minimum interface.
No initial objective bound, minimum, input trajectory or curvature predicate is needed. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual inexact-oracle objective error at most 2 L diam(C)^2 (1+δ)/(n+2)")]
theorem frankWolfeInexact_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (a : ℕ → C → C)
    (ha : ∀ n (x : C), IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E))
    (x₀ : C) {z : E} (hz : z ∈ C) {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfeInexact hf.1 a x₀ n) - f z ≤
      2 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / ((n : ℝ) + 2) := by
  let x := frankWolfeInexact hf.1 a x₀
  have hIt : IsIteration (frankWolfeInexactStep hf.1 a) x₀ x :=
    frankWolfeInexact_isIteration hf.1 a x₀
  refine canonical_quadratic_recurrence_rate (u := fun k ↦ f (x k) - f z)
    (A := ((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) (by positivity) (fun k ↦ ?_) hn
  change f (x (k + 1)) - f z ≤ (1 - frankWolfeStepSize k) * (f (x k) - f z) + _
  rw [hIt.succ]
  exact frankWolfeInexactStep_sub_objective_le hC hne hf hF hLip δ a k (x k) (ha k _) hz

/-- A true VI gap certificate holds at an actual inexact-oracle iterate in `[K,2K]`.
This differs from [paperlib2026z] by constructing the scheduled path and objective
minimum, and returning the shared `GapLE` certificate for the true linearization,
rather than a gap defined by the approximate oracle point. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "True VI gap at most 9 L diam(C)^2 (1+δ)/(2(K+1)) for an actual inexact iterate")]
theorem frankWolfeInexact_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (a : ℕ → C → C)
    (ha : ∀ n (x : C), IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E))
    (x₀ : C) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), GapLE D C (frankWolfeInexact hf.1 a x₀ k)
      (9 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / (2 * ((K : ℝ) + 1))) := by
  let x := frankWolfeInexact hf.1 a x₀
  have hIt : IsIteration (frankWolfeInexactStep hf.1 a) x₀ x :=
    frankWolfeInexact_isIteration hf.1 a x₀
  let A := ((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))
  let g (k : ℕ) := D (x k) ((x k : E) - frankWolfeAtom hC hne (D (x k)))
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      (2 / ((k : ℝ) + 2)) * g k + A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 := by
    have hh := frankWolfeInexactStep_objective_le hC hne hf.1 hF hLip δ a k (x k) (ha k _)
    change f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2
    rw [hIt.succ]
    change f (frankWolfeInexactStep hf.1 a k (x k)) ≤
      f (x k) - frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2 at hh
    linarith
  obtain ⟨k, hk, hg⟩ := canonical_quadratic_recurrence_gap_certificate
    (u := fun k ↦ f (x k) - f z) (g := g) (A := A) (by positivity)
    (fun k ↦ sub_nonneg.mpr (hmin (x k).2))
    (fun k ↦ frankWolfeAtom_objective_gap_le hC hne hf (x k).2 hz (hF _ (x k).2)) hstep hK
  exact ⟨k, hk, (frankWolfeAtom_gap_le hC hne (x k)).mono_bound hg⟩

/-- Actual inexact-oracle objective values tend to a compact-domain minimum.
This differs from [paperlib2026z] by constructing both the minimum and the path,
and deriving the limit from the proved objective envelope. Zero smoothness and
zero oracle error are included in the same theorem. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual inexact-oracle objective values converge to a constructed minimum")]
theorem frankWolfeInexact_exists_minimum_tendsto (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (a : ℕ → C → C)
    (ha : ∀ n (x : C), IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E))
    (x₀ : C) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun n ↦ f (frankWolfeInexact hf.1 a x₀ n)) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  refine ⟨z, hz, hmin, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦
      2 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / ((n : ℝ) + 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat
        (2 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))))).comp
        (tendsto_add_atTop_nat 2)
  have hgap : Tendsto (fun n ↦ f (frankWolfeInexact hf.1 a x₀ n) - f z)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (frankWolfeInexact hf.1 a x₀ n).2)) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact frankWolfeInexact_objective_le hC hne hf hF hLip δ a ha x₀ hz hn
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

/-- Original compact convex calculus data construct an oracle family and actual
path with all three guarantees. This differs from [paperlib2026z] by deriving the
oracle, trajectory and minimum rather than assuming their existence or quality.
The generic results above also apply to genuinely inexact user-supplied oracle maps. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Constructed oracle and actual path with objective, true-gap and minimizing limits")]
theorem frankWolfeInexactOracle_rates (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (x₀ : C) :
    let a := frankWolfeInexactOracle hC hne D (frankWolfeInexactTolerance C L δ)
      (frankWolfeInexactTolerance_nonneg C L δ)
    let x := frankWolfeInexact hf.1 a x₀
    (∀ z ∈ C, ∀ n : ℕ, 1 ≤ n → f (x n) - f z ≤
      2 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / ((n : ℝ) + 2)) ∧
    (∀ K : ℕ, 1 ≤ K → ∃ k ∈ Finset.Icc K (2 * K), GapLE D C (x k)
      (9 * (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / (2 * ((K : ℝ) + 1)))) ∧
    ∃ z ∈ C, IsMinOn f C z ∧ Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f z)) := by
  dsimp only
  let a := frankWolfeInexactOracle hC hne D (frankWolfeInexactTolerance C L δ)
    (frankWolfeInexactTolerance_nonneg C L δ)
  have ha (n : ℕ) (x : C) :
      IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E) :=
    frankWolfeInexactOracle_isApproxMinOn hC hne D _ _ n x
  exact ⟨fun _ hz _ hn ↦ frankWolfeInexact_objective_le hC hne hf hF hLip δ a ha x₀ hz hn,
    fun _ hK ↦ frankWolfeInexact_exists_gap_le hC hne hf hF hLip δ a ha x₀ hK,
    frankWolfeInexact_exists_minimum_tendsto hC hne hf hF hLip δ a ha x₀⟩

end OptimizationDynamics
