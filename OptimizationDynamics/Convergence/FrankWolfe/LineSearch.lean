/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FrankWolfe/LineSearch.lean and
PaperLib/Optimization/FirstOrder/ConditionalGradient.lean, formal-papers commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026a], [paperlib2026z]).
Changes: actual constructed line-search paths, shared local models and scalar
telescopes, ordinary compact minima and the existing VI gap certificate.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe.LineSearch
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.VI.Gap
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth
import OptimizationDynamics.Sequences.ConditionalGradient

/-! # Actual exact-line-search objective and VI gap rates -/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- Actual line-search objective values decrease and converge to a real level under
compact-domain continuity. This differs from [paperlib2026a] by constructing the
whole path and the compact lower bound, and deriving the objective limit without
assuming objective convexity, differentiability or a supplied trajectory. -/
@[main_result, cite paperlib2026a (relation := adapted),
  convergence (problem := general) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Monotone convergence of actual line-search objective levels under continuity")]
theorem frankWolfeLineSearch_objective_monotone_limit (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hcont : ContinuousOn f C) (D : E → StrongDual ℝ E) (x₀ : C) :
    Antitone (fun n ↦ f (frankWolfeLineSearch hC hne hconv hcont D x₀ n)) ∧
      ∃ v : ℝ, Tendsto (fun n ↦ f (frankWolfeLineSearch hC hne hconv hcont D x₀ n))
        atTop (𝓝 v) := by
  let x := frankWolfeLineSearch hC hne hconv hcont D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeLineSearchStep hC hne hconv hcont D) x₀ x :=
    frankWolfeLineSearch_isIteration hC hne hconv hcont D x₀
  have hanti : Antitone (fun n ↦ f (x n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hIt.succ]
    exact frankWolfeLineSearchStep_objective_le_self hC hne hconv hcont D (x n)
  obtain ⟨z, _, hmin⟩ := hC.exists_isMinOn hne hcont
  have hb : BddBelow (range (fun n ↦ f (x n))) :=
    ⟨f z, by rintro _ ⟨n, rfl⟩; exact hmin (x n).2⟩
  exact ⟨hanti, ⟨⨅ n, f (x n), tendsto_atTop_ciInf hanti hb⟩⟩

/-- Actual exact line search has objective error at most `2 L diam(C)^2/(n+2)`
for every feasible comparator and `n≥1`. This differs from [paperlib2026z] by
deriving the canonical recurrence for the constructed exact-line-search path of
[paperlib2026a], using comparison with every canonical segment competitor. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual exact-line-search objective error at most 2 L diam(C)^2/(n+2)")]
theorem frankWolfeLineSearch_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C)
    (x₀ : C) {z : E} (hz : z ∈ C) {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfeLineSearch hC hne hf.1 hcont D x₀ n) - f z ≤
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2) := by
  let x := frankWolfeLineSearch hC hne hf.1 hcont D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeLineSearchStep hC hne hf.1 hcont D) x₀ x :=
    frankWolfeLineSearch_isIteration hC hne hf.1 hcont D x₀
  refine canonical_quadratic_recurrence_rate (u := fun k ↦ f (x k) - f z)
    (A := (L : ℝ) * Metric.diam C ^ 2) (by positivity) (fun k ↦ ?_) hn
  have hη : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 :=
    ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
  change f (x (k + 1)) - f z ≤ (1 - frankWolfeStepSize k) * (f (x k) - f z) + _
  rw [hIt.succ]
  exact (sub_le_sub_right
    (frankWolfeLineSearchStep_objective_le hC hne hf.1 hcont D (x k) hη) (f z)).trans
      (frankWolfeStep_sub_objective_le hC hne hf hF hLip (x k).2 hz hη)

/-- An actual line-search iterate in `[K,2K]` has VI gap at most
`9 L diam(C)^2/(2(K+1))`. This differs from [paperlib2026z] by constructing the
path through the exact segment minima of [paperlib2026a] and constructing the
objective minimum used by the shared scalar telescope. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "Actual exact-line-search VI gap at most 9 L diam(C)^2/(2(K+1)) in [K,2K]")]
theorem frankWolfeLineSearch_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C)
    (x₀ : C) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      GapLE D C (frankWolfeLineSearch hC hne hf.1 hcont D x₀ k)
        (9 * ((L : ℝ) * Metric.diam C ^ 2) / (2 * ((K : ℝ) + 1))) := by
  let x := frankWolfeLineSearch hC hne hf.1 hcont D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeLineSearchStep hC hne hf.1 hcont D) x₀ x :=
    frankWolfeLineSearch_isIteration hC hne hf.1 hcont D x₀
  let A := (L : ℝ) * Metric.diam C ^ 2
  let g (k : ℕ) := D (x k) ((x k : E) - frankWolfeAtom hC hne (D (x k)))
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hcont
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      (2 / ((k : ℝ) + 2)) * g k + A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 := by
    have hη : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 :=
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
    have hh := (frankWolfeLineSearchStep_objective_le hC hne hf.1 hcont D (x k) hη).trans
      (frankWolfeStep_objective_le_diam hC hne hf.1 hF hLip (x k).2 hη)
    change f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2
    rw [hIt.succ]
    change f (frankWolfeLineSearchStep hC hne hf.1 hcont D (x k)) ≤
      f (x k) - frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2 at hh
    linarith
  obtain ⟨k, hk, hg⟩ := canonical_quadratic_recurrence_gap_certificate
    (u := fun k ↦ f (x k) - f z) (g := g) (A := A) (by positivity)
    (fun k ↦ sub_nonneg.mpr (hmin (x k).2))
    (fun k ↦ frankWolfeAtom_objective_gap_le hC hne hf (x k).2 hz (hF _ (x k).2)) hstep hK
  exact ⟨k, hk, (frankWolfeAtom_gap_le hC hne (x k)).mono_bound hg⟩

/-- Actual exact line search converges in objective value to a constructed minimum.
This differs from [paperlib2026z] by using the constructed segment-minimizing path
of [paperlib2026a] and deriving the limit from its proved objective envelope. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual exact-line-search objectives converge to a constructed minimum")]
theorem frankWolfeLineSearch_exists_minimum_tendsto (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C) (x₀ : C) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun n ↦ f (frankWolfeLineSearch hC hne hf.1 hcont D x₀ n)) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hcont
  refine ⟨z, hz, hmin, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((L : ℝ) * Metric.diam C ^ 2))).comp
        (tendsto_add_atTop_nat 2)
  have hgap : Tendsto
      (fun n ↦ f (frankWolfeLineSearch hC hne hf.1 hcont D x₀ n) - f z) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (frankWolfeLineSearch hC hne hf.1 hcont D x₀ n).2)) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact frankWolfeLineSearch_objective_le hC hne hf hcont hF hLip x₀ hz hn
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

end OptimizationDynamics
