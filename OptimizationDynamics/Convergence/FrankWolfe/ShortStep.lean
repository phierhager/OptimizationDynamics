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
Changes: actual constructed short-step paths, shared continuous-dual local models
and scalar telescopes, compact minimum construction, and the existing VI gap certificate.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.FrankWolfe.ShortStep
public import OptimizationDynamics.VI.Gap
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Dynamics.FrankWolfe.ShortStepSmooth
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth
import OptimizationDynamics.Sequences.ConditionalGradient

/-! # Actual short-step objective convergence and VI gap certificates -/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- Actual short-step objective values decrease and converge to a real level, including
the stationary zero-smoothness case. This differs from [paperlib2026a] by constructing
the whole path and a compact objective lower bound from the shared derivative inputs,
and deriving the objective limit for possibly nonconvex objectives. -/
@[main_result, cite paperlib2026a (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Monotone convergence of actual short-step objective levels, including L=0")]
theorem frankWolfeShortStepIterate_objective_monotone_limit (hC : IsCompact C)
    (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C) (x₀ : C) :
    Antitone (fun n ↦ f (frankWolfeShortStepIterate hC hne hconv L D x₀ n)) ∧
      ∃ v : ℝ, Tendsto (fun n ↦ f (frankWolfeShortStepIterate hC hne hconv L D x₀ n))
        atTop (𝓝 v) := by
  let x := frankWolfeShortStepIterate hC hne hconv L D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeShortStep hC hne hconv L D) x₀ x :=
    frankWolfeShortStepIterate_isIteration hC hne hconv L D x₀
  have hanti : Antitone (fun n ↦ f (x n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hIt.succ]
    exact frankWolfeShortStep_objective_le_self hC hne hconv hF hLip (x n)
  obtain ⟨z, _, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hb : BddBelow (range (fun n ↦ f (x n))) :=
    ⟨f z, by rintro _ ⟨n, rfl⟩; exact hmin (x n).2⟩
  exact ⟨hanti, ⟨⨅ n, f (x n), tendsto_atTop_ciInf hanti hb⟩⟩

/-- Positive-smoothness actual short steps have objective error at most
`2 L diam(C)^2/(n+2)` for every feasible comparator and `n≥1`. This differs from
[paperlib2026z] by deriving its scalar recurrence for the constructed short-step
path of [paperlib2026a], using its proved local-model minimization. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual positive-smoothness short-step objective error at most 2 L diam(C)^2/(n+2)")]
theorem frankWolfeShortStepIterate_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (hL : 0 < (L : ℝ)) (x₀ : C)
    {z : E} (hz : z ∈ C) {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfeShortStepIterate hC hne hf.1 L D x₀ n) - f z ≤
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2) := by
  let x := frankWolfeShortStepIterate hC hne hf.1 L D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeShortStep hC hne hf.1 L D) x₀ x :=
    frankWolfeShortStepIterate_isIteration hC hne hf.1 L D x₀
  let A := (L : ℝ) * Metric.diam C ^ 2
  refine canonical_quadratic_recurrence_rate (u := fun k ↦ f (x k) - f z)
    (A := A) (by positivity) (fun k ↦ ?_) hn
  have hη : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 :=
    ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
  have hh := frankWolfeShortStep_objective_le_diam hC hne hf.1 hF hLip hL (x k) hη
  have hg := frankWolfeAtom_objective_gap_le hC hne hf (x k).2 hz (hF _ (x k).2)
  have hm := mul_le_mul_of_nonneg_left hg hη.1
  change f (x (k + 1)) - f z ≤ (1 - frankWolfeStepSize k) * (f (x k) - f z) +
    A / 2 * frankWolfeStepSize k ^ 2
  rw [hIt.succ]
  linarith

/-- An actual positive-smoothness short-step iterate in `[K,2K]` has VI gap at most
`9 L diam(C)^2/(2(K+1))`. This differs from [paperlib2026z] by constructing the
short-step path of [paperlib2026a], deriving its model comparisons from calculus,
and constructing the minimum used by the scalar gap telescope. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "Actual positive-smoothness short-step VI gap at most 9 L diam(C)^2/(2(K+1))")]
theorem frankWolfeShortStepIterate_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (hL : 0 < (L : ℝ)) (x₀ : C) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      GapLE D C (frankWolfeShortStepIterate hC hne hf.1 L D x₀ k)
        (9 * ((L : ℝ) * Metric.diam C ^ 2) / (2 * ((K : ℝ) + 1))) := by
  let x := frankWolfeShortStepIterate hC hne hf.1 L D x₀
  have hIt : IsIteration (fun _ ↦ frankWolfeShortStep hC hne hf.1 L D) x₀ x :=
    frankWolfeShortStepIterate_isIteration hC hne hf.1 L D x₀
  let A := (L : ℝ) * Metric.diam C ^ 2
  let g (k : ℕ) := D (x k) ((x k : E) - frankWolfeAtom hC hne (D (x k)))
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      (2 / ((k : ℝ) + 2)) * g k + A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 := by
    have hη : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 :=
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
    have hh := frankWolfeShortStep_objective_le_diam hC hne hf.1 hF hLip hL (x k) hη
    change f (x (k + 1)) - f z ≤ (f (x k) - f z) -
      frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2
    rw [hIt.succ]
    change f (frankWolfeShortStep hC hne hf.1 L D (x k)) ≤
      f (x k) - frankWolfeStepSize k * g k + A / 2 * frankWolfeStepSize k ^ 2 at hh
    linarith
  obtain ⟨k, hk, hg⟩ := canonical_quadratic_recurrence_gap_certificate
    (u := fun k ↦ f (x k) - f z) (g := g) (A := A) (by positivity)
    (fun k ↦ sub_nonneg.mpr (hmin (x k).2))
    (fun k ↦ frankWolfeAtom_objective_gap_le hC hne hf (x k).2 hz (hF _ (x k).2)) hstep hK
  exact ⟨k, hk, (frankWolfeAtom_gap_le hC hne (x k)).mono_bound hg⟩

/-- Actual positive-smoothness short steps converge in objective value to a constructed
minimum. This differs from [paperlib2026z] by deriving the limit for the actual
short-step path of [paperlib2026a] from its proved objective envelope. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual positive-smoothness short-step objectives converge to a constructed minimum")]
theorem frankWolfeShortStepIterate_exists_minimum_tendsto (hC : IsCompact C)
    (hne : C.Nonempty) (hf : ConvexOn ℝ C f)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C)
    (hL : 0 < (L : ℝ)) (x₀ : C) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun n ↦ f (frankWolfeShortStepIterate hC hne hf.1 L D x₀ n))
        atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  refine ⟨z, hz, hmin, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((L : ℝ) * Metric.diam C ^ 2))).comp
        (tendsto_add_atTop_nat 2)
  have hgap : Tendsto
      (fun n ↦ f (frankWolfeShortStepIterate hC hne hf.1 L D x₀ n) - f z)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (frankWolfeShortStepIterate hC hne hf.1 L D x₀ n).2)) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact frankWolfeShortStepIterate_objective_le hC hne hf hF hLip hL x₀ hz hn
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

end OptimizationDynamics
