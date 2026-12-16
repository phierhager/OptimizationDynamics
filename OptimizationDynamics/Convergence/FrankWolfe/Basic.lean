/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: actual recursively constructed trajectories and compact linear minima, the
shared smoothness theorem and VI gap certificate, and an attained objective minimum.
-/

module

public import OptimizationDynamics.VI.Gap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OptimizationDynamics.Dynamics.FrankWolfe
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth
import OptimizationDynamics.Sequences.ConditionalGradient

/-! # Primal and VI gap rates for the actual canonical Frank–Wolfe path -/

@[expose] public section

open Set
open Filter Topology
open scoped BigOperators

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- The actual canonical path has objective error at most `2 L diam(C)^2/(n+2)`
against every feasible comparator for `n ≥ 1`. This differs from [paperlib2026z]
by constructing every linear minimum and iterate, and deriving the quadratic model
from the shared Lipschitz-derivative theorem rather than assuming curvature or a path.
The ambient real normed space need not be complete or finite dimensional; `L = 0` is allowed. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Objective error at most 2 L diam(C)^2/(n+2) for the actual canonical path")]
theorem frankWolfe_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ z : E} (hx₀ : x₀ ∈ C) (hz : z ∈ C)
    {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfe hC hne D x₀ n) - f z ≤
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2) := by
  refine canonical_quadratic_recurrence_rate
    (u := fun k ↦ f (frankWolfe hC hne D x₀ k) - f z)
    (A := (L : ℝ) * Metric.diam C ^ 2) (by positivity) (fun k ↦ ?_) hn
  simpa only [frankWolfe_succ, frankWolfeStepSize] using
    frankWolfeStep_sub_objective_le hC hne hf hF hLip
      (frankWolfe_mem hC hne hf.1 D hx₀ k) hz
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩

/-- Some actual iterate between `K` and `2K` has VI gap at most
`9 L diam(C)^2/(2(K+1))`. This differs from [paperlib2026z] by constructing the
objective minimum from compactness and continuity, using the actual canonical path,
and returning the existing `GapLE` certificate. No minimizer, oracle, scalar supremum,
curvature predicate, or trajectory is supplied. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "VI gap at most 9 L diam(C)^2/(2(K+1)) at an actual iterate in [K,2K]")]
theorem frankWolfe_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ : E} (hx₀ : x₀ ∈ C)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), GapLE D C (frankWolfe hC hne D x₀ k)
      (9 * ((L : ℝ) * Metric.diam C ^ 2) / (2 * ((K : ℝ) + 1))) := by
  let x := frankWolfe hC hne D x₀
  let A := (L : ℝ) * Metric.diam C ^ 2
  let g (k : ℕ) := D (x k) (x k - frankWolfeAtom hC hne (D (x k)))
  have hx (k : ℕ) : x k ∈ C := frankWolfe_mem hC hne hf.1 D hx₀ k
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤
      (f (x k) - f z) - (2 / ((k : ℝ) + 2)) * g k +
        A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 := by
    have hh := frankWolfeStep_objective_le_diam hC hne hf.1 hF hLip (hx k)
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
    change f (x (k + 1)) ≤ f (x k) - (2 / ((k : ℝ) + 2)) * g k +
      A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 at hh
    linarith
  obtain ⟨k, hk, hg⟩ := canonical_quadratic_recurrence_gap_certificate
    (u := fun k ↦ f (x k) - f z) (g := g) (A := A) (by positivity)
    (fun k ↦ sub_nonneg.mpr (hmin (hx k)))
    (fun k ↦ frankWolfeAtom_objective_gap_le hC hne hf (hx k) hz (hF _ (hx k))) hstep hK
  exact ⟨k, hk, (frankWolfeAtom_gap_le hC hne (x k)).mono_bound hg⟩

/-- Compactness constructs a minimum and the actual canonical objective values converge
to it. This differs from [paperlib2026z] by constructing the minimum and deriving the
limit from the proved actual-path rate, without an assumed optimizing trajectory. -/
@[main_result, cite paperlib2026z (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Actual objective values converge to a constructed compact-domain minimum")]
theorem frankWolfe_exists_minimum_tendsto (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun n ↦ f (frankWolfe hC hne D x₀ n)) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  refine ⟨z, hz, hmin, ?_⟩
  have hr : Tendsto (fun n : ℕ ↦
      2 * ((L : ℝ) * Metric.diam C ^ 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((L : ℝ) * Metric.diam C ^ 2))).comp
        (tendsto_add_atTop_nat 2)
  have hgap : Tendsto (fun n ↦ f (frankWolfe hC hne D x₀ n) - f z) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      sub_nonneg.mpr (hmin (frankWolfe_mem hC hne hf.1 D hx₀ n))) ?_ hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact frankWolfe_objective_le hC hne hf hF hLip hx₀ hz hn
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

end OptimizationDynamics
