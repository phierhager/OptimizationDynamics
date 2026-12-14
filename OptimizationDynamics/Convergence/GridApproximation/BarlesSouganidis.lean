/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.GridApproximation.HalfRelaxedLimit
public import OptimizationDynamics.Dynamics.GridApproximation.MonotoneScheme
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.PDE.Viscosity.GridStability

/-!
# The half-relaxed-limit argument for monotone schemes

For first-order equations on a time–space strip, monotonicity and
consistency give the viscosity inequalities for the half-relaxed limits.
Comparison and the relevant boundary data then give uniform convergence
on the grid nodes. See [barlessouganidis1991].
-/

public section

namespace OptimizationDynamics.GridApproximation

open Set Filter Topology PDE.Viscosity

/-- First-order, time-marching form of the Barles–Souganidis convergence theorem.
The scheme is stable, order-preserving and consistent at the tested points.
The comparison hypothesis applies to the actual upper and lower half-relaxed
limits, so an application can supply its own consistency of boundary data.
The limit is a viscosity solution and the grid error vanishes uniformly on the
given horizon. See [barlessouganidis1991]. -/
@[main_result, cite barlessouganidis1991 "Theorem 2.1, convergence of monotone schemes"
    (relation := specializes),
  convergence (problem := general) (algorithm := monotoneFiniteDifference) (mode := flowTracking)]
theorem barlesSouganidis_uniform_grid_convergence
    {a b T : ℝ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {h : ℕ → ℝ}
    {V : ℕ → ℕ → ℕ → ℝ} {H : ℝ → ℝ → ℝ → ℝ} {step : ℕ → (ℕ → ℝ) → ℕ → ℝ}
    (hg : IsRefiningGrid a b N q h) (hV : IsStable N h T V)
    (hm : IsMonotoneStep N step) (hc : IsConsistentOn H (Ioc 0 T) (Ico a b) N q h step)
    (hstep : ∀ j n k, k ≤ N j → V j (n + 1) k = step j (V j n) k)
    (hcomp : IsStripSubsolution H T a b (relaxedUpper N q h T V) →
      IsStripSupersolution H T a b (relaxedLower N q h T V) →
      ∀ z ∈ strip T a b, relaxedUpper N q h T V z.1 z.2 ≤ relaxedLower N q h T V z.1 z.2) :
    IsStripSolution H T a b (relaxedUpper N q h T V) ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ relaxedUpper N q h T V z.1 z.2) (strip T a b) ∧
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j →
      |V j n k - relaxedUpper N q h T V (n * h j) (q j k)| < ε := by
  have hsub := upperHalfRelaxedLimit_isSubsolution hg hV hm hc hstep
  have hsuper := lowerHalfRelaxedLimit_isSupersolution hg hV hm hc hstep
  have horder := hcomp hsub hsuper
  refine ⟨⟨hsub, ?_⟩, tendstoUniformlyOn_grid_of_relaxed_comparison hg hV horder⟩
  obtain ⟨R, hR⟩ := hV
  have heq : ∀ z ∈ strip T a b,
      relaxedUpper N q h T V z.1 z.2 = relaxedLower N q h T V z.1 z.2 :=
    fun z hz ↦ le_antisymm (horder z hz) (relaxedLower_le_relaxedUpper hg hR hz.1 hz.2)
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  have hz : (t, x) ∈ strip T a b := ⟨⟨ht.1.le, ht.2⟩, ⟨hx.1, hx.2.le⟩⟩
  rw [heq (t, x) hz]
  apply hsuper φ φt φx t x ht hx hφt hφx hφtc hφxc
  intro z hz'
  change relaxedLower N q h T V t x - φ t x ≤ relaxedLower N q h T V z.1 z.2 - φ z.1 z.2
  rw [← heq (t, x) hz, ← heq z hz']
  exact hmin hz'

end OptimizationDynamics.GridApproximation
