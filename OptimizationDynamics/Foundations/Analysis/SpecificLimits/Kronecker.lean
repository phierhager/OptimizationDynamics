/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Kronecker's lemma for arithmetic averages

Convergence of the ordered partial sums of `d k / (k + 1)` implies that the
arithmetic averages of `d` tend to zero. The weighted series need not converge
absolutely. Summation by parts and the native Cesàro theorem give the result.
-/

@[expose] public section

open Filter Finset Topology

namespace Filter.Tendsto

/-- **Kronecker's lemma for arithmetic averages.** Ordered weighted partial-sum
convergence suffices; absolute summability of the weighted terms is unnecessary. -/
@[folklore]
theorem kronecker_average_convergence {d : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n ↦ ∑ k ∈ range n, d k / (k + 1 : ℕ)) atTop (𝓝 l)) :
    Tendsto (fun n ↦ (∑ k ∈ range n, d k) / (n : ℝ)) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ range n, d k / (k + 1 : ℕ)
  have hs (n : ℕ) : S (n + 1) = S n + d n / (n + 1 : ℕ) := sum_range_succ _ n
  have hsum (n : ℕ) : (∑ k ∈ range n, d k) = (n : ℝ) * S n - ∑ j ∈ range n, S j := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, hs, ih]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
  have hS : Tendsto S atTop (𝓝 l) := h
  have hc : Tendsto (fun n ↦ S n - (n : ℝ)⁻¹ * ∑ j ∈ range n, S j) atTop (𝓝 0) := by
    simpa using hS.sub hS.cesaro
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hsum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Filter.Tendsto
