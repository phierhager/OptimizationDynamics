/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.SpecificLimits.Kronecker
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum

/-! # Ordered weighted convergence without absolute summability -/

noncomputable section

open Filter Finset Topology

namespace OptimizationDynamicsTest.KroneckerStrongLaw

private lemma alternating_weighted_limit : ∃ l : ℝ,
    Tendsto (fun n ↦ ∑ k ∈ range n, (-1 : ℝ) ^ k / (k + 1 : ℕ)) atTop (𝓝 l) := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℕ)
  have hm : Antitone f := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hz : Tendsto f atTop (𝓝 0) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨l, hl⟩ := hm.tendsto_alternating_series_of_tendsto_zero hz
  exact ⟨l, by simpa only [f, div_eq_mul_inv, one_mul] using hl⟩

-- Kronecker's input genuinely permits conditional ordered series convergence.
example : ¬Summable (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n / (n + 1 : ℕ)‖) := by
  intro h
  have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℕ)) := by
    convert h using 1
    funext n
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (Nat.cast_nonneg (n + 1))]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hs)

example : Tendsto (fun n ↦ (∑ k ∈ range n, (-1 : ℝ) ^ k) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := alternating_weighted_limit
  exact hl.kronecker_average_convergence

end OptimizationDynamicsTest.KroneckerStrongLaw
