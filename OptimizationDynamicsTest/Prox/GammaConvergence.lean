/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.GammaConvergence

/-!
# Regression tests for Dal Maso Γ-convergence

Exercises `SeqGammaConverges`, `IsEquicoercive`, `gamma_convergence_fundamental`,
`gamma_convergence_unique_minimizer_tendsto`, and `gamma_convergence_min_add_continuous` on concrete
real sequences.
-/

open OptimizationDynamics.ConvexAnalysis Filter Metric Set Topology

section GammaConvergenceTests

/-- Concrete shifted quadratic sequence `F n x = ((x - 1/(n+1))^2 : EReal)` Γ-converges to
`F₀ x = (x^2 : EReal)`, is equicoercive, and its exact minimizers converge to `0`. -/
example :
    let F : ℕ → ℝ → EReal := fun n x ↦ (((x - 1 / ((n : ℝ) + 1)) ^ 2 : ℝ) : EReal)
    let F₀ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    SeqGammaConverges F F₀ ∧
    IsEquicoercive F ∧
    Tendsto (fun n ↦ ⨅ x : ℝ, F n x) atTop (𝓝 (⨅ x : ℝ, F₀ x)) ∧
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  intro F F₀
  have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hGamma : SeqGammaConverges F F₀ := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · have ht : Tendsto (fun n : ℕ ↦ (u n - 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (x ^ 2)) := by
        simpa using (hu.sub hshift).pow 2
      have hct : Tendsto (fun n : ℕ ↦ F n (u n)) atTop (𝓝 (F₀ x)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp ht
      exact hct.liminf_eq.symm.le
    · have ht : Tendsto (fun n : ℕ ↦ (x - 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (x ^ 2)) := by
        simpa using (tendsto_const_nhds.sub hshift).pow 2
      have hct : Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (F₀ x)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp ht
      exact hct.limsup_eq.le
  have hco : IsEquicoercive F := by
    intro t
    let R : ℝ := Real.sqrt (max t 0) + 1
    refine ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun n x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hsq : (x - 1 / ((n : ℝ) + 1)) ^ 2 ≤ max t 0 :=
      (EReal.coe_le_coe_iff.mp hx).trans (le_max_left t 0)
    have habs : |x - 1 / ((n : ℝ) + 1)| ≤ Real.sqrt (max t 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hinv : |1 / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc |x| = |(x - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)| := by ring_nf
      _ ≤ |x - 1 / ((n : ℝ) + 1)| + |1 / ((n : ℝ) + 1)| := abs_add_le _ _
      _ ≤ R := by linarith
  have hinf : Tendsto (fun n ↦ ⨅ x : ℝ, F n x) atTop (𝓝 (⨅ x : ℝ, F₀ x)) :=
    gamma_convergence_inf_tendsto hGamma hco
  have hmin : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    gamma_convergence_unique_minimizer_tendsto hGamma hco (x₀ := 0)
      (by simp [F₀])
      (fun y hy ↦ by
        have hle : y ^ 2 ≤ (0 : ℝ) ^ 2 := EReal.coe_le_coe_iff.mp (hy 0)
        nlinarith [sq_nonneg y])
      (fun _ ↦ le_refl 0)
      tendsto_const_nhds
      (fun n z ↦ by
        simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          EReal.coe_zero, add_zero, EReal.coe_nonneg]
        exact sq_nonneg _)
  exact ⟨hGamma, hco, hinf, hmin⟩

end GammaConvergenceTests
