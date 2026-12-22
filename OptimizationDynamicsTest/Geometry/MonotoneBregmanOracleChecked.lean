/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Interpolation.Monotone
import OptimizationDynamics.Complexity.Interpolation.Bregman
import OptimizationDynamics.Complexity.ResistingOracle

/-!
# Verification tests for Section 9.10–9.12

Tests `Monotone` (`9.10`), `Bregman` (`9.11`), and `ResistingOracle` (`9.12`) with concrete
non-vacuous witnesses plus `#print axioms` on all 12 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.MonotoneBregmanOracleChecked

open Set
open OptimizationDynamics
open OptimizationDynamics.OperatorInterpolation
open OptimizationDynamics.BregmanInterpolation
open OptimizationDynamics.ResistingOracle
open scoped InnerProductSpace

/-! ### `9.10`: monotone & cocoercive interpolation witnesses on `ℝ` -/

example : ∃ T : ℝ → ℝ, (∀ p q : ℝ, 1 * ‖T p - T q‖ ^ 2 ≤ ⟪T p - T q, p - q⟫_ℝ) ∧
    T 0 = 0 ∧ T 2 = 1 := by
  have hco : ∀ i j : Fin 2,
      1 * ‖(![0, (1 : ℝ)] i) - (![0, 1] j)‖ ^ 2 ≤
        ⟪(![0, (1 : ℝ)] i) - (![0, 1] j), (![0, (2 : ℝ)] i) - (![0, 2] j)⟫_ℝ := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨T, hT, hmem⟩ :=
    (cocoercive_operator_interpolation_iff (H := ℝ) one_pos ![0, 2] ![0, 1]).1.mpr hco
  exact ⟨T, hT, hmem 0, hmem 1⟩

/-! ### `9.11`: Bregman `Ω(1/(k+1))` tightness witness -/

example : ∃ (fk : ℝ → ℝ) (xk : ℕ → ℝ),
    IsRelativelySmoothOn (fun u ↦ u ^ 2 / 2) fk 1 univ ∧
    ConvexOn ℝ univ fk ∧
    (1 : ℝ) * bregmanDivergence (fun u : ℝ ↦ u ^ 2 / 2) 0 1 / (16 * (2 : ℝ)) ≤
      fk (xk 1) - fk 0 := by
  let ψE : BregmanRegularizerOn ℝ univ univ :=
    { potential := fun a ↦ a ^ 2 / 2
      gradient := fun a ↦ innerSL ℝ a
      divergence_nonneg' := fun a _ b _ ↦ by
        simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
        nlinarith [sq_nonneg (a - b)] }
  let fk : ℝ → ℝ := fun u ↦ ((1 : ℝ) / (2 * ((1 : ℕ) + 1 : ℝ))) * u ^ 2
  let xk : ℕ → ℝ := fun j ↦ (1 - 1 / ((1 : ℕ) + 1 : ℝ)) ^ j * (1 : ℝ)
  have h := (bregman_gradient_tight_rate_and_lower_bound ψE one_pos
    (f := fun _ ↦ 0) (x := fun _ ↦ 0) (g := fun _ ↦ 0)
    (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)).2.2 1 1 one_pos
  refine ⟨fk, xk, h.1, h.2.1, ?_⟩
  have h4 := h.2.2.2
  norm_num only [Nat.cast_one] at h4 ⊢
  exact h4

/-! ### `9.12`: unrestricted resisting-oracle lower bound on `EuclideanSpace ℝ (Fin 5)` -/

example (A : DeterministicFirstOrderMethod (EuclideanSpace ℝ (Fin 5)) 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 5) → ℝ) (g : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
      (xstar : EuclideanSpace ℝ (Fin 5)),
      ConvexOn ℝ univ f ∧
      (∀ p q, ‖g p - g q‖ ≤ 1 * ‖p - q‖) ∧
      IsMinOn f univ xstar ∧
      ‖xstar‖ ≤ 1 ∧
      (1 : ℝ) / 128 ≤
        f (A.output (runTranscript A (fun x ↦ (f x, g x)) 1)) - f xstar := by
  have hdim : ¬ FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 5)) ∨
      3 * 1 + 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) :=
    Or.inr (by simp)
  obtain ⟨f, g, xstar, hc, -, hlip, hmin, hnorm, hgap⟩ :=
    smooth_convex_multi_query_lower_bound_resisting (T := 1) (L := 1) (R := 1)
      one_pos one_pos hdim A
  exact ⟨f, g, xstar, hc, hlip, hmin, hnorm, by norm_num at hgap; exact hgap⟩

#print axioms OptimizationDynamics.OperatorInterpolation.monotone_operator_interpolation_iff
#print axioms OptimizationDynamics.OperatorInterpolation.strongly_monotone_interpolation_iff
#print axioms OptimizationDynamics.OperatorInterpolation.lipschitz_operator_interpolation_iff
#print axioms OptimizationDynamics.OperatorInterpolation.cocoercive_operator_interpolation_iff
#print axioms bregman_relative_smooth_convex_interpolation_nec
#print axioms OptimizationDynamics.BregmanInterpolation.bregman_convex_interpolation_suff
#print axioms OptimizationDynamics.BregmanInterpolation.bregman_relative_smooth_interpolation_iff
#print axioms OptimizationDynamics.BregmanInterpolation.bregman_gradient_tight_rate_and_lower_bound
#print axioms OptimizationDynamics.ResistingOracle.resisting_oracle_indistinguishable_lower_bound
#print axioms OptimizationDynamics.ResistingOracle.orthogonal_subspace_resisting_oracle
#print axioms OptimizationDynamics.ResistingOracle.smooth_convex_multi_query_lower_bound_resisting
#print axioms OptimizationDynamics.ResistingOracle.resisting_oracle_zero_chain_reduction

end OptimizationDynamicsTest.MonotoneBregmanOracleChecked
