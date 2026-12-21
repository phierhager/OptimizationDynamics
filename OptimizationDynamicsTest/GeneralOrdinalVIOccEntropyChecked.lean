/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.GeneralOrdinalMPGAndVI
import OptimizationDynamics.Game.Stochastic.GeneralOccupancyAndEntropy

/-!
# Verification tests for Section 17.28–17.32

Concrete non-vacuous witnesses for `GeneralOrdinalMPGAndVI` (`17.28`–`17.30`) and
`GeneralOccupancyAndEntropy` (`17.31`–`17.32`), plus `#print axioms` on all 15 `@[main_result]`
declarations.
-/

namespace OptimizationDynamicsTest.GeneralOrdinalVIOccEntropyChecked

open OptimizationDynamics.GeneralMarkovGame
open Finset

/-! ### `17.29`: Rosen strict monotonicity uniqueness witness on `Fin 2 → ℝ` -/

example : ∀ x y : Fin 2 → ℝ,
    (∀ z : Fin 2 → ℝ, 0 ≤ ∑ i : Fin 2, (x i) * (z i - x i)) →
    (∀ z : Fin 2 → ℝ, 0 ≤ ∑ i : Fin 2, (y i) * (z i - y i)) →
    x = y := by
  have h := (rosen_strict_monotonicity_unique_equilibrium (ι := Fin 2)
    (E := fun _ ↦ ℝ) Set.univ id fun x _ y _ hne ↦ by
      have hpos : 0 < ∑ i : Fin 2, (x i - y i) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : ∑ i : Fin 2, (x i - y i) ^ 2 = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h0
        apply hne; funext i
        have hi := hall i (mem_univ i)
        linarith [sq_eq_zero_iff.mp hi]
      simpa only [id_eq, RCLike.inner_apply, conj_trivial, ← sq] using hpos).1
  intro x y hx hy
  exact h x (Set.mem_univ _) y (Set.mem_univ _)
    (fun z _ ↦ by simpa only [id_eq, RCLike.inner_apply, conj_trivial, mul_comm] using hx z)
    (fun z _ ↦ by simpa only [id_eq, RCLike.inner_apply, conj_trivial, mul_comm] using hy z)

/-! ### `17.32`: Concrete Gibbs variational identity & bias witness on `Fin 2` -/

example : let q : Fin 2 → ℝ := ![0, 1]
    let π := softmaxPolicy 1 q
    (∀ a : Fin 2, 0 < π a) ∧
    (∑ a : Fin 2, π a * q a + 1 * negEntropy π = softMin 1 q) ∧
    0 ≤ (univ.inf' univ_nonempty q) - softMin 1 q ∧
    (univ.inf' univ_nonempty q) - softMin 1 q ≤ 1 * Real.log (Fintype.card (Fin 2)) := by
  intro q π
  have hπ := softmaxPolicy_mem_simplex 1 q
  have hg := (gibbs_variational_identity_and_unique_min one_pos q π
    (fun a ↦ (hπ.1 a).le) hπ.2).2.2.mpr rfl
  have hb := soft_min_nonexpansive_and_bias_bound one_pos q q
  exact ⟨hπ.1, hg, hb.2.1, hb.2.2⟩

#print axioms weighted_mpg_implies_ordinal_and_gap_bound
#print axioms ordinal_mpg_monotone_transform_invariance
#print axioms ordinal_mpg_minimizer_is_nash_and_acyclic
#print axioms stagewise_zero_sum_nikaido_isoda_skew_symm
#print axioms rosen_strict_monotonicity_unique_equilibrium
#print axioms mpe_iff_stagewise_vi
#print axioms stationary_nash_iff_nikaido_isoda_vi
#print axioms nikaido_isoda_stampacchia_to_minty_of_monotone
#print axioms general_game_occupancy_flow_conservation
#print axioms general_game_occupancy_return_and_tv_bound
#print axioms nash_iff_occupancy_lp_optimality
#print axioms gibbs_variational_identity_and_unique_min
#print axioms soft_min_nonexpansive_and_bias_bound
#print axioms entropy_reg_bellman_contraction_general
#print axioms entropy_reg_qre_approx_nash

end OptimizationDynamicsTest.GeneralOrdinalVIOccEntropyChecked
