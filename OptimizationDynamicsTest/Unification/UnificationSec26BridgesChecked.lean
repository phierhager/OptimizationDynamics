/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Unification.ControlPMDAndFisherBridges
import OptimizationDynamics.Unification.ReplicatorSANoRegretBridges

/-!
# Checked tests for Section 26 unification bridges (`26.09`, `26.13–26.17`)

Concrete non-vacuous witnesses for roadmap entries `26.09`, `26.13`, `26.14`, `26.15`, `26.16`,
and `26.17`, together with `#print axioms` checks on all 18 `@[main_result]` declarations.
-/

open Finset Filter
open scoped RealInnerProductSpace

namespace OptimizationDynamicsTest.UnificationSec26BridgesChecked

open OptimizationDynamics
open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.Game
open OptimizationDynamics.Unification

/-! ### `26.09`: Finite-horizon control ↔ trajectory-space optimization witness -/

def demoCtrl : FiniteHorizonControl ℕ (fun _ ↦ Bool) where
  nextState _ s a := if a then s + 1 else s
  runningCost _ _ a := if a then 1 else 0
  terminalCost s := (s : ℝ)

example :
    IsLeast {r | ∃ (x : Fin 3 → ℕ) (u : (k : Fin 2) → Bool),
        IsFeasibleTrajectory demoCtrl 2 0 5 x u ∧ trajectoryCost demoCtrl 2 0 x u = r}
      (demoCtrl.value 2 0 5) :=
  (finite_horizon_control_eq_trajectory_opt demoCtrl 2 0 5).2

/-! ### `26.13`: KL PMD ↔ softmax Bregman proximal minimizer witness -/

noncomputable def uPol0 : PosFinitePolicy Unit Bool where
  prob _ _ := 1 / 2
  measurable_prob _ := measurable_const
  prob_pos _ _ := by norm_num
  sum_prob _ := by norm_num [Fintype.sum_bool]

noncomputable def uPol1 : PosFinitePolicy Unit Bool where
  prob s a := mirrorStep (uPol0.prob s) (fun b ↦ if b then 1 else 0) 1 a
  measurable_prob _ := measurable_of_finite _
  prob_pos s a := mirrorStep_pos (uPol0.prob_pos s) _ 1 a
  sum_prob s := sum_mirrorStep_eq_one (uPol0.prob_pos s) _ 1

example :
    ∀ (p : Bool → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      1 * ∑ a, p a * (if a then (1 : ℝ) else 0) + klDiv p (uPol0.prob ()) =
        (1 * ∑ a, uPol1.prob () a * (if a then (1 : ℝ) else 0) +
          klDiv (uPol1.prob ()) (uPol0.prob ())) + klDiv p (uPol1.prob ()) :=
  (pmd_kl_step_eq_softmax_proximal_min 1 (fun _ b ↦ if b then 1 else 0) uPol0 uPol1
    (fun _ _ ↦ rfl)).2 ()

/-! ### `26.14`: Natural policy gradient ↔ Fisher–Rao replicator witness -/

example :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let adv : Bool → ℝ := fun b ↦ if b then 1 else 0
    simplexFisher p (replicator p (-adv)) (replicator p (-adv)) =
      ∑ a : Bool, p a * (adv a - ∑ b : Bool, p b * adv b) ^ 2 := by
  have hp : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ positiveSimplex Bool :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fintype.sum_bool]⟩
  exact (npg_trust_region_eq_kl_second_order_step (Θ := ℝ) (A := Bool)
    LinearMap.id (fun u v ↦ by dsimp [LinearMap.id])
    (fun u hu ↦ by dsimp [LinearMap.id]; simpa using mul_self_pos.mpr hu)
    1 1 rfl one_ne_zero zero_lt_one hp (fun b ↦ if b then 1 else 0)).2

/-! ### `26.15`: Replicator ODE ↔ entropic mirror flow witness -/

example :
    let g : (Bool → ℝ) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    let y : ℝ → Bool → ℝ := fun t b ↦ -t * (if b then 1 else 0)
    ∀ i : Bool, HasDerivAt (fun s ↦ softmax (y s) i)
      (replicator (softmax (y 0)) (-g (softmax (y 0))) i) 0 := by
  have hy : HasDerivAt (fun t : ℝ ↦ fun b : Bool ↦ -t * (if b = true then (1 : ℝ) else 0))
      (-(fun b : Bool ↦ if b = true then (1 : ℝ) else 0)) 0 := by
    rw [hasDerivAt_pi]
    intro b
    cases b
    · simpa [Pi.neg_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [Pi.neg_apply] using hasDerivAt_neg (0 : ℝ)
  exact (replicator_eq_entropic_mirror_flow (g := fun _ b ↦ if b = true then 1 else 0) hy).1

/-! ### `26.16`: Zero-drift SA interpolation ↔ perturbed ODE witness -/

example :
    IsDifferentialInclusionPerturbedSolution (fun _p : ℝ ↦ {(0 : ℝ)}) (fun _ ↦ 0) (fun _ ↦ 0) :=
  (sa_interpolation_is_perturbed_ode (E := ℝ) (F := fun _ ↦ 0) (η := fun _ ↦ 1)
    (ξ := fun _ ↦ 0) (u := fun _ ↦ 0) (x := fun _ ↦ 0) (w := fun _ ↦ 0)
    ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    (fun _ ↦ zero_le_one)
    (by
      have h : stochasticApproximationTime (fun _ ↦ (1 : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
        funext n; simp [stochasticApproximationTime]
      rw [h]; exact tendsto_natCast_atTop_atTop)
    (by simp)
    (W := 0) (by simp)).2.1

/-! ### `26.17`: No-regret ↔ (coarse) correlated equilibrium witness -/

example :
    IsApproxCoarseCorrelatedEquilibrium (ι := Fin 2) (A := fun _ ↦ Bool)
      (fun _ _ ↦ (0 : ℝ)) 0 (empiricalDistribution (fun _ _ ↦ false) 1) :=
  (no_external_regret_iff_average_cce (ι := Fin 2) (A := fun _ ↦ Bool)
    (fun _ _ ↦ (0 : ℝ)) zero_lt_one
    (fun _ ↦ Game.single_mem_simplex (fun _ ↦ false)) (fun _ _ ↦ false)).2.mpr
    (fun _ _ ↦ by simp)

/-! ### `#print axioms` verification for all 18 `@[main_result]` theorems -/

#print axioms finite_horizon_control_eq_trajectory_opt
#print axioms finite_horizon_optimal_feedback_matches_trajectory_min
#print axioms continuous_control_eq_reduced_trajectory_opt
#print axioms pmd_step_iff_bregman_proximal_subproblem
#print axioms pmd_kl_step_eq_softmax_proximal_min
#print axioms pmd_bregman_proximal_descent_and_improvement
#print axioms npg_fisher_natural_gradient_iff_replicator
#print axioms npg_trust_region_eq_kl_second_order_step
#print axioms npg_continuous_flow_is_fisher_replicator
#print axioms replicator_eq_entropic_mirror_flow
#print axioms entropic_mirror_flow_log_score_bridge
#print axioms replicator_vs_fenchel_coupling_dissipation
#print axioms sa_interpolation_is_perturbed_ode
#print axioms sa_perturbed_system_apt_and_ict_bridge
#print axioms sa_martingale_noise_to_apt_bridge
#print axioms no_external_regret_iff_average_cce
#print axioms no_swap_regret_iff_average_ce
#print axioms no_regret_hierarchy_ce_cce_nash_bridge

end OptimizationDynamicsTest.UnificationSec26BridgesChecked
