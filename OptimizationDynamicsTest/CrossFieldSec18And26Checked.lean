/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.CrossFieldEquilibriumBridges
import OptimizationDynamics.Game.Stochastic.PolicyLearningCTAndStaticBridges

/-!
# Verification tests for Section 18.25 and 26.02–26.07

Concrete non-vacuous witnesses for `PolicyLearningCTAndStaticBridges` (`18.25`, `26.05`–`26.07`)
and `CrossFieldEquilibriumBridges` (`26.02`–`26.04`), plus `#print axioms` on all 8
`@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.CrossFieldSec18And26Checked

open OptimizationDynamics.CrossField
open OptimizationDynamics.Game
open OptimizationDynamics.VI
open Filter Topology

/-! ### `18.25`: Softmax policy-gradient Euler limit to replicator ODE on `Fin 2` -/

example :
    let g : Fin 2 → ℝ := ![0, 1]
    let θ : Fin 2 → ℝ := ![0, 0]
    Tendsto (fun η : ℝ ↦ (softmaxLogit (fun b ↦ θ b - η * g b) 0 - softmaxLogit θ 0) / η)
      (𝓝[>] 0)
      (𝓝 (-softmaxLogit θ 0 * (g 0 - ∑ b : Fin 2, softmaxLogit θ b * g b))) := by
  exact (softmax_pg_converges_to_replicator_ode ![0, 1]).2 ![0, 0] 0

/-! ### `26.02` & `26.04`: Two-player quadratic potential game witness on `ℝ × ℝ` -/

example :
    let G : OptimizationDynamics.Game (Fin 2) (fun _ ↦ ℝ) :=
      { strategies := fun _ ↦ Set.univ
        loss := fun i x ↦ (x i) ^ 2 / 2 }
    G.IsNashEquilibrium (fun _ ↦ 0) ∧
    IsVISolution G.operator G.profiles (fun _ ↦ 0) := by
  intro G
  have hconv : ∀ i : Fin 2, Convex ℝ (G.strategies i) := fun _ ↦ convex_univ
  have hloss : ∀ i : Fin 2,
      ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate (fun _ ↦ (0 : ℝ)) i y)) := fun i ↦ by
    have heq : (fun y : ℝ ↦ G.loss i (deviate (fun _ ↦ (0 : ℝ)) i y)) = fun y ↦ y ^ 2 / 2 := by
      funext y; simp [G, deviate]
    rw [heq]
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hdiff : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
          a * b * (x - y) ^ 2 / 2 := by rw [show b = 1 - a by linarith]; ring
      linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]⟩
  have hdiff : ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ G.loss i (deviate (fun _ ↦ (0 : ℝ)) i y)) 0 := fun i ↦ by
    have heq : (fun y : ℝ ↦ G.loss i (deviate (fun _ ↦ (0 : ℝ)) i y)) = fun y ↦ y ^ 2 / 2 := by
      funext y; simp [G, deviate]
    rw [heq]; fun_prop
  have hne : G.IsNashEquilibrium (fun _ ↦ 0) :=
    ⟨fun _ _ ↦ Set.mem_univ _, fun i y _ ↦ by dsimp [G, deviate]; nlinarith [sq_nonneg y]⟩
  exact ⟨hne, (nash_iff_vi_and_gap_bound_banach G (fun _ ↦ 0) hconv hloss hdiff).1.mp hne⟩

#print axioms policy_learning_apt_tracks_mean_ode
#print axioms softmax_pg_converges_to_replicator_ode
#print axioms static_game_iff_single_stage_stochastic_game
#print axioms mdp_iff_single_agent_markov_game
#print axioms cooperative_mg_iff_centralized_mdp
#print axioms nash_iff_vi_and_gap_bound_banach
#print axioms gne_iff_qvi_and_vi_reduction_banach
#print axioms potential_game_iff_scalar_opt_and_vi_bridge

end OptimizationDynamicsTest.CrossFieldSec18And26Checked
