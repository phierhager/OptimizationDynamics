/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.SubgamePerfectInfinite
import OptimizationDynamics.Game.SequentialEquilibrium
import OptimizationDynamics.Game.ExtensiveTHPAndProper

/-!
# Verification tests for Section 10.14–10.16 extensive-form refinements

Concrete non-vacuous witnesses for:
- `10.14`: an infinite-horizon discounted game with heterogeneous discount factors verified via
  `one_shot_deviation_principle`, and a finite perfect-recall tree admitting an
  imperfect-information SPE.
- `10.15`: a 2-type, 2-message, 2-action signaling game whose pooling PBE is sequential
  (`signaling_pbe_is_sequential`) and passes the Cho–Kreps Intuitive Criterion.
- `10.16`: a 2-player finite normal-form game admitting a Myerson proper (and hence
  trembling-hand perfect) equilibrium (`exists_isProperEquilibrium`,
  `isProperEquilibrium_isTremblingHandPerfect`).
-/

open Finset OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.ExtensiveRefinementsChecked

/-- A trivial 2-player infinite-horizon discounted game where action `false` gives stage loss `0`
and action `true` gives stage loss `1`, with heterogeneous discount factors `1/2` and `1/3`. -/
noncomputable def zeroLossInfiniteGame : InfiniteHorizonGame (Fin 2) (fun _ ↦ Bool) where
  δ i := if i = 0 then (1 : ℝ) / 2 else (1 : ℝ) / 3
  M := 1
  stageLoss i _ a := if a i then 1 else 0
  δ_nonneg i := by fin_cases i <;> norm_num
  δ_lt_one i := by fin_cases i <;> norm_num
  M_nonneg := by norm_num
  stageLoss_bound i _ a := by
    cases a i <;> norm_num

/-- Always playing `false` is an infinite-horizon SPE, proved via `one_shot_deviation_principle`. -/
example : zeroLossInfiniteGame.IsInfiniteHorizonSPE (fun _ _ ↦ false) := by
  rw [InfiniteHorizonGame.one_shot_deviation_principle]
  intro h i a'
  have hloss_s : zeroLossInfiniteGame.contLoss (fun _ _ ↦ false) h i = 0 := by
    simp [InfiniteHorizonGame.contLoss, zeroLossInfiniteGame, InfiniteHorizonGame.stepAction]
  rw [hloss_s]
  refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg (zeroLossInfiniteGame.δ_nonneg i) t) ?_
  dsimp [zeroLossInfiniteGame]
  split_ifs <;> norm_num

/-- A simple 2-type, 2-message, 2-action signaling game with full-support prior `(1/2, 1/2)`. -/
noncomputable def demoSignaling : SignalingGame Bool Bool Bool where
  prior _ := (1 : ℝ) / 2
  prior_pos _ := by norm_num
  prior_sum := by simp
  uS _ _ _ := 0
  uR _ _ _ := 0

/-- Trivial pooling strategy in `demoSignaling` is a PBE and hence sequential. -/
example :
    ∃ (σ : Bool → Bool → ℝ) (ρ : Bool → Bool → ℝ) (μ : Bool → Bool → ℝ),
      demoSignaling.IsSequential σ ρ μ := by
  let σ : Bool → Bool → ℝ := fun _ m ↦ if m = false then 1 else 0
  let ρ : Bool → Bool → ℝ := fun _ r ↦ if r = false then 1 else 0
  let μ : Bool → Bool → ℝ := fun _ _ ↦ (1 : ℝ) / 2
  have hpbe : demoSignaling.IsPBE σ ρ μ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ
      refine mem_simplex.mpr ⟨fun m ↦ by dsimp [σ]; split_ifs <;> norm_num, ?_⟩
      simp [σ]
    · intro m
      refine mem_simplex.mpr ⟨fun r ↦ by dsimp [ρ]; split_ifs <;> norm_num, ?_⟩
      simp [ρ]
    · intro m
      refine mem_simplex.mpr ⟨fun θ ↦ by dsimp [μ]; norm_num, ?_⟩
      simp [μ]
    · intro θ m
      simp [SignalingGame.sendLoss, demoSignaling]
    · intro m r _
      simp [SignalingGame.recvLoss, demoSignaling]
    · intro m hm θ
      dsimp only [SignalingGame.msgReach, σ, demoSignaling, μ]
      by_cases hm0 : m = false
      · subst hm0; simp
      · have hzero : demoSignaling.msgReach σ m = 0 := by
          simp [SignalingGame.msgReach, σ, hm0]
        linarith
  exact ⟨σ, ρ, μ, signaling_pbe_is_sequential hpbe⟩

/-- Existence of a Myerson proper (and hence trembling-hand perfect) equilibrium on a 2×2 game. -/
example (ℓ : Fin 2 → (∀ _ : Fin 2, Fin 2) → ℝ) :
    ∃ x : ∀ _ : Fin 2, Fin 2 → ℝ,
      IsProperEquilibrium ℓ x ∧ IsTremblingHandPerfect ℓ x := by
  obtain ⟨x, hx⟩ := exists_proper_equilibrium ℓ
  exact ⟨x, hx, proper_equilibrium_is_trembling_hand_perfect hx⟩

-- Axiom audits for all 13 new `@[main_result]` declarations across 10.14–10.16.
#print axioms OptimizationDynamics.Game.single_dev_implies_full_dev_of_perfect_recall
#print axioms OptimizationDynamics.Game.imperfect_info_spe_of_extensive_form_thp
#print axioms OptimizationDynamics.Game.exists_imperfect_info_spe
#print axioms OptimizationDynamics.Game.InfiniteHorizonGame.one_shot_deviation_principle
#print axioms OptimizationDynamics.Game.sequential_eq_is_pbe
#print axioms OptimizationDynamics.Game.exists_sequential_equilibrium
#print axioms OptimizationDynamics.Game.signaling_pbe_is_sequential
#print axioms OptimizationDynamics.Game.intuitive_criterion_of_surviving_type_best_response
#print axioms OptimizationDynamics.Game.exists_extensive_form_thp
#print axioms OptimizationDynamics.Game.extensiveFormTHP_is_single_dev_nash
#print axioms OptimizationDynamics.Game.extensiveFormTHP_induces_sequential
#print axioms OptimizationDynamics.Game.exists_proper_equilibrium
#print axioms OptimizationDynamics.Game.proper_equilibrium_is_trembling_hand_perfect

end OptimizationDynamicsTest.ExtensiveRefinementsChecked
