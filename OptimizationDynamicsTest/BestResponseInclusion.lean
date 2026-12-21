/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.BestResponseInclusion

/-!
# Regression tests for best-response differential inclusions (`11.01`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.BestResponseInclusion

/-- Matching pennies loss function for finite normal-form best-response inclusion tests. -/
def matchingPenniesLoss (i : Bool) (a : Bool → Bool) : ℝ :=
  if i then (if a false = a true then 1 else -1)
  else (if a false = a true then -1 else 1)

example : ODE.IsMarchaudMap (bestResponseVelocity matchingPenniesLoss) :=
  isMarchaudMap_best_response_velocity matchingPenniesLoss

example : ∃ γ : ℝ → ∀ _i : Bool, Bool → ℝ,
    γ 0 = (fun _ ↦ simplexBarycenter Bool) ∧
    (∀ t ≥ 0, γ t ∈ (mixedExtension matchingPenniesLoss).profiles) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
    (∀ᵐ t ∂MeasureTheory.Measure.restrict MeasureTheory.volume (Ici (0 : ℝ)),
      ∃ v, HasDerivAt γ v t ∧ v ∈ bestResponseVelocity matchingPenniesLoss (γ t)) :=
  exists_best_response_inclusion_solution matchingPenniesLoss
    (fun _ _ ↦ simplexBarycenter_mem_simplex)

example (x : ∀ _i : Bool, Bool → ℝ) :
    (mixedExtension matchingPenniesLoss).IsNashEquilibrium x ↔
      (0 : ∀ _i : Bool, Bool → ℝ) ∈ bestResponseVelocity matchingPenniesLoss x :=
  isNashEquilibrium_iff_zero_mem_best_response_velocity matchingPenniesLoss x

/-- Two-player continuous convex game on `[0, 1]` for general best-response inclusion existence. -/
noncomputable def toyQuadraticGame : Game Bool (fun _ ↦ ℝ) where
  strategies _ := Icc 0 1
  loss i x := (x i - x (!i) / 2 - (if i then 1 / 4 else 3 / 4)) ^ 2

example : ∃ γ : ℝ → ∀ _i : Bool, ℝ,
    γ 0 = (fun _ ↦ (1 / 2 : ℝ)) ∧
    (∀ t ≥ 0, γ t ∈ toyQuadraticGame.profiles) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) := by
  have hcomp : ∀ i : Bool, IsCompact (toyQuadraticGame.strategies i) := fun _ ↦ isCompact_Icc
  have hne : ∀ i : Bool, (toyQuadraticGame.strategies i).Nonempty :=
    fun _ ↦ ⟨0, by norm_num, by norm_num⟩
  have hconv : ∀ i : Bool, Convex ℝ (toyQuadraticGame.strategies i) := fun _ ↦ convex_Icc 0 1
  have hcont : ∀ i : Bool, Continuous (toyQuadraticGame.loss i) := by
    intro i
    change Continuous (fun x : Bool → ℝ ↦ (x i - x (!i) / 2 - (if i then 1 / 4 else 3 / 4)) ^ 2)
    fun_prop
  have hloss_conv : ∀ i x,
      ConvexOn ℝ (toyQuadraticGame.strategies i)
        (fun y ↦ toyQuadraticGame.loss i (deviate x i y)) := by
    intro i x
    have hfun : (fun y : ℝ ↦ toyQuadraticGame.loss i (deviate x i y)) =
        fun y ↦ (y - (x (!i) / 2 + (if i then 1 / 4 else 3 / 4))) ^ 2 := by
      ext y
      cases i <;> simp [toyQuadraticGame, deviate] <;> ring
    rw [hfun]
    refine ⟨convex_Icc 0 1, fun u _ v _ a b ha hb hab ↦ ?_⟩
    set c := x (!i) / 2 + (if i then (1 / 4 : ℝ) else 3 / 4)
    have hsq : (a * u + b * v - c) ^ 2 ≤ a * (u - c) ^ 2 + b * (v - c) ^ 2 := by
      have hid : a * u + b * v - c = a * (u - c) + b * (v - c) := by
        calc a * u + b * v - c = a * u + b * v - (a + b) * c := by rw [hab, one_mul]
          _ = a * (u - c) + b * (v - c) := by ring
      rw [hid]
      nlinarith [mul_nonneg ha hb, sq_nonneg ((u - c) - (v - c)),
        show a * b = a * (1 - a) by rw [← hab]; ring]
    simpa [smul_eq_mul] using hsq
  have hx₀ : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ toyQuadraticGame.profiles :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  obtain ⟨γ, h0, hprof, hac, _⟩ :=
    exists_best_response_inclusion_solution_of_convex toyQuadraticGame
      hcomp hne hconv hcont hloss_conv hx₀
  exact ⟨γ, h0, hprof, hac⟩

end OptimizationDynamicsTest.BestResponseInclusion
