/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.LastIterateGames

/-!
# Regression tests for last-iterate convergence in zero-sum and potential games (`11.22`–`11.23`)
-/

open Finset Filter Topology OptimizationDynamics OptimizationDynamics.Game
open scoped InnerProductSpace NNReal

namespace OptimizationDynamicsTest.LastIterateGames

example {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [ProperSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {s₁ : Set H₁} {s₂ : Set H₂} (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂)
    (M : H₁ →L[ℝ] H₂) (P : SaddleSpace H₁ H₂ → SaddleSpace H₁ H₂)
    (hP : IsMetricProjection (saddleSet s₁ s₂) P)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖M‖ ≤ 1 / 8)
    {x₀ u : SaddleSpace H₁ H₂} (hx₀ : x₀ ∈ saddleSet s₁ s₂)
    (hu : VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) (saddleSet s₁ s₂) u) :
    let w := fun n ↦ (VI.projectedPopovStep η P (twoPlayerSaddleField M))^[n] (x₀, x₀)
    ∃ p, VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) (saddleSet s₁ s₂) p ∧
      Tendsto (fun n ↦ (w n).1) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ VI.projectedPopovQuery η P (twoPlayerSaddleField M) (w n)) atTop (𝓝 p) :=
  hilbertBilinear_popov_last_iterate_convergence hs₁ hs₂ M P hP hη hstep hx₀ hu

example {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (M : Matrix I J ℝ)
    (P : SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I) →
      SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I))
    (hP : IsMetricProjection (saddleSet (euclideanSimplex J) (euclideanSimplex I)) P)
    {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ 1 / 8)
    {x₀ u : SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I)}
    (hx₀ : x₀ ∈ saddleSet (euclideanSimplex J) (euclideanSimplex I))
    (hu : VI.IsVISolution
      (fun z ↦ innerSL ℝ
        (twoPlayerSaddleField (Matrix.toEuclideanLin M).toContinuousLinearMap z))
      (saddleSet (euclideanSimplex J) (euclideanSimplex I)) u) :
    let Mc := (Matrix.toEuclideanLin M).toContinuousLinearMap
    let w := fun n ↦ (VI.projectedPopovStep η P (twoPlayerSaddleField Mc))^[n] (x₀, x₀)
    ∃ p, VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField Mc z))
        (saddleSet (euclideanSimplex J) (euclideanSimplex I)) p ∧
      Tendsto (fun n ↦ (w n).1) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ VI.projectedPopovQuery η P (twoPlayerSaddleField Mc) (w n))
        atTop (𝓝 p) :=
  zeroSumMatrix_popov_last_iterate_convergence M P hP hη hstep hx₀ hu

example {g : (Bool → ℝ) → StrongDual ℝ (Bool → ℝ)} {L : ℝ≥0} (hg : LipschitzWith L g)
    {u : Bool → ℝ} (hu : u ∈ simplex Bool) {μ : ℝ} (hμ : 0 < μ)
    (hminty : ∀ z ∈ simplex Bool, μ * ‖z - u‖ ^ 2 ≤ (g z) (z - u))
    {η : ℝ} (hη : 0 < η) (hstep : η * L ≤ 1 / 4) (y₀ : StrongDual ℝ (Bool → ℝ)) :
    Tendsto (mirrorProxQueries (entropyMirrorMap Bool) g η y₀) atTop (𝓝 u) ∧
      Tendsto (mirrorProxAnchors (entropyMirrorMap Bool) g η y₀) atTop (𝓝 u) :=
  mirrorProx_strong_minty_last_iterate_convergence
    (isExactMirrorMap_entropyMirrorMap Bool)
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    (by norm_num) hg hu hμ hminty hη hstep y₀

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC_conv : Convex ℝ C) {P : H → H} (hP : IsMetricProjection C P)
    {Φ : H → ℝ} {grad : H → H} (hgrad : ∀ x ∈ C, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {L : ℝ≥0} (hL : LipschitzOnWith L grad C)
    {η : ℝ} (hη : 0 < η) (hstep : η * L < 2)
    {x₀ : H} (hx₀ : x₀ ∈ C) {Φmin : ℝ} (hlower : ∀ x ∈ C, Φmin ≤ Φ x) :
    let x := Splitting.projectedGradientIterate η grad P x₀
    (∀ n : ℕ, Φ (x (n + 1)) ≤ Φ (x n) - (1 / η - (L : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ 2) ∧
      (Antitone (fun n ↦ Φ (x n))) ∧
      (∀ T : ℕ, 0 < T → ∃ n ∈ range T,
        ‖x (n + 1) - x n‖ ^ 2 ≤ (Φ x₀ - Φmin) / (T * (1 / η - (L : ℝ) / 2))) ∧
      (∀ n : ℕ, ∀ u ∈ C,
        ⟪grad (x (n + 1)), x (n + 1) - u⟫_ℝ ≤
          (1 / η + (L : ℝ)) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖) :=
  projectedGradient_smooth_potential_descent hC_conv hP hgrad hL hη hstep hx₀ hlower

example {Φ : (Bool → ℝ) → ℝ} {g : (Bool → ℝ) → StrongDual ℝ (Bool → ℝ)} {L : ℝ}
    (hsmooth : ∀ x ∈ simplex Bool, ∀ y ∈ simplex Bool,
      Φ y ≤ Φ x + (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (x : ℕ → Bool → ℝ) (y : ℕ → StrongDual ℝ (Bool → ℝ))
    (hchoice : ∀ n, x n = (entropyMirrorMap Bool).choice (y n))
    (hstep_map : ∀ n, x (n + 1) = (entropyMirrorMap Bool).choice (y n - η • g (x n))) :
    ∀ n : ℕ, Φ (x (n + 1)) ≤ Φ (x n) - (2 * (1 / 4 : ℝ) / η - L / 2) * ‖x (n + 1) - x n‖ ^ 2 :=
  mirrorDescent_smooth_potential_descent
    (isExactMirrorMap_entropyMirrorMap Bool)
    (isQuadraticFenchelCoupling_entropyMirrorMap Bool)
    hsmooth hη hchoice hstep_map

end OptimizationDynamicsTest.LastIterateGames
