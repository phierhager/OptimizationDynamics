/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent

/-!
# State-space feedback for first-order algorithms

An explicit feedback system first observes `C x`, then evaluates the field there
and updates by `A x + B u`. A momentum state stores the current and previous
iterates. This distinction makes the gradient evaluation point explicit.
-/

@[expose] public section

namespace OptimizationDynamics

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A linear plant with state `X`, field input and observation in `H`, and no direct feedthrough. -/
structure FeedbackPlant (X H : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  /-- State transition. -/
  A : X →L[ℝ] X
  /-- Input map. -/
  B : H →L[ℝ] X
  /-- Observation map. -/
  C : X →L[ℝ] H

/-- The state transition with the observation fed through `F`. -/
def FeedbackPlant.step (P : FeedbackPlant X H) (F : H → H) (x : X) : X :=
  P.A x + P.B (F (P.C x))

/-- Gradient descent as a feedback system. -/
def gradientDescentPlant (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (η : ℝ) : FeedbackPlant H H where
  A := ContinuousLinearMap.id ℝ H
  B := (-η) • ContinuousLinearMap.id ℝ H
  C := ContinuousLinearMap.id ℝ H

/-- Momentum with momentum coefficient `β` and observation extrapolation coefficient `γ`.
Heavy-ball uses `γ = 0`, and the look-ahead form of Nesterov uses `γ = β`. -/
def momentumPlant (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (η β γ : ℝ) : FeedbackPlant (H × H) H where
  A := ((1 + β) • ContinuousLinearMap.fst ℝ H H - β • ContinuousLinearMap.snd ℝ H H).prod
    (ContinuousLinearMap.fst ℝ H H)
  B := ((-η) • ContinuousLinearMap.id ℝ H).prod 0
  C := (1 + γ) • ContinuousLinearMap.fst ℝ H H - γ • ContinuousLinearMap.snd ℝ H H

@[simp]
theorem gradientDescentPlant_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (η : ℝ) (F : H → H) :
    (gradientDescentPlant H η).step F = gradientStep η F := by
  funext x
  simp [gradientDescentPlant, FeedbackPlant.step, gradientStep, sub_eq_add_neg]

/-- The explicit momentum recurrence, including the two different gradient evaluation points. -/
theorem momentumPlant_step (η β γ : ℝ) (F : H → H) (x : H × H) :
    (momentumPlant H η β γ).step F x =
      (x.1 + β • (x.1 - x.2) - η • F (x.1 + γ • (x.1 - x.2)), x.1) := by
  have hC : (1 + γ) • x.1 - γ • x.2 = x.1 + γ • (x.1 - x.2) := by module
  simp [momentumPlant, FeedbackPlant.step, hC]
  module

end OptimizationDynamics
