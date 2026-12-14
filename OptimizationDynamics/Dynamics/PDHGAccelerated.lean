/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.PDHG

/-!
# Variable-step and accelerated Chambolle–Pock iterates

The variable-step sequence uses the same dual-first step as fixed-step
PDHG. In the accelerated schedule the primal step shrinks, the dual step
grows to preserve their product, and the next extrapolation uses their
primal ratio.
-/

@[expose] public section

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]

/-- Dual-first PDHG with variable steps and extrapolation. Its third coordinate
is the extrapolation displacement to add to the first coordinate at the next step. -/
noncomputable def chambollePockWithSteps (K : X →L[ℝ] Y) (τ σ θ : ℕ → ℝ)
    (JG : ℕ → X → X) (JH : ℕ → Y → Y) (x₀ : X) (y₀ : Y) : ℕ → X × Y × X
  | 0 => (x₀, y₀, 0)
  | n + 1 =>
    let p := chambollePockStep K (τ n) (σ n) (JG n) (JH n)
      (chambollePockWithSteps K τ σ θ JG JH x₀ y₀ n)
    (p.1, p.2.1, θ n • p.2.2)

/-- Fixed steps and full extrapolation recover the original dual-first sequence. -/
theorem chambollePockWithSteps_const (K : X →L[ℝ] Y) (τ σ : ℝ) (JG : X → X) (JH : Y → Y)
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    chambollePockWithSteps K (fun _ ↦ τ) (fun _ ↦ σ) (fun _ ↦ 1) (fun _ ↦ JG) (fun _ ↦ JH) x₀ y₀ n =
      chambollePock K τ σ JG JH x₀ y₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chambollePockWithSteps, ih, chambollePock, one_smul]

/-- Primal steps of the one-sided strongly convex Chambolle–Pock acceleration. -/
noncomputable def acceleratedPrimalStep (μ τ₀ : ℝ) : ℕ → ℝ
  | 0 => τ₀
  | n + 1 => let τ := acceleratedPrimalStep μ τ₀ n; τ / Real.sqrt (1 + 2 * μ * τ)

theorem acceleratedPrimalStep_pos {μ τ₀ : ℝ} (hμ : 0 ≤ μ) (hτ₀ : 0 < τ₀) (n : ℕ) :
    0 < acceleratedPrimalStep μ τ₀ n := by
  induction n with
  | zero => exact hτ₀
  | succ n ih =>
    rw [acceleratedPrimalStep]
    exact div_pos ih (Real.sqrt_pos.mpr (by positivity))

theorem acceleratedPrimalStep_le_initial {μ τ₀ : ℝ} (hμ : 0 ≤ μ) (hτ₀ : 0 < τ₀) (n : ℕ) :
    acceleratedPrimalStep μ τ₀ n ≤ τ₀ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [acceleratedPrimalStep]
    have hpos := acceleratedPrimalStep_pos hμ hτ₀ n
    have hroot : 1 ≤ Real.sqrt (1 + 2 * μ * acceleratedPrimalStep μ τ₀ n) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg hμ hpos.le])
    exact (div_le_self hpos.le hroot).trans ih

/-- The accelerated PDHG sequence of [chambolle2011], Algorithm 2.
The dual steps are expressed using the invariant stepsize product. -/
noncomputable def acceleratedChambollePock (K : X →L[ℝ] Y) (μ τ₀ σ₀ : ℝ)
    (JG : ℕ → X → X) (JH : ℕ → Y → Y) (x₀ : X) (y₀ : Y) : ℕ → X × Y × X :=
  let τ := acceleratedPrimalStep μ τ₀
  chambollePockWithSteps K τ (fun n ↦ τ₀ * σ₀ / τ n)
    (fun n ↦ (Real.sqrt (1 + 2 * μ * τ n))⁻¹) JG JH x₀ y₀

alias pdhgWithSteps := chambollePockWithSteps

alias pdhgWithSteps_const := chambollePockWithSteps_const

alias acceleratedPDHG := acceleratedChambollePock

end OptimizationDynamics
