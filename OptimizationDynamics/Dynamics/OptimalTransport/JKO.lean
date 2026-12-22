/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.Descent

/-!
# Wasserstein minimizing-movement steps

The JKO objective is the free energy plus the squared Wasserstein-2 cost divided
by twice the step size. The statements control actual minimizing steps on the
finite-second-moment domain. They apply whenever the minimizers exist.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace OptimizationDynamics

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A Jordan–Kinderlehrer–Otto step, or Wasserstein proximal step, for a finite real energy.
It is a minimizing-movement step with the squared Wasserstein-2 transport cost as penalty. -/
def IsJKOStep (o : X) (τ : ℝ) (E : Measure X → ℝ) (μ ν : Measure X) : Prop :=
  0 < τ ∧ μ ∈ secondMomentProbabilities o ∧ ν ∈ secondMomentProbabilities o ∧
    IsMinOn (fun σ ↦ E σ + (wassersteinTwoCost σ μ).toReal / (2 * τ))
      (secondMomentProbabilities o) ν

/-- Comparing to the previous distribution bounds the energy drop by the transport penalty.
The update is the variational scheme of [jordan1998] for a general finite energy. -/
@[main_result, cite jordan1998 "Time-discrete variational scheme" (relation := generalizes)]
theorem IsJKOStep.energy_dissipation {o : X} {τ : ℝ} {E : Measure X → ℝ} {μ ν : Measure X}
    (h : IsJKOStep o τ E μ ν) :
    E ν + (wassersteinTwoCost ν μ).toReal / (2 * τ) ≤ E μ := by
  have hmin : E ν + (wassersteinTwoCost ν μ).toReal / (2 * τ) ≤
      E μ + (wassersteinTwoCost μ μ).toReal / (2 * τ) := h.2.2.2 h.2.1
  simpa only [wassersteinTwoCost_self, ENNReal.toReal_zero, zero_div, add_zero] using hmin

/-- The extended transport cost in the JKO objective is finite for feasible distributions. -/
theorem IsJKOStep.cost_lt_top [OpensMeasurableSpace X] {o : X} {τ : ℝ} {E : Measure X → ℝ}
    {μ ν : Measure X} (h : IsJKOStep o τ E μ ν) : wassersteinTwoCost ν μ < ⊤ := by
  have := h.2.1.1
  have := h.2.2.1.1
  exact wassersteinTwoCost_lt_top o h.2.2.1.2 h.2.1.2

/-- The sum of squared displacement costs of constant-step JKO iterates is bounded by the initial
    energy excess times twice the step size. -/
theorem tsum_wassersteinTwoCost_jko_le {o : X} {τ : ℝ} {E : Measure X → ℝ} {μ : ℕ → Measure X}
    {m : ℝ} (hmin : ∀ n, m ≤ E (μ n)) (h : ∀ n, IsJKOStep o τ E (μ n) (μ (n + 1))) :
    (∑' n, (wassersteinTwoCost (μ (n + 1)) (μ n)).toReal) ≤ 2 * τ * (E (μ 0) - m) := by
  have hτ := (h 0).1
  have hrec (n : ℕ) : E (μ (n + 1)) - m ≤ E (μ n) - m -
      (2 * τ)⁻¹ * (wassersteinTwoCost (μ (n + 1)) (μ n)).toReal := by
    have hs := (h n).energy_dissipation
    rw [div_eq_inv_mul] at hs
    linarith
  have hb := tsum_le_div_of_le_sub_mul (inv_pos.mpr (by positivity : 0 < 2 * τ))
    (fun n ↦ sub_nonneg.mpr (hmin n)) (fun _ ↦ ENNReal.toReal_nonneg) hrec
  simpa only [div_inv_eq_mul, mul_comm (2 * τ)] using hb

alias IsWassersteinProximalStep := IsJKOStep

alias IsWassersteinProximalStep.energyDissipation := IsJKOStep.energy_dissipation

alias IsWassersteinProximalStep.cost_lt_top := IsJKOStep.cost_lt_top

alias IsJKOStep.wassersteinMinimizingMovement_energyDissipation := IsJKOStep.energy_dissipation

alias jko_minimizingMovement_totalTransportCost_le := tsum_wassersteinTwoCost_jko_le

@[deprecated (since := "2026-12-13")]
alias IsJKOStep.energy_add_cost_le := IsJKOStep.energy_dissipation

@[deprecated (since := "2026-12-13")]
alias IsJKOStep.energyDissipation := OptimizationDynamics.IsJKOStep.energy_dissipation

end OptimizationDynamics
