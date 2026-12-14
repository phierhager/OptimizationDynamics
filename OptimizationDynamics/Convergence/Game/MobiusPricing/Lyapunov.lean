/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.SupError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Strict sup-norm Lyapunov decrease for Möbius pricing games

A positive error has a strictly negative upper right Dini derivative.
The lower bound on damping depends on the active error level.
-/

public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology TransportDamping

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Strict dissipation.**  Wherever the uniform error `V(t)` is positive, for every `ε > 0`
there is `s₀ > 0` with `V(t + s) ≤ V(t) − s (φmin Ψ(V(t)/2) V(t)/2 − ε)` for `0 < s < s₀`; so the
upper right Dini derivative of `V` at `t` is at most `−φmin Ψ(V(t)/2) V(t)/2 < 0`. See
[bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 1(ii), strict Dini dissipation",
      convergence (problem := mobiusPricing) (algorithm := mirrorFlow) (mode := lastIterate)]
theorem IsMetricSolution.strict_lyapunov (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < G.supError β t) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      G.supError β (t + s) ≤ G.supError β t
        - s * (φmin * G.dissipationRate (G.supError β t / 2) * G.supError β t / 2 - ε) := by
  obtain ⟨s₀, hs₀, h⟩ := hβ.supError_dini_fraction hφ ht hpos
    (θ := 1 / 2) (by norm_num) (by norm_num) hε
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  have he (V : ℝ) :
      φmin * G.dissipationRate ((1 / 2) * V) * ((1 - 1 / 2) * V) =
        φmin * G.dissipationRate (V / 2) * V / 2 := by
    rw [show (1 / 2 : ℝ) * V = V / 2 by ring]
    ring
  simpa only [he] using h s hs hss

/-- **Uniform power-rate bound from any restart time.** Under the growth condition `A ≥ a w^p`,
the sup-norm error is bounded by the solution of `e' = −φmin a e^p` starting at the actual error
`V(t₀)`. This is the bound in [bichler2026], Theorem 1(ii). -/
@[main_result, cite bichler2026 "Theorem 1(ii), power rate from the current error",
  convergence (problem := mobiusPricing) (algorithm := mirrorFlow) (mode := lastIterate)
    (rate := "Exponential for p = 1; O(t^(-1/(p-1))) for p > 1")]
theorem IsMetricSolution.uniform_error_le (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {p a : ℝ} (hp : 1 ≤ p)
    (ha : 0 < a) (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) {t₀ s : ℝ}
    (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) :
    G.supError β (t₀ + s) ≤ powerDecay p (φmin * a) (G.supError β t₀) s :=
  hβ.supError_power hφ hp ha hgrowth ht₀ hs

end PricingGame

end OptimizationDynamics.Game.MobiusPricing
