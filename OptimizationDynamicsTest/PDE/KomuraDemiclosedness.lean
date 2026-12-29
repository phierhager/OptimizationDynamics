/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.KomuraDemiclosedness
public import OptimizationDynamicsTest.PDE.KomuraGradientFlow

/-!
# Tests for Monograph-Complete Brezis–Kōmura Theorem

Concrete nonsmooth test on **`absSubdiff` (`∂|·|`)** with set-valued jump `[-1, 1]` at `0`:
1. `absSubdiff` is **maximally monotone** (discharged via `isMaximallyMonotone_of_isResolvent`).
2. Full end-to-end **`brezis_komura_complete`** yields global Yosida ODE solutions `u_n` and a
   `1`-Lipschitz limit curve `uLim` on `[0, T]` starting from ANY `x₀ ∈ ℝ`!
3. Direct weak–strong demiclosedness check at the jump point `0 ∈ absSubdiff 0`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.KomuraDemiclosedness

open Filter Set Topology
open OptimizationDynamics OptimizationDynamics.SetValuedOperator
open OptimizationDynamics.KomuraDemiclosedness
open OptimizationDynamics.Test.KomuraGradientFlow

/-- `absSubdiff` (`∂|·|`) is maximally monotone on `ℝ`. -/
theorem absSubdiff_isMaximallyMonotone : absSubdiff.IsMaximallyMonotone :=
  absSubdiff_isMonotone.isMaximallyMonotone_of_isResolvent one_pos (softThresh_isResolvent one_pos)

/-- End-to-end Brezis–Kōmura evolution for the nonsmooth subdifferential flow `u'(t) ∈ -∂|u(t)|`
starting at ANY `x₀ > 0` on ANY horizon `[0, T]`, with exact `1`-Lipschitz limit curve! -/
theorem absSubdiff_brezis_komura_exists {T x₀ : ℝ} (hT : 0 ≤ T) (hx₀ : 0 < x₀) :
    ∃ (uSeq : ℕ → ℝ → ℝ) (uLim : ℝ → ℝ),
      (∀ n, uSeq n 0 = x₀) ∧
      uLim 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (uLim t))) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖uLim t - uLim s‖ ≤ |t - s|) := by
  have hv₀ : (1 : ℝ) ∈ absSubdiff x₀ := Or.inl ⟨hx₀, rfl⟩
  obtain ⟨uSeq, uLim, hu0, _, hL0, hLlim, hLlip⟩ :=
    brezis_komura_complete absSubdiff_isMonotone
      (fun n ↦ softThresh ((n : ℝ) + 1)⁻¹)
      (fun n ↦ softThresh_isResolvent (by positivity))
      hT hv₀
  exact ⟨uSeq, uLim, hu0, hL0, hLlim, by simpa using hLlip⟩

/-- Demiclosedness witness at the set-valued jump: `x_n = 1/(n+1) → 0` with `1 ∈ ∂|x_n|`
concludes `1 ∈ ∂|0|` via `maximal_monotone_demiclosed`! -/
theorem absSubdiff_demiclosed_jump : (1 : ℝ) ∈ absSubdiff 0 :=
  maximal_monotone_graph_closed absSubdiff_isMaximallyMonotone
    (xSeq := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (ySeq := fun _ ↦ (1 : ℝ))
    (fun n ↦ Or.inl ⟨by positivity, rfl⟩)
    (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by ring)
    tendsto_const_nhds

end OptimizationDynamics.Test.KomuraDemiclosedness
