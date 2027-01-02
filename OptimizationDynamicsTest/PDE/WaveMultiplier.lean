/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.WaveMultiplier
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Komornik–Lions wave multiplier observability (`WaveMultiplier`) -/

open Set OptimizationDynamics.PDE.Hyperbolic.WaveMultiplier

example (x x₀ ut ux utt uxx uxt : ℝ) :
    (x - x₀) * (utt * ux + ut * uxt) -
      ((ut ^ 2 + ux ^ 2) / 2 + (x - x₀) * (ut * uxt + ux * uxx)) =
    (x - x₀) * ux * (utt - uxx) - (ut ^ 2 + ux ^ 2) / 2 :=
  wave1D_multiplier_identity x x₀ ut ux utt uxx uxt

example (m g g_t : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (u ut utt : ℝ) :
    let mDotG := ∑ i, m i * g i
    let mDotGt := ∑ i, m i * g_t i
    let gradSq := ∑ i, g i ^ 2
    let lap := ∑ i, H i i
    let M := mDotG + (((3 : ℝ) - 1) / 2) * u
    let d_t := utt * M + ut * (mDotGt + (((3 : ℝ) - 1) / 2) * ut)
    let cross := ∑ i, ∑ j, m j * g i * H i j
    let div_Mgrad := M * lap + gradSq + cross + (((3 : ℝ) - 1) / 2) * gradSq
    let div_half := ((3 : ℝ) / 2) * (gradSq - ut ^ 2) + cross - ut * mDotGt
    d_t - (div_Mgrad - div_half) = (utt - lap) * M - (gradSq + ut ^ 2) / 2 :=
  waveND_radial_multiplier_identity 3 m g g_t H u ut utt

example {T E₀ M₀ MT BΓ I_Γ : ℝ}
    (hident : MT - M₀ - BΓ = -T * E₀)
    (hM0 : |M₀| ≤ 1 * E₀) (hMT : |MT| ≤ 1 * E₀) (hB : BΓ ≤ 2 * I_Γ) :
    (T - 2) * E₀ ≤ 2 * I_Γ := by
  have h := waveND_radial_observability_bound hident hM0 hMT hB
  linarith
