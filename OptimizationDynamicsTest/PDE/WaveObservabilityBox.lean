/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for `d`-D wave equation Morawetz identity and boundary observability on boxes -/

open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox

example (u ut : ℝ) (m du dtu : Fin 2 → ℝ) (d2u : Fin 2 → Fin 2 → ℝ)
    (hsym : ∀ i j, d2u i j = d2u j i) :
    let utt := ∑ i : Fin 2, d2u i i
    let Mu := ∑ j : Fin 2, m j * du j
    let gradSq := ∑ j : Fin 2, du j ^ 2
    let alpha : ℝ := ((2 : ℝ) - 1) / 2
    (utt * (Mu + alpha * u) + ut * ((∑ j : Fin 2, m j * dtu j) + alpha * ut)) -
      (∑ i : Fin 2,
        (d2u i i * (Mu + alpha * u) +
          du i * (du i + (∑ j : Fin 2, m j * d2u i j) + alpha * du i) +
          (1 / 2 : ℝ) * (ut ^ 2 - gradSq) +
          m i * (ut * dtu i - ∑ j : Fin 2, du j * d2u i j))) =
      -((1 / 2 : ℝ) * (ut ^ 2 + gradSq)) :=
  wave_morawetz_pointwise_id u ut (∑ i : Fin 2, d2u i i) m du dtu d2u rfl hsym

example (u : ℝ) (m du : Fin 3 → ℝ) :
    let Mu := ∑ j : Fin 3, m j * du j
    (Mu + (((3 : ℝ) - 1) / 2) * u) ^ 2 =
      Mu ^ 2 + (((3 : ℝ) - 1) / 2) * (∑ j : Fin 3, (u ^ 2 + 2 * m j * u * du j)) -
        (((3 : ℝ) ^ 2 - 1) / 4) * u ^ 2 :=
  wave_cross_term_algebra_id u m du
