/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete
import OptimizationDynamics.Meta.Provenance

/-! # Tests for end-to-end `C²` `d`-D wave boundary observability on boxes -/

open MeasureTheory Set
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityBox
open OptimizationDynamics.PDE.Hyperbolic.WaveObservabilityComplete

example (i : Fin 2) (m du : Fin 2 → ℝ) (htang : ∀ j ≠ i, du j = 0) :
    du i * ((∑ j : Fin 2, m j * du j) + (1 / 2 : ℝ) * 0) +
        (1 / 2 : ℝ) * m i * ((0 : ℝ) ^ 2 - ∑ j : Fin 2, du j ^ 2) =
      (1 / 2 : ℝ) * m i * du i ^ 2 :=
  morawetz_flux_on_face i m du 0 0 (1 / 2) rfl rfl htang

example (i : Fin 3) (m du : Fin 3 → ℝ) (htang : ∀ j ≠ i, du j = 0) :
    du i * ((∑ j : Fin 3, m j * du j) + (1 : ℝ) * 0) +
        (1 / 2 : ℝ) * m i * ((0 : ℝ) ^ 2 - ∑ j : Fin 3, du j ^ 2) =
      (1 / 2 : ℝ) * m i * du i ^ 2 :=
  morawetz_flux_on_face i m du 0 0 1 rfl rfl htang
