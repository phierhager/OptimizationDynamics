/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for `d`-D linear Schrödinger conservation laws and boundary observability -/

open OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox

example (p q : ℝ) (m dp dq dtp dtq : Fin 2 → ℝ) (d2p d2q : Fin 2 → Fin 2 → ℝ)
    (hsp : ∀ i j, d2p i j = d2p j i) (hsq : ∀ i j, d2q i j = d2q j i) :
    let pt := -∑ i : Fin 2, d2q i i
    let qt := ∑ i : Fin 2, d2p i i
    let Mp := ∑ j : Fin 2, m j * dp j
    let Mq := ∑ j : Fin 2, m j * dq j
    let gSq := (∑ j : Fin 2, dp j ^ 2) + (∑ j : Fin 2, dq j ^ 2)
    (qt * Mp + q * (∑ j, m j * dtp j) - (pt * Mq + p * (∑ j, m j * dtq j))) -
      (∑ i : Fin 2,
        ((q * pt - p * qt - gSq) +
          m i * ((dq i * pt + q * dtp i - dp i * qt - p * dtq i) -
            2 * ((∑ j, dp j * d2p i j) + (∑ j, dq j * d2q i j))) +
          2 * (d2p i i * Mp + dp i * (dp i + ∑ j, m j * d2p i j) +
            d2q i i * Mq + dq i * (dq i + ∑ j, m j * d2q i j)) +
          (2 : ℝ) * (dp i ^ 2 + p * d2p i i + dq i ^ 2 + q * d2q i i))) =
      -2 * gSq :=
  schrodinger_morawetz_pointwise_id p q (-∑ i, d2q i i) (∑ i, d2p i i)
    m dp dq dtp dtq d2p d2q rfl rfl hsp hsq

example (i : Fin 3) (m dp dq : Fin 3 → ℝ)
    (hp : ∀ j ≠ i, dp j = 0) (hq : ∀ j ≠ i, dq j = 0) :
    m i * (0 * 0 - 0 * 0 - ((∑ j : Fin 3, dp j ^ 2) + (∑ j : Fin 3, dq j ^ 2))) +
        2 * (dp i * (∑ j : Fin 3, m j * dp j) + dq i * (∑ j : Fin 3, m j * dq j)) +
        (3 : ℝ) * (0 * dp i + 0 * dq i) =
      m i * (dp i ^ 2 + dq i ^ 2) :=
  schrodinger_flux_on_face i m dp dq 0 0 0 0 rfl rfl rfl rfl hp hq
