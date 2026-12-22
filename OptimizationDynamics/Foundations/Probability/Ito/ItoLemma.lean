/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected proofs from MathFin/Probability/Brownian/Ito/ItoLemma.lean in
formal-applied-math/formal-mathfin,
commit 61178a4b01dcf27f4da05705c876d2dd6f6ae6c5 (see [mathfin2026calculus]).
Source: https://github.com/formal-applied-math/formal-mathfin/blob/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability/Brownian/Ito/ItoLemma.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes for Lean/mathlib v4.34.1: project import paths and minimal public visibility; native
norm and measurable-set APIs; explicit version-specific coercions and proof style. The original
mathematical hypotheses and conclusions are retained.
-/

/-
Adapted from Theorem 5.1 ("Itô's Lemma") and Theorem 5.2 ("GBM Drift") of:

  Tamás Nagy, "From Itô to Black–Scholes: A Machine-Verified Derivation in
  Lean 4", SSRN Working Paper 6336503, March 2026.
  <https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6336503>

Author of this MathFin Lean 4 adaptation: Raphael Coelho.
Original Lean derivation: Tamás Nagy (SSRN 6336503, 2026).
Copyright (c) 2026 Raphael Coelho (this adaptation).
Mathematical content and original Lean code © Tamás Nagy 2026, used here
under academic fair use for derivative work with attribution.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Scalar Ito drift identities

For supplied scalar derivative values, drift and volatility, `itoDrift` is the
algebraic coefficient `μ * f' + (1 / 2) * σ ^ 2 * f''`. The identities cover the
identity function and the logarithm of a nonzero geometric Brownian state.

This module proves coefficient algebra. The integral chain rule for constructed
original Wiener processes is developed in `OptimizationDynamics.Probability.ItoFormula`.
-/

@[expose] public section

namespace MathFin

/-- **Itô drift coefficient**: for `f` `C²` and `X_t` an Itô process with
local drift `μ_X` and local volatility `σ_X`, the drift coefficient of
`f(X_t)` under Itô's lemma is

  `itoDrift f' f'' μ_X σ_X := μ_X · f' + (1/2) · σ_X² · f''`.

This is the per-time-unit `dt` coefficient in `df(X_t) = itoDrift … dt
+ σ_X · f'(X_t) dB_t`. Definition matches Nagy 2026 §5 (the `ito_drift`
abbreviation). -/
noncomputable def itoDrift (f' f'' μ_X σ_X : ℝ) : ℝ :=
  μ_X * f' + (1 / 2) * σ_X ^ 2 * f''

/-- **Sanity check: identity function**. With `f = id` (so `f' = 1`,
`f'' = 0`), the Itô drift collapses to the underlying process's local
drift `μ_X`. -/
lemma itoDrift_id (μ_X σ_X : ℝ) :
    itoDrift 1 0 μ_X σ_X = μ_X := by
  unfold itoDrift
  ring

/-- **GBM log-drift** (Nagy 2026, Theorem 5.2). For geometric Brownian
motion `dS_t = μ S_t dt + σ S_t dB_t` and `f = log`, so `f'(S) = 1/S` and
`f''(S) = −1/S²`, the Itô drift of `log S_t` is

  `μ S · (1/S) + (1/2) · (σ S)² · (−1/S²) = μ − σ²/2`.

This is the celebrated `−σ²/2` Itô correction that distinguishes
stochastic from ordinary calculus, and the reason BS uses `r − σ²/2` in
the `d_2` argument (vs `r + σ²/2` for `d_1`). -/
theorem itoDrift_log_gbm (μ σ S : ℝ) (hS : S ≠ 0) :
    itoDrift (1 / S) (-1 / S ^ 2) (μ * S) (σ * S) = μ - σ ^ 2 / 2 := by
  unfold itoDrift
  field_simp
  ring

/-- The scalar identity `σ·S·(1/S) = σ` for `S ≠ 0`. Named for the step it marks in the
GBM log-price computation — the `dB_t` coefficient of `d(log S_t)` is `σ_X · f'(X)`, which
at `σ_X = σS`, `f' = 1/S` is the constant `σ`. The statement itself is only the algebra;
the process content lives in `itoDrift_log_gbm` and the Itô-formula layer. -/
lemma gbm_log_volatility (σ S : ℝ) (hS : S ≠ 0) :
    σ * S * (1 / S) = σ := by
  field_simp

end MathFin
