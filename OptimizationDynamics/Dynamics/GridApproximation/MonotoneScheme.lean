/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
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

/-!
# Monotone, stable and consistent grid schemes

The step maps the vector of values on the previous time slice to the next
one. Order preservation uses just the finite set of in-range spatial indices.
Consistency is tested on smooth functions shifted by convergent constants,
as in the half-relaxed-limit argument of Barles and Souganidis.
-/

@[expose] public section

namespace OptimizationDynamics.GridApproximation

open Filter Set Topology

/-- Order preservation of a spatial grid step. -/
def IsMonotoneStep (N : ℕ → ℕ) (step : ℕ → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ j {u v}, (∀ k ≤ N j, u k ≤ v k) → ∀ k ≤ N j, step j u k ≤ step j v k

/-- Uniform boundedness of all grid values on the time horizon. -/
def IsStable (N : ℕ → ℕ) (h : ℕ → ℝ) (T : ℝ)
    (V : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ R : ℝ, ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ N j → |V j n k| ≤ R

/-- The residual of a one-step scheme evaluated on a shifted smooth test function. -/
noncomputable def testResidual (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ)
    (step : ℕ → (ℕ → ℝ) → ℕ → ℝ) (φ : ℝ → ℝ → ℝ) (d : ℝ) (j n k : ℕ) : ℝ :=
  (φ (n * h j) (q j k) + d - step j (fun l ↦ φ ((n - 1 : ℕ) * h j) (q j l) + d) k) / h j

/-- Sequential consistency with `∂ₜu + H(x, u, ∂ₓu) = 0` at positive-time grid points
approaching the tested point with indices in the grid and level tending to infinity. -/
def IsConsistentOn (H : ℝ → ℝ → ℝ → ℝ) (J X : Set ℝ)
    (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ)
    (step : ℕ → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ (φ φt φx : ℝ → ℝ → ℝ),
    (∀ s x, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x, HasDerivAt (fun y ↦ φ s y) (φx s x) x) →
    Continuous (fun z : ℝ × ℝ ↦ φt z.1 z.2) →
    Continuous (fun z : ℝ × ℝ ↦ φx z.1 z.2) →
    ∀ t ∈ J, ∀ x ∈ X, ∀ d : ℝ, ∀ (j n k : ℕ → ℕ) (shift : ℕ → ℝ),
      Tendsto j atTop atTop → (∀ᶠ i in atTop, 0 < n i ∧ k i ≤ N (j i)) →
      Tendsto (fun i ↦ (n i : ℝ) * h (j i)) atTop (𝓝 t) →
      Tendsto (fun i ↦ q (j i) (k i)) atTop (𝓝 x) → Tendsto shift atTop (𝓝 d) →
      Tendsto (fun i ↦ testResidual q h step φ (shift i) (j i) (n i) (k i)) atTop
        (𝓝 (φt t x + H x (φ t x + d) (φx t x)))

end OptimizationDynamics.GridApproximation
