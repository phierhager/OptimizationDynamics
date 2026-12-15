/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.Bilinear
public import Mathlib.Order.SaddlePoint
public import OptimizationDynamics.Probability.FiniteControlledProcess
import OptimizationDynamics.Meta.Provenance

/-!
# The value of a finite zero-sum matrix game

The row player minimizes cost and the column player maximizes it. Existence of mixed saddle
points comes from the existing finite minimax theorem. The selected strategies need not be
unique, but their value is unique. The value is monotone and nonexpansive in the entrywise
supremum norm, which is the key estimate for the Shapley operator.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Expected cost of a finite matrix game under independent mixed actions. -/
def matrixPayoff (C : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  FiniteProbability.expectation p (fun a ↦ FiniteProbability.expectation q (C a))

/-- A mixed saddle pair, using the existing simplex and saddle-point definitions. -/
structure MatrixSaddle (C : A → B → ℝ) where
  /-- Minimizing row strategy. -/
  row : {p : A → ℝ // p ∈ simplex A}
  /-- Maximizing column strategy. -/
  col : {q : B → ℝ // q ∈ simplex B}
  /-- Neither player can improve unilaterally. -/
  isSaddle : IsSaddlePointOn (simplex A) (simplex B) (matrixPayoff C) row.1 col.1

variable [Nonempty A] [Nonempty B]

/-- The existing finite minimax theorem supplies a mixed saddle certificate. -/
theorem nonempty_matrixSaddle (C : A → B → ℝ) : Nonempty (MatrixSaddle C) := by
  classical
  obtain ⟨p, hp, q, hq, h⟩ := exists_isSaddlePointOn_matrix (Matrix.of C)
  refine ⟨⟨⟨p, hp⟩, ⟨q, hq⟩, ?_⟩⟩
  simpa only [IsSaddlePointOn, matrixPayoff, FiniteProbability.expectation,
    dotProduct, Matrix.mulVec, Matrix.of_apply, mul_comm] using h

/-- Select an attained mixed saddle point by finite minimax. -/
noncomputable def matrixSaddle (C : A → B → ℝ) : MatrixSaddle C :=
  Classical.choice (nonempty_matrixSaddle C)

/-- The unique mixed minimax cost of a finite matrix game. -/
noncomputable def matrixValue (C : A → B → ℝ) : ℝ :=
  matrixPayoff C (matrixSaddle C).row.1 (matrixSaddle C).col.1

theorem MatrixSaddle.payoff_eq_value {C : A → B → ℝ} (z : MatrixSaddle C) :
    matrixPayoff C z.row.1 z.col.1 = matrixValue C := by
  let w := matrixSaddle C
  exact le_antisymm
    ((z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2).trans
      (w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2))
    ((w.isSaddle z.row.1 z.row.2 w.col.1 w.col.2).trans
      (z.isSaddle z.row.1 z.row.2 w.col.1 w.col.2))

omit [Nonempty A] [Nonempty B] in
theorem matrixPayoff_mono {C D : A → B → ℝ} (h : ∀ a b, C a b ≤ D a b)
    {p : A → ℝ} {q : B → ℝ} (hp : p ∈ simplex A) (hq : q ∈ simplex B) :
    matrixPayoff C p q ≤ matrixPayoff D p q :=
  FiniteProbability.expectation_mono hp fun a ↦ FiniteProbability.expectation_mono hq (h a)

theorem matrixValue_mono {C D : A → B → ℝ} (h : ∀ a b, C a b ≤ D a b) :
    matrixValue C ≤ matrixValue D := by
  let z := matrixSaddle C
  let w := matrixSaddle D
  exact (z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2).trans
    ((matrixPayoff_mono h w.row.2 z.col.2).trans
      (w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2))

omit [Nonempty A] [Nonempty B] in
theorem abs_matrixPayoff_sub_le {C D : A → B → ℝ} {ε : ℝ}
    (h : ∀ a b, |C a b - D a b| ≤ ε) {p : A → ℝ} {q : B → ℝ}
    (hp : p ∈ simplex A) (hq : q ∈ simplex B) :
    |matrixPayoff C p q - matrixPayoff D p q| ≤ ε := by
  unfold matrixPayoff
  rw [← FiniteProbability.expectation_sub]
  apply FiniteProbability.abs_expectation_le hp
  intro a
  change |FiniteProbability.expectation q (C a) - FiniteProbability.expectation q (D a)| ≤ ε
  rw [← FiniteProbability.expectation_sub]
  exact FiniteProbability.abs_expectation_le hq (h a)

/-- Perturbing every matrix entry by at most `ε` perturbs its mixed value by at most `ε`. -/
@[main_result, folklore]
theorem abs_matrixValue_sub_le {C D : A → B → ℝ} {ε : ℝ}
    (h : ∀ a b, |C a b - D a b| ≤ ε) : |matrixValue C - matrixValue D| ≤ ε := by
  let z := matrixSaddle C
  let w := matrixSaddle D
  apply abs_sub_le_iff.2
  constructor
  · have hε := (abs_sub_le_iff.1 (abs_matrixPayoff_sub_le h w.row.2 z.col.2)).1
    have hC := z.isSaddle w.row.1 w.row.2 z.col.1 z.col.2
    have hD := w.isSaddle w.row.1 w.row.2 z.col.1 z.col.2
    change matrixPayoff C z.row.1 z.col.1 - matrixPayoff D w.row.1 w.col.1 ≤ ε
    linarith
  · have hε := (abs_sub_le_iff.1 (abs_matrixPayoff_sub_le h z.row.2 w.col.2)).2
    have hC := z.isSaddle z.row.1 z.row.2 w.col.1 w.col.2
    have hD := w.isSaddle z.row.1 z.row.2 w.col.1 w.col.2
    change matrixPayoff D w.row.1 w.col.1 - matrixPayoff C z.row.1 z.col.1 ≤ ε
    linarith

end OptimizationDynamics.Game
