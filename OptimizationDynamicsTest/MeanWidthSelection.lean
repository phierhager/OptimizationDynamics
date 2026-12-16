/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Certificates.FiniteCut
public import OptimizationDynamics.Complexity.Precision.DirectionalRounding
public import OptimizationDynamics.Geometry.MeanWidth.ApproximationBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Conserved rational flow, relative price budgets and a cardinality obstruction. -/

public section

namespace OptimizationDynamicsTest.MeanWidthSelection

open OptimizationDynamics

def pathFlow (q : ℚ) (u v : Fin 3) : ℚ :=
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then q else 0

/-- Source/sink separation crosses the path even though its middle vertex is
unconstrained by the chosen cut. Conservation is checked at that vertex. -/
theorem path_cut (q : ℚ) (hq : 0 ≤ q) (side : Finset (Fin 3))
    (hs : 0 ∈ side) (ht : 1 ∉ side) :
    q ≤ FiniteCut.cutCapacity (pathFlow q) side := by
  have h := FiniteCut.weak_duality (pathFlow q) (pathFlow q) 0 1 side hs ht
    (by intro u v; unfold pathFlow; split_ifs <;> simp_all)
    (by intro _ _; exact le_rfl)
    (by
      intro u hu hv
      fin_cases u <;> simp_all [FiniteCut.divergence, pathFlow])
  simpa [FiniteCut.divergence, pathFlow, Fin.sum_univ_succ] using h

example : 1 / MeanWidthBudget.factor 8 - 1 = (1 / 128 : ℝ) := by
  have h := MeanWidthBudget.reciprocal_excess (n := 8) (by decide)
  norm_num at h ⊢
  exact h

example : MeanWidthBudget.factor 0 ^ 2 ≤ (0 : ℝ) := by
  simpa using MeanWidthBudget.factor_sq_le 0

example (penalty : ℝ) : min 0 ((8 / 5 : ℝ) * penalty - 2) < penalty - 1 :=
  MeanWidthBudget.cardinality_one_unsupported penalty

example : (⌊((10 : ℚ) - 1) * (1 / 5)⌋ + ⌊((10 : ℚ) - 1) * (3 / 10)⌋ +
    ⌊((10 : ℚ) - 1) * (3 / 10)⌋ + ⌊((10 : ℚ) - 1) * (1 / 5)⌋ : ℤ) = 10 - 4 := by
  norm_num

end OptimizationDynamicsTest.MeanWidthSelection
