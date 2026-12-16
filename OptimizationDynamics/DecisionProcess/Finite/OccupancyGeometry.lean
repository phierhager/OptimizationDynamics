/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

/-!
# Geometry of finite discounted occupancy constraints

Nonnegative discounted flow solutions form a compact convex polytope. Their total mass bounds
every coordinate, including zero rows. Closedness, convexity, and compactness hold for any real
initial vector; feasibility for a probability initial law follows from a stationary policy.
-/

@[expose] public section

open Finset Set

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- Every feasible occupancy coordinate is bounded by the total discounted mass. -/
theorem IsOccupancy.le_total_mass {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (s : S) (a : A s) :
    x s a ≤ (∑ t, μ t) / (1 - M.discount) := by
  calc
    x s a ≤ ∑ b, x s b := single_le_sum (fun b _ ↦ hx.1 s b) (mem_univ a)
    _ ≤ ∑ t, ∑ b, x t b :=
      single_le_sum (f := fun t ↦ ∑ b, x t b)
        (fun t _ ↦ sum_nonneg fun b _ ↦ hx.1 t b) (mem_univ s)
    _ = _ := hx.total_mass M

/-- Discounted nonnegativity and flow conservation are closed constraints. -/
theorem isClosed_setOf_isOccupancy (μ : S → ℝ) :
    IsClosed {x | M.IsOccupancy μ x} := by
  have hpos : IsClosed {x : (s : S) → A s → ℝ | ∀ s a, 0 ≤ x s a} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)
  have hflow : IsClosed {x : (s : S) → A s → ℝ | ∀ t,
      (∑ a, x t a) = μ t + M.discount * ∑ s, ∑ a, x s a * M.transition s a t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_eq (by fun_prop) (by fun_prop)
  exact hpos.inter hflow

/-- Discounted occupancy flow constraints form a convex set. -/
theorem convex_setOf_isOccupancy (μ : S → ℝ) : Convex ℝ {x | M.IsOccupancy μ x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s c ↦ add_nonneg (mul_nonneg ha (hx.1 s c)) (mul_nonneg hb (hy.1 s c)), ?_⟩
  intro t
  change (∑ c, (a * x t c + b * y t c)) = μ t + M.discount *
    ∑ s, ∑ c, (a * x s c + b * y s c) * M.transition s c t
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [hx.2 t, hy.2 t]
  calc
    a * (μ t + M.discount * ∑ s, ∑ c, x s c * M.transition s c t) +
        b * (μ t + M.discount * ∑ s, ∑ c, y s c * M.transition s c t) =
        (a + b) * μ t + M.discount *
          (a * (∑ s, ∑ c, x s c * M.transition s c t) +
            b * (∑ s, ∑ c, y s c * M.transition s c t)) := by ring
    _ = _ := by rw [hab, one_mul]

/-- Discounted occupancies form a compact polytope, even if the constraints are infeasible. -/
@[main_result, folklore]
theorem isCompact_setOf_isOccupancy (μ : S → ℝ) :
    IsCompact {x | M.IsOccupancy μ x} := by
  apply (isCompact_Icc (a := (0 : (s : S) → A s → ℝ))
    (b := fun _ _ ↦ (∑ t, μ t) / (1 - M.discount))).of_isClosed_subset
      (M.isClosed_setOf_isOccupancy μ)
  exact fun x hx ↦ ⟨hx.1, fun s a ↦ hx.le_total_mass M s a⟩

end OptimizationDynamics.FiniteMDP
