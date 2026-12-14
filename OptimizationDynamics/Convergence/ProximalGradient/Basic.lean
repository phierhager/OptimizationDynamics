/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module


public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Dynamics.Splitting.ProximalGradient

/-!
# Convex proximal gradient

The proximal gradient step is forward–backward splitting with the gradient of
the smooth term and the subdifferential of the extended-real convex term. The
three-point inequality gives the ordinary last-iterate objective bound.
-/

public section

open Function Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {F J : H → H} {s t : Set H} {L : NNReal} {γ : ℝ} {x u : H}

/-- **Proximal gradient last-iterate rate.** For a convex smooth term with
`L`-Lipschitz gradient, a proper convex proximal term with a total subdifferential
resolvent, and `0 < γ` with `γ L ≤ 1`, the objective at iterate `n ≥ 1` exceeds
the value at any feasible comparator by at most `‖x₀ - u‖² / (2 γ n)`.
This statement differs from [beckt2009], Theorem 3.1, by using a constant
admissible step on a Hilbert space and allowing any feasible comparator. -/
@[main_result, cite beckt2009 "Theorem 3.1" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "O(1/n) objective gap")]
theorem _root_.OptimizationDynamics.proximalGradient_objective_gap_le (hf : ConvexOn ℝ s f)
    (hF : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F s) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ s) (hu : u ∈ s)
    {n : ℕ} (hn : 0 < n) :
    let x := forwardBackwardIterate γ F J x₀
    f (x n) + g (x n) - (f u + g u) ≤ ‖x₀ - u‖ ^ 2 / (2 * γ * n) := by
  dsimp only
  let x := fun k ↦ (forwardBackwardStep γ F J)^[k] x₀
  let G := fun v ↦ f v + g v
  have hx (k : ℕ) : x k ∈ s := by
    cases k with
    | zero => exact hx₀
    | succ k =>
      change (forwardBackwardStep γ F J)^[k + 1] x₀ ∈ s
      rw [Function.iterate_succ_apply']
      exact ((SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ (x k - γ • F (x k)))).1
  have hthree {v : H} (hv : v ∈ s) (k : ℕ) :
      γ * (G (x (k + 1)) - G v) ≤ (‖x k - v‖ ^ 2 - ‖x (k + 1) - v‖ ^ 2) / 2 := by
    simpa only [x, Function.iterate_succ_apply'] using
      proximalGradient_three_point hf Subset.rfl hF hL hJ hγ hstep (hx k) hv
  have hanti : Antitone (fun k ↦ G (x k)) := antitone_nat_of_succ_le fun k ↦ by
    have h := hthree (hx k) k
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith [sq_nonneg ‖x (k + 1) - x k‖]) hγ)
  have hacc (k : ℕ) : k * (γ * (G (x k) - G u)) ≤ (‖x₀ - u‖ ^ 2 - ‖x k - u‖ ^ 2) / 2 := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti (Nat.le_succ k)) (G u)) hγ.le
      have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
      rw [Nat.cast_succ]
      linarith [hthree hu k]
  change G (x n) - G u ≤ ‖x₀ - u‖ ^ 2 / (2 * γ * n)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hacc n, sq_nonneg ‖x n - u‖]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.proximalGradient_objective_sub_le_div :=
  proximalGradient_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias proximalGradient_sub_le_div := proximalGradient_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias proximalGradient_objectiveGap_le := OptimizationDynamics.proximalGradient_objective_gap_le

end OptimizationDynamics
