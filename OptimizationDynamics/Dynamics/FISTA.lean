/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import OptimizationDynamics.Dynamics.FixedPoint.Iteration

/-!
# FISTA iterates

Each state records the last proximal point and the next extrapolated point.
The recurrence is the constant-step FISTA algorithm of [beckt2009], with
the literature's weight and extrapolated-point indices shifted by one.
-/

@[expose] public section

namespace OptimizationDynamics.Splitting

/-- FISTA acceleration weights, with `t₀ = 1`. -/
noncomputable def fistaWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + Real.sqrt (1 + 4 * fistaWeight n ^ 2)) / 2

@[simp]
theorem fistaWeight_zero : fistaWeight 0 = 1 := rfl

theorem fistaWeight_succ (n : ℕ) :
    fistaWeight (n + 1) = (1 + Real.sqrt (1 + 4 * fistaWeight n ^ 2)) / 2 := rfl

theorem fistaWeight_sq_sub (n : ℕ) :
    fistaWeight (n + 1) ^ 2 - fistaWeight (n + 1) = fistaWeight n ^ 2 := by
  rw [fistaWeight_succ]
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 4 * fistaWeight n ^ 2 by positivity)]

theorem le_fistaWeight (n : ℕ) : ((n : ℝ) + 2) / 2 ≤ fistaWeight n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hs : 2 * fistaWeight n ≤ Real.sqrt (1 + 4 * fistaWeight n ^ 2) := by
      apply (sq_le_sq₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) n]) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    rw [fistaWeight_succ, Nat.cast_succ]
    linarith

theorem one_le_fistaWeight (n : ℕ) : 1 ≤ fistaWeight n := by
  linarith [le_fistaWeight n, Nat.cast_nonneg (α := ℝ) n]

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The next accepted and extrapolated points at iteration `n` of FISTA. -/
noncomputable def fistaStep (T : H → H) (n : ℕ) (p : H × H) : H × H :=
  let x := T p.2
  (x, x + ((fistaWeight n - 1) / fistaWeight (n + 1)) • (x - p.1))

/-- Constant-step FISTA applied to a proximal gradient map `T`. The two
coordinates are the accepted proximal iterate and the extrapolated point. -/
noncomputable def fistaIterate (T : H → H) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | n + 1 => fistaStep T n (fistaIterate T x₀ n)

/-- The FISTA trajectory satisfies the time-dependent step recurrence. -/
theorem isIteration_fistaIterate (T : H → H) (x₀ : H) :
    IsIteration (fistaStep T) (x₀, x₀) (fistaIterate T x₀) := ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem fistaIterate_zero (T : H → H) (x₀ : H) : fistaIterate T x₀ 0 = (x₀, x₀) := rfl

theorem fistaIterate_succ (T : H → H) (x₀ : H) (n : ℕ) :
    let p := fistaIterate T x₀ n
    let x := T p.2
    fistaIterate T x₀ (n + 1) =
      (x, x + ((fistaWeight n - 1) / fistaWeight (n + 1)) • (x - p.1)) := rfl

/-- A fixed-length FISTA restart uses each epoch's accepted proximal point to
start the next epoch with a fresh weight. -/
noncomputable def restartedFistaIterate (T : H → H) (steps : ℕ) (x₀ : H) (epochs : ℕ) : H :=
  (fun x ↦ (fistaIterate T x steps).1)^[epochs] x₀

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (fistaWeight fistaWeight_zero fistaWeight_succ fistaWeight_sq_sub
  le_fistaWeight one_le_fistaWeight)

@[deprecated (since := "2026-12-13")]
alias fista := Splitting.fistaIterate

@[deprecated (since := "2026-12-13")]
alias fista_zero := Splitting.fistaIterate_zero

@[deprecated (since := "2026-12-13")]
alias fista_succ := Splitting.fistaIterate_succ

@[deprecated (since := "2026-12-13")]
alias restartedFista := Splitting.restartedFistaIterate

end OptimizationDynamics
