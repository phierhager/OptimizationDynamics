/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.RobustError
import Mathlib.Analysis.Complex.Order

/-!
# Separable certificates for integer precision budgets

A nonnegative combination of necessary directional constraints yields a lower
bound on every feasible bit budget. Each one-dimensional minimization is over
all nonnegative integers. The theorem accepts witnesses for these minima; it
does not assume that a numerical dual solver succeeded.

The argument is weak Lagrange duality. Its use for orientation-sensitive
precision allocation and the exact rational verifier are documented in
`docs/research/precision.md`. No claim of mathematical priority is attached.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Precision

/-- The absolute error radius associated with a nonnegative integer bit count. -/
noncomputable def bitScale (b : ℕ) : ℝ := ((2 : ℝ) ^ b)⁻¹

/-- Error radii are positive at every finite precision. -/
theorem bitScale_pos (b : ℕ) : 0 < bitScale b := by
  unfold bitScale
  positivity

/-- One extra bit halves the absolute error radius. -/
theorem bitScale_succ (b : ℕ) : bitScale (b + 1) = bitScale b / 2 := by
  simp [bitScale, pow_succ, div_eq_mul_inv, mul_comm]

/-- Independent bit counts add in the exponent. -/
theorem bitScale_add (a b : ℕ) : bitScale (a + b) = bitScale a * bitScale b := by
  simp [bitScale, pow_add, mul_comm]

/-- The radius strictly decreases as precision increases. -/
theorem bitScale_strictAnti : StrictAnti bitScale := by
  apply strictAnti_nat_of_succ_lt
  intro b
  rw [bitScale_succ]
  linarith [bitScale_pos b]

/-- Adjacent-level inequalities certify a global minimum of the integer
one-coordinate Lagrangian. Its successive differences are increasing. -/
theorem precision_coordinate_minimum {c h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hnext : h * bitScale (k + 1) ≤ c) (hprev : k ≠ 0 → c ≤ h * bitScale k)
    (b : ℕ) : c * (k : ℝ) + h * bitScale k ≤ c * (b : ℝ) + h * bitScale b := by
  let f : ℕ → ℝ := fun j ↦ c * (j : ℝ) + h * bitScale j
  have hstep (j : ℕ) : f (j + 1) - f j = c - h * bitScale (j + 1) := by
    simp only [f, Nat.cast_add, Nat.cast_one, bitScale_succ]
    ring
  have hinc (j : ℕ) (hj : k ≤ j) : f j ≤ f (j + 1) := by
    have hmono := mul_le_mul_of_nonneg_left
      (bitScale_strictAnti.antitone (Nat.add_le_add_right hj 1)) hh
    have hbound := hmono.trans hnext
    linarith [hstep j]
  have hdec (j : ℕ) (hj : j < k) : f (j + 1) ≤ f j := by
    have hmono := mul_le_mul_of_nonneg_left
      (bitScale_strictAnti.antitone (show j + 1 ≤ k by omega)) hh
    have hbound := (hprev (by omega)).trans hmono
    linarith [hstep j]
  have hup : ∀ n, f k ≤ f (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hinc (k + n) (by omega))
  have hdown : ∀ n a, a + n ≤ k → f (a + n) ≤ f a := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      exact (hdec (a + n) (by omega)).trans (ih a (by omega))
  change f k ≤ f b
  rcases le_total k b with hb | hb
  · have heq : k + (b - k) = b := by omega
    simpa only [heq] using hup (b - k)
  · have heq : b + (k - b) = k := by omega
    simpa only [heq] using hdown (k - b) b (by omega)

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [Fintype κ]

/-- A separable integer Lagrange certificate bounds every feasible precision
budget. The local inequalities must hold for every nonnegative integer, not
just the finite levels sampled by a certificate-discovery program. -/
theorem precision_cost_lower_bound (base : H) (g : ι → H) (v : κ → H)
    (cost lower : ι → ℝ) (weight : κ → ℝ) (bits : ι → ℕ) (ε : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hw : ∀ j, 0 ≤ weight j)
    (hrobust : RobustBoxBound base g (fun i ↦ bitScale (bits i)) ε)
    (hlocal : ∀ i (k : ℕ), lower i ≤ cost i * (k : ℝ) +
      (∑ j, weight j * |⟪v j, g i⟫_ℝ|) * bitScale k) :
    (∑ i, lower i) - (∑ j, weight j * (ε - ⟪v j, base⟫_ℝ)) ≤
      ∑ i, cost i * (bits i : ℝ) := by
  have htest (j : κ) := hrobust.directional_constraint
    (fun i ↦ by unfold bitScale; positivity) (hv j)
  have hweighted :
      (∑ i, (∑ j, weight j * |⟪v j, g i⟫_ℝ|) * bitScale (bits i)) ≤
        ∑ j, weight j * (ε - ⟪v j, base⟫_ℝ) := by
    calc
      _ = ∑ j, weight j * (∑ i, bitScale (bits i) * |⟪v j, g i⟫_ℝ|) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        ext j
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (htest j) (hw j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hlocal i (bits i)
  rw [Finset.sum_add_distrib] at hsum
  linarith

end OptimizationDynamics.Precision
