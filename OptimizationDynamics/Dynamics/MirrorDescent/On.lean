/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanOn

/-!
# Mirror descent with a set-relative prox oracle

Starting at `x₀`, apply `P.prox x (η t • g t x)` at each round. The oracle can vary by round, as
in online mirror descent and stochastic subgradient methods. The admissible centers are in
`P.domain`, and comparisons can use any point of `P.feasible`.

## References

* [beck2003] for mirror descent and nonlinear projected subgradient methods.
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Bregman proximal step for a supplied dual observation. -/
def mirrorDescentStepOn (P : ProxOracleOn E) (q : StrongDual ℝ E) (η : ℝ) (x : E) : E :=
  P.prox x (η • q)

/-- Mirror descent with step sizes `η`, dual observations `g`, and initial center `x₀`. -/
def mirrorDescentOn (P : ProxOracleOn E) (g : ℕ → E → StrongDual ℝ E) (η : ℕ → ℝ)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    let x := mirrorDescentOn P g η x₀ t
    mirrorDescentStepOn P (g t x) (η t) x

/-- The iterates of mirror descent with the supplied step sizes and observations. -/
abbrev mirrorDescentIterateOn (P : ProxOracleOn E) (g : ℕ → E → StrongDual ℝ E) (η : ℕ → ℝ)
    (x₀ : E) : ℕ → E := mirrorDescentOn P g η x₀

variable {P : ProxOracleOn E} {g : ℕ → E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ : E}

@[simp]
theorem mirrorDescentOn_zero : mirrorDescentOn P g η x₀ 0 = x₀ := rfl

theorem mirrorDescentOn_succ (t : ℕ) :
    mirrorDescentOn P g η x₀ (t + 1) =
      P.prox (mirrorDescentOn P g η x₀ t) (η t • g t (mirrorDescentOn P g η x₀ t)) := rfl

theorem mirrorDescentOn_mem (hx₀ : x₀ ∈ P.domain) : ∀ t, mirrorDescentOn P g η x₀ t ∈ P.domain
  | 0 => hx₀
  | t + 1 => P.prox_mem (mirrorDescentOn_mem hx₀ t) _

variable {u : E} {c : ℝ}

/-- **Mirror descent at one step.** The current linearized error against a feasible `u` is
controlled by the change in Bregman divergence and the quadratic cost of the dual step.
This is the basic estimate of [beck2003], with `D(y, x) ≥ c ‖y - x‖²`. -/
theorem mirrorDescentOn_step_le (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hu : u ∈ P.feasible) (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (t : ℕ) :
    let x := mirrorDescentOn P g η x₀ t
    let y := mirrorDescentOn P g η x₀ (t + 1)
    η t * g t x (x - u) + P.regularizer.divergence u y ≤
      P.regularizer.divergence u x + η t ^ 2 * ‖g t x‖ ^ 2 / (4 * c) := by
  dsimp only
  set x := mirrorDescentOn P g η x₀ t
  set y := mirrorDescentOn P g η x₀ (t + 1)
  have hx : x ∈ P.domain := mirrorDescentOn_mem hx₀ t
  have hy : y ∈ P.domain := mirrorDescentOn_mem hx₀ (t + 1)
  let d : StrongDual ℝ E := η t • g t x
  have hprox : d (y - u) ≤ P.regularizer.divergence u x - P.regularizer.divergence u y -
      P.regularizer.divergence y x := P.prox_inequality hP hx hu d
  have habs : d (x - y) ≤ P.regularizer.divergence y x + η t ^ 2 * ‖g t x‖ ^ 2 / (4 * c) := by
    have h := P.regularizer.mul_apply_le_of_coercivePowerOn_two hD hc one_pos
      (P.domain_subset hy) hx (-(η t)) (g t x)
    rw [← neg_sub x y, map_neg, neg_mul_neg, neg_sq, mul_one, one_mul] at h
    exact h
  have hsplit : d (x - u) = d (x - y) + d (y - u) := by rw [← map_add, sub_add_sub_cancel]
  change d (x - u) + _ ≤ _
  rw [hsplit]
  linarith

end OptimizationDynamics
