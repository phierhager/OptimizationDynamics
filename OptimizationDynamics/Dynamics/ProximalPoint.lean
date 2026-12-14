/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent

/-!
# Proximal point iteration and implicit Euler

With `J n = (Id + γ n A)⁻¹`, the update `x (n + 1) = J n (x n)` is the implicit Euler step
for the differential inclusion `x' + A x ∋ 0`.

## References

* [rockafellar1976], the proximal point algorithm.
-/

@[expose] public section

namespace OptimizationDynamics

variable {H : Type*}

/-- Proximal point iteration with step-dependent resolvent maps `J n`. -/
def proximalPoint (J : ℕ → H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => J n (proximalPoint J x₀ n)

variable {J : ℕ → H → H} {x₀ : H}

@[simp]
theorem proximalPoint_zero : proximalPoint J x₀ 0 = x₀ := rfl

theorem proximalPoint_succ (n : ℕ) : proximalPoint J x₀ (n + 1) = J n (proximalPoint J x₀ n) := rfl

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SetValuedOperator H} {γ : ℕ → ℝ}

/-- Resolvent steps satisfy the implicit Euler inclusion. -/
theorem proximalPoint_succ_sub_mem (hJ : ∀ n, A.IsResolvent (γ n) (J n)) (n : ℕ)
    (hγ : γ n ≠ 0) :
    (γ n)⁻¹ • (proximalPoint J x₀ n - proximalPoint J x₀ (n + 1)) ∈
      A (proximalPoint J x₀ (n + 1)) :=
  (SetValuedOperator.mem_resolvent_iff hγ).mp (hJ n (proximalPoint J x₀ n))

/-- On a monotone graph a nonzero positive implicit Euler step is uniquely the resolvent step. -/
theorem eq_resolvent_of_implicitEuler {J : H → H} {γ : ℝ} {x y : H} (hA : A.IsMonotone)
    (hJ : A.IsResolvent γ J) (hγ : 0 < γ) (hy : γ⁻¹ • (x - y) ∈ A y) :
    y = J x := hA.eq_of_mem_resolvent hγ.le ((SetValuedOperator.mem_resolvent_iff hγ.ne').mpr hy)
      (hJ x)

/-- Proximal point iterates driven by the supplied step-dependent resolvent maps. -/
alias resolventIteration := proximalPoint

alias resolventIteration_zero := proximalPoint_zero

alias resolventIteration_succ := proximalPoint_succ

alias resolventIteration_succ_sub_mem := proximalPoint_succ_sub_mem

end OptimizationDynamics
