/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Gram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Signed Gram divisibility and a three-dimensional obstruction
-/

open GaussianInt
open scoped BigOperators

example : (pointContent {⟨3, 3⟩, ⟨-4, 4⟩} : GaussianInt) ∣
    (⟨3, 3⟩ : GaussianInt) * star ⟨-4, 4⟩ := by
  apply pointContent_dvd_mul_star <;> simp

-- In dimension three, the anchored triangle has all three squared distances
-- equal to two, while the mutual inner product is one.
example :
    let v : Fin 3 → ℤ := ![1, 1, 0]
    let w : Fin 3 → ℤ := ![1, 0, 1]
    let content := Nat.gcd (∑ i, (v i)^2).natAbs
      (Nat.gcd (∑ i, (w i)^2).natAbs (∑ i, (v i-w i)^2).natAbs)
    content = 2 ∧ ¬ (content : ℤ) ∣ ∑ i, v i*w i := by
  norm_num [Fin.sum_univ_succ]
