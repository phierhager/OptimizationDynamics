/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import OptimizationDynamics.Meta.Provenance

/-! # Primitive powers from native irreducibility and positive holding entries

Native irreducibility provides positive matrix-power entries between each pair.
Positive diagonal entries extend those paths to any greater length. A finite
maximum therefore constructs a common strictly positive matrix power.
-/

@[expose] public section

open Finset

namespace Matrix

variable {S R : Type*} [Fintype S] [DecidableEq S] [Ring R] [LinearOrder R]
  [IsOrderedRing R] [PosMulStrictMono R] [Nontrivial R] {A : Matrix S S R}

/-- Native graph irreducibility and original positive diagonal entries construct
a strictly positive common power, without a supplied primitive exponent. -/
@[folklore]
theorem IsIrreducible.primitive_of_positive_diagonal (hA : IsIrreducible A)
    (hdiag : ∀ i, 0 < A i i) : IsPrimitive A := by
  classical
  have hp := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA
  choose k _hkpos hk using hp
  let M := (univ : Finset (S × S)).sup fun p ↦ k p.1 p.2
  refine ⟨hA.nonneg, M + 1, Nat.succ_pos _, ?_⟩
  intro i j
  have hpad {m n : ℕ} (hmn : m ≤ n) (hm : 0 < (A ^ m) i j) : 0 < (A ^ n) i j := by
    induction n, hmn using Nat.le_induction with
    | base => exact hm
    | succ n _hmn ih =>
      rw [pow_succ, mul_apply]
      exact (mul_pos ih (hdiag j)).trans_le (single_le_sum (fun v _ ↦
        mul_nonneg (pow_apply_nonneg hA.nonneg n i v) (hA.nonneg v j)) (mem_univ j))
  have hkM : k i j ≤ M := le_sup (f := fun p : S × S ↦ k p.1 p.2) (mem_univ (i, j))
  exact hpad (hkM.trans (Nat.le_succ M)) (hk i j)

end Matrix
