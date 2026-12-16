/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Basic

/-!
# Set-valued operators on a real inner product space

The values of `A : SetValuedOperator H` are sets, so an operator can have an empty value outside
its domain or several values at one point. Maximality is with respect to inclusion of monotone
graphs. The single-valued operator API embeds by taking singleton values and using `innerSL`.

## References

* [minty1962]
* [bauschke2017], the chapter on monotone operators.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

/-- A set-valued operator on `H`. Pointwise order is inclusion of its graph. -/
abbrev SetValuedOperator (H : Type*) := H → Set H

namespace SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of the graph of `A`. -/
def IsMonotone (A : SetValuedOperator H) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ

/-- Strong monotonicity of the graph of `A`, with modulus `μ`. -/
def IsStronglyMonotone (A : SetValuedOperator H) (μ : ℝ) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ A x → v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ

/-- `A` is monotone and every monotone graph containing it is contained in it. -/
def IsMaximallyMonotone (A : SetValuedOperator H) : Prop :=
  A.IsMonotone ∧ ∀ ⦃B : SetValuedOperator H⦄, A ≤ B → B.IsMonotone → B ≤ A

/-- The pointwise sum of two operator graphs. -/
def add (A B : SetValuedOperator H) : SetValuedOperator H :=
  fun x ↦ {z | ∃ u ∈ A x, ∃ v ∈ B x, u + v = z}

/-- The zero set of `A`, including only points where zero is an operator value. -/
def zeros (A : SetValuedOperator H) : Set H := {x | 0 ∈ A x}

/-- Embed a single-valued operator in the graph API. -/
def ofFunction (T : H → H) : SetValuedOperator H := fun x ↦ {T x}

variable {A B : SetValuedOperator H} {μ : ℝ} {x y u : H}

/-- Pointwise graph addition preserves monotonicity. -/
theorem IsMonotone.add (hA : A.IsMonotone) (hB : B.IsMonotone) : (A.add B).IsMonotone := by
  rintro x y u v ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
  rw [add_sub_add_comm, inner_add_left]
  exact add_nonneg (hA ha hc) (hB hb hd)

theorem isMonotone_ofFunction_iff {T : H → H} : (ofFunction T).IsMonotone ↔
    IsMonotoneOn (fun x ↦ innerSL ℝ (T x)) univ := by
  rw [isMonotoneOn_innerSL_iff]
  constructor
  · intro h x _ y _
    exact h (mem_singleton (T x)) (mem_singleton (T y))
  · intro h x y u v hu hv
    rw [show u = T x from hu, show v = T y from hv]
    exact h (mem_univ _) (mem_univ _)

theorem IsStronglyMonotone.isMonotone (hA : A.IsStronglyMonotone μ) (hμ : 0 ≤ μ) :
    A.IsMonotone :=
  fun _ _ _ _ hu hv ↦ (mul_nonneg hμ (sq_nonneg _)).trans (hA hu hv)

/-- Two zeros of a strongly monotone operator with positive modulus coincide. -/
theorem IsStronglyMonotone.eq_of_mem_zeros (hA : A.IsStronglyMonotone μ) (hμ : 0 < μ)
    (hx : x ∈ A.zeros) (hy : y ∈ A.zeros) : x = y := by
  have h := hA (show 0 ∈ A x from hx) (show 0 ∈ A y from hy)
  simp only [sub_self, inner_zero_left] at h
  have hz : ‖x - y‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h hμ) (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz

theorem IsMaximallyMonotone.isMonotone (hA : A.IsMaximallyMonotone) : A.IsMonotone := hA.1

/-- A pair monotonically related to a maximal monotone graph belongs to the graph. -/
theorem IsMaximallyMonotone.mem_of_related (hA : A.IsMaximallyMonotone)
    (h : ∀ ⦃y v⦄, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫_ℝ) : u ∈ A x := by
  let B : SetValuedOperator H := fun z ↦ A z ∪ {w | z = x ∧ w = u}
  have hAB : A ≤ B := fun _ _ hw ↦ Or.inl hw
  have hB : B.IsMonotone := by
    intro p q a b ha hb
    rcases ha with ha | ⟨hp, ha⟩ <;> rcases hb with hb | ⟨hq, hb⟩
    · exact hA.1 ha hb
    · rw [hq, hb, ← neg_sub u a, ← neg_sub x p, inner_neg_left, inner_neg_right, neg_neg]
      exact h ha
    · simpa only [hp, ha] using h hb
    · simp [hp, ha, hq, hb]
  exact hA.2 hAB hB x (Or.inr ⟨rfl, rfl⟩)

end SetValuedOperator
end OptimizationDynamics
